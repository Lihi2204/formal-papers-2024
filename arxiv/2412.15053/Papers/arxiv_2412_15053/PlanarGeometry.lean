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
public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Green.Examples.CurveArea.Winding
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Planar geometry of simple polygons

This module develops the planar Jordan-domain geometry for simple polygons `poly : Polygon ℂ n`
used throughout the formalization of `arXiv:2412.15053`:

* Triangle filled hulls and Observation 1 (`edge_covering_endpoints_obs`, `main.tex:267-275`):
  a guard sees a boundary segment `s ⊆ ∂P` if and only if it sees both endpoints of `s`.
* Equivalence of `IsStarShaped` with guarding the boundary (`isStarShaped_iff_sees_boundary`).
* Absolute continuity of `poly.boundaryParam` on `[0, n]` and orientation equivalence
  `IsCCW poly ↔ 0 < signedArea poly`.
* Left-normal interior / right-normal exterior theorem along every edge of a CCW simple polygon,
  yielding the supporting-halfplane necessity lemma (`sees_edgeInterior_implies_cross_nonneg`).
* Chord-splitting properties for internal diagonals and visibility chords.

## Main results

* `Papers.arxiv_2412_15053.convexHull_triangle_subset_polyRegion`: if all three sides of a
  triangle lie in `polyRegion poly`, then the entire closed triangle lies in `polyRegion poly`.
* `Papers.arxiv_2412_15053.edge_covering_endpoints_obs`: **Observation 1**
  (`edge-covering-endpoints-obs`, `main.tex:267-270`).
* `Papers.arxiv_2412_15053.isStarShaped_iff_sees_boundary`: a simple polygon is star-shaped
  iff a single guard in `polyRegion poly` sees its entire boundary.
* `Papers.arxiv_2412_15053.absolutelyContinuousOnInterval_boundaryParam`: `poly.boundaryParam`
  is absolutely continuous on `[0, n]`.
* `Papers.arxiv_2412_15053.isCCW_iff_signedArea_pos`: a simple polygon is counter-clockwise
  iff its shoelace signed area is positive.
* `Papers.arxiv_2412_15053.edge_left_mem_polyInterior_and_right_notMem`: at every interior
  point of an edge of a CCW simple polygon, the leftward normal points into `polyInterior poly`
  and the rightward normal points outside `polyRegion poly`.
* `Papers.arxiv_2412_15053.sees_edgeInterior_implies_cross_nonneg`: any guard seeing an
  interior point of a directed edge `e` of a CCW simple polygon lies in its closed left
  halfplane.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Topology MeasureTheory

/-! ### Filled-hull monotonicity, triangles, and Observation 1 -/

/-- Any compact subset `K ⊆ polyRegion poly` has its filled hull contained in `polyRegion poly`. -/
theorem filledHull_subset_polyRegion {n : ℕ} {poly : Polygon ℂ n} {K : Set ℂ}
    (hK : K ⊆ polyRegion poly) : TauCeti.filledHull K ⊆ polyRegion poly := by
  rw [polyRegion_eq] at hK ⊢
  intro x hx
  by_contra hnot
  have hcomp :
      connectedComponentIn (poly.boundary ℝ)ᶜ x ⊆ (TauCeti.filledHull (poly.boundary ℝ))ᶜ := by
    intro y hy hyP
    exact hnot ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hy).mp hyP)
  have hsub : connectedComponentIn (poly.boundary ℝ)ᶜ x ⊆ Kᶜ :=
    hcomp.trans (Set.compl_subset_compl.mpr hK)
  have hconn : IsPreconnected (connectedComponentIn (poly.boundary ℝ)ᶜ x) :=
    isPreconnected_connectedComponentIn
  have hxmem : x ∈ connectedComponentIn (poly.boundary ℝ)ᶜ x :=
    mem_connectedComponentIn (fun h => hnot (TauCeti.subset_filledHull h))
  have hle : connectedComponentIn (poly.boundary ℝ)ᶜ x ⊆ connectedComponentIn Kᶜ x :=
    hconn.subset_connectedComponentIn hxmem hsub
  exact hnot (TauCeti.mem_filledHull_iff.mpr ((TauCeti.mem_filledHull_iff.mp hx).subset hle))

/-- The frontier of the convex hull of three points lies in the union of its three closed sides. -/
theorem frontier_convexHull_triple_subset_sides (a b c : ℂ) :
    frontier (convexHull ℝ ({a, b, c} : Set ℂ)) ⊆
      segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  intro x hx
  have hfin : ({a, b, c} : Set ℂ).Finite := by simp
  have hcl : IsClosed (convexHull ℝ ({a, b, c} : Set ℂ)) :=
    (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hxmem : x ∈ convexHull ℝ ({a, b, c} : Set ℂ) := hcl.frontier_subset hx
  rw [convexHull_insert (by simp : ({b, c} : Set ℂ).Nonempty),
    convexHull_pair] at hxmem
  -- Represent `x = r • a + s • b + t • c` with `r, s, t ≥ 0`, `r + s + t = 1`.
  obtain ⟨y, hy, r, u, hr, hu, hru, rfl⟩ := by
    simpa only [convexJoin_singleton_left, mem_iUnion] using hxmem
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hy
  have hcomb : r • a + u • (p • b + q • c) = r • a + (u * p) • b + (u * q) • c := by
    rw [smul_add, mul_smul, mul_smul, add_assoc]
  have hsum : r + u * p + u * q = 1 := by
    calc
      r + u * p + u * q = r + u * (p + q) := by ring
      _ = r + u * 1 := by rw [hpq]
      _ = 1 := by linarith
  by_cases hdet : orient a b c = 0
  · -- Degenerate (collinear) triangle: `x` lies on one of the three sides.
    by_cases hab : b = a
    · subst hab
      refine Or.inl (Or.inr ?_)
      rw [hcomb]
      have h1 : r • b + (u * p) • b + (u * q) • c = (r + u * p) • b + (u * q) • c := by module
      rw [h1]
      exact ⟨r + u * p, u * q, add_nonneg hr (mul_nonneg hu hp), mul_nonneg hu hq, by linarith, rfl⟩
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab
      have hcol : ∃ lam : ℝ, c - a = lam • (b - a) := by
        simp only [orient_eq_cross, cross_eq_re_im] at hdet
        by_cases hre : (b - a).re ≠ 0
        · refine ⟨(c - a).re / (b - a).re, Complex.ext ?_ ?_⟩
          · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            field_simp [hre]
          · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]
            field_simp [hre]
            linarith
        · push Not at hre
          have him : (b - a).im ≠ 0 := by
            intro him
            exact hba (Complex.ext (by simpa using hre) (by simpa using him))
          refine ⟨(c - a).im / (b - a).im, Complex.ext ?_ ?_⟩
          · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, hre, mul_zero]
            rw [hre, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact (mul_eq_zero.mp hdet).resolve_left him
          · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]
            field_simp [him]
      obtain ⟨lam, hlam⟩ := hcol
      have hca : c = a + lam • (b - a) := by rw [← hlam]; abel
      set τ := u * p + u * q * lam
      have hx_eq : r • a + u • (p • b + q • c) = a + τ • (b - a) := by
        rw [hcomb, hca]
        have hr1 : r = 1 - u * p - u * q := by linarith
        rw [hr1]
        dsimp only [τ]
        module
      have hmem_seg : ∀ {α β : ℝ}, α ≤ τ → τ ≤ β →
          a + τ • (b - a) ∈ segment ℝ (a + α • (b - a)) (a + β • (b - a)) := by
        intro α β hα hβ
        rcases eq_or_lt_of_le (hα.trans hβ) with h | hlt
        · have hτα : τ = α := le_antisymm (h ▸ hβ) hα
          subst hτα; subst h
          exact left_mem_segment _ _ _
        · rw [segment_eq_image']
          refine ⟨(τ - α) / (β - α), ⟨div_nonneg (sub_nonneg.mpr hα) (sub_nonneg.mpr hlt.le),
            (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hβ α)⟩, ?_⟩
          have hne : β - α ≠ 0 := sub_ne_zero.mpr hlt.ne'
          dsimp only
          have h1 : a + β • (b - a) - (a + α • (b - a)) = (β - α) • (b - a) := by module
          rw [h1, smul_smul, div_mul_cancel₀ _ hne]
          module
      have hup_nn : 0 ≤ u * p := mul_nonneg hu hp
      have huq_nn : 0 ≤ u * q := mul_nonneg hu hq
      have hupq_le : u * p + u * q ≤ 1 := by linarith
      rw [hx_eq]
      by_cases h01 : 0 ≤ τ ∧ τ ≤ 1
      · left; left
        simpa using hmem_seg h01.1 h01.2
      · by_cases hlam0 : lam ≤ 0
        · right
          have hlo : lam ≤ τ := by nlinarith
          have hhi : τ ≤ 1 := by nlinarith
          have hτ0 : τ ≤ 0 := by
            by_contra hpos
            exact h01 ⟨le_of_not_ge hpos, hhi⟩
          rw [hca]
          simpa using hmem_seg hlo hτ0
        · push Not at hlam0
          by_cases hlam1 : lam ≤ 1
          · exfalso
            exact h01 ⟨by nlinarith, by nlinarith⟩
          · push Not at hlam1
            left; right
            have hlo : 0 ≤ τ := by nlinarith
            have hhi : τ ≤ lam := by nlinarith
            have h1τ : 1 ≤ τ := by
              by_contra hlt
              exact h01 ⟨hlo, le_of_not_ge hlt⟩
            rw [hca]
            simpa using hmem_seg h1τ hhi
  · -- Non-degenerate triangle: if all 3 barycentric weights are strictly positive, `x ∈ interior`.
    by_cases hr0 : r = 0
    · subst hr0
      have hu1 : u = 1 := by linarith
      subst hu1
      exact Or.inl (Or.inr (by rw [zero_smul, zero_add, one_smul]; exact ⟨p, q, hp, hq, hpq, rfl⟩))
    by_cases hup0 : u * p = 0
    · rcases mul_eq_zero.mp hup0 with rfl | rfl
      · have hr1 : r = 1 := by linarith
        subst hr1
        exact Or.inl (Or.inl (by simp [left_mem_segment]))
      · have hq1 : q = 1 := by linarith
        subst hq1
        right
        rw [segment_symm]
        exact ⟨r, u, hr, hu, hru, by simp⟩
    by_cases huq0 : u * q = 0
    · rcases mul_eq_zero.mp huq0 with rfl | rfl
      · have hr1 : r = 1 := by linarith
        subst hr1
        exact Or.inl (Or.inl (by simp [left_mem_segment]))
      · have hp1 : p = 1 := by linarith
        subst hp1
        exact Or.inl (Or.inl ⟨r, u, hr, hu, hru, by simp⟩)
    -- All three barycentric coordinates `r, u*p, u*q` are strictly positive: show `x ∈ interior`.
    exfalso
    apply hx.2
    have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have huppos : 0 < u * p := lt_of_le_of_ne (mul_nonneg hu hp) (Ne.symm hup0)
    have huqpos : 0 < u * q := lt_of_le_of_ne (mul_nonneg hu hq) (Ne.symm huq0)
    -- Define the continuous barycentric coordinate map `ℂ → ℝ × ℝ × ℝ`.
    let f1 : ℂ → ℝ := fun z => orient z b c / orient a b c
    let f2 : ℂ → ℝ := fun z => orient a z c / orient a b c
    let f3 : ℂ → ℝ := fun z => orient a b z / orient a b c
    have hf1 : Continuous f1 := by
      dsimp only [f1]; simp only [orient_eq_cross, cross_eq_re_im]
      fun_prop
    have hf2 : Continuous f2 := by
      dsimp only [f2]; simp only [orient_eq_cross, cross_eq_re_im]
      fun_prop
    have hf3 : Continuous f3 := by
      dsimp only [f3]; simp only [orient_eq_cross, cross_eq_re_im]
      fun_prop
    have hval1 : f1 (r • a + u • (p • b + q • c)) = r := by
      dsimp only [f1]
      rw [hcomb]
      have hnum : orient (r • a + (u * p) • b + (u * q) • c) b c = r * orient a b c := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have : r = 1 - u * p - u * q := by linarith
        rw [this]; ring
      rw [hnum, mul_div_cancel_right₀ _ hdet]
    have hval2 : f2 (r • a + u • (p • b + q • c)) = u * p := by
      dsimp only [f2]
      rw [hcomb]
      have hnum : orient a (r • a + (u * p) • b + (u * q) • c) c = (u * p) * orient a b c := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have : r = 1 - u * p - u * q := by linarith
        rw [this]; ring
      rw [hnum, mul_div_cancel_right₀ _ hdet]
    have hval3 : f3 (r • a + u • (p • b + q • c)) = u * q := by
      dsimp only [f3]
      rw [hcomb]
      have hnum : orient a b (r • a + (u * p) • b + (u * q) • c) = (u * q) * orient a b c := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have : r = 1 - u * p - u * q := by linarith
        rw [this]; ring
      rw [hnum, mul_div_cancel_right₀ _ hdet]
    let U : Set ℂ := {z | 0 < f1 z ∧ 0 < f2 z ∧ 0 < f3 z}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const hf1).inter
        ((isOpen_lt continuous_const hf2).inter (isOpen_lt continuous_const hf3))
    have hxU : r • a + u • (p • b + q • c) ∈ U :=
      ⟨by rw [hval1]; exact hrpos, by rw [hval2]; exact huppos, by rw [hval3]; exact huqpos⟩
    have hUsub : U ⊆ convexHull ℝ ({a, b, c} : Set ℂ) := by
      intro z ⟨h1, h2, h3⟩
      have hsumz : f1 z + f2 z + f3 z = 1 := by
        dsimp only [f1, f2, f3]
        have hnum : orient z b c + orient a z c + orient a b z = orient a b c := by
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.sub_re, Complex.sub_im]
          ring
        rw [← add_div, ← add_div, hnum, div_self hdet]
      have hreconst : f1 z • a + f2 z • b + f3 z • c = z := by
        dsimp only [f1, f2, f3]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          field_simp [hdet]
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.sub_re, Complex.sub_im]
          ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          field_simp [hdet]
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.sub_re, Complex.sub_im]
          ring
      have h23pos : 0 < f2 z + f3 z := add_pos h2 h3
      have hy_seg : (f2 z / (f2 z + f3 z)) • b + (f3 z / (f2 z + f3 z)) • c ∈
          segment ℝ b c := by
        refine ⟨f2 z / (f2 z + f3 z), f3 z / (f2 z + f3 z),
          div_nonneg h2.le h23pos.le, div_nonneg h3.le h23pos.le, ?_, rfl⟩
        rw [← add_div, div_self h23pos.ne']
      rw [convexHull_insert (by simp : ({b, c} : Set ℂ).Nonempty), convexHull_pair]
      simp only [convexJoin_singleton_left, mem_iUnion]
      refine ⟨(f2 z / (f2 z + f3 z)) • b + (f3 z / (f2 z + f3 z)) • c, hy_seg,
        f1 z, f2 z + f3 z, h1.le, h23pos.le, by linarith, ?_⟩
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23pos.ne',
        mul_div_cancel₀ _ h23pos.ne', ← add_assoc, hreconst]
    exact mem_interior.mpr ⟨U, hUsub, hUopen, hxU⟩

/-- If all three closed sides of a triangle `△ a b c` lie in `polyRegion poly`, then the entire
closed triangle `convexHull ℝ {a, b, c}` lies in `polyRegion poly`. -/
theorem convexHull_triangle_subset_polyRegion {n : ℕ} {poly : Polygon ℂ n} {a b c : ℂ}
    (hab : Sees poly a b) (hbc : Sees poly b c) (hca : Sees poly c a) :
    convexHull ℝ ({a, b, c} : Set ℂ) ⊆ polyRegion poly := by
  have hfin : ({a, b, c} : Set ℂ).Finite := by simp
  have hbdd : Bornology.IsBounded (convexHull ℝ ({a, b, c} : Set ℂ)) :=
    (hfin.isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hsub := TauCeti.subset_filledHull_of_frontier_subset hbdd
    (frontier_convexHull_triple_subset_sides a b c)
  have hsides : segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a ⊆ polyRegion poly :=
    union_subset (union_subset hab.segment_subset hbc.segment_subset) hca.segment_subset
  exact hsub.trans (filledHull_subset_polyRegion hsides)

/-- **Observation 1 (`edge-covering-endpoints-obs`, `main.tex:267-275`)**: A guard `g` covers a
segment `s = segment ℝ a b ⊆ poly.boundary ℝ` (or any segment `s ⊆ polyRegion poly`) if and only
if `g` sees both endpoints `a` and `b`. -/
theorem edge_covering_endpoints_obs {n : ℕ} {poly : Polygon ℂ n} {g a b : ℂ}
    (hs : segment ℝ a b ⊆ polyRegion poly) :
    (∀ x ∈ segment ℝ a b, Sees poly g x) ↔ Sees poly g a ∧ Sees poly g b := by
  refine ⟨fun h => ⟨h a (left_mem_segment ℝ a b), h b (right_mem_segment ℝ a b)⟩, ?_⟩
  rintro ⟨hga, hgb⟩ x hx
  have htri : convexHull ℝ ({g, a, b} : Set ℂ) ⊆ polyRegion poly :=
    convexHull_triangle_subset_polyRegion hga (sees_iff.mpr hs) hgb.symm
  have hg_mem : g ∈ convexHull ℝ ({g, a, b} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hx_mem : x ∈ convexHull ℝ ({g, a, b} : Set ℂ) :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hx
  exact sees_iff.mpr (((convex_convexHull ℝ _).segment_subset hg_mem hx_mem).trans htri)

/-- Corollary of Observation 1 for a segment contained in `poly.boundary ℝ`. -/
theorem edge_covering_endpoints_obs_boundary {n : ℕ} {poly : Polygon ℂ n} {g a b : ℂ}
    (hs : segment ℝ a b ⊆ poly.boundary ℝ) :
    (∀ x ∈ segment ℝ a b, Sees poly g x) ↔ Sees poly g a ∧ Sees poly g b :=
  edge_covering_endpoints_obs (hs.trans (boundary_subset_polyRegion poly))

/-- A point `q ∈ polyRegion poly` lies in the kernel of a simple polygon iff `q` sees every point
on `poly.boundary ℝ`. -/
theorem mem_kernel_iff_sees_boundary {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) {q : ℂ} :
    q ∈ kernel poly ↔ q ∈ polyRegion poly ∧ ∀ x ∈ poly.boundary ℝ, Sees poly q x := by
  rw [mem_kernel_iff]
  refine ⟨fun ⟨hq, hall⟩ => ⟨hq, fun x hx => hall x (boundary_subset_polyRegion poly hx)⟩, ?_⟩
  rintro ⟨hq, hbd⟩
  refine ⟨hq, fun p hp => ?_⟩
  by_cases hpq : p = q
  · subst hpq
    exact sees_self_iff.mpr hq
  · -- Shoot the ray from `q` through `p`; since `polyRegion poly` is compact, it leaves at a
    -- boundary point `x` with `p ∈ segment ℝ q x`.
    let d := p - q
    have hd : d ≠ 0 := sub_ne_zero.mpr hpq
    let T := {t : ℝ | 1 ≤ t ∧ q + t • d ∈ polyRegion poly}
    have hTne : T.Nonempty := ⟨1, le_rfl, by simp [d, hp]⟩
    have hTbdd : BddAbove T := by
      obtain ⟨R, hR⟩ := (isCompact_polyRegion h).isBounded.subset_closedBall q
      refine ⟨R / ‖d‖ + 1, fun t ht => ?_⟩
      have hdist : dist (q + t • d) q ≤ R := Metric.mem_closedBall.mp (hR ht.2)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (le_trans zero_le_one ht.1)] at hdist
      have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      have : t ≤ R / ‖d‖ := (le_div_iff₀ hdpos).mpr hdist
      linarith
    set tMax := sSup T
    have htMax_ge : 1 ≤ tMax := le_csSup hTbdd ⟨le_rfl, by simp [d, hp]⟩
    have hTclosed : IsClosed T :=
      isClosed_Ici.inter ((isClosed_polyRegion h).preimage (by fun_prop))
    have htMax_mem : q + tMax • d ∈ polyRegion poly :=
      (hTclosed.csSup_mem hTne hTbdd).2
    have htMax_bd : q + tMax • d ∈ poly.boundary ℝ := by
      rw [← frontier_polyRegion h, frontier, (isClosed_polyRegion h).closure_eq]
      refine ⟨htMax_mem, fun hint => ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
      have hstep : tMax + ε / (2 * ‖d‖) ∈ T := by
        refine ⟨by linarith [div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hd))], ?_⟩
        apply interior_subset (hball _)
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : q + (tMax + ε / (2 * ‖d‖)) • d - (q + tMax • d) =
            (ε / (2 * ‖d‖)) • d := by
          rw [add_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hd)))]
        have hdne : ‖d‖ ≠ 0 := (norm_pos_iff.mpr hd).ne'
        field_simp [hdne]
        linarith
      have hle := le_csSup hTbdd hstep
      linarith [div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hd))]
    have hqsees : Sees poly q (q + tMax • d) := hbd _ htMax_bd
    have hp_seg : p ∈ segment ℝ q (q + tMax • d) := by
      rw [segment_eq_image']
      have htpos : 0 < tMax := lt_of_lt_of_le zero_lt_one htMax_ge
      refine ⟨1 / tMax, ⟨div_nonneg zero_le_one htpos.le,
        (div_le_one htpos).mpr htMax_ge⟩, ?_⟩
      dsimp only
      rw [add_sub_cancel_left, smul_smul, one_div_mul_cancel htpos.ne', one_smul]
      simp [d]
    exact sees_iff.mpr ((segment_subset_segment_of_mem_left hp_seg).trans hqsees.segment_subset)
where
  segment_subset_segment_of_mem_left {a b c : ℂ} (hb : b ∈ segment ℝ a c) :
      segment ℝ a b ⊆ segment ℝ a c :=
    (convex_segment a c).segment_subset (left_mem_segment ℝ a c) hb

/-- A simple polygon is star-shaped iff some point of `polyRegion poly` sees its entire boundary. -/
theorem isStarShaped_iff_sees_boundary {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) :
    IsStarShaped poly ↔ ∃ q ∈ polyRegion poly, ∀ x ∈ poly.boundary ℝ, Sees poly q x := by
  rw [isStarShaped_iff, Set.Nonempty]
  simp only [mem_kernel_iff_sees_boundary h]

/-! ### Absolute continuity, Jordan orientation, and signed area -/

/-- On `[i, i + 1]`, `poly.boundaryParam t` equals
`poly i + (t - i) • (poly (nextVertex i) - poly i)`. -/
theorem boundaryParam_eq_of_mem_Icc {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    poly.boundaryParam t = poly i + (t - (i : ℝ)) • (poly (nextVertex i) - poly i) := by
  have hs : t - (i : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := poly.boundaryParam_natCast_add i hs
  have hadd : ((i : ℕ) : ℝ) + (t - (i : ℝ)) = t := by ring
  rw [hadd] at h
  rw [h]
  simp only [Polygon.edgePath, AffineMap.lineMap_apply_module', nextVertex_eq_finRotate]
  module

/-- `poly.boundaryParam` is polygonal (hence absolutely continuous) on `[0, n]`. -/
theorem absolutelyContinuousOnInterval_boundaryParam {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    AbsolutelyContinuousOnInterval poly.boundaryParam 0 n := by
  refine AbsolutelyContinuousOnInterval.of_affine_subdivision
    (N := n) (s := fun k : Fin (n + 1) => (k : ℝ))
    (fun a b hab => Nat.cast_lt.mpr hab) (by simp) (by simp) ?_
  intro i t ht
  have ht' : t ∈ Icc (i : ℝ) ((i : ℝ) + 1) := by
    simpa [Fin.val_castSucc, Fin.val_succ, Nat.cast_add] using ht
  have hval := boundaryParam_eq_of_mem_Icc poly i ht'
  have h0 := boundaryParam_eq_of_mem_Icc poly i (by simp : (i : ℝ) ∈ Icc (i : ℝ) ((i : ℝ) + 1))
  have h1 := boundaryParam_eq_of_mem_Icc poly i
    (by simp : (i : ℝ) + 1 ∈ Icc (i : ℝ) ((i : ℝ) + 1))
  have hdiv : ((t - ((i.castSucc : ℕ) : ℝ)) / (((i.succ : ℕ) : ℝ) - ((i.castSucc : ℕ) : ℝ))) =
      t - (i : ℝ) := by
    simp [Fin.val_castSucc, Fin.val_succ, Nat.cast_add]
  rw [hdiv]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [hval, h0, h1]
  simp only [sub_self, zero_smul, add_zero, add_sub_cancel_left, one_smul]

/-- On the open edge interval `(i, i + 1)`, `poly.boundaryParam` has derivative
`poly (nextVertex i) - poly i`. -/
theorem hasDerivAt_boundaryParam_of_mem_Ioo {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (i : Fin n)
    {t : ℝ} (ht : t ∈ Ioo (i : ℝ) ((i : ℝ) + 1)) :
    HasDerivAt poly.boundaryParam (poly (nextVertex i) - poly i) t := by
  have heq : poly.boundaryParam =ᶠ[𝓝 t]
      fun s : ℝ => poly i + (s - (i : ℝ)) • (poly (nextVertex i) - poly i) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact boundaryParam_eq_of_mem_Icc poly i (Ioo_subset_Icc_self hs)
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd : HasDerivAt (fun s : ℝ => (s - (i : ℝ)) • (poly (nextVertex i) - poly i))
      ((1 : ℝ) • (poly (nextVertex i) - poly i)) t :=
    ((hasDerivAt_id t).sub_const (i : ℝ)).smul_const (poly (nextVertex i) - poly i)
  simpa using hd.const_add (poly i)

/-- The image of `uIcc 0 n` under `poly.boundaryParam` is `poly.boundary ℝ`. -/
theorem image_boundaryParam_uIcc {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    poly.boundaryParam '' uIcc (0 : ℝ) n = poly.boundary ℝ := by
  rw [uIcc_of_le (Nat.cast_nonneg n)]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, _, rfl⟩
    exact poly.boundaryParam_mem_boundary t
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := poly.exists_mem_Ico_boundaryParam_eq hx
    exact ⟨t, Ico_subset_Icc_self ht, rfl⟩

/-- `poly.boundaryParam` is closed on `[0, n]`. -/
theorem boundaryParam_zero_eq_natCast {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    poly.boundaryParam 0 = poly.boundaryParam n := by
  simpa using (poly.periodic_boundaryParam 0).symm

/-- The integral signed area `TauCeti.signedArea poly.boundaryParam 0 n` equals the shoelace
formula `signedArea poly`. -/
theorem tauCeti_signedArea_boundaryParam {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    TauCeti.signedArea poly.boundaryParam 0 n = signedArea poly := by
  rw [TauCeti.signedArea_def, signedArea_eq, one_div, inv_mul_eq_div]
  congr 1
  have hint : ∀ k : ℕ, k < n →
      IntervalIntegrable (fun t =>
        (poly.boundaryParam t).re * (deriv poly.boundaryParam t).im -
          (poly.boundaryParam t).im * (deriv poly.boundaryParam t).re)
        volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    let i : Fin n := ⟨k, hk⟩
    have hconst : ∀ᵐ t ∂volume, t ∈ uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
        (poly.boundaryParam t).re * (deriv poly.boundaryParam t).im -
          (poly.boundaryParam t).im * (deriv poly.boundaryParam t).re =
        cross (poly i) (poly (nextVertex i)) := by
      have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) :=
        ae_iff.mpr (by simp)
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le (by exact_mod_cast Nat.le_succ k)] at hmem
      have htIoo : t ∈ Ioo (i : ℝ) ((i : ℝ) + 1) := by
        refine ⟨hmem.1, lt_of_le_of_ne ?_ ?_⟩
        · simpa [Nat.cast_add] using hmem.2
        · simpa [Nat.cast_add] using ht
      have hderiv := (hasDerivAt_boundaryParam_of_mem_Ioo poly i htIoo).deriv
      have hval := boundaryParam_eq_of_mem_Icc poly i (Ioo_subset_Icc_self htIoo)
      rw [hderiv, hval]
      simp only [cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    exact intervalIntegrable_const.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hconst.mono fun t ht h => (ht h).symm))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t => (poly.boundaryParam t).re * (deriv poly.boundaryParam t).im -
      (poly.boundaryParam t).im * (deriv poly.boundaryParam t).re)
    (a := fun k : ℕ => (k : ℝ)) hint
  rw [Nat.cast_zero] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range
    (fun k => ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (poly.boundaryParam t).re * (deriv poly.boundaryParam t).im -
        (poly.boundaryParam t).im * (deriv poly.boundaryParam t).re)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ᵐ t ∂volume, t ∈ uIoc ((i : ℕ) : ℝ) (((i : ℕ) + 1 : ℕ) : ℝ) →
      (poly.boundaryParam t).re * (deriv poly.boundaryParam t).im -
        (poly.boundaryParam t).im * (deriv poly.boundaryParam t).re =
      cross (poly i) (poly (nextVertex i)) := by
    have hne : ∀ᵐ t ∂volume, t ≠ (((i : ℕ) + 1 : ℕ) : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le (by exact_mod_cast Nat.le_succ (i : ℕ))] at hmem
    have htIoo : t ∈ Ioo (i : ℝ) ((i : ℝ) + 1) := by
      refine ⟨hmem.1, lt_of_le_of_ne ?_ ?_⟩
      · simpa [Nat.cast_add] using hmem.2
      · simpa [Nat.cast_add] using ht
    have hderiv := (hasDerivAt_boundaryParam_of_mem_Ioo poly i htIoo).deriv
    have hval := boundaryParam_eq_of_mem_Icc poly i (Ioo_subset_Icc_self htIoo)
    rw [hderiv, hval]
    simp only [cross_eq_re_im]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  rw [intervalIntegral.integral_congr_ae hconst, intervalIntegral.integral_const]
  simp [Nat.cast_add]

/-- **Orientation criterion**: a simple polygon is counter-clockwise (`IsCCW poly`) if and only if
its shoelace signed area is strictly positive. -/
theorem isCCW_iff_signedArea_pos {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    IsCCW poly ↔ 0 < signedArea poly := by
  have hγ := absolutelyContinuousOnInterval_boundaryParam poly
  have hclosed := boundaryParam_zero_eq_natCast poly
  have hinj := h.injOn_boundaryParam
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have himg := image_boundaryParam_uIcc poly
  have hvol_pos : 0 < volume.real (polyInterior poly) := by
    rw [Measure.real_def, polyInterior_eq]
    refine ENNReal.toReal_pos ?_ ?_
    · refine (isOpen_interior.measure_pos volume ?_).ne'
      rw [← polyInterior_eq, polyInterior_eq_sdiff h, polyRegion_eq]
      exact h.isJordanCurve_boundary.nonempty_filledHull_sdiff
    · exact ((isCompact_polyRegion h).isBounded.subset interior_subset).measure_lt_top.ne
  have harea : signedArea poly =
      (TauCeti.Contour.jordanSign poly.boundaryParam 0 n : ℝ) *
        volume.real (polyInterior poly) := by
    rw [← tauCeti_signedArea_boundaryParam poly]
    have hidx : ∀ z ∈ TauCeti.filledHull (poly.boundaryParam '' uIcc (0 : ℝ) n) \
        (poly.boundaryParam '' uIcc (0 : ℝ) n),
        TauCeti.Contour.windingNumber poly.boundaryParam 0 n z =
          TauCeti.Contour.jordanSign poly.boundaryParam 0 n :=
      fun z hz => hγ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hn hclosed hinj hz
    have hEq := TauCeti.signedArea_eq_intCast_mul_volume_real_of_windingNumber_eq hγ hclosed
      (TauCeti.Contour.jordanSign poly.boundaryParam 0 n) hidx
    rwa [himg, ← polyRegion_eq, ← polyInterior_eq_sdiff h] at hEq
  rcases hγ.jordanSign_eq_one_or_neg_one hn hclosed hinj with h1 | hn1
  · simp only [isCCW_iff, h1, harea, Int.cast_one, one_mul, hvol_pos]
  · simp only [isCCW_iff, hn1, Int.cast_neg, Int.cast_one, neg_mul, one_mul, harea]
    constructor
    · intro heq; omega
    · intro hpos; linarith

/-- **Left-normal interior theorem**: at every interior point `t ∈ (i, i + 1)` of edge `i` of a
CCW simple polygon `poly`, moving slightly in the leftward normal direction
`I * (poly (nextVertex i) - poly i)` enters `polyInterior poly`, while moving slightly in the
rightward normal direction leaves `polyRegion poly`. -/
theorem edge_left_mem_polyInterior_and_right_notMem {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioo (i : ℝ) ((i : ℝ) + 1)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      poly.boundaryParam t + h • (Complex.I * (poly (nextVertex i) - poly i)) ∈
        polyInterior poly ∧
      poly.boundaryParam t - h • (Complex.I * (poly (nextVertex i) - poly i)) ∉
        polyRegion poly := by
  have hγ := absolutelyContinuousOnInterval_boundaryParam poly
  have hclosed := boundaryParam_zero_eq_natCast poly
  have hinj := hs.injOn_boundaryParam
  have ht0n : t ∈ Ioo (0 : ℝ) n := by
    refine ⟨lt_of_le_of_lt (Nat.cast_nonneg i) ht.1, lt_of_lt_of_le ht.2 ?_⟩
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hd := hasDerivAt_boundaryParam_of_mem_Ioo poly i ht
  have hv : poly (nextVertex i) - poly i ≠ 0 :=
    sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm
  have hev := hγ.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt hclosed hinj ht0n hd hv
  rw [isCCW_iff] at hccw
  rw [hccw, Int.cast_one, one_smul, image_boundaryParam_uIcc] at hev
  simpa only [← polyRegion_eq, ← polyInterior_eq_sdiff hs] using hev

/-- At any interior point `x = poly.boundaryParam t` (`t ∈ (i, i + 1)`) of edge `i` of a CCW
simple polygon, there is a radius `r > 0` such that the open left half-disk lies in
`polyInterior poly` and the open right half-disk is disjoint from `polyRegion poly`. -/
theorem exists_ball_edge_halfdisks {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioo (i : ℝ) ((i : ℝ) + 1)) :
    ∃ r > 0,
      ({z ∈ Metric.ball (poly.boundaryParam t) r |
          0 < cross (poly (nextVertex i) - poly i) (z - poly i)} ⊆ polyInterior poly) ∧
      ({z ∈ Metric.ball (poly.boundaryParam t) r |
          cross (poly (nextVertex i) - poly i) (z - poly i) < 0} ⊆ (polyRegion poly)ᶜ) := by
  set x := poly.boundaryParam t
  set v := poly (nextVertex i) - poly i
  have hv : v ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hx_edge : x ∈ poly.edgeSet ℝ i := by
    rw [Polygon.edgeSet_eq_image_edgePath]
    refine ⟨t - (i : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have := poly.boundaryParam_natCast_add i (s := t - (i : ℝ))
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [x] using this.symm
  have hx_bd : x ∈ poly.boundary ℝ := Set.mem_iUnion.mpr ⟨i, hx_edge⟩
  -- Find a ball around `x` meeting `poly.boundary ℝ` only along edge `i`.
  have hclosed_other : IsClosed (⋃ (j : Fin n) (_ : j ≠ i), poly.edgeSet ℝ j) :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hx_not_other : x ∉ ⋃ (j : Fin n) (_ : j ≠ i), poly.edgeSet ℝ j := by
    simp only [mem_iUnion, not_exists]
    intro j hji hxj
    have hxi_ne_left : x ≠ poly i := by
      have hxval := boundaryParam_eq_of_mem_Icc poly i (Ioo_subset_Icc_self ht)
      intro heq
      have h0 : (t - (i : ℝ)) • v = 0 := by
        have := congrArg (fun z => z - poly i) (hxval.symm.trans heq)
        simpa [v] using this
      rcases smul_eq_zero.mp h0 with h1 | h2
      · linarith [ht.1]
      · exact hv h2
    have hxi_ne_right : x ≠ poly (nextVertex i) := by
      have hxval := boundaryParam_eq_of_mem_Icc poly i (Ioo_subset_Icc_self ht)
      intro heq
      have h0 : (t - (i : ℝ) - 1) • v = 0 := by
        have := congrArg (fun z => z - poly (nextVertex i)) (hxval.symm.trans heq)
        have hcalc : poly i + (t - (i : ℝ)) • v - poly (nextVertex i) =
            (t - (i : ℝ) - 1) • v := by
          dsimp only [v]; module
        rwa [hcalc, sub_self] at this
      rcases smul_eq_zero.mp h0 with h1 | h2
      · linarith [ht.2]
      · exact hv h2
    rcases hs.eq_vertex_of_mem_edgeSet hji hxj hx_edge with ⟨-, hx_eq⟩ | ⟨hji', hx_eq⟩
    · exact hxi_ne_left hx_eq
    · exact hxi_ne_right (by rw [hx_eq, nextVertex_eq_finRotate, hji'])
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed_other.isOpen_compl x hx_not_other
  have hcross_eq : ∀ z : ℂ, cross v (z - poly i) = cross v (z - x) := by
    intro z
    have hxval := boundaryParam_eq_of_mem_Icc poly i (Ioo_subset_Icc_self ht)
    have hsub : z - poly i = (z - x) + (t - (i : ℝ)) • v := by
      change z - poly i = (z - poly.boundaryParam t) + (t - (i : ℝ)) • v
      rw [hxval]; abel
    rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
  have hdisj_bd : ∀ z ∈ Metric.ball x r, cross v (z - poly i) ≠ 0 → z ∉ poly.boundary ℝ := by
    intro z hz hne hzbd
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzbd
    by_cases hji : j = i
    · rw [hji, Polygon.edgeSet_eq_image_edgePath] at hzj
      obtain ⟨s, _, rfl⟩ := hzj
      apply hne
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module']
      rw [add_sub_cancel_right]
      change cross v (s • v) = 0
      rw [cross_smul_right, cross_self, mul_zero]
    · exact hball hz (mem_iUnion₂_of_mem hji hzj)
  -- Pick a small `h > 0` where `x + h • (I * v) ∈ polyInterior` and `x - h • (I * v) ∉ polyRegion`.
  have hev := edge_left_mem_polyInterior_and_right_notMem hs hccw i ht
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (r / ‖v‖) :=
    Ioo_mem_nhdsGT (div_pos hr hvnorm)
  obtain ⟨h, ⟨hleft, hright⟩, hhpos, hhlt⟩ := (hev.and hsmall).exists
  have hnormIv : ‖Complex.I * v‖ = ‖v‖ := by simp
  have hhr : h * ‖v‖ < r := (lt_div_iff₀ hvnorm).mp hhlt
  have hball_left : x + h • (Complex.I * v) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hhpos, hnormIv]
    exact hhr
  have hball_right : x - h • (Complex.I * v) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hhpos, hnormIv]
    exact hhr
  have hpos_left : 0 < cross v (x + h • (Complex.I * v) - poly i) := by
    rw [hcross_eq, add_sub_cancel_left, cross_smul_right, cross_I_mul_right]
    exact mul_pos hhpos (Complex.normSq_pos.mpr hv)
  have hneg_right : cross v (x - h • (Complex.I * v) - poly i) < 0 := by
    rw [hcross_eq, sub_sub_cancel_left, cross_neg_right, cross_smul_right, cross_I_mul_right]
    exact neg_lt_zero.mpr (mul_pos hhpos (Complex.normSq_pos.mpr hv))
  -- Both open half-disks are convex (hence preconnected) and miss `poly.boundary ℝ`.
  have hlin : IsLinearMap ℝ (fun z : ℂ => cross v z) :=
    ⟨fun a b => cross_add_right v a b, fun c a => cross_smul_right c v a⟩
  have hconv_left : Convex ℝ {z ∈ Metric.ball x r | 0 < cross v (z - poly i)} := by
    change Convex ℝ (Metric.ball x r ∩ {z | 0 < cross v (z - poly i)})
    refine (convex_ball x r).inter ?_
    intro a ha b hb s u hs' hu' hsu
    simp only [mem_ofPred_eq] at ha hb ⊢
    have hsub : s • a + u • b - poly i = s • (a - poly i) + u • (b - poly i) := by
      have : poly i = (s + u) • poly i := by rw [hsu, one_smul]
      conv_lhs => rw [this]
      module
    rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
    rcases eq_or_lt_of_le hs' with rfl | hspos
    · have hu1 : u = 1 := by linarith
      subst hu1; simpa using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hspos ha) (mul_nonneg hu' hb.le)
  have hconv_right : Convex ℝ {z ∈ Metric.ball x r | cross v (z - poly i) < 0} := by
    change Convex ℝ (Metric.ball x r ∩ {z | cross v (z - poly i) < 0})
    refine (convex_ball x r).inter ?_
    intro a ha b hb s u hs' hu' hsu
    simp only [mem_ofPred_eq] at ha hb ⊢
    have hsub : s • a + u • b - poly i = s • (a - poly i) + u • (b - poly i) := by
      have : poly i = (s + u) • poly i := by rw [hsu, one_smul]
      conv_lhs => rw [this]
      module
    rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
    rcases eq_or_lt_of_le hs' with rfl | hspos
    · have hu1 : u = 1 := by linarith
      subst hu1; simpa using hb
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hspos ha)
        (mul_nonpos_of_nonneg_of_nonpos hu' hb.le)
  refine ⟨r, hr, ?_, ?_⟩
  · intro z hz
    have hdisj : Disjoint {w ∈ Metric.ball x r | 0 < cross v (w - poly i)} (poly.boundary ℝ) :=
      Set.disjoint_left.mpr fun w hw => hdisj_bd w hw.1 hw.2.ne'
    have hleft_reg : x + h • (Complex.I * v) ∈ TauCeti.filledHull (poly.boundary ℝ) := by
      rw [← polyRegion_eq]
      exact interior_subset (by simpa [polyInterior_eq] using hleft)
    have hsub := hconv_left.isPreconnected.subset_filledHull hdisj
      ⟨x + h • (Complex.I * v), ⟨hball_left, hpos_left⟩, hleft_reg⟩
    rw [polyInterior_eq_sdiff hs, polyRegion_eq]
    exact ⟨hsub hz, hdisj_bd z hz.1 hz.2.ne'⟩
  · intro z hz hzP
    have hdisj : Disjoint {w ∈ Metric.ball x r | cross v (w - poly i) < 0} (poly.boundary ℝ) :=
      Set.disjoint_left.mpr fun w hw => hdisj_bd w hw.1 hw.2.ne
    have hsub := hconv_right.isPreconnected.subset_filledHull hdisj
      ⟨z, hz, by rwa [← polyRegion_eq]⟩
    exact hright (by rw [polyRegion_eq]; exact hsub ⟨hball_right, hneg_right⟩)

/-- **Supporting-halfplane necessity**: if a point `g` sees an interior point `poly.boundaryParam t`
(`t ∈ (i, i + 1)`) of edge `i` of a CCW simple polygon `poly`, then `g` lies in the closed left
halfplane of directed edge `i`. -/
theorem sees_edgeInterior_implies_cross_nonneg {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioo (i : ℝ) ((i : ℝ) + 1)) {g : ℂ}
    (hsees : Sees poly g (poly.boundaryParam t)) :
    0 ≤ cross (poly (nextVertex i) - poly i) (g - poly i) := by
  by_contra hlt
  push Not at hlt
  set x := poly.boundaryParam t with hx_def
  set v := poly (nextVertex i) - poly i
  obtain ⟨r, hr, _, hright⟩ := exists_ball_edge_halfdisks hs hccw i ht
  have hxval : x = poly i + (t - (i : ℝ)) • v :=
    boundaryParam_eq_of_mem_Icc poly i (Ioo_subset_Icc_self ht)
  have hgx_ne : g - x ≠ 0 := by
    intro heq
    have hg : g = x := sub_eq_zero.mp heq
    subst hg
    have hsub : x - poly i = (t - (i : ℝ)) • v := by rw [hxval]; abel
    rw [hsub, cross_smul_right, cross_self, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  set s := min (1 / 2 : ℝ) (r / (2 * ‖g - x‖))
  have hspos : 0 < s :=
    lt_min (by norm_num) (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hgx_ne)))
  have hsle1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let z := x + s • (g - x)
  have hz_seg : z ∈ segment ℝ g x := by
    rw [segment_symm, segment_eq_image']
    exact ⟨s, ⟨hspos.le, hsle1⟩, rfl⟩
  have hz_ball : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [z]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hspos]
    have hsle : s ≤ r / (2 * ‖g - x‖) := min_le_right _ _
    have hmul : s * ‖g - x‖ ≤ r / (2 * ‖g - x‖) * ‖g - x‖ :=
      mul_le_mul_of_nonneg_right hsle (norm_nonneg _)
    have hne : ‖g - x‖ ≠ 0 := (norm_pos_iff.mpr hgx_ne).ne'
    have hsimp : r / (2 * ‖g - x‖) * ‖g - x‖ = r / 2 := by field_simp [hne]
    linarith
  have hz_neg : cross v (z - poly i) < 0 := by
    have hsub : z - poly i = (t - (i : ℝ)) • v + s • (g - poly i - (t - (i : ℝ)) • v) := by
      dsimp only [z]
      rw [hxval]
      abel_nf
    rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add,
      cross_smul_right, cross_sub_right, cross_smul_right, cross_self, mul_zero, sub_zero]
    exact mul_neg_of_pos_of_neg hspos hlt
  exact hright ⟨hz_ball, hz_neg⟩ (hsees.segment_subset hz_seg)

end Papers.arxiv_2412_15053
