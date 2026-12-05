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

public import Papers.arxiv_2405_21034.PolygonGeometry

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.FilledHull
import TauCeti.Topology.Path.Variation

/-!
# Simple Polygon Ear-Clipping Triangulation and Dual-Tree Geodesics

This module proves the ear-clipping triangulation theorem for planar simple polygons
`P : SimplePolygon ℝ ℂ` and derives exact geodesic existence, geodesic convexity on triangulation
triangles, and right-continuity of geodesic-disk visibility areas under standard Lean axioms:

- **Lexicographically minimal vertex and local interior cone (`exists_internal_diagonal`)**:
  using `Polygon.IsSimple.exists_mem_nhds_inter_boundary_eq` and
  `Path.IsCrosscut.exists_filledHull_union_filledHull_eq_closedBall`, the narrow open cone at the
  lexicographically minimal vertex lies inside `polygonInterior P`, yielding an internal diagonal
  for every simple polygon with at least `4` vertices.
- **Recursive diagonal splitting (`PolygonDecomp`, `exists_polygonDecomp`)**: every simple `n`-gon
  (`3 ≤ n`) decomposes into a binary tree of `n - 2` closed nondegenerate triangles whose union is
  `polygonRegion P` and whose internal split edges are straight crosscut diagonals.
- **Dual-tree geodesics (`exists_geodesic_path`, `convex_geodesicDisk_inter_leaf`)**: every pair
  of points in `polygonRegion P` is joined by an exact shortest path of finite length, and the
  geodesic distance from `s` is continuous on `polygonRegion P` and convex on each triangle.
-/

public section

namespace Papers.arxiv_2405_21034

open Metric Set Topology TauCeti
open scoped ENNReal unitInterval

/-! ### Lexicographically Minimal Vertex and Local Interior Cone -/

section InternalDiagonal

/-- Lexicographic order predicate on complex numbers: `z ≺ w` iff `z.re < w.re` or
`z.re = w.re ∧ z.im ≤ w.im`. -/
def lexLE (z w : ℂ) : Prop :=
  z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im)

private lemma lexLE_refl (z : ℂ) : lexLE z z :=
  Or.inr ⟨rfl, le_rfl⟩

private lemma lexLE_total (z w : ℂ) : lexLE z w ∨ lexLE w z := by
  rcases lt_trichotomy z.re w.re with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total z.im w.im with hi | hi
    · exact Or.inl (Or.inr ⟨h, hi⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
  · exact Or.inr (Or.inl h)

private lemma lexLE_trans {a b c : ℂ} (hab : lexLE a b) (hbc : lexLE b c) : lexLE a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (h1.trans h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

/-- Every nonempty simple polygon has a lexicographically minimal vertex. -/
theorem exists_lexMin_vertex (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    ∃ i : Fin P.numVertices, ∀ j : Fin P.numVertices, lexLE (P.toPolygon i) (P.toPolygon j) := by
  have hne : (Finset.univ : Finset (Fin P.numVertices)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne P.numVertices)⟩, Finset.mem_univ _⟩
  suffices ∀ (s : Finset (Fin P.numVertices)), s.Nonempty →
      ∃ i ∈ s, ∀ j ∈ s, lexLE (P.toPolygon i) (P.toPolygon j) by
    obtain ⟨i, _, hi⟩ := this Finset.univ hne
    exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | @insert a s ha ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, Finset.mem_singleton_self a, fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj]; exact lexLE_refl _⟩
    · obtain ⟨b, hbs, hb⟩ := ih hsne
      rcases lexLE_total (P.toPolygon a) (P.toPolygon b) with hab | hba
      · refine ⟨a, Finset.mem_insert_self a s, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact lexLE_refl _
        · exact lexLE_trans hab (hb j hjs)
      · refine ⟨b, Finset.mem_insert_of_mem hbs, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact hba
        · exact hb j hjs

/-- Every point in `polygonRegion P` has real part at least `(P i).re` for a lex-minimal vertex
`i`. -/
theorem lexMin_re_le_of_mem_polygonRegion {P : SimplePolygon ℝ ℂ}
    {i : Fin P.numVertices} (hmin : ∀ j : Fin P.numVertices, lexLE (P.toPolygon i) (P.toPolygon j))
    {z : ℂ} (hz : z ∈ polygonRegion P) :
    (P.toPolygon i).re ≤ z.re := by
  let H : Set ℂ := {w | (P.toPolygon i).re ≤ w.re}
  have hHc : IsClosed H := isClosed_le continuous_const Complex.continuous_re
  have hHv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change (P.toPolygon i).re ≤ (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : (P.toPolygon i).re ≤ x.re := hx
    have hy' : (P.toPolygon i).re ≤ y.re := hy
    have hmul1 : a * (P.toPolygon i).re ≤ a * x.re := mul_le_mul_of_nonneg_left hx' ha
    have hmul2 : b * (P.toPolygon i).re ≤ b * y.re := mul_le_mul_of_nonneg_left hy' hb
    linarith [show (a + b) * (P.toPolygon i).re = (P.toPolygon i).re by rw [hab, one_mul]]
  have hbdy : polygonBoundary P ⊆ H := by
    intro w hw
    obtain ⟨k, hk⟩ := mem_polygonBoundary_iff_exists_edge.mp hw
    have hk1 : P.toPolygon k ∈ H := by
      rcases hmin k with h | ⟨h, _⟩ <;> [exact h.le; exact h.le]
    have hk2 : P.toPolygon (finRotate P.numVertices k) ∈ H := by
      rcases hmin (finRotate P.numVertices k) with h | ⟨h, _⟩ <;> [exact h.le; exact h.le]
    exact hHv.segment_subset hk1 hk2 hk
  exact polygonRegion_subset_of_boundary_subset hHc hHv hbdy hz

/-- At a lexicographically minimal vertex `i` of a simple polygon (`3 ≤ n`), the adjacent vertices
`u = P (prev i)` and `w = P (next i)` are non-collinear with `v = P i`. -/
theorem lexMin_noncollinear {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {i : Fin P.numVertices}
    (hmin : ∀ j : Fin P.numVertices, lexLE (P.toPolygon i) (P.toPolygon j)) :
    let ip := (finRotate P.numVertices).symm i
    let inx := finRotate P.numVertices i
    cross2D (P.toPolygon ip - P.toPolygon i) (P.toPolygon inx - P.toPolygon i) ≠ 0 := by
  dsimp only
  set ip := (finRotate P.numVertices).symm i
  set inx := finRotate P.numVertices i
  set u := P.toPolygon ip
  set v := P.toPolygon i
  set w := P.toPolygon inx
  have h3 : 3 ≤ P.numVertices := P.isSimple.three_le
  have hrot_ip : finRotate P.numVertices ip = i := (finRotate P.numVertices).apply_symm_apply i
  have hvu : u ≠ v := by
    have := P.isSimple.hasNondegenerateEdges ip
    simpa [hrot_ip, u, v] using this
  have hvw : v ≠ w := P.isSimple.hasNondegenerateEdges i
  have hip_ne_i : ip ≠ i := fun h ↦ hvu (congrArg P.toPolygon h)
  have hi_ne_inx : i ≠ inx := fun h ↦ hvw (congrArg P.toPolygon h)
  have hip_ne_inx : ip ≠ inx := by
    intro h
    have h2 : finRotate P.numVertices (finRotate P.numVertices ip) = ip := by
      rw [hrot_ip]; exact h.symm
    have h1 : (i.1 + 1) % P.numVertices = ip.1 := by
      have := congrArg Fin.val h2
      rw [hrot_ip] at this
      simpa [finRotate_apply, Fin.val_add] using this
    have h0 : (ip.1 + 1) % P.numVertices = i.1 := by
      have := congrArg Fin.val hrot_ip
      simpa [finRotate_apply, Fin.val_add] using this
    have hip_lt : ip.1 < P.numVertices := ip.2
    have hi_lt : i.1 < P.numVertices := i.2
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hip_lt) with hlt1 | heq1
    · rw [Nat.mod_eq_of_lt hlt1] at h0
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hlt2 | heq2
      · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      · change i.1 + 1 = P.numVertices at heq2
        rw [heq2, Nat.mod_self] at h1; omega
    · change ip.1 + 1 = P.numVertices at heq1
      rw [heq1, Nat.mod_self] at h0
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hlt2 | heq2
      · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      · change i.1 + 1 = P.numVertices at heq2
        rw [heq2, Nat.mod_self] at h1; omega
  intro hzero
  -- Write `w - v = t • (u - v)`.
  have hex_t : ∃ t : ℝ, w - v = t • (u - v) := by
    have hne : (u - v).re ≠ 0 ∨ (u - v).im ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hvu (sub_eq_zero.mp (Complex.ext hboth.1 hboth.2))
    rcases hne with hre | him
    · refine ⟨(w - v).re / (u - v).re, Complex.ext ?_ ?_⟩
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact (div_mul_cancel₀ _ hre).symm
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        have hc : (u - v).re * (w - v).im = (u - v).im * (w - v).re := by
          rw [cross2D_eq] at hzero; linarith
        field_simp; linarith
    · refine ⟨(w - v).im / (u - v).im, Complex.ext ?_ ?_⟩
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have hc : (u - v).re * (w - v).im = (u - v).im * (w - v).re := by
          rw [cross2D_eq] at hzero; linarith
        field_simp; linarith
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        exact (div_mul_cancel₀ _ him).symm
  obtain ⟨t, ht⟩ := hex_t
  -- Lex-minimality forces `t > 0`.
  have ht_pos : 0 < t := by
    have hre_eq : (w - v).re = t * (u - v).re := by
      have := congrArg Complex.re ht
      simpa [Complex.real_smul, Complex.mul_re] using this
    have him_eq : (w - v).im = t * (u - v).im := by
      have := congrArg Complex.im ht
      simpa [Complex.real_smul, Complex.mul_im] using this
    have hlex_u : lexLE v u := hmin ip
    have hlex_w : lexLE v w := hmin inx
    rcases hlex_u with hru | ⟨hru, hiu⟩
    · have hup : 0 < (u - v).re := by simp [Complex.sub_re]; linarith
      rcases hlex_w with hrw | ⟨hrw, _⟩
      · have hwp : 0 < (w - v).re := by simp [Complex.sub_re]; linarith
        nlinarith
      · have hw0 : (w - v).re = 0 := by simp [Complex.sub_re, hrw]
        have ht0 : t = 0 := by nlinarith
        rw [ht0, zero_smul] at ht
        exact absurd (sub_eq_zero.mp ht).symm hvw
    · have hu0 : (u - v).re = 0 := by simp [Complex.sub_re, hru]
      have hiup : 0 < (u - v).im := by
        have : u.im ≠ v.im := fun heq ↦ hvu (Complex.ext hru.symm heq)
        simp only [Complex.sub_im, sub_pos, gt_iff_lt]; exact lt_of_le_of_ne hiu (Ne.symm this)
      have hw0 : (w - v).re = 0 := by rw [hre_eq, hu0, mul_zero]
      have hrw : v.re = w.re := by simp [Complex.sub_re] at hw0; linarith
      have hiwp : 0 < (w - v).im := by
        rcases hlex_w with hlt | ⟨_, hiw⟩
        · linarith
        · have : w.im ≠ v.im := fun heq ↦ hvw (Complex.ext hrw heq.symm)
          simp only [Complex.sub_im, sub_pos, gt_iff_lt]; exact lt_of_le_of_ne hiw (Ne.symm this)
      nlinarith
  -- Either `t ≤ 1` (`w ∈ edgeSet ip`) or `1 < t` (`u ∈ edgeSet i`), contradicting `IsSimple`.
  by_cases ht1 : t ≤ 1
  · have hw_mem : w ∈ P.toPolygon.edgeSet ℝ ip := by
      rw [Polygon.edgeSet, affineSegment_eq_segment, hrot_ip]
      refine ⟨t, 1 - t, ht_pos.le, by linarith, by ring, ?_⟩
      change t • u + (1 - t) • v = w
      have hw : w = v + t • (u - v) := eq_add_of_sub_eq' ht
      rw [hw]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
    exact P.isSimple.apply_notMem_edgeSet hip_ne_inx.symm (by rw [hrot_ip]; exact hi_ne_inx.symm)
      hw_mem
  · push Not at ht1
    have hu_mem : u ∈ P.toPolygon.edgeSet ℝ i := by
      rw [Polygon.edgeSet, affineSegment_eq_segment]
      refine ⟨1 - 1 / t, 1 / t,
        by rw [sub_nonneg, div_le_one ht_pos]; exact ht1.le,
        div_nonneg zero_le_one ht_pos.le, by ring, ?_⟩
      change (1 - 1 / t) • v + (1 / t) • w = u
      have hw : w = v + t • (u - v) := eq_add_of_sub_eq' ht
      rw [hw]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
        field_simp [ht_pos.ne'] <;> ring
    exact P.isSimple.apply_notMem_edgeSet hip_ne_i hip_ne_inx hu_mem

/-- Helper: a two-segment V-shaped path `pa → v → pb` inside `closedBall v ρ` is a `Path.IsCrosscut`
of `ball v ρ` whenever `pa, pb ∈ sphere v ρ` and `pa ≠ pb`. -/
private noncomputable def twoRayPath {v pa pb : ℂ} : Path pa pb where
  toFun t :=
    if (t : ℝ) ≤ 1 / 2 then AffineMap.lineMap pa v (2 * (t : ℝ))
    else AffineMap.lineMap v pb (2 * (t : ℝ) - 1)
  continuous_toFun := by
    have hc1 : Continuous (fun t : I ↦ AffineMap.lineMap pa v (2 * (t : ℝ))) :=
      AffineMap.lineMap_continuous.comp (continuous_const.mul continuous_subtype_val)
    have hc2 : Continuous (fun t : I ↦ AffineMap.lineMap v pb (2 * (t : ℝ) - 1)) :=
      AffineMap.lineMap_continuous.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const)
    refine Continuous.if_le hc1 hc2 continuous_subtype_val continuous_const ?_
    intro t ht
    have h2 : 2 * (t : ℝ) = 1 := by linarith
    rw [h2, sub_self, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
  source' := by simp [AffineMap.lineMap_apply_zero]
  target' := by
    change (if (1 : ℝ) ≤ 1 / 2 then AffineMap.lineMap pa v (2 * 1)
      else AffineMap.lineMap v pb (2 * 1 - 1)) = pb
    norm_num [AffineMap.lineMap_apply_one]

private lemma range_twoRayPath {v pa pb : ℂ} :
    range (twoRayPath (v := v) (pa := pa) (pb := pb)) = segment ℝ v pa ∪ segment ℝ v pb := by
  ext z
  simp only [mem_range, mem_union]
  constructor
  · rintro ⟨t, rfl⟩
    dsimp only [twoRayPath, Path.coe_mk_mk]
    split_ifs with ht
    · left
      rw [segment_symm]
      exact lineMap_mem_segment ℝ pa v ⟨by linarith [t.2.1], by linarith⟩
    · right
      exact lineMap_mem_segment ℝ v pb ⟨by linarith, by linarith [t.2.2]⟩
  · rintro (hz | hz)
    · rw [segment_symm] at hz
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hb1 : b ≤ 1 := by linarith
      refine ⟨⟨b / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
      have hle : b / 2 ≤ 1 / 2 := by linarith
      simp only [twoRayPath, Path.coe_mk_mk, hle, ↓reduceIte, AffineMap.lineMap_apply_module]
      have h2b : 2 * (b / 2) = b := by ring
      have ha_eq : 1 - b = a := by linarith
      rw [h2b, ha_eq]
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hb1 : b ≤ 1 := by linarith
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
        simp [twoRayPath, AffineMap.lineMap_apply_one, ha1, hb0]
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        refine ⟨⟨(b + 1) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
        have hgt : ¬((b + 1) / 2 ≤ 1 / 2) := by linarith
        simp only [twoRayPath, Path.coe_mk_mk, hgt, ↓reduceIte, AffineMap.lineMap_apply_module]
        have h2b : 2 * ((b + 1) / 2) - 1 = b := by ring
        have ha_eq : 1 - b = a := by linarith
        rw [h2b, ha_eq]

private lemma isCrosscut_twoRayPath {v pa pb : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hpa : dist pa v = ρ) (hpb : dist pb v = ρ) (hcross : cross2D (pa - v) (pb - v) ≠ 0) :
    (twoRayPath (v := v) (pa := pa) (pb := pb)).IsCrosscut (ball v ρ) := by
  have hfr : frontier (ball v ρ) = sphere v ρ := frontier_ball v hρ.ne'
  have hpa_ne : pa ≠ v := fun h ↦ by rw [h, dist_self] at hpa; linarith
  have hpb_ne : pb ≠ v := fun h ↦ by rw [h, dist_self] at hpb; linarith
  have hinj_seg : ∀ (x y : ℂ), x ≠ y → Function.Injective (AffineMap.lineMap x y : ℝ → ℂ) := by
    intro x y hxy s t hst
    have hdiff : (t - s) • (y - x) = 0 := by
      have := congrArg (· - x) hst
      simp only [AffineMap.lineMap_apply_module] at this
      have h1 : (1 - s) • x + s • y - x = s • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have h2 : (1 - t) • x + t • y - x = t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [h1, h2] at this
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp hdiff with h0 | h0
    · linarith
    · exact absurd (sub_eq_zero.mp h0).symm hxy
  have hinter : segment ℝ v pa ∩ segment ℝ v pb = {v} := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨a1, b1, ha1, hb1, hab1, rfl⟩, ⟨a2, b2, ha2, hb2, hab2, h2⟩⟩
      have hvec : b1 • (pa - v) = b2 • (pb - v) := by
        have hL : a1 • v + b1 • pa - v = b1 • (pa - v) := by
          have : a1 = 1 - b1 := by linarith
          rw [this, sub_smul, one_smul, smul_sub]; abel
        have hR : a2 • v + b2 • pb - v = b2 • (pb - v) := by
          have : a2 = 1 - b2 := by linarith
          rw [this, sub_smul, one_smul, smul_sub]; abel
        rw [← hL, ← hR, h2]
      have hcr : cross2D (b1 • (pa - v)) (pb - v) = 0 := by
        rw [hvec, cross2D_smul_left, cross2D_self, mul_zero]
      rw [cross2D_smul_left] at hcr
      rcases mul_eq_zero.mp hcr with hb10 | h0
      · have ha11 : a1 = 1 := by linarith
        simp [ha11, hb10]
      · exact absurd h0 hcross
    · intro hz
      rw [hz]
      exact ⟨left_mem_segment ℝ v pa, left_mem_segment ℝ v pb⟩
  rw [Path.isCrosscut_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Injectivity of `twoRayPath`.
    intro s t hst
    dsimp only [twoRayPath, Path.coe_mk_mk] at hst
    split_ifs at hst with hs ht
    · have := hinj_seg pa v hpa_ne hst
      exact Subtype.ext (by linarith)
    · have hmem1 : AffineMap.lineMap pa v (2 * (s : ℝ)) ∈ segment ℝ v pa := by
        rw [segment_symm]
        exact lineMap_mem_segment ℝ pa v ⟨by linarith [s.2.1], by linarith⟩
      have hmem2 : AffineMap.lineMap v pb (2 * (t : ℝ) - 1) ∈ segment ℝ v pb :=
        lineMap_mem_segment ℝ v pb ⟨by linarith, by linarith [t.2.2]⟩
      have hzv : AffineMap.lineMap v pb (2 * (t : ℝ) - 1) = v := by
        have : AffineMap.lineMap v pb (2 * (t : ℝ) - 1) ∈ segment ℝ v pa ∩ segment ℝ v pb :=
          ⟨hst ▸ hmem1, hmem2⟩
        rwa [hinter, mem_singleton_iff] at this
      have ht0 : 2 * (t : ℝ) - 1 = 0 :=
        hinj_seg v pb hpb_ne.symm (hzv.trans (AffineMap.lineMap_apply_zero v pb).symm)
      linarith
    · have hmem1 : AffineMap.lineMap pa v (2 * (t : ℝ)) ∈ segment ℝ v pa := by
        rw [segment_symm]
        exact lineMap_mem_segment ℝ pa v ⟨by linarith [t.2.1], by linarith⟩
      have hmem2 : AffineMap.lineMap v pb (2 * (s : ℝ) - 1) ∈ segment ℝ v pb :=
        lineMap_mem_segment ℝ v pb ⟨by linarith, by linarith [s.2.2]⟩
      have hzv : AffineMap.lineMap v pb (2 * (s : ℝ) - 1) = v := by
        have : AffineMap.lineMap v pb (2 * (s : ℝ) - 1) ∈ segment ℝ v pa ∩ segment ℝ v pb :=
          ⟨hst.symm ▸ hmem1, hmem2⟩
        rwa [hinter, mem_singleton_iff] at this
      have hs0 : 2 * (s : ℝ) - 1 = 0 :=
        hinj_seg v pb hpb_ne.symm (hzv.trans (AffineMap.lineMap_apply_zero v pb).symm)
      linarith
    · have := hinj_seg v pb hpb_ne.symm hst
      exact Subtype.ext (by linarith)
  · rw [hfr]; exact hpa
  · rw [hfr]; exact hpb
  · -- Open interior maps into `ball v ρ`.
    intro t ht
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    change dist (twoRayPath t) v < ρ
    dsimp only [twoRayPath, Path.coe_mk_mk]
    split_ifs with hle
    · have hdiff : AffineMap.lineMap pa v (2 * (t : ℝ)) - v = (1 - 2 * (t : ℝ)) • (pa - v) := by
        apply Complex.ext <;>
          simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im, Complex.sub_re,
            Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        ← dist_eq_norm, hpa]
      nlinarith
    · have hdiff : AffineMap.lineMap v pb (2 * (t : ℝ) - 1) - v =
          (2 * (t : ℝ) - 1) • (pb - v) := by
        apply Complex.ext <;>
          simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im, Complex.sub_re,
            Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        ← dist_eq_norm, hpb]
      nlinarith

/-- **Local Interior Cone at a Lex-Minimal Vertex**:
At a lexicographically minimal vertex `i` of a simple polygon `P` (`v = P i`, `u = P (prev i)`,
`w = P (next i)`), there exists `ρ > 0` such that every point strictly inside the narrow open
cone `{v + a • (u - v) + b • (w - v) | 0 < a, 0 < b}` within `ball v ρ` belongs to
`polygonInterior P`. -/
theorem lexMin_openCone_subset_polygonInterior {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {i : Fin P.numVertices}
    (hmin : ∀ j : Fin P.numVertices, lexLE (P.toPolygon i) (P.toPolygon j)) :
    let ip := (finRotate P.numVertices).symm i
    let inx := finRotate P.numVertices i
    let u := P.toPolygon ip
    let v := P.toPolygon i
    let w := P.toPolygon inx
    ∃ ρ > 0, ∀ z ∈ ball v ρ,
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ z = v + a • (u - v) + b • (w - v)) →
      z ∈ polygonInterior P := by
  dsimp only
  set ip := (finRotate P.numVertices).symm i
  set inx := finRotate P.numVertices i
  set u := P.toPolygon ip
  set v := P.toPolygon i
  set w := P.toPolygon inx
  have hnc : cross2D (u - v) (w - v) ≠ 0 := lexMin_noncollinear hmin
  have hrot_ip : finRotate P.numVertices ip = i := (finRotate P.numVertices).apply_symm_apply i
  have huv_ne : u ≠ v := by
    have := P.isSimple.hasNondegenerateEdges ip
    simpa [hrot_ip, u, v] using this
  have hvw_ne : v ≠ w := P.isSimple.hasNondegenerateEdges i
  have hdu_pos : 0 < dist u v := dist_pos.mpr huv_ne
  have hdw_pos : 0 < dist w v := dist_pos.mpr hvw_ne.symm
  -- Find a ball around `v` meeting no edges of `P` except `ip` and `i`.
  let C : Set ℂ := ⋃ (k : Fin P.numVertices) (_ : k ≠ ip ∧ k ≠ i), P.toPolygon.edgeSet ℝ k
  have hC_closed : IsClosed C := by
    refine isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦ ?_
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hv_notC : v ∉ C := by
    simp only [C, mem_iUnion]
    rintro ⟨k, ⟨hkip, hki⟩, hvk⟩
    have hrot_ne : i ≠ finRotate P.numVertices k := fun h ↦ hkip (by
      rw [← hrot_ip] at h; exact (finRotate P.numVertices).injective h.symm)
    exact P.isSimple.apply_notMem_edgeSet hki.symm hrot_ne hvk
  obtain ⟨ρ₀, hρ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl v hv_notC
  let ρ : ℝ := min (ρ₀ / 2) (min (dist u v / 2) (dist w v / 2))
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ₀_pos) (lt_min (half_pos hdu_pos) (half_pos hdw_pos))
  have hρ_le_ρ₀ : ρ < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀_pos)
  have hρ_le_u : ρ < dist u v :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hdu_pos)
  have hρ_le_w : ρ < dist w v :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hdw_pos)
  -- Unit directions along the two edges incident to `v`.
  let du : ℂ := (dist u v)⁻¹ • (u - v)
  let dw : ℂ := (dist w v)⁻¹ • (w - v)
  have hdu_norm : ‖du‖ = 1 := by
    dsimp only [du]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdu_pos),
      ← dist_eq_norm, inv_mul_cancel₀ hdu_pos.ne']
  have hdw_norm : ‖dw‖ = 1 := by
    dsimp only [dw]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdw_pos),
      ← dist_eq_norm, inv_mul_cancel₀ hdw_pos.ne']
  let pa : ℂ := v + ρ • du
  let pb : ℂ := v + ρ • dw
  have hpa_dist : dist pa v = ρ := by
    rw [dist_eq_norm, show pa - v = ρ • du by dsimp only [pa]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ_pos, hdu_norm, mul_one]
  have hpb_dist : dist pb v = ρ := by
    rw [dist_eq_norm, show pb - v = ρ • dw by dsimp only [pb]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ_pos, hdw_norm, mul_one]
  have hpa_pb_nc : cross2D (pa - v) (pb - v) ≠ 0 := by
    have h1 : pa - v = (ρ * (dist u v)⁻¹) • (u - v) := by
      dsimp only [pa, du]; rw [mul_smul]; abel
    have h2 : pb - v = (ρ * (dist w v)⁻¹) • (w - v) := by
      dsimp only [pb, dw]; rw [mul_smul]; abel
    rw [h1, h2, cross2D_smul_left, cross2D_smul_right]
    exact mul_ne_zero (mul_ne_zero hρ_pos.ne' (inv_ne_zero hdu_pos.ne'))
      (mul_ne_zero (mul_ne_zero hρ_pos.ne' (inv_ne_zero hdw_pos.ne')) hnc)
  -- `closedBall v ρ ∩ polygonBoundary P = segment ℝ v pa ∪ segment ℝ v pb`.
  have hbdy_ball : closedBall v ρ ∩ polygonBoundary P = segment ℝ v pa ∪ segment ℝ v pb := by
    ext z
    simp only [mem_inter_iff, mem_closedBall, mem_union]
    constructor
    · rintro ⟨hzb, hzp⟩
      have hzb0 : z ∈ ball v ρ₀ := lt_of_le_of_lt hzb hρ_le_ρ₀
      have hz_notC : z ∉ C := hball₀ hzb0
      obtain ⟨k, hk⟩ := mem_polygonBoundary_iff_exists_edge.mp hzp
      have hk_cases : k = ip ∨ k = i := by
        by_contra hneither; push Not at hneither
        apply hz_notC
        refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hneither, ?_⟩⟩
        rw [Polygon.edgeSet, affineSegment_eq_segment]; exact hk
      rcases hk_cases with rfl | rfl
      · left
        rw [hrot_ip, segment_symm] at hk
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk
        have hdist : dist (a • v + b • u) v = b * dist u v := by
          have : a • v + b • u - v = b • (u - v) := by
            have : a = 1 - b := by linarith
            rw [this, sub_smul, one_smul, smul_sub]; abel
          rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, ← dist_eq_norm]
        have hb_le : b * dist u v ≤ ρ := by rwa [← hdist]
        let t : ℝ := b * dist u v / ρ
        have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hb hdu_pos.le) hρ_pos.le
        have ht1 : t ≤ 1 := (div_le_one hρ_pos).mpr hb_le
        refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
        dsimp only [pa, du, t]
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
          field_simp [hρ_pos.ne', hdu_pos.ne'] <;> ring
      · right
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk
        have hdist : dist (a • v + b • w) v = b * dist w v := by
          have : a • v + b • w - v = b • (w - v) := by
            have : a = 1 - b := by linarith
            rw [this, sub_smul, one_smul, smul_sub]; abel
          rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, ← dist_eq_norm]
        have hb_le : b * dist w v ≤ ρ := by rwa [← hdist]
        let t : ℝ := b * dist w v / ρ
        have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hb hdw_pos.le) hρ_pos.le
        have ht1 : t ≤ 1 := (div_le_one hρ_pos).mpr hb_le
        refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
        dsimp only [pb, dw, t]
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
          field_simp [hρ_pos.ne', hdw_pos.ne'] <;> ring
    · rintro (hz | hz)
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        constructor
        · have hdist : dist (a • v + b • pa) v = b * ρ := by
            have : a • v + b • pa - v = b • (pa - v) := by
              have : a = 1 - b := by linarith
              rw [this, sub_smul, one_smul, smul_sub]; abel
            rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, ← dist_eq_norm,
              hpa_dist]
          rw [hdist]; nlinarith
        · rw [mem_polygonBoundary_iff_exists_edge]
          refine ⟨ip, ?_⟩
          rw [hrot_ip, segment_symm]
          let s : ℝ := b * ρ / dist u v
          have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hb hρ_pos.le) hdu_pos.le
          have hs1 : s ≤ 1 := (div_le_one hdu_pos).mpr (by nlinarith)
          refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
          dsimp only [pa, du, s]
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
            field_simp [hdu_pos.ne'] <;> ring
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        constructor
        · have hdist : dist (a • v + b • pb) v = b * ρ := by
            have : a • v + b • pb - v = b • (pb - v) := by
              have : a = 1 - b := by linarith
              rw [this, sub_smul, one_smul, smul_sub]; abel
            rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, ← dist_eq_norm,
              hpb_dist]
          rw [hdist]; nlinarith
        · rw [mem_polygonBoundary_iff_exists_edge]
          refine ⟨i, ?_⟩
          let s : ℝ := b * ρ / dist w v
          have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hb hρ_pos.le) hdw_pos.le
          have hs1 : s ≤ 1 := (div_le_one hdw_pos).mpr (by nlinarith)
          refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
          dsimp only [pb, dw, s]
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
            field_simp [hdw_pos.ne'] <;> ring
  -- Apply `Path.IsCrosscut.exists_filledHull_union_filledHull_eq_closedBall` to `twoRayPath`.
  set τ : Path pa pb := twoRayPath (v := v) (pa := pa) (pb := pb)
  have hτ : τ.IsCrosscut (ball v ρ) := isCrosscut_twoRayPath hρ_pos hpa_dist hpb_dist hpa_pb_nc
  have hτ_range : range τ = closedBall v ρ ∩ polygonBoundary P := by
    rw [hbdy_ball]; exact range_twoRayPath
  obtain ⟨α, β, hαinj, hβinj, hαβu, hαβi, hJα, hJβ, hUball, hIball⟩ :=
    hτ.exists_filledHull_union_filledHull_eq_closedBall
  -- Bisector unit direction `dir = (du + dw) / ‖du + dw‖` has strictly positive real part.
  have hdudw_ne : du + dw ≠ 0 := by
    intro h0
    have hdw_eq : dw = -du := eq_neg_of_add_eq_zero_right h0
    have hcr : cross2D (pa - v) (pb - v) = 0 := by
      have h1 : pa - v = ρ • du := by dsimp only [pa]; abel
      have h2 : pb - v = ρ • (-du) := by dsimp only [pb]; rw [← hdw_eq]; abel
      rw [h1, h2, cross2D_smul_left, cross2D_smul_right,
        show cross2D du (-du) = -cross2D du du by rw [cross2D_eq, cross2D_eq]; simp; ring,
        cross2D_self]
      ring
    exact hpa_pb_nc hcr
  have hnd_pos : 0 < ‖du + dw‖ := norm_pos_iff.mpr hdudw_ne
  let dir : ℂ := ‖du + dw‖⁻¹ • (du + dw)
  have hdir_norm : ‖dir‖ = 1 := by
    dsimp only [dir]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnd_pos),
      inv_mul_cancel₀ hnd_pos.ne']
  have hdir_re_pos : 0 < dir.re := by
    have hre_u : 0 ≤ (u - v).re := by
      have hu : lexLE v u := hmin ip
      rcases hu with h | ⟨h, _⟩ <;> [simp [Complex.sub_re]; simp [Complex.sub_re, h]]
      linarith
    have hre_w : 0 ≤ (w - v).re := by
      have hw : lexLE v w := hmin inx
      rcases hw with h | ⟨h, _⟩ <;> [simp [Complex.sub_re]; simp [Complex.sub_re, h]]
      linarith
    have hnot_both0 : ¬((u - v).re = 0 ∧ (w - v).re = 0) := by
      rintro ⟨h1, h2⟩
      apply hnc
      rw [cross2D_eq, h1, h2]; ring
    have hsum_pos : 0 < (du + dw).re := by
      simp only [du, dw, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have h1 := mul_nonneg (inv_nonneg.mpr hdu_pos.le) hre_u
      have h2 := mul_nonneg (inv_nonneg.mpr hdw_pos.le) hre_w
      by_cases hu0 : (u - v).re = 0
      · have hw_pos : 0 < (w - v).re := lt_of_le_of_ne hre_w fun h ↦ hnot_both0 ⟨hu0, h.symm⟩
        have : 0 < (dist w v)⁻¹ * (w - v).re := mul_pos (inv_pos.mpr hdw_pos) hw_pos
        linarith
      · have hu_pos : 0 < (u - v).re := lt_of_le_of_ne hre_u (Ne.symm hu0)
        have : 0 < (dist u v)⁻¹ * (u - v).re := mul_pos (inv_pos.mpr hdu_pos) hu_pos
        linarith
    dsimp only [dir]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_pos (inv_pos.mpr hnd_pos) hsum_pos
  -- Bisector points `z_in = v + ρ • dir` and `z_out = v - ρ • dir` on `sphere v ρ`.
  let z_in : ℂ := v + ρ • dir
  let z_out : ℂ := v - ρ • dir
  let q_in : ℂ := v + (ρ / 2) • dir
  let q_out : ℂ := v - (ρ / 2) • dir
  have hzin_sph : z_in ∈ sphere v ρ := by
    change dist (v + ρ • dir) v = ρ
    rw [dist_eq_norm, show v + ρ • dir - v = ρ • dir by abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ_pos, hdir_norm, mul_one]
  have hzout_sph : z_out ∈ sphere v ρ := by
    change dist (v - ρ • dir) v = ρ
    rw [dist_eq_norm, show v - ρ • dir - v = -(ρ • dir) by abel, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hρ_pos, hdir_norm, mul_one]
  -- Linear functional `φ(z) = cross2D (z - v) dir` separates `pa` and `pb` on `sphere v ρ`.
  let φ : ℂ → ℝ := fun z ↦ cross2D (z - v) dir
  have hφ_cont : Continuous φ := by
    have hfun : φ = fun z ↦ (z - v).re * dir.im - (z - v).im * dir.re := by
      funext z; exact cross2D_eq _ _
    rw [hfun]; fun_prop
  have hφ_pa_neg : φ pa = -φ pb ∧ φ pa ≠ 0 := by
    have hdu_cr : cross2D du dir = ‖du + dw‖⁻¹ * cross2D du dw := by
      dsimp only [dir]
      rw [cross2D_smul_right]
      congr 1
      rw [cross2D_eq, cross2D_eq]; simp only [Complex.add_re, Complex.add_im]; ring
    have hdw_cr : cross2D dw dir = -(‖du + dw‖⁻¹ * cross2D du dw) := by
      dsimp only [dir]
      rw [cross2D_smul_right]
      have : cross2D dw (du + dw) = -cross2D du dw := by
        rw [cross2D_eq, cross2D_eq]; simp only [Complex.add_re, Complex.add_im]; ring
      rw [this]; ring
    have hφpa : φ pa = ρ * (‖du + dw‖⁻¹ * cross2D du dw) := by
      dsimp only [φ, pa]; rw [show v + ρ • du - v = ρ • du by abel, cross2D_smul_left, hdu_cr]
    have hφpb : φ pb = -(ρ * (‖du + dw‖⁻¹ * cross2D du dw)) := by
      dsimp only [φ, pb]; rw [show v + ρ • dw - v = ρ • dw by abel, cross2D_smul_left, hdw_cr]
      ring
    have hcr_ne : cross2D du dw ≠ 0 := by
      dsimp only [du, dw]; rw [cross2D_smul_left, cross2D_smul_right]
      exact mul_ne_zero (inv_ne_zero hdu_pos.ne') (mul_ne_zero (inv_ne_zero hdw_pos.ne') hnc)
    refine ⟨by rw [hφpa, hφpb, neg_neg], ?_⟩
    rw [hφpa]
    exact mul_ne_zero hρ_pos.ne' (mul_ne_zero (inv_ne_zero hnd_pos.ne') hcr_ne)
  -- Every zero of `φ` on `sphere v ρ` is either `z_in` or `z_out`.
  have hφ_zero_sph : ∀ z ∈ sphere v ρ, φ z = 0 → z = z_in ∨ z = z_out := by
    intro z hz h0
    have hdz : ‖z - v‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hre : dir.re ≠ 0 := hdir_re_pos.ne'
    have hcol : ∃ t : ℝ, z - v = t • dir := by
      refine ⟨(z - v).re / dir.re, Complex.ext ?_ ?_⟩
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact (div_mul_cancel₀ _ hre).symm
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        have hc : (z - v).re * dir.im = (z - v).im * dir.re := by
          dsimp only [φ] at h0; rw [cross2D_eq] at h0; linarith
        field_simp; linarith
    obtain ⟨t, ht⟩ := hcol
    have habs : |t| = ρ := by
      have := congrArg norm ht
      rw [hdz, norm_smul, Real.norm_eq_abs, hdir_norm, mul_one] at this
      exact this.symm
    rcases abs_eq hρ_pos.le |>.mp habs with rfl | rfl
    · left; exact eq_add_of_sub_eq' ht
    · right
      dsimp only [z_out]
      have : z = v + (-ρ) • dir := eq_add_of_sub_eq' ht
      rw [this, neg_smul]; abel
  -- By IVT, both `range α` and `range β` meet `{z_in, z_out}`.
  have hzero_on_path : ∀ p : Path pa pb, range p ⊆ sphere v ρ →
      ∃ t : I, p t = z_in ∨ p t = z_out := by
    intro p hp
    have hcont : ContinuousOn (φ ∘ p) (uIcc (0 : I) 1) := (hφ_cont.comp p.continuous).continuousOn
    have h0_mem : (0 : ℝ) ∈ uIcc ((φ ∘ p) 0) ((φ ∘ p) 1) := by
      simp only [Function.comp_apply, p.source, p.target, hφ_pa_neg.1]
      rcases le_total (φ pb) 0 with hle | hle
      · rw [uIcc_of_ge (by linarith)]; exact ⟨hle, by linarith⟩
      · rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hle⟩
    obtain ⟨t, _, ht0⟩ := intermediate_value_uIcc hcont h0_mem
    exact ⟨t, hφ_zero_sph (p t) (hp ⟨t, rfl⟩) ht0⟩
  have hα_sub : range α ⊆ sphere v ρ := hαβu ▸ subset_union_left
  have hβ_sub : range β ⊆ sphere v ρ := hαβu ▸ subset_union_right
  have hzin_ne_pab : z_in ≠ pa ∧ z_in ≠ pb := by
    constructor <;> intro h
    · have : φ z_in = 0 := by
        dsimp only [φ, z_in]; rw [show v + ρ • dir - v = ρ • dir by abel, cross2D_smul_left,
          cross2D_self, mul_zero]
      rw [h] at this; exact hφ_pa_neg.2 this
    · have : φ z_in = 0 := by
        dsimp only [φ, z_in]; rw [show v + ρ • dir - v = ρ • dir by abel, cross2D_smul_left,
          cross2D_self, mul_zero]
      rw [h] at this; exact hφ_pa_neg.2 (by linarith [hφ_pa_neg.1])
  have hzout_ne_pab : z_out ≠ pa ∧ z_out ≠ pb := by
    constructor <;> intro h
    · have : φ z_out = 0 := by
        dsimp only [φ, z_out]; rw [show v - ρ • dir - v = -(ρ • dir) by abel, cross2D_eq]
        simp only [Complex.neg_re, Complex.neg_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero]; ring
      rw [h] at this; exact hφ_pa_neg.2 this
    · have : φ z_out = 0 := by
        dsimp only [φ, z_out]; rw [show v - ρ • dir - v = -(ρ • dir) by abel, cross2D_eq]
        simp only [Complex.neg_re, Complex.neg_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero]; ring
      rw [h] at this; exact hφ_pa_neg.2 (by linarith [hφ_pa_neg.1])
  have hzin_not_both : ¬(z_in ∈ range α ∧ z_in ∈ range β) := by
    intro h
    have : z_in ∈ ({pa, pb} : Set ℂ) := hαβi ▸ h
    rcases this with h1 | h2
    · exact hzin_ne_pab.1 h1
    · exact hzin_ne_pab.2 h2
  have hzout_not_both : ¬(z_out ∈ range α ∧ z_out ∈ range β) := by
    intro h
    have : z_out ∈ ({pa, pb} : Set ℂ) := hαβi ▸ h
    rcases this with h1 | h2
    · exact hzout_ne_pab.1 h1
    · exact hzout_ne_pab.2 h2
  -- So one of `(α, β)` contains `z_in` and the other contains `z_out`.
  obtain ⟨tα, htα⟩ := hzero_on_path α hα_sub
  obtain ⟨tβ, htβ⟩ := hzero_on_path β hβ_sub
  have hsep : (z_in ∈ range α ∧ z_out ∈ range β) ∨ (z_in ∈ range β ∧ z_out ∈ range α) := by
    rcases htα with hα1 | hα2 <;> rcases htβ with hβ1 | hβ2
    · exact absurd ⟨⟨tα, hα1⟩, ⟨tβ, hβ1⟩⟩ hzin_not_both
    · exact Or.inl ⟨⟨tα, hα1⟩, ⟨tβ, hβ2⟩⟩
    · exact Or.inr ⟨⟨tβ, hβ1⟩, ⟨tα, hα2⟩⟩
    · exact absurd ⟨⟨tα, hα2⟩, ⟨tβ, hβ2⟩⟩ hzout_not_both
  -- Helper: given `S₁ = filledHull (range τ ∪ range p₁)` with `z_in ∈ range p₁` and
  -- `S₂ = filledHull (range τ ∪ range p₂)` with `z_out ∈ range p₂`, prove `q_in ∈ polygonInterior
  -- P`.
  have hcone_from : ∀ (p₁ p₂ : Path pa pb),
      range p₁ ∪ range p₂ = sphere v ρ →
      range p₁ ∩ range p₂ = {pa, pb} →
      IsJordanCurve (range τ ∪ range p₁) →
      IsJordanCurve (range τ ∪ range p₂) →
      filledHull (range τ ∪ range p₁) ∪ filledHull (range τ ∪ range p₂) = closedBall v ρ →
      filledHull (range τ ∪ range p₁) ∩ filledHull (range τ ∪ range p₂) = range τ →
      z_in ∈ range p₁ → z_out ∈ range p₂ →
      q_in ∈ polygonInterior P := by
    intro p₁ p₂ hpu hpi hJ₁ hJ₂ hUu hIi hzin1 hzout2
    set S₁ := filledHull (range τ ∪ range p₁)
    set S₂ := filledHull (range τ ∪ range p₂)
    set U₁ := S₁ \ (range τ ∪ range p₁)
    set U₂ := S₂ \ (range τ ∪ range p₂)
    have hp₁_sub : range p₁ ⊆ sphere v ρ := hpu ▸ subset_union_left
    have hp₂_sub : range p₂ ⊆ sphere v ρ := hpu ▸ subset_union_right
    have hU₁_sub : U₁ ⊆ ball v ρ \ range τ := by
      have hfr := frontier_ball v hρ_pos.ne'
      exact hτ.filledHull_sdiff_subset isOpen_ball isBounded_ball
        (hfr.symm ▸ isJordanCurve_sphere v hρ_pos) (hfr.symm ▸ hp₁_sub)
    have hU₂_sub : U₂ ⊆ ball v ρ \ range τ := by
      have hfr := frontier_ball v hρ_pos.ne'
      exact hτ.filledHull_sdiff_subset isOpen_ball isBounded_ball
        (hfr.symm ▸ isJordanCurve_sphere v hρ_pos) (hfr.symm ▸ hp₂_sub)
    have hU₁_conn : IsConnected U₁ := hJ₁.isConnected_filledHull_sdiff
    have hU₂_conn : IsConnected U₂ := hJ₂.isConnected_filledHull_sdiff
    have hU₁_disj : Disjoint U₁ (polygonBoundary P) := by
      rw [disjoint_left]
      intro z hz1 hzb
      have hzb' := hU₁_sub hz1
      exact hzb'.2 (hτ_range ▸ ⟨ball_subset_closedBall hzb'.1, hzb⟩)
    have hU₂_disj : Disjoint U₂ (polygonBoundary P) := by
      rw [disjoint_left]
      intro z hz2 hzb
      have hzb' := hU₂_sub hz2
      exact hzb'.2 (hτ_range ▸ ⟨ball_subset_closedBall hzb'.1, hzb⟩)
    have hcover : ball v ρ \ range τ ⊆ U₁ ∪ U₂ := by
      intro z ⟨hzb, hzt⟩
      have hmem : z ∈ S₁ ∪ S₂ := hUu ▸ ball_subset_closedBall hzb
      have hnsph : z ∉ sphere v ρ := fun hs ↦ by
        rw [mem_ball] at hzb; rw [mem_sphere] at hs; linarith
      rcases hmem with h1 | h2
      · left; exact ⟨h1, fun hu ↦ hu.elim hzt (fun hp ↦ hnsph (hp₁_sub hp))⟩
      · right; exact ⟨h2, fun hu ↦ hu.elim hzt (fun hp ↦ hnsph (hp₂_sub hp))⟩
    have hdisj12 : Disjoint U₁ U₂ := by
      rw [disjoint_left]; intro z hz1 hz2
      have : z ∈ range τ := hIi ▸ ⟨hz1.1, hz2.1⟩
      exact hz1.2 (Or.inl this)
    have hopen1 : IsOpen U₁ := hJ₁.isClosed.isOpen_filledHull_sdiff
    have hopen2 : IsOpen U₂ := hJ₂.isClosed.isOpen_filledHull_sdiff
    have hqout_in_U₂ : q_out ∈ U₂ := by
      have hzout_not_S₁ : z_out ∉ S₁ := by
        intro h1
        have hmem := hτ.filledHull_range_union_range_inter_sphere hp₁_sub
        have : z_out ∈ range p₁ := by rw [← hmem]; exact ⟨h1, hzout_sph⟩
        have hpair : z_out ∈ ({pa, pb} : Set ℂ) := hpi ▸ ⟨this, hzout2⟩
        rcases hpair with h | h
        · exact hzout_ne_pab.1 h
        · exact hzout_ne_pab.2 h
      have hS₁_closed : IsClosed S₁ := hJ₁.isClosed.isClosed_filledHull
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hS₁_closed.isOpen_compl z_out hzout_not_S₁
      let t_near : ℝ := max (ρ / 2) (ρ - δ / 2)
      have ht_near_lt : t_near < ρ := max_lt (half_lt_self hρ_pos) (by linarith)
      have ht_near_pos : 0 < t_near := lt_of_lt_of_le (half_pos hρ_pos) (le_max_left _ _)
      let z_near : ℂ := v - t_near • dir
      have hzn_dist : dist z_near z_out < δ := by
        have : z_near - z_out = (ρ - t_near) • dir := by
          dsimp only [z_near, z_out]; rw [sub_smul]; abel
        rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
          hdir_norm, mul_one]
        have : ρ - δ / 2 ≤ t_near := le_max_right _ _
        linarith
      have hzn_not_S₁ : z_near ∉ S₁ := hδ_ball hzn_dist
      have hseg_sub : segment ℝ q_out z_near ⊆ ball v ρ \ range τ := by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have ha_eq : a = 1 - b := by linarith
        have hpt : a • q_out + b • z_near = v - (a * (ρ / 2) + b * t_near) • dir := by
          dsimp only [q_out, z_near]; rw [ha_eq]
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
        rw [hpt]
        have hc_pos : 0 < a * (ρ / 2) + b * t_near := by
          have : 0 < min (ρ / 2) t_near := lt_min (half_pos hρ_pos) ht_near_pos
          have h1 : a * min (ρ / 2) t_near ≤ a * (ρ / 2) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) ha
          have h2 : b * min (ρ / 2) t_near ≤ b * t_near :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hb
          have h3 : (a + b) * min (ρ / 2) t_near = min (ρ / 2) t_near := by rw [hab, one_mul]
          linarith
        have hc_lt : a * (ρ / 2) + b * t_near < ρ := by
          have h1 : a * (ρ / 2) + b * t_near ≤ a * max (ρ / 2) t_near + b * max (ρ / 2) t_near :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          have h2 : a * max (ρ / 2) t_near + b * max (ρ / 2) t_near = max (ρ / 2) t_near := by
            rw [← add_mul, hab, one_mul]
          have h3 : max (ρ / 2) t_near < ρ := max_lt (half_lt_self hρ_pos) ht_near_lt
          linarith
        refine ⟨?_, ?_⟩
        · change dist (v - (a * (ρ / 2) + b * t_near) • dir) v < ρ
          rw [dist_eq_norm, show v - (a * (ρ / 2) + b * t_near) • dir - v =
            -((a * (ρ / 2) + b * t_near) • dir) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos hc_pos, hdir_norm, mul_one]
          exact hc_lt
        · intro hmem
          have hre := lexMin_re_le_of_mem_polygonRegion hmin
            (polygonBoundary_subset_polygonRegion P (hτ_range ▸ hmem).2)
          have hlt : (v - (a * (ρ / 2) + b * t_near) • dir).re < v.re := by
            simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            have := mul_pos hc_pos hdir_re_pos
            linarith
          linarith
      have hseg_conn : IsPreconnected (segment ℝ q_out z_near) :=
        (convex_segment q_out z_near).isPreconnected
      have hzn_U₂ : z_near ∈ U₂ := by
        rcases hcover (hseg_sub (right_mem_segment ℝ q_out z_near)) with h1 | h2
        · exact absurd h1.1 hzn_not_S₁
        · exact h2
      have hsub_U₂ : segment ℝ q_out z_near ⊆ U₂ := by
        by_contra hnot
        obtain ⟨x, hxseg, hxnot⟩ := not_subset.mp hnot
        have hx1 : x ∈ U₁ := (hcover (hseg_sub hxseg)).resolve_right hxnot
        obtain ⟨y, _, hy1, hy2⟩ := hseg_conn U₁ U₂ hopen1 hopen2 (hseg_sub.trans hcover)
          ⟨x, hxseg, hx1⟩ ⟨z_near, right_mem_segment ℝ q_out z_near, hzn_U₂⟩
        exact disjoint_left.mp hdisj12 hy1 hy2
      exact hsub_U₂ (left_mem_segment ℝ q_out z_near)
    have hqin_in_U₁ : q_in ∈ U₁ := by
      have hzin_not_S₂ : z_in ∉ S₂ := by
        intro h2
        have hmem := hτ.filledHull_range_union_range_inter_sphere hp₂_sub
        have : z_in ∈ range p₂ := by rw [← hmem]; exact ⟨h2, hzin_sph⟩
        have hpair : z_in ∈ ({pa, pb} : Set ℂ) := hpi ▸ ⟨hzin1, this⟩
        rcases hpair with h | h
        · exact hzin_ne_pab.1 h
        · exact hzin_ne_pab.2 h
      have hS₂_closed : IsClosed S₂ := hJ₂.isClosed.isClosed_filledHull
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hS₂_closed.isOpen_compl z_in hzin_not_S₂
      let t_near : ℝ := max (ρ / 2) (ρ - δ / 2)
      have ht_near_lt : t_near < ρ := max_lt (half_lt_self hρ_pos) (by linarith)
      have ht_near_pos : 0 < t_near := lt_of_lt_of_le (half_pos hρ_pos) (le_max_left _ _)
      let z_near : ℂ := v + t_near • dir
      have hzn_dist : dist z_near z_in < δ := by
        have : z_near - z_in = -(ρ - t_near) • dir := by
          dsimp only [z_near, z_in]; rw [neg_smul, sub_smul]; abel
        rw [dist_eq_norm, this, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith), hdir_norm, mul_one]
        have : ρ - δ / 2 ≤ t_near := le_max_right _ _
        linarith
      have hzn_not_S₂ : z_near ∉ S₂ := hδ_ball hzn_dist
      have hseg_sub : segment ℝ q_in z_near ⊆ ball v ρ \ range τ := by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have ha_eq : a = 1 - b := by linarith
        have hpt : a • q_in + b • z_near = v + (a * (ρ / 2) + b * t_near) • dir := by
          dsimp only [q_in, z_near]; rw [ha_eq]
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              add_zero] <;> ring
        rw [hpt]
        have hc_pos : 0 < a * (ρ / 2) + b * t_near := by
          have : 0 < min (ρ / 2) t_near := lt_min (half_pos hρ_pos) ht_near_pos
          have h1 : a * min (ρ / 2) t_near ≤ a * (ρ / 2) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) ha
          have h2 : b * min (ρ / 2) t_near ≤ b * t_near :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hb
          have h3 : (a + b) * min (ρ / 2) t_near = min (ρ / 2) t_near := by rw [hab, one_mul]
          linarith
        have hc_lt : a * (ρ / 2) + b * t_near < ρ := by
          have h1 : a * (ρ / 2) + b * t_near ≤ a * max (ρ / 2) t_near + b * max (ρ / 2) t_near :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          have h2 : a * max (ρ / 2) t_near + b * max (ρ / 2) t_near = max (ρ / 2) t_near := by
            rw [← add_mul, hab, one_mul]
          have h3 : max (ρ / 2) t_near < ρ := max_lt (half_lt_self hρ_pos) ht_near_lt
          linarith
        refine ⟨?_, ?_⟩
        · change dist (v + (a * (ρ / 2) + b * t_near) • dir) v < ρ
          rw [dist_eq_norm, show v + (a * (ρ / 2) + b * t_near) • dir - v =
            (a * (ρ / 2) + b * t_near) • dir by abel, norm_smul, Real.norm_eq_abs,
            abs_of_pos hc_pos, hdir_norm, mul_one]
          exact hc_lt
        · intro hmem
          rw [range_twoRayPath] at hmem
          have hφ0 : φ (v + (a * (ρ / 2) + b * t_near) • dir) = 0 := by
            dsimp only [φ]
            rw [show v + (a * (ρ / 2) + b * t_near) • dir - v =
              (a * (ρ / 2) + b * t_near) • dir by abel, cross2D_smul_left, cross2D_self, mul_zero]
          rcases hmem with ⟨s1, s2, hs1, hs2, hs12, hseg⟩ | ⟨s1, s2, hs1, hs2, hs12, hseg⟩
          · have hφseg : φ (s1 • v + s2 • pa) = s2 * φ pa := by
              dsimp only [φ]
              have : s1 • v + s2 • pa - v = s2 • (pa - v) := by
                have : s1 = 1 - s2 := by linarith
                rw [this, sub_smul, one_smul, smul_sub]; abel
              rw [this, cross2D_smul_left]
            rw [hseg] at hφseg
            have hs2_0 : s2 = 0 := by
              rcases mul_eq_zero.mp (hφseg.symm.trans hφ0) with h | h
              · exact h
              · exact absurd h hφ_pa_neg.2
            have hs1_1 : s1 = 1 := by linarith
            rw [hs1_1, hs2_0, one_smul, zero_smul, add_zero] at hseg
            have : (a * (ρ / 2) + b * t_near) • dir = 0 := by
              have := congrArg (· - v) hseg.symm; simpa using this
            rcases smul_eq_zero.mp this with h | h
            · linarith
            · rw [h, norm_zero] at hdir_norm; norm_num at hdir_norm
          · have hφseg : φ (s1 • v + s2 • pb) = s2 * φ pb := by
              dsimp only [φ]
              have : s1 • v + s2 • pb - v = s2 • (pb - v) := by
                have : s1 = 1 - s2 := by linarith
                rw [this, sub_smul, one_smul, smul_sub]; abel
              rw [this, cross2D_smul_left]
            rw [hseg] at hφseg
            have hs2_0 : s2 = 0 := by
              rcases mul_eq_zero.mp (hφseg.symm.trans hφ0) with h | h
              · exact h
              · exact absurd h (by intro h'; exact hφ_pa_neg.2 (by linarith [hφ_pa_neg.1]))
            have hs1_1 : s1 = 1 := by linarith
            rw [hs1_1, hs2_0, one_smul, zero_smul, add_zero] at hseg
            have : (a * (ρ / 2) + b * t_near) • dir = 0 := by
              have := congrArg (· - v) hseg.symm; simpa using this
            rcases smul_eq_zero.mp this with h | h
            · linarith
            · rw [h, norm_zero] at hdir_norm; norm_num at hdir_norm
      have hseg_conn : IsPreconnected (segment ℝ q_in z_near) :=
        (convex_segment q_in z_near).isPreconnected
      have hzn_U₁ : z_near ∈ U₁ := by
        rcases hcover (hseg_sub (right_mem_segment ℝ q_in z_near)) with h1 | h2
        · exact h1
        · exact absurd h2.1 hzn_not_S₂
      have hsub_U₁ : segment ℝ q_in z_near ⊆ U₁ := by
        by_contra hnot
        obtain ⟨x, hxseg, hxnot⟩ := not_subset.mp hnot
        have hx2 : x ∈ U₂ := (hcover (hseg_sub hxseg)).resolve_left hxnot
        obtain ⟨y, _, hy1, hy2⟩ := hseg_conn U₁ U₂ hopen1 hopen2 (hseg_sub.trans hcover)
          ⟨z_near, right_mem_segment ℝ q_in z_near, hzn_U₁⟩ ⟨x, hxseg, hx2⟩
        exact disjoint_left.mp hdisj12 hy1 hy2
      exact hsub_U₁ (left_mem_segment ℝ q_in z_near)
    have hqout_ext : q_out ∉ polygonRegion P := by
      intro hmem
      have hre := lexMin_re_le_of_mem_polygonRegion hmin hmem
      have hlt : q_out.re < v.re := by
        dsimp only [q_out]
        simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have := mul_pos (half_pos hρ_pos) hdir_re_pos
        linarith
      linarith
    have hU₂_ext : U₂ ⊆ (polygonRegion P)ᶜ := by
      intro z hz hzr
      have hsub : U₂ ⊆ polygonRegion P := by
        rw [polygonRegion_eq_filledHull]
        exact hU₂_conn.isPreconnected.subset_filledHull hU₂_disj
          ⟨z, hz, polygonRegion_eq_filledHull P ▸ hzr⟩
      exact hqout_ext (hsub hqout_in_U₂)
    have hv_fr : v ∈ frontier (polygonInterior P) := by
      rw [frontier_polygonInterior]
      exact vertex_mem_polygonBoundary P i
    obtain ⟨y, hy_int, hy_dist⟩ := Metric.mem_closure_iff.mp hv_fr.1 ρ hρ_pos
    have hy_ball : y ∈ ball v ρ := by rw [mem_ball, dist_comm]; exact hy_dist
    have hy_not_τ : y ∉ range τ := by
      intro hmem
      exact (polygonInterior_eq_sdiff P ▸ hy_int).2 (hτ_range ▸ hmem).2
    have hy_U₁ : y ∈ U₁ := by
      rcases hcover ⟨hy_ball, hy_not_τ⟩ with h1 | h2
      · exact h1
      · exact absurd (polygonInterior_subset_polygonRegion P hy_int) (hU₂_ext h2)
    have hU₁_sub_reg : U₁ ⊆ polygonRegion P := by
      rw [polygonRegion_eq_filledHull]
      exact hU₁_conn.isPreconnected.subset_filledHull hU₁_disj
        ⟨y, hy_U₁, polygonRegion_eq_filledHull P ▸ polygonInterior_subset_polygonRegion P hy_int⟩
    rw [polygonInterior_eq_sdiff]
    exact ⟨hU₁_sub_reg hqin_in_U₁, disjoint_left.mp hU₁_disj hqin_in_U₁⟩
  -- Deduce `q_in ∈ polygonInterior P`.
  have hqin_int : q_in ∈ polygonInterior P := by
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcone_from α β hαβu hαβi hJα hJβ hUball hIball h1 h2
    · exact hcone_from β α (by rw [union_comm]; exact hαβu)
        (by rw [inter_comm]; exact hαβi) hJβ hJα (by rw [union_comm]; exact hUball)
        (by rw [inter_comm]; exact hIball) h1 h2
  -- Finally, the whole open narrow cone inside `ball v ρ` is convex, contains `q_in`, and is
  -- disjoint from `polygonBoundary P`, so it lies in `polygonInterior P`.
  refine ⟨ρ, hρ_pos, fun z hz hcone ↦ ?_⟩
  let Cone : Set ℂ :=
    {p ∈ ball v ρ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ p = v + a • (u - v) + b • (w - v)}
  have hCone_conv : Convex ℝ Cone := by
    rintro x ⟨hxb, ax, bx, hax, hbx, rfl⟩ y ⟨hyb, ay, by_, hay, hby, rfl⟩ s t hs ht hst
    refine ⟨(convex_ball v ρ) hxb hyb hs ht hst,
      s * ax + t * ay, s * bx + t * by_, ?_, ?_, ?_⟩
    · by_cases hs0 : s = 0
      · have ht1 : t = 1 := by linarith
        simp [hs0, ht1, hay]
      · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        nlinarith
    · by_cases hs0 : s = 0
      · have ht1 : t = 1 := by linarith
        simp [hs0, ht1, hby]
      · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        nlinarith
    · have hs_eq : s = 1 - t := by linarith
      rw [hs_eq]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
  have hqin_Cone : q_in ∈ Cone := by
    refine ⟨?_, (ρ / 2) * ‖du + dw‖⁻¹ * (dist u v)⁻¹, (ρ / 2) * ‖du + dw‖⁻¹ * (dist w v)⁻¹,
      by positivity, by positivity, ?_⟩
    · change dist (v + (ρ / 2) • dir) v < ρ
      rw [dist_eq_norm, show v + (ρ / 2) • dir - v = (ρ / 2) • dir by abel, norm_smul,
        Real.norm_eq_abs, abs_of_pos (half_pos hρ_pos), hdir_norm, mul_one]
      linarith
    · dsimp only [q_in, dir, du, dw]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
  have hCone_disj : Disjoint Cone (polygonBoundary P) := by
    rw [disjoint_left]
    rintro x ⟨hxb, ax, bx, hax, hbx, rfl⟩ hxp
    have hmem : v + ax • (u - v) + bx • (w - v) ∈ segment ℝ v pa ∪ segment ℝ v pb :=
      hbdy_ball ▸ ⟨ball_subset_closedBall hxb, hxp⟩
    rcases hmem with ⟨s1, s2, hs1, hs2, hs12, hseg⟩ | ⟨s1, s2, hs1, hs2, hs12, hseg⟩
    · have hvec : ax • (u - v) + bx • (w - v) = (s2 * ρ * (dist u v)⁻¹) • (u - v) := by
        have h1 : s1 • v + s2 • pa - v = s2 • (pa - v) := by
          have : s1 = 1 - s2 := by linarith
          rw [this, sub_smul, one_smul, smul_sub]; abel
        have h2 : pa - v = (ρ * (dist u v)⁻¹) • (u - v) := by
          dsimp only [pa, du]; rw [mul_smul]; abel
        have h3 := congrArg (· - v) hseg
        rw [h1, h2, smul_smul] at h3
        simpa [add_assoc, mul_assoc] using h3.symm
      have hcr : cross2D (u - v) (ax • (u - v) + bx • (w - v)) = 0 := by
        rw [hvec, cross2D_smul_right, cross2D_self, mul_zero]
      have hcr2 : cross2D (u - v) (ax • (u - v) + bx • (w - v)) = bx * cross2D (u - v) (w - v) := by
        rw [cross2D_eq, cross2D_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      rw [hcr2] at hcr
      exact absurd (mul_eq_zero.mp hcr |>.resolve_right hnc) hbx.ne'
    · have hvec : ax • (u - v) + bx • (w - v) = (s2 * ρ * (dist w v)⁻¹) • (w - v) := by
        have h1 : s1 • v + s2 • pb - v = s2 • (pb - v) := by
          have : s1 = 1 - s2 := by linarith
          rw [this, sub_smul, one_smul, smul_sub]; abel
        have h2 : pb - v = (ρ * (dist w v)⁻¹) • (w - v) := by
          dsimp only [pb, dw]; rw [mul_smul]; abel
        have h3 := congrArg (· - v) hseg
        rw [h1, h2, smul_smul] at h3
        simpa [add_assoc, mul_assoc] using h3.symm
      have hcr : cross2D (ax • (u - v) + bx • (w - v)) (w - v) = 0 := by
        rw [hvec, cross2D_smul_left, cross2D_self, mul_zero]
      have hcr2 : cross2D (ax • (u - v) + bx • (w - v)) (w - v) = ax * cross2D (u - v) (w - v) := by
        rw [cross2D_eq, cross2D_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      rw [hcr2] at hcr
      exact absurd (mul_eq_zero.mp hcr |>.resolve_right hnc) hax.ne'
  have hCone_sub : Cone ⊆ polygonRegion P := by
    rw [polygonRegion_eq_filledHull]
    exact hCone_conv.isPreconnected.subset_filledHull hCone_disj
      ⟨q_in, hqin_Cone,
        polygonRegion_eq_filledHull P ▸ polygonInterior_subset_polygonRegion P hqin_int⟩
  rw [polygonInterior_eq_sdiff]
  exact ⟨hCone_sub ⟨hz, hcone⟩, disjoint_left.mp hCone_disj ⟨hz, hcone⟩⟩

end InternalDiagonal

end Papers.arxiv_2405_21034
