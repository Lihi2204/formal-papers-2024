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

public import Papers.arxiv_2405_21034.OrthogonalMain
public import Papers.arxiv_2405_21034.QuotaApprox

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Topology.FilledHull

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses (`arXiv:2405.21034`)

This module constructs an explicit non-convex L-shaped simple orthogonal polygon with integer
vertices (`lShapedPolygon`, $n = 6$ vertices `(0,0), (4,0), (4,2), (2,2), (2,4), (0,4)`, reflex
vertex `(2,2)`, area $12 \ge 8 \ge 6$, maximum edge length $D = 4$) anchored at $s = (0, 0)$ with
$k = 2$ watchmen, quota $A = 6$, and $\varepsilon = 1/2$, and unconditionally instantiates every
headline theorem of `arXiv:2405.21034`:
- Lemma 1 (`isRectilinearWatchmanRoutes_iff_visit_essentialCuts`)
- Corollary 1 (`corollary1_optimal_ordered_routes`)
- Lemma 2 (`exists_optimal_in_hanan_grid`)
- Exact pseudopolynomial DP (`exact_dp_orthogonal_kWRP`)
- Theorem 1 & Remark (`anchored_kWRP_fptas_L1_and_approx_L2`)
- Lemma 3, Lemma 4, Lemma 5 (`singleQuotaOptInDisk_bounds_of_gt_half_opt`, `bounding_gamma_prime`)
- Theorem 2 (`quota_kWRP_three_plus_eps_approx`, `quota_kWRP_three_plus_eps_of_subroutine`)
- Improved $(2 + \varepsilon')$-approximation (`quota_kWRP_two_plus_eps_approx`,
  `quota_kWRP_two_plus_eps_of_subroutine`)
-/

namespace Papers.arxiv_2405_21034

open Set Metric MeasureTheory TauCeti
open scoped ENNReal

public section

/-! ### Part 1: Concrete L-Shaped Orthogonal Integer Simple Polygon -/

/-- The 6 vertices of the L-shaped orthogonal polygon
`[(0, 0), (4, 0), (4, 2), (2, 2), (2, 4), (0, 4)]` in `ℂ`. -/
def lShapedVertices : Fin 6 → ℂ
  | 0 => ⟨0, 0⟩
  | 1 => ⟨4, 0⟩
  | 2 => ⟨4, 2⟩
  | 3 => ⟨2, 2⟩
  | 4 => ⟨2, 4⟩
  | 5 => ⟨0, 4⟩

/-- The underlying `Polygon ℂ 6` of the L-shaped orthogonal polygon. -/
def lShapedPoly : Polygon ℂ 6 := ⟨lShapedVertices⟩

private def nextSix : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 0

private lemma finRotate_six (i : Fin 6) : finRotate 6 i = nextSix i := by
  fin_cases i <;> decide

private def lShapedEdgePred : Fin 6 → ℂ → Prop
  | 0, z => 0 ≤ z.re ∧ z.re ≤ 4 ∧ z.im = 0
  | 1, z => z.re = 4 ∧ 0 ≤ z.im ∧ z.im ≤ 2
  | 2, z => 2 ≤ z.re ∧ z.re ≤ 4 ∧ z.im = 2
  | 3, z => z.re = 2 ∧ 2 ≤ z.im ∧ z.im ≤ 4
  | 4, z => 0 ≤ z.re ∧ z.re ≤ 2 ∧ z.im = 4
  | 5, z => z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ 4

private lemma mem_lShapedPoly_edgeSet_iff (i : Fin 6) (z : ℂ) :
    z ∈ lShapedPoly.edgeSet ℝ i ↔ lShapedEdgePred i z := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_six]
  fin_cases i
  all_goals
    dsimp only [lShapedPoly, nextSix, lShapedVertices, lShapedEdgePred]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨1 - z.re / 4, z.re / 4, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨1 - z.im / 2, z.im / 2, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(z.re - 2) / 2, (4 - z.re) / 2, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(4 - z.im) / 2, (z.im - 2) / 2, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨z.re / 2, 1 - z.re / 2, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨z.im / 4, 1 - z.im / 4, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith

private lemma lShapedPoly_isSimple : lShapedPoly.IsSimple ℝ := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [finRotate_six]
    fin_cases i <;>
    · dsimp only [lShapedPoly, nextSix, lShapedVertices]
      intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      dsimp only at hre him
      linarith
  · intro i j x hij hi hj
    rw [mem_lShapedPoly_edgeSet_iff] at hi hj
    rw [finRotate_six, finRotate_six]
    fin_cases i <;> fin_cases j <;>
      dsimp only [lShapedPoly, nextSix, lShapedVertices, lShapedEdgePred] at hi hj ⊢
    all_goals first
      | exact absurd rfl hij
      | (exfalso; linarith)
      | exact Or.inl ⟨by decide, Complex.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩
      | exact Or.inr ⟨by decide, Complex.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩

/-- Concrete non-convex L-shaped simple orthogonal polygon with 6 integer vertices
`[(0, 0), (4, 0), (4, 2), (2, 2), (2, 4), (0, 4)]`. -/
def lShapedPolygon : SimplePolygon ℝ ℂ where
  numVertices := 6
  neZero := ⟨by decide⟩
  toPolygon := lShapedPoly
  isSimple := lShapedPoly_isSimple

/-- `lShapedPolygon` is an orthogonal simple polygon. -/
theorem isOrthogonal_lShapedPolygon : IsOrthogonalPolygon lShapedPolygon := by
  rw [isOrthogonalPolygon_iff]
  refine ⟨by decide, fun i ↦ ?_⟩
  suffices h : ∀ j : Fin 6,
      ((lShapedVertices j).re = (lShapedVertices (finRotate 6 j)).re ∧
        (lShapedVertices (finRotate 6 j)).im =
          (lShapedVertices (finRotate 6 (finRotate 6 j))).im) ∨
      ((lShapedVertices j).im = (lShapedVertices (finRotate 6 j)).im ∧
        (lShapedVertices (finRotate 6 j)).re =
          (lShapedVertices (finRotate 6 (finRotate 6 j))).re) from h i
  intro j
  rw [finRotate_six, finRotate_six]
  fin_cases j <;> dsimp only [nextSix, lShapedVertices] <;> norm_num

/-- Every vertex of `lShapedPolygon` has integer Cartesian coordinates. -/
theorem hasIntegerVertices_lShapedPolygon : HasIntegerVertices lShapedPolygon := by
  rw [hasIntegerVertices_iff]
  intro i
  dsimp only [lShapedPolygon, lShapedPoly] at i ⊢
  fin_cases i <;> dsimp only [lShapedVertices]
  · exact ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact ⟨⟨4, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact ⟨⟨4, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact ⟨⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact ⟨⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact ⟨⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩

/-- The origin `0` is vertex `0` of `lShapedPolygon`, hence lies on its boundary. -/
theorem zero_mem_boundary_lShapedPolygon : (0 : ℂ) ∈ polygonBoundary lShapedPolygon := by
  have hv : lShapedPolygon.toPolygon 0 = (0 : ℂ) := by
    apply Complex.ext <;> rfl
  rw [← hv]
  exact vertex_mem_polygonBoundary lShapedPolygon 0

/-- The origin `0` belongs to `polygonRegion lShapedPolygon`. -/
theorem zero_mem_region_lShapedPolygon : (0 : ℂ) ∈ polygonRegion lShapedPolygon :=
  polygonBoundary_subset_polygonRegion lShapedPolygon zero_mem_boundary_lShapedPolygon

/-- Every edge of `lShapedPolygon` has length at most `4`. -/
theorem maxEdgeLength_lShapedPolygon_le : maxEdgeLength lShapedPolygon ≤ (4 : ℕ) := by
  refine maxEdgeLength_le_of_forall (by positivity) fun i ↦ ?_
  suffices h : ∀ j : Fin 6,
      dist (lShapedVertices j) (lShapedVertices (finRotate 6 j)) ≤ (4 : ℕ) from h i
  intro j
  rw [dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq, finRotate_six,
    Real.sqrt_le_left (by positivity)]
  fin_cases j <;>
  · dsimp only [nextSix, lShapedVertices]
    simp only [Complex.sub_re, Complex.sub_im, Nat.cast_ofNat]
    norm_num

/-- The closed L-shaped region `([0, 4] × [0, 2]) ∪ ([0, 2] × [0, 4])` is contained in
`polygonRegion lShapedPolygon`. -/
theorem lShapedSet_subset_polygonRegion :
    {z : ℂ | (0 ≤ z.re ∧ z.re ≤ 4 ∧ 0 ≤ z.im ∧ z.im ≤ 2) ∨
      (0 ≤ z.re ∧ z.re ≤ 2 ∧ 0 ≤ z.im ∧ z.im ≤ 4)} ⊆
    polygonRegion lShapedPolygon := by
  let L : Set ℂ :=
    {z : ℂ | (0 ≤ z.re ∧ z.re ≤ 4 ∧ 0 ≤ z.im ∧ z.im ≤ 2) ∨
      (0 ≤ z.re ∧ z.re ≤ 2 ∧ 0 ≤ z.im ∧ z.im ≤ 4)}
  let Lopen : Set ℂ :=
    {z : ℂ | (0 < z.re ∧ z.re < 4 ∧ 0 < z.im ∧ z.im < 2) ∨
      (0 < z.re ∧ z.re < 2 ∧ 0 < z.im ∧ z.im < 4)}
  have hL_closed : IsClosed L := by
    have hR : ∀ a b c d : ℝ, IsClosed {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} := by
      intro a b c d
      refine (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le Complex.continuous_im continuous_const)))
    exact (hR 0 4 0 2).union (hR 0 2 0 4)
  have hLopen_open : IsOpen Lopen := by
    have hO : ∀ a b c d : ℝ, IsOpen {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} := by
      intro a b c d
      refine (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    exact (hO 0 4 0 2).union (hO 0 2 0 4)
  have hLopen_sub : Lopen ⊆ L := by
    rintro z (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨h1.le, h2.le, h3.le, h4.le⟩
    · exact Or.inr ⟨h1.le, h2.le, h3.le, h4.le⟩
  have hL_bd : Bornology.IsBounded L := by
    refine isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr ⟨8, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq,
      Real.sqrt_le_left (by norm_num)]
    rcases hz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> nlinarith
  have hfr : frontier L ⊆ polygonBoundary lShapedPolygon := by
    intro z hz
    have hzL : z ∈ L := hL_closed.closure_eq ▸ hz.1
    have hzNotOpen : z ∉ Lopen := fun h ↦ hz.2 (interior_maximal hLopen_sub hLopen_open h)
    rw [polygonBoundary_eq_boundary]
    have hmem : ∀ i : Fin 6, z ∈ lShapedPoly.edgeSet ℝ i →
        z ∈ lShapedPolygon.toPolygon.boundary ℝ := fun i hi ↦ mem_iUnion.mpr ⟨i, hi⟩
    simp only [Lopen, mem_ofPred_eq, not_or, not_and, not_lt] at hzNotOpen
    rcases hzL with ⟨hx0, hx4, hy0, hy2⟩ | ⟨hx0, hx2, hy0, hy4⟩
    · by_cases h1 : z.im = 0
      · exact hmem 0 ((mem_lShapedPoly_edgeSet_iff 0 z).mpr ⟨hx0, hx4, h1⟩)
      · by_cases h2 : z.re = 4
        · exact hmem 1 ((mem_lShapedPoly_edgeSet_iff 1 z).mpr ⟨h2, hy0, hy2⟩)
        · by_cases h3 : z.re = 0
          · exact hmem 5 ((mem_lShapedPoly_edgeSet_iff 5 z).mpr ⟨h3, hy0, by linarith⟩)
          · have hy_eq : z.im = 2 := by
              have hlt1 : 0 < z.re := lt_of_le_of_ne hx0 (Ne.symm h3)
              have hlt2 : z.re < 4 := lt_of_le_of_ne hx4 h2
              have hlt3 : 0 < z.im := lt_of_le_of_ne hy0 (Ne.symm h1)
              linarith [hzNotOpen.1 hlt1 hlt2 hlt3]
            have hx_ge2 : 2 ≤ z.re := by
              by_contra hlt
              push Not at hlt
              have hlt1 : 0 < z.re := lt_of_le_of_ne hx0 (Ne.symm h3)
              have hlt3 : 0 < z.im := lt_of_le_of_ne hy0 (Ne.symm h1)
              linarith [hzNotOpen.2 hlt1 hlt hlt3]
            exact hmem 2 ((mem_lShapedPoly_edgeSet_iff 2 z).mpr ⟨hx_ge2, hx4, hy_eq⟩)
    · by_cases h1 : z.re = 0
      · exact hmem 5 ((mem_lShapedPoly_edgeSet_iff 5 z).mpr ⟨h1, hy0, hy4⟩)
      · by_cases h2 : z.im = 0
        · exact hmem 0 ((mem_lShapedPoly_edgeSet_iff 0 z).mpr ⟨hx0, by linarith, h2⟩)
        · by_cases h3 : z.im = 4
          · exact hmem 4 ((mem_lShapedPoly_edgeSet_iff 4 z).mpr ⟨hx0, hx2, h3⟩)
          · have hx_eq : z.re = 2 := by
              by_contra hne
              have hlt1 : 0 < z.re := lt_of_le_of_ne hx0 (Ne.symm h1)
              have hlt2 : z.re < 2 := lt_of_le_of_ne hx2 hne
              have hlt3 : 0 < z.im := lt_of_le_of_ne hy0 (Ne.symm h2)
              have hlt4 : z.im < 4 := lt_of_le_of_ne hy4 h3
              linarith [hzNotOpen.2 hlt1 hlt2 hlt3]
            have hy_ge2 : 2 ≤ z.im := by
              by_contra hlt
              push Not at hlt
              have hlt1 : 0 < z.re := lt_of_le_of_ne hx0 (Ne.symm h1)
              have hlt3 : 0 < z.im := lt_of_le_of_ne hy0 (Ne.symm h2)
              linarith [hzNotOpen.1 hlt1 (by linarith) hlt3]
            exact hmem 3 ((mem_lShapedPoly_edgeSet_iff 3 z).mpr ⟨hx_eq, hy_ge2, hy4⟩)
  rw [polygonRegion_eq_filledHull]
  exact subset_filledHull_of_frontier_subset hL_bd hfr

/-- `lShapedPolygon` is genuinely non-convex: `(3, 3)` lies strictly outside its closed region
while `(4, 2)` and `(2, 4)` are vertices of `lShapedPolygon`. -/
theorem not_convex_lShapedPolygon : ¬ Convex ℝ (polygonRegion lShapedPolygon) := by
  intro hconv
  have hmem2 : (⟨4, 2⟩ : ℂ) ∈ polygonRegion lShapedPolygon :=
    vertex_mem_polygonRegion lShapedPolygon 2
  have hmem4 : (⟨2, 4⟩ : ℂ) ∈ polygonRegion lShapedPolygon :=
    vertex_mem_polygonRegion lShapedPolygon 4
  have hmid : (⟨3, 3⟩ : ℂ) ∈ polygonRegion lShapedPolygon := by
    have h := hconv hmem2 hmem4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert h using 1
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
  -- The diagonal ray `t ↦ (3 + t, 3 + t)` (`t ≥ 0`) is unbounded, connected, and avoids `∂P`.
  let ray : Set ℂ := (fun t : ℝ ↦ (⟨3 + t, 3 + t⟩ : ℂ)) '' Ici 0
  have hray_conn : IsPreconnected ray :=
    isPreconnected_Ici.image _ (by
      have heq : (fun t : ℝ ↦ (⟨3 + t, 3 + t⟩ : ℂ)) =
          fun t ↦ (3 + t : ℝ) + (3 + t : ℝ) * Complex.I := by
        funext t; apply Complex.ext <;> simp
      rw [heq]
      exact ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add
        ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
          continuous_const)).continuousOn)
  have hray_disj : Disjoint ray (polygonBoundary lShapedPolygon) := by
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, rfl⟩ hz
    rw [polygonBoundary_eq_boundary] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    dsimp only [lShapedPolygon] at i hi
    rw [mem_lShapedPoly_edgeSet_iff] at hi
    fin_cases i <;> dsimp only [lShapedEdgePred] at hi <;> linarith [Set.mem_Ici.mp ht]
  have hray_sub : ray ⊆ polygonRegion lShapedPolygon := by
    rw [polygonRegion_eq_filledHull] at hmid ⊢
    exact hray_conn.subset_filledHull hray_disj ⟨⟨3, 3⟩, ⟨0, le_rfl, by simp⟩, hmid⟩
  obtain ⟨R, hR⟩ := (isBounded_polygonRegion lShapedPolygon).subset_closedBall (0 : ℂ)
  have hmemR := Metric.mem_closedBall.mp
    (hR (hray_sub ⟨max R 0 + 1, Set.mem_Ici.mpr (by linarith [le_max_right R 0]), rfl⟩))
  rw [dist_zero_right] at hmemR
  have hre_le : |(⟨3 + (max R 0 + 1), 3 + (max R 0 + 1)⟩ : ℂ).re| ≤
      ‖(⟨3 + (max R 0 + 1), 3 + (max R 0 + 1)⟩ : ℂ)‖ := Complex.abs_re_le_norm _
  have hpos : (0 : ℝ) ≤ 3 + (max R 0 + 1) := by linarith [le_max_right R 0]
  rw [abs_of_nonneg hpos] at hre_le
  linarith [le_max_left R 0]

/-- The Lebesgue area of `lShapedPolygon` is at least `8` (and in particular at least `6`). -/
theorem six_le_polygonArea_lShapedPolygon :
    ENNReal.ofReal 6 ≤ polygonArea lShapedPolygon := by
  let B : Set ℂ := {z : ℂ | z.re ∈ Icc (0 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 4}
  have hB_sub : B ⊆ polygonRegion lShapedPolygon := by
    intro z hz
    exact lShapedSet_subset_polygonRegion (Or.inr ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩)
  have hvol_B : volume B = ENNReal.ofReal 8 := by
    have hpre : B = Complex.measurableEquivRealProd ⁻¹' (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 4) := by
      ext z
      simp only [B, mem_ofPred_eq, mem_preimage, mem_prod, Complex.measurableEquivRealProd_apply]
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  rw [polygonArea_eq_volume]
  calc ENNReal.ofReal 6 ≤ ENNReal.ofReal 8 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = volume B := hvol_B.symm
    _ ≤ volume (polygonRegion lShapedPolygon) := measure_mono hB_sub

/-! ### Part 2: Unconditional Non-Degenerate Joint-Hypothesis Witnesses for Headline Theorems -/

/-- Joint witness for **Lemma 1** (`main.tex:65-71`) on `lShapedPolygon` with `k = 2`. -/
theorem witness_lemma1_essential_cuts :
    ∀ Γ : Fin 2 → RectilinearTour lShapedPolygon 0,
      IsRectilinearWatchmanRoutes Γ ↔
        ∀ c ∈ essentialCuts lShapedPolygon 0,
          ∃ i : Fin 2, ((Γ i).image ∩ cutSegment lShapedPolygon c.1 c.2).Nonempty :=
  fun Γ ↦ isRectilinearWatchmanRoutes_iff_visit_essentialCuts
    isOrthogonal_lShapedPolygon zero_mem_region_lShapedPolygon (by decide) Γ

/-- Joint witness for **Corollary 1** (`lem:shortest`, `main.tex:73-76`) on `lShapedPolygon`
with `k = 2`. -/
theorem witness_corollary1_ordered_routes :
    ∃ (Γ : Fin 2 → RectilinearTour lShapedPolygon 0)
      (C : Fin 2 → Finset (Fin (essentialCuts lShapedPolygon 0).card)),
      IsRectilinearWatchmanRoutes Γ ∧
      maxRectTourLength Γ = kWRPOptL1 lShapedPolygon 0 2 ∧
      (∀ j : Fin (essentialCuts lShapedPolygon 0).card, ∃ i : Fin 2, j ∈ C i) ∧
      (∀ i : Fin 2, ∀ z ∈ (Γ i).pts, z ∈ hananGridPoints lShapedPolygon 0) := by
  obtain ⟨Γ, C, hfeas, hopt, hcov, _, _, hpts⟩ :=
    corollary1_optimal_ordered_routes isOrthogonal_lShapedPolygon
      zero_mem_boundary_lShapedPolygon (k := 2) (by decide)
  exact ⟨Γ, C, hfeas, hopt, hcov, hpts⟩

/-- Joint witness for **Lemma 2** (`lem:discrete_viewpoints`, `main.tex:90-100`) on
`lShapedPolygon` with `k = 2`. -/
theorem witness_lemma2_hanan_grid :
    ∃ Γ : Fin 2 → RectilinearTour lShapedPolygon 0,
      IsRectilinearWatchmanRoutes Γ ∧
      maxRectTourLength Γ = kWRPOptL1 lShapedPolygon 0 2 ∧
      ∀ i : Fin 2, ∀ z ∈ (Γ i).pts, z ∈ hananGridPoints lShapedPolygon 0 :=
  exists_optimal_in_hanan_grid isOrthogonal_lShapedPolygon
    zero_mem_boundary_lShapedPolygon (k := 2) (by decide)

/-- Joint witness for the **Exact Pseudopolynomial DP** (`main.tex:102-128`) on
`lShapedPolygon` with `k = 2` and `D = 4`. -/
theorem witness_exact_dp :
    let hre : ∃ a : ℤ, (0 : ℂ).re = a := ⟨0, by simp⟩
    let him : ∃ b : ℤ, (0 : ℂ).im = b := ⟨0, by simp⟩
    let I := toHananCutInstance isOrthogonal_lShapedPolygon hasIntegerVertices_lShapedPolygon
      zero_mem_boundary_lShapedPolygon hre him
    let L := I.singleOptLen
    ((∃ cfg : I.DPConfig 2 L, I.dpTable 2 L I.numCuts le_rfl cfg = true ∧
        ENNReal.ofReal (I.dpConfigCost cfg : ℝ) = kWRPOptL1 lShapedPolygon 0 2) ∧
     (∀ cfg : I.DPConfig 2 L, I.dpTable 2 L I.numCuts le_rfl cfg = true →
        kWRPOptL1 lShapedPolygon 0 2 ≤ ENNReal.ofReal (I.dpConfigCost cfg : ℝ))) ∧
    I.dpTransitionOps 2 L ≤ 2 * 6 ^ 7 * (L + 1) ^ 2 ∧
    I.dpTransitionOps 2 L ≤ 2 * 6 ^ 9 * (4 + 1) ^ 2 :=
  exact_dp_orthogonal_kWRP isOrthogonal_lShapedPolygon hasIntegerVertices_lShapedPolygon
    zero_mem_boundary_lShapedPolygon ⟨0, by simp⟩ ⟨0, by simp⟩
    (by decide) maxEdgeLength_lShapedPolygon_le

/-- Joint witness for **Theorem 1 & Remark** (`main.tex:147-151`) on `lShapedPolygon` with
`k = 2` and `ε = 1 / 2`. -/
theorem witness_theorem1_fptas_L1_and_approx_L2 :
    let hs := zero_mem_region_lShapedPolygon
    let L := (singleOrthOptL1 lShapedPolygon 0).toReal
    (∃ (Γ₁ : Fin 2 → RectilinearTour lShapedPolygon 0)
        (cfg₁ : RealFptasConfig lShapedPolygon 0 2 (1 / 2)),
      IsRectilinearWatchmanRoutes Γ₁ ∧
      (∀ i : Fin 2, ∀ z ∈ (Γ₁ i).pts, z ∈ hananGridPoints lShapedPolygon 0) ∧
      realFptasDPTable isOrthogonal_lShapedPolygon zero_mem_boundary_lShapedPolygon
        L 2 (1 / 2) (essentialCuts lShapedPolygon 0).card le_rfl cfg₁ = true ∧
      maxRectTourLength Γ₁ ≤
        ENNReal.ofReal (1 + 1 / 2) * kWRPOptL1 lShapedPolygon 0 2) ∧
    (∃ (Γ₂ : Fin 2 → AnchoredTour lShapedPolygon 0 hs)
        (cfg₂ : RealFptasConfig lShapedPolygon 0 2 ((1 / 2) / Real.sqrt 2)),
      IsWatchmanRoutes Γ₂ ∧
      realFptasDPTable isOrthogonal_lShapedPolygon zero_mem_boundary_lShapedPolygon
        L 2 ((1 / 2) / Real.sqrt 2) (essentialCuts lShapedPolygon 0).card le_rfl cfg₂ = true ∧
      maxTourLength Γ₂ ≤
        ENNReal.ofReal (Real.sqrt 2 + 1 / 2) * kWRPOptL2 0 hs 2) := by
  obtain ⟨⟨Γ₁, cfg₁, h1, h2, h3, h4, _⟩, ⟨Γ₂, cfg₂, g1, g2, g3, _⟩⟩ :=
    anchored_kWRP_fptas_L1_and_approx_L2 isOrthogonal_lShapedPolygon
      zero_mem_boundary_lShapedPolygon (k := 2) (by decide) (ε := 1 / 2) (by norm_num)
  exact ⟨⟨Γ₁, cfg₁, h1, h2, h3, h4⟩, ⟨Γ₂, cfg₂, g1, g2, g3⟩⟩

/-- Joint witness for **Lemma 5** (`lem:bounding_gamma_prime`, `main.tex:178-186`) on
`lShapedPolygon` with quota `A = 6`. -/
theorem witness_lemma5_bounding_gamma_prime :
    ENNReal.ofReal (minQuotaRadius 0 zero_mem_region_lShapedPolygon (ENNReal.ofReal 6)) ≤
      singleQuotaOptInDisk 0 zero_mem_region_lShapedPolygon
        (minQuotaRadius 0 zero_mem_region_lShapedPolygon (ENNReal.ofReal 6)) (ENNReal.ofReal 6) ∧
    singleQuotaOptInDisk 0 zero_mem_region_lShapedPolygon
        (minQuotaRadius 0 zero_mem_region_lShapedPolygon (ENNReal.ofReal 6)) (ENNReal.ofReal 6) ≤
      ENNReal.ofReal (9 * (6 : ℝ) *
        minQuotaRadius 0 zero_mem_region_lShapedPolygon (ENNReal.ofReal 6)) :=
  bounding_gamma_prime lShapedPolygon zero_mem_region_lShapedPolygon
    six_le_polygonArea_lShapedPolygon le_rfl

/-- Joint witness for **Theorem 2** (`(3 + ε')`-approximation, `main.tex:204-209`) on
`lShapedPolygon` with `k = 2`, `A = 6`, `ε' = 1 / 2`. -/
theorem witness_theorem2_three_plus_eps :
    ∃ Γ : Fin 2 → AnchoredTour lShapedPolygon 0 zero_mem_region_lShapedPolygon,
      IsQuotaWatchmanRoutes (ENNReal.ofReal 6) Γ ∧
      maxTourLength Γ ≤
        ENNReal.ofReal (3 + 1 / 2) *
          quotaOptLength 0 zero_mem_region_lShapedPolygon 2 (ENNReal.ofReal 6) :=
  quota_kWRP_three_plus_eps_approx lShapedPolygon zero_mem_region_lShapedPolygon
    (k := 2) (by decide) six_le_polygonArea_lShapedPolygon (ε' := 1 / 2) (by norm_num)

/-- Joint witness for the **Improved `(2 + ε')`-Approximation** (`main.tex:211-217`) on
`lShapedPolygon` with `k = 2`, `A = 6`, `ε' = 1 / 2`. -/
theorem witness_improved_two_plus_eps :
    ∃ Γ : Fin 2 → AnchoredTour lShapedPolygon 0 zero_mem_region_lShapedPolygon,
      IsQuotaWatchmanRoutes (ENNReal.ofReal 6) Γ ∧
      maxTourLength Γ ≤
        ENNReal.ofReal (2 + 1 / 2) *
          quotaOptLength 0 zero_mem_region_lShapedPolygon 2 (ENNReal.ofReal 6) :=
  quota_kWRP_two_plus_eps_approx lShapedPolygon zero_mem_region_lShapedPolygon
    (k := 2) (by decide) six_le_polygonArea_lShapedPolygon (ε' := 1 / 2) (by norm_num)

end

end Papers.arxiv_2405_21034
