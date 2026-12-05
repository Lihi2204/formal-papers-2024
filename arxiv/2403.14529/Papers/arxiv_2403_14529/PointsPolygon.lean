module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Papers.arxiv_2403_14529.PointsHull

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.InteriorSector
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Section 3 (Part 2): Convex Polygons and Proposition 9 (`Pangle`)

Formalization of Proposition 9 of Marko Slapar, *"Polynomial convexity with
degree bounds"* (`arXiv:2403.14529v1`, lines 359–442):
* Repaired Proposition 9 (`\label{Pangle}`, `mem_polyHullDeg₁_convexPolygon_iff_angle_sum`): for a
  strictly positively convex $(n + 1)$-sided polygon $P$ ($n > 1$) in counter-clockwise order on
  $\mathbb{C}$ (`P.IsStrictlyPosConvex Complex.orientation`) and a point
  $w \in \mathrm{conv}(K) \setminus K$ ($K = P.\mathrm{vertexSet}$), $w \in \mathcal{P}_n(K)$ if
  and only if for every edge $i$,
  $\beta_i + \sum_{j \neq i, i + 1} \alpha_{i,j} = \pi$.
* Counterexamples to `arXiv:2403.14529v1` (`erratum1_square_counterexample` and
  `erratum1_vertex_counterexample`): on the regular square $P = (1, i, -1, -i)$ ($n = 3$) and
  $w = 0 \in \mathcal{P}_3(K) \setminus K$, excluding $j = i - 1$ gives
  $\frac{\pi}{2} + \frac{\pi}{4} = \frac{3\pi}{4} \neq \pi$; and at the vertex $w = 1 \in K$,
  $w \in \mathcal{P}_3(K)$ holds while $\beta_0 = 0$ causes the angle sum to fall strictly short of
  $\pi$.

Triangles and orthocenters (Example 11) are formalized in
`Papers/arxiv_2403_14529/PointsTriangles.lean`.

## Source correspondence

In `main.tex` (Section 3, `arXiv:2403.14529v1`):
* Proposition 9 (`\label{Pangle}`, `main.tex:359–370`):
  `Papers.arxiv_2403_14529.mem_polyHullDeg₁_convexPolygon_iff_angle_sum`,
  `Papers.arxiv_2403_14529.erratum1_square_counterexample`,
  `Papers.arxiv_2403_14529.erratum1_vertex_counterexample`.

## Formalization Notes

In `arXiv:2403.14529v1`, Proposition 9 (`\label{Pangle}`, `main.tex:363`) writes the angle-sum
index exclusion as $j \neq i - 1, i, i + 1$ instead of $j \neq i, i + 1$ (whereas line 381 of its
proof, line 390 where $\sum_{i,j} \alpha_{i,j} = (n - 1)\pi$, and line 480 of the following
proposition use $j \neq i, i + 1$), and states the equivalence for $w \in \mathrm{conv}(K)$ without
excluding vertices $w = z_k \in K$ (where $\beta_k$ and $\beta_{k-1}$ vanish while
$z_k \in \mathcal{P}_n(K)$ always holds). See
`Papers.arxiv_2403_14529.erratum1_square_counterexample`,
`Papers.arxiv_2403_14529.erratum1_vertex_counterexample`, and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex EuclideanGeometry InnerProductGeometry Polygon Polynomial Set
open scoped EuclideanGeometry Polynomial Real RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 3.4: Counter-Clockwise Convex Polygons and Proposition 9 -/

/-- On $\mathbb{C}$ with its standard orientation,
`0 < Complex.orientation.areaForm u v` ($u \neq 0$) is equivalent to `0 < (v / u).im`. -/
theorem areaForm_complex_pos_iff_im_div_pos {u v : ℂ} (hu : u ≠ 0) :
    0 < Complex.orientation.areaForm u v ↔ 0 < (v / u).im := by
  rw [Complex.areaForm, starRingEnd_apply]
  have hrel : (star u * v).im = Complex.normSq u * (v / u).im := by
    rw [Complex.div_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    have hnsq : Complex.normSq u ≠ 0 := (Complex.normSq_pos.mpr hu).ne'
    field_simp [hnsq]
    ring
  rw [hrel]
  exact mul_pos_iff_of_pos_left (Complex.normSq_pos.mpr hu)

/-- On $\mathbb{C}$ with its standard orientation,
`0 ≤ Complex.orientation.areaForm u v` ($u \neq 0$) is equivalent to `0 ≤ (v / u).im`. -/
theorem areaForm_complex_nonneg_iff_im_div_nonneg {u v : ℂ} (hu : u ≠ 0) :
    0 ≤ Complex.orientation.areaForm u v ↔ 0 ≤ (v / u).im := by
  rw [Complex.areaForm, starRingEnd_apply]
  have hrel : (star u * v).im = Complex.normSq u * (v / u).im := by
    rw [Complex.div_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    have hnsq : Complex.normSq u ≠ 0 := (Complex.normSq_pos.mpr hu).ne'
    field_simp [hnsq]
    ring
  rw [hrel]
  exact mul_nonneg_iff_of_pos_left (Complex.normSq_pos.mpr hu)

private lemma im_div_edge_pos_of_isStrictlyPosConvex {m : ℕ} {P : Polygon ℂ m}
    (hP : P.IsStrictlyPosConvex Complex.orientation) (i j : Fin m)
    (hji : j ≠ i) (hjr : j ≠ finRotate m i) :
    0 < ((P j - P i) / (P (finRotate m i) - P i)).im := by
  have hnd : P.edgeVec i ≠ 0 :=
    vsub_ne_zero.mpr (hP.isWeaklyPosConvex.hasNondegenerateEdges i).symm
  have hmem := hP.vertex_mem_openEdgeHalfPlane i j hji hjr
  rw [Polygon.mem_openEdgeHalfPlane_iff, areaForm_complex_pos_iff_im_div_pos hnd] at hmem
  simpa [Polygon.edgeVec_def] using hmem

/-- For any strictly positively convex $(n + 1)$-gon $P$ in $\mathbb{C}$ and any point
$w \in \mathrm{interior}(P.\mathrm{hull}\,\mathbb{R})$, the central angles
$\beta_i = \angle (P_i)\,w\,(P_{i+1})$ around $w$ sum to $2\pi$. -/
theorem sum_central_angles_eq_two_pi {n : ℕ} {P : Polygon ℂ (n + 1)}
    (hP : P.IsStrictlyPosConvex Complex.orientation) {w : ℂ}
    (hw_int : w ∈ interior (P.hull ℝ)) :
    ∑ i : Fin (n + 1), ∠ (P i) w (P (finRotate (n + 1) i)) = 2 * π := by
  have hn3 : 3 ≤ n + 1 := hP.three_le
  have hrot_ne : ∀ i : Fin (n + 1), P i ≠ P (finRotate (n + 1) i) :=
    hP.isWeaklyPosConvex.hasNondegenerateEdges
  have hw_open_set := mem_iInter.mp (hP.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hw_int)
  have hw_open : ∀ i : Fin (n + 1), 0 < ((w - P i) / (P (finRotate (n + 1) i) - P i)).im :=
    fun i ↦ by
      have hnd : P.edgeVec i ≠ 0 := vsub_ne_zero.mpr (hrot_ne i).symm
      have hm := hw_open_set i
      rw [Polygon.mem_openEdgeHalfPlane_iff, areaForm_complex_pos_iff_im_div_pos hnd] at hm
      simpa [Polygon.edgeVec_def] using hm
  have hw_im : ∀ i : Fin (n + 1), 0 < ((P (finRotate (n + 1) i) - w) / (P i - w)).im := fun i ↦
    (im_div_sub_pos_iff (hrot_ne i)).mpr (hw_open i)
  have hzw_ne : ∀ i : Fin (n + 1), P i - w ≠ 0 := fun i h0 ↦ by
    have := hw_im i; simp [h0] at this
  let u : Fin (n + 1) → ℂ := fun i ↦ P i - w
  have hu_step : ∀ i : Fin (n + 1), 0 < (u (finRotate (n + 1) i) / u i).im := hw_im
  have hccw_step_mem : ∀ i : Fin (n + 1),
      0 < Polygon.ccwAngle (u i) (u (finRotate (n + 1) i)) ∧
        Polygon.ccwAngle (u i) (u (finRotate (n + 1) i)) < π :=
    fun i ↦ (Polygon.ccwAngle_mem_Ioo_pi_iff _ _).mpr (hu_step i)
  have hβ_eq_ccw : ∀ i : Fin (n + 1),
      ∠ (P i) w (P (finRotate (n + 1) i)) = Polygon.ccwAngle (u i) (u (finRotate (n + 1) i)) :=
    fun i ↦ by
      rw [angle_eq_arg_of_im_pos (hw_im i), Polygon.ccwAngle_def]
      exact (ite_eq_left (Complex.arg_nonneg_iff.mpr (hw_im i).le)).symm
  have hno_ray_vertex : ∀ i : Fin (n + 1), i ≠ 0 → Polygon.ccwAngle (u 0) (u i) ≠ 0 := by
    intro i hi0 h0
    obtain ⟨r, hr_pos, hr_eq⟩ := (Polygon.ccwAngle_eq_zero_iff (hzw_ne 0) (hzw_ne i)).mp h0
    have hPi : P i = w + r • (P 0 - w) := by
      have hr' : P i - w = r • (P 0 - w) := hr_eq
      rw [← hr']; abel
    have hfront : P.boundary ℝ = frontier (P.hull ℝ) := hP.frontier_hull_eq_boundary.symm
    rcases lt_trichotomy r 1 with hr_lt | rfl | hr_gt
    · have hmem_int : P i ∈ interior (P.hull ℝ) := by
        have hconv : Convex ℝ (P.hull ℝ) := P.convex_hull ℝ
        have hseg := hconv.openSegment_interior_self_subset_interior hw_int (P.apply_mem_hull ℝ 0)
        refine hseg ⟨1 - r, r, by linarith, hr_pos, by ring, ?_⟩
        rw [hPi]; simp only [Complex.real_smul]; push_cast; ring
      have hmem_bdry : P i ∈ P.boundary ℝ := P.vertexSet_subset_boundary ℝ (P.apply_mem_vertexSet i)
      rw [hfront] at hmem_bdry
      exact hmem_bdry.2 hmem_int
    · rw [one_smul, add_sub_cancel] at hPi
      exact hi0 (hP.injective hPi)
    · have hmem_int : P 0 ∈ interior (P.hull ℝ) := by
        have hconv : Convex ℝ (P.hull ℝ) := P.convex_hull ℝ
        have hseg := hconv.openSegment_interior_self_subset_interior hw_int (P.apply_mem_hull ℝ i)
        refine hseg ⟨1 - r⁻¹, r⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt),
          inv_pos.mpr (by linarith), by ring, ?_⟩
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        rw [hPi]; simp only [Complex.real_smul]; push_cast; field_simp [hrC]; ring
      have hmem_bdry : P 0 ∈ P.boundary ℝ := P.vertexSet_subset_boundary ℝ (P.apply_mem_vertexSet 0)
      rw [hfront] at hmem_bdry
      exact hmem_bdry.2 hmem_int
  have hstep_add : ∀ i : Fin (n + 1), i ≠ 0 → finRotate (n + 1) i ≠ 0 →
      Polygon.ccwAngle (u 0) (u (finRotate (n + 1) i)) =
        Polygon.ccwAngle (u 0) (u i) + Polygon.ccwAngle (u i) (u (finRotate (n + 1) i)) := by
    intro i hi0 hir0
    suffices hle :
        Polygon.ccwAngle (u 0) (u i) ≤ Polygon.ccwAngle (u 0) (u (finRotate (n + 1) i)) by
      exact (Polygon.ccwAngle_add_ccwAngle (hzw_ne 0) (hzw_ne (finRotate (n + 1) i))
        (hzw_ne i) hle).symm
    by_contra hgt
    replace hgt : Polygon.ccwAngle (u 0) (u (finRotate (n + 1) i)) < Polygon.ccwAngle (u 0) (u i) :=
      lt_of_not_ge hgt
    let j := finRotate (n + 1) i
    have h1 := Polygon.ccwAngle_add_ccwAngle (hzw_ne 0) (hzw_ne i) (hzw_ne j) hgt.le
    have h2 := Polygon.ccwAngle_add_symm (hzw_ne j) (hzw_ne i) (by
      intro h0
      have hsymm := Polygon.ccwAngle_add_symm (hzw_ne i) (hzw_ne j) (hccw_step_mem i).1.ne'
      rw [h0, add_zero] at hsymm
      linarith [(hccw_step_mem i).2, Real.pi_pos])
    have hi_symm := Polygon.ccwAngle_add_symm (hzw_ne 0) (hzw_ne i) (hno_ray_vertex i hi0)
    have hsplit : Polygon.ccwAngle (u i) (u 0) + Polygon.ccwAngle (u 0) (u j) =
        Polygon.ccwAngle (u i) (u j) := by linarith [h1, h2, hi_symm]
    have hj_pos : 0 < Polygon.ccwAngle (u 0) (u j) :=
      (Polygon.ccwAngle_nonneg _ _).lt_of_ne' (hno_ray_vertex j hir0)
    have hi0_pos : 0 < Polygon.ccwAngle (u i) (u 0) := by
      linarith [Polygon.ccwAngle_lt_two_pi (u 0) (u i), hi_symm]
    have hij_lt_pi : Polygon.ccwAngle (u i) (u j) < π := (hccw_step_mem i).2
    have h_area_i0 : 0 < (u 0 / u i).im :=
      (Polygon.ccwAngle_mem_Ioo_pi_iff (u i) (u 0)).mp ⟨hi0_pos, by linarith⟩
    have h_area_0j : 0 < (u j / u 0).im :=
      (Polygon.ccwAngle_mem_Ioo_pi_iff (u 0) (u j)).mp ⟨hj_pos, by linarith⟩
    have ha1 : 0 < Complex.orientation.areaForm (u i) (u 0) :=
      (areaForm_complex_pos_iff_im_div_pos (hzw_ne i)).mpr h_area_i0
    have ha2 : 0 < Complex.orientation.areaForm (u 0) (u j) :=
      (areaForm_complex_pos_iff_im_div_pos (hzw_ne 0)).mpr h_area_0j
    have ha3 : 0 < Complex.orientation.areaForm (u i) (u j) :=
      (areaForm_complex_pos_iff_im_div_pos (hzw_ne i)).mpr (hu_step i)
    let a1 := Complex.orientation.areaForm (u 0) (u j)
    let a2 := Complex.orientation.areaForm (u i) (u 0)
    let a3 := Complex.orientation.areaForm (u i) (u j)
    have hcramer : a1 • u i + a2 • u j = a3 • u 0 := by
      dsimp [a1, a2, a3]
      simp only [Complex.areaForm, starRingEnd_apply]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
          Complex.conj_im] <;> ring
    have ha12_pos : 0 < a1 + a2 := add_pos ha2 ha1
    let s : ℝ := a2 / (a1 + a2)
    have hs0 : 0 < s := div_pos ha1 ha12_pos
    have hs1 : s < 1 := (div_lt_one ha12_pos).mpr (by linarith)
    let q : ℂ := P.edgePath ℝ i s
    have hq_bdry : q ∈ P.boundary ℝ := mem_iUnion.mpr
      ⟨i, by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩⟩
    have hq_u : q - w = (a3 / (a1 + a2)) • u 0 := by
      have hq_eq : q - w = (a1 / (a1 + a2)) • u i + (a2 / (a1 + a2)) • u j := by
        change AffineMap.lineMap (P i) (P j) s - w = _
        rw [AffineMap.lineMap_apply_module']
        have h1s : 1 - s = a1 / (a1 + a2) := by
          dsimp [s]; field_simp [ha12_pos.ne']; ring
        have hlin_s : s • (P j - P i) + P i - w = (1 - s) • (P i - w) + s • (P j - w) := by module
        rw [hlin_s, h1s]
      rw [hq_eq, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul,
        ← smul_add, hcramer]
    let r : ℝ := a3 / (a1 + a2)
    have hr_pos : 0 < r := div_pos ha3 ha12_pos
    have hq_ray : q = w + r • (P 0 - w) := by
      have hr' : q - w = r • (P 0 - w) := hq_u
      rw [← hr']; abel
    have hfront : P.boundary ℝ = frontier (P.hull ℝ) := hP.frontier_hull_eq_boundary.symm
    rcases lt_trichotomy r 1 with hr_lt | hr_eq1 | hr_gt
    · have hmem_int : q ∈ interior (P.hull ℝ) := by
        have hseg := (P.convex_hull ℝ).openSegment_interior_self_subset_interior
          hw_int (P.apply_mem_hull ℝ 0)
        refine hseg ⟨1 - r, r, by linarith, hr_pos, by ring, ?_⟩
        rw [hq_ray]; simp only [Complex.real_smul]; push_cast; ring
      rw [hfront] at hq_bdry
      exact hq_bdry.2 hmem_int
    · have hq_eq_P0 : q = P 0 := by rw [hq_ray, hr_eq1, one_smul, add_sub_cancel]
      have hq_edge : q ∈ P.edgeSet ℝ i := by
        rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩
      have hP0_edge : P 0 ∈ P.edgeSet ℝ 0 := P.apply_mem_edgeSet_self ℝ 0
      rcases hP.isSimple.eq_vertex_of_mem_edgeSet hi0 hq_edge (hq_eq_P0 ▸ hP0_edge) with
        ⟨hrot_i, _⟩ | ⟨_, hq_Pi⟩
      · exact hir0 hrot_i.symm
      · change AffineMap.lineMap (P i) (P j) s = P i at hq_Pi
        rw [AffineMap.lineMap_apply_module'] at hq_Pi
        have hsmul0 : s • (P j - P i) = 0 := by linear_combination (norm := abel) hq_Pi
        rcases smul_eq_zero.mp hsmul0 with hs_z | hdiff_z
        · exact hs0.ne' hs_z
        · exact hrot_ne i (sub_eq_zero.mp hdiff_z).symm
    · have hmem_int : P 0 ∈ interior (P.hull ℝ) := by
        have hq_hull : q ∈ P.hull ℝ := P.boundary_subset_hull ℝ hq_bdry
        have hseg := (P.convex_hull ℝ).openSegment_interior_self_subset_interior hw_int hq_hull
        refine hseg ⟨1 - r⁻¹, r⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt),
          inv_pos.mpr (by linarith), by ring, ?_⟩
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        rw [hq_ray]; simp only [Complex.real_smul]; push_cast; field_simp [hrC]; ring
      have hP0_bdry : P 0 ∈ P.boundary ℝ := P.vertexSet_subset_boundary ℝ (P.apply_mem_vertexSet 0)
      rw [hfront] at hP0_bdry
      exact hP0_bdry.2 hmem_int
  have hsum_tel : ∀ k : ℕ, (hk : k ≤ n) →
      ∑ m ∈ Finset.range k,
        (if hm : m < n + 1 then
          Polygon.ccwAngle (u ⟨m, hm⟩) (u (finRotate (n + 1) ⟨m, hm⟩))
        else 0) =
        Polygon.ccwAngle (u 0) (u ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < n + 1 := by omega
      have hk1_lt : k + 1 < n + 1 := by omega
      rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hk_lt]
      have hrot_k : finRotate (n + 1) ⟨k, hk_lt⟩ = ⟨k + 1, hk1_lt⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt hk1_lt)
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0_eq : (⟨0, hk_lt⟩ : Fin (n + 1)) = 0 := rfl
        rw [h0_eq, Polygon.ccwAngle_self, zero_add, ← h0_eq, hrot_k]
      · rw [hrot_k]
        symm
        rw [← hrot_k]
        refine hstep_add ⟨k, hk_lt⟩ (fun h ↦ hk0 (congrArg Fin.val h)) ?_
        rw [hrot_k]; intro h; exact Nat.succ_ne_zero k (congrArg Fin.val h)
  simp_rw [hβ_eq_ccw]
  rw [Fin.sum_univ_castSucc]
  have hsum_cast : (∑ i : Fin n,
        Polygon.ccwAngle (u i.castSucc) (u (finRotate (n + 1) i.castSucc))) =
      ∑ m ∈ Finset.range n,
        (if hm : m < n + 1 then
          Polygon.ccwAngle (u ⟨m, hm⟩) (u (finRotate (n + 1) ⟨m, hm⟩))
        else 0) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dite_eq_left (Nat.lt_succ_of_lt m.isLt)]
    rfl
  rw [hsum_cast, hsum_tel n le_rfl]
  have hlast_eq : (Fin.last n : Fin (n + 1)) = ⟨n, by omega⟩ := rfl
  rw [← hlast_eq, finRotate_last]
  exact Polygon.ccwAngle_add_symm (hzw_ne 0) (hzw_ne (Fin.last n))
    (hno_ray_vertex (Fin.last n) (by intro h; simp [Fin.ext_iff] at h; omega))

private lemma angle_add_of_pos_areaForm {p a b c : ℂ}
    (hab : 0 < Complex.orientation.areaForm (a - p) (b - p))
    (hbc : 0 < Complex.orientation.areaForm (b - p) (c - p))
    (hac : 0 < Complex.orientation.areaForm (a - p) (c - p)) :
    ∠ a p b + ∠ b p c = ∠ a p c := by
  have ha : a - p ≠ 0 := fun h0 ↦ by simp [h0] at hab
  have hb : b - p ≠ 0 := fun h0 ↦ by simp [h0] at hbc
  have hc : c - p ≠ 0 := fun h0 ↦ by simp [h0] at hac
  have him_ab : 0 < ((b - p) / (a - p)).im := (areaForm_complex_pos_iff_im_div_pos ha).mp hab
  have him_bc : 0 < ((c - p) / (b - p)).im := (areaForm_complex_pos_iff_im_div_pos hb).mp hbc
  have him_ac : 0 < ((c - p) / (a - p)).im := (areaForm_complex_pos_iff_im_div_pos ha).mp hac
  have h_ab : ∠ a p b = Polygon.ccwAngle (a - p) (b - p) := by
    rw [angle_eq_arg_of_im_pos him_ab, Polygon.ccwAngle_def]
    exact (ite_eq_left (Complex.arg_nonneg_iff.mpr him_ab.le)).symm
  have h_bc : ∠ b p c = Polygon.ccwAngle (b - p) (c - p) := by
    rw [angle_eq_arg_of_im_pos him_bc, Polygon.ccwAngle_def]
    exact (ite_eq_left (Complex.arg_nonneg_iff.mpr him_bc.le)).symm
  have h_ac : ∠ a p c = Polygon.ccwAngle (a - p) (c - p) := by
    rw [angle_eq_arg_of_im_pos him_ac, Polygon.ccwAngle_def]
    exact (ite_eq_left (Complex.arg_nonneg_iff.mpr him_ac.le)).symm
  rw [h_ab, h_bc, h_ac]
  have hlt_pi_ab := ((Polygon.ccwAngle_mem_Ioo_pi_iff _ _).mpr him_ab).2
  have ⟨hpos_bc, hlt_pi_bc⟩ := (Polygon.ccwAngle_mem_Ioo_pi_iff _ _).mpr him_bc
  refine Polygon.ccwAngle_add_ccwAngle ha hc hb ?_
  by_contra hgt
  replace hgt : Polygon.ccwAngle (a - p) (c - p) < Polygon.ccwAngle (a - p) (b - p) :=
    lt_of_not_ge hgt
  have h1 := Polygon.ccwAngle_add_ccwAngle ha hb hc hgt.le
  have h2 := Polygon.ccwAngle_add_symm hb hc hpos_bc.ne'
  linarith [Polygon.ccwAngle_nonneg (a - p) (c - p)]

private lemma areaForm_cyclic_pos {x y z : ℂ}
    (h : 0 < Complex.orientation.areaForm (y - x) (z - x)) :
    0 < Complex.orientation.areaForm (z - y) (x - y) := by
  have heq : Complex.orientation.areaForm (z - y) (x - y) =
      Complex.orientation.areaForm (y - x) (z - x) := by
    set u := y - x
    set v := z - x
    have h1 : z - y = v - u := by simp [u, v]
    have h2 : x - y = -u := by simp [u]
    rw [h1, h2, map_sub, LinearMap.sub_apply, map_neg, map_neg,
      Complex.orientation.areaForm_apply_self, neg_zero, sub_zero,
      Complex.orientation.areaForm_swap v u, neg_neg]
  rwa [heq]

private lemma sum_edge_subtended_angles_aux : ∀ (m : ℕ) (Q : Polygon ℂ (m + 3)),
    Q.IsStrictlyPosConvex Complex.orientation →
    ∑ i : Fin (m + 3), ∑ j ∈ (Finset.univ.erase i).erase (finRotate (m + 3) i),
      ∠ (Q i) (Q j) (Q (finRotate (m + 3) i)) = ((m + 1 : ℕ) : ℝ) * π
  | 0, Q, hQ => by
    have hne : Function.Injective Q := hQ.injective
    have h0 : (Finset.univ.erase (0 : Fin 3)).erase (finRotate 3 0) = {2} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 3)).erase (finRotate 3 1) = {0} := by decide
    have h2 : (Finset.univ.erase (2 : Fin 3)).erase (finRotate 3 2) = {1} := by decide
    rw [Fin.sum_univ_three, h0, h1, h2, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton]
    have hr0 : finRotate 3 0 = 1 := by decide
    have hr1 : finRotate 3 1 = 2 := by decide
    have hr2 : finRotate 3 2 = 0 := by decide
    rw [hr0, hr1, hr2]
    push_cast; rw [one_mul]
    have htri := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (Q 0)
      (hne.ne (by decide : (1 : Fin 3) ≠ 2))
    linarith [EuclideanGeometry.angle_comm (Q 2) (Q 0) (Q 1)]
  | m + 1, (Q : Polygon ℂ (m + 4)), hQ => by
    let Q' : Polygon ℂ (m + 3) := ⟨fun k ↦ Q k.castSucc⟩
    have hrot_cast : ∀ k : Fin (m + 2),
        finRotate (m + 3) k.castSucc = k.succ ∧
        finRotate (m + 4) k.castSucc.castSucc = k.succ.castSucc := fun k ↦
      ⟨Fin.ext (Fin.coe_finRotate_of_add_one_lt (Nat.succ_lt_succ k.isLt)),
       Fin.ext (Fin.coe_finRotate_of_add_one_lt (by have := k.isLt; dsimp; omega))⟩
    have hQ' : Q'.IsStrictlyPosConvex Complex.orientation := by
      refine ⟨by omega, fun i k hki hkr ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
      · obtain ⟨hr3, hr4⟩ := hrot_cast i₀
        have hmem := hQ.vertex_mem_openEdgeHalfPlane i₀.castSucc.castSucc k.castSucc
          ((Fin.castSucc_injective _).ne hki)
          (by rw [hr4]; exact (Fin.castSucc_injective _).ne (hr3 ▸ hkr))
        rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hr4] at hmem
        rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hr3]
        exact hmem
      · have hrlast : finRotate (m + 3) (Fin.last (m + 2)) = 0 := finRotate_last
        have hk0 : 0 < k.val := by
          have hk_ne0 : k ≠ 0 := hrlast ▸ hkr
          exact Nat.pos_of_ne_zero fun h ↦ hk_ne0 (Fin.ext h)
        have hk_lt : k < Fin.last (m + 2) := lt_of_le_of_ne (Fin.le_last k) hki
        have hpos := hQ.areaForm_vsub_zero_pos (a := k.castSucc) (b := (Fin.last (m + 2)).castSucc)
          (by simpa using hk0) (Fin.castSucc_lt_castSucc_iff.mpr hk_lt)
        rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hrlast]
        exact areaForm_cyclic_pos (areaForm_cyclic_pos hpos)
    have ihQ' := sum_edge_subtended_angles_aux m Q' hQ'
    have hord_area : ∀ a b c : Fin (m + 4), a < b → b < c →
        0 < Complex.orientation.areaForm (Q b - Q a) (Q c - Q a) := by
      intro a b c hab hbc
      let R : Polygon ℂ (m + 4) := Polygon.rotate^[a.val] Q
      have hR : R.IsStrictlyPosConvex Complex.orientation := by
        dsimp [R]
        clear hab hbc b c
        induction a.val with
        | zero => exact hQ
        | succ t iht =>
          rw [Function.iterate_succ_apply']
          exact (Polygon.isStrictlyPosConvex_rotate_iff _ _).mpr iht
      have hR_apply : ∀ (t : ℕ) (k : Fin (m + 4)),
          (Polygon.rotate^[t] Q) k = Q ((finRotate (m + 4))^[t] k) := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro k
          rw [Function.iterate_succ_apply', Polygon.rotate_apply, iht,
            ← Function.iterate_succ_apply]
      let b' : Fin (m + 4) := ⟨b.val - a.val, by have := b.isLt; omega⟩
      let c' : Fin (m + 4) := ⟨c.val - a.val, by have := c.isLt; omega⟩
      have he_val : ∀ x : Fin (m + 4), x.val + a.val < m + 4 →
          ((finRotate (m + 4))^[a.val] x).val = x.val + a.val := by
        intro x hx
        have haux : ∀ t : ℕ, x.val + t < m + 4 →
            ((finRotate (m + 4))^[t] x).val = x.val + t := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro hxt
            rw [Function.iterate_succ_apply', Fin.coe_finRotate_of_add_one_lt]
            · rw [iht (by omega)]; omega
            · rw [iht (by omega)]; exact hxt
        exact haux a.val hx
      have he0 : (finRotate (m + 4))^[a.val] 0 = a :=
        Fin.ext (by rw [he_val 0 (by simp [a.isLt])]; simp)
      have heb : (finRotate (m + 4))^[a.val] b' = b := Fin.ext (by
        have hab_le : a.val ≤ b.val := hab.le
        rw [he_val b' (by dsimp [b']; have := b.isLt; omega)]; dsimp [b']; omega)
      have hec : (finRotate (m + 4))^[a.val] c' = c := Fin.ext (by
        have hac_le : a.val ≤ c.val := (hab.trans hbc).le
        rw [he_val c' (by dsimp [c']; have := c.isLt; omega)]; dsimp [c']; omega)
      have hb'_pos : 0 < b'.val := by dsimp [b']; have : a.val < b.val := hab; omega
      have hbc'_lt : b' < c' := by
        rw [Fin.lt_def]; dsimp [b', c']
        have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
      have hpos := hR.areaForm_vsub_zero_pos hb'_pos hbc'_lt
      simpa [R, hR_apply, he0, heb, hec] using hpos
    let i_m2 : Fin (m + 4) := (Fin.last (m + 2)).castSucc
    let i_m3 : Fin (m + 4) := Fin.last (m + 3)
    have hrot_m2 : finRotate (m + 4) i_m2 = i_m3 :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp [i_m2]; omega))
    have hrot_m3 : finRotate (m + 4) i_m3 = 0 := finRotate_last
    have hrot_Q'_last : finRotate (m + 3) (Fin.last (m + 2)) = 0 := finRotate_last
    have hQ_outer : ∑ i : Fin (m + 4),
        ∑ j ∈ (Finset.univ.erase i).erase (finRotate (m + 4) i),
          ∠ (Q i) (Q j) (Q (finRotate (m + 4) i)) =
        (∑ k : Fin (m + 2),
          ∑ j ∈ (Finset.univ.erase k.castSucc.castSucc).erase k.succ.castSucc,
            ∠ (Q k.castSucc.castSucc) (Q j) (Q k.succ.castSucc)) +
        (∑ j ∈ (Finset.univ.erase i_m2).erase i_m3, ∠ (Q i_m2) (Q j) (Q i_m3)) +
        (∑ j ∈ (Finset.univ.erase i_m3).erase 0, ∠ (Q i_m3) (Q j) (Q 0)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [(hrot_cast k).2]
        · change (∑ j ∈ (Finset.univ.erase i_m2).erase (finRotate (m + 4) i_m2),
              ∠ (Q i_m2) (Q j) (Q (finRotate (m + 4) i_m2))) = _
          rw [hrot_m2]
      · change (∑ j ∈ (Finset.univ.erase i_m3).erase (finRotate (m + 4) i_m3),
            ∠ (Q i_m3) (Q j) (Q (finRotate (m + 4) i_m3))) = _
        rw [hrot_m3]
    have hQ'_outer : ∑ i : Fin (m + 3),
        ∑ j ∈ (Finset.univ.erase i).erase (finRotate (m + 3) i),
          ∠ (Q' i) (Q' j) (Q' (finRotate (m + 3) i)) =
        (∑ k : Fin (m + 2),
          ∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ,
            ∠ (Q k.castSucc.castSucc) (Q j.castSucc) (Q k.succ.castSucc)) +
        (∑ j ∈ (Finset.univ.erase (Fin.last (m + 2))).erase 0,
          ∠ (Q i_m2) (Q j.castSucc) (Q 0)) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(hrot_cast k).1]
      · change (∑ j ∈ (Finset.univ.erase (Fin.last (m + 2))).erase
            (finRotate (m + 3) (Fin.last (m + 2))),
          ∠ (Q' (Fin.last (m + 2))) (Q' j) (Q' (finRotate (m + 3) (Fin.last (m + 2))))) = _
        rw [hrot_Q'_last]; rfl
    have hinner_k : ∀ k : Fin (m + 2),
        ∑ j ∈ (Finset.univ.erase k.castSucc.castSucc).erase k.succ.castSucc,
          ∠ (Q k.castSucc.castSucc) (Q j) (Q k.succ.castSucc) =
        (∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ,
          ∠ (Q k.castSucc.castSucc) (Q j.castSucc) (Q k.succ.castSucc)) +
        ∠ (Q k.castSucc.castSucc) (Q i_m3) (Q k.succ.castSucc) := fun k ↦ by
      have hm3_mem : i_m3 ∈ (Finset.univ.erase k.castSucc.castSucc).erase k.succ.castSucc := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, i_m3]
        exact ⟨(Fin.castSucc_lt_last k.succ).ne', (Fin.castSucc_lt_last k.castSucc).ne'⟩
      rw [← Finset.add_sum_erase _ _ hm3_mem, add_comm]
      congr 1
      refine (Finset.sum_bij (fun (j : Fin (m + 3)) _ ↦ j.castSucc) ?_ ?_ ?_
        (fun _ _ ↦ rfl)).symm
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact ⟨(Fin.castSucc_lt_last j).ne,
          (Fin.castSucc_injective _).ne hj.1, (Fin.castSucc_injective _).ne hj.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
        · refine ⟨j₀, ?_, rfl⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h ↦ hj.2.1 (congrArg Fin.castSucc h),
            fun h ↦ hj.2.2 (congrArg Fin.castSucc h)⟩
        · exact (hj.1 rfl).elim
    have htel_m3 : ∑ k : Fin (m + 2),
        ∠ (Q k.castSucc.castSucc) (Q i_m3) (Q k.succ.castSucc) =
        ∠ (Q 0) (Q i_m3) (Q i_m2) := by
      have hrec : ∀ (r : ℕ) (hr : r ≤ m + 1),
          ∑ t ∈ Finset.range (r + 1),
            (if ht : t < m + 2 then
              ∠ (Q (⟨t, ht⟩ : Fin (m + 2)).castSucc.castSucc) (Q i_m3)
                (Q (⟨t, ht⟩ : Fin (m + 2)).succ.castSucc)
            else 0) =
          ∠ (Q 0) (Q i_m3) (Q ⟨r + 1, by omega⟩) := by
        intro r
        induction r with
        | zero =>
          intro hr
          rw [Finset.sum_range_one, dite_eq_left (by omega)]
          rfl
        | succ r ihr =>
          intro hr
          have hr1_lt : r + 1 < m + 2 := by omega
          rw [Finset.sum_range_succ, ihr (by omega), dite_eq_left hr1_lt]
          let a : Fin (m + 4) := 0
          let b : Fin (m + 4) := ⟨r + 1, by omega⟩
          let c : Fin (m + 4) := ⟨r + 2, by omega⟩
          have hb_eq : (⟨r + 1, hr1_lt⟩ : Fin (m + 2)).castSucc.castSucc = b := rfl
          have hc_eq : (⟨r + 1, hr1_lt⟩ : Fin (m + 2)).succ.castSucc = c := rfl
          rw [hb_eq, hc_eq]
          have hab_area : 0 < Complex.orientation.areaForm (Q a - Q i_m3) (Q b - Q i_m3) :=
            areaForm_cyclic_pos (areaForm_cyclic_pos
              (hord_area a b i_m3 (by simp [Fin.lt_def, a, b])
                (by simp [Fin.lt_def, b, i_m3]; omega)))
          have hbc_area : 0 < Complex.orientation.areaForm (Q b - Q i_m3) (Q c - Q i_m3) :=
            areaForm_cyclic_pos (areaForm_cyclic_pos
              (hord_area b c i_m3 (by simp [Fin.lt_def, b, c])
                (by simp [Fin.lt_def, c, i_m3]; omega)))
          have hac_area : 0 < Complex.orientation.areaForm (Q a - Q i_m3) (Q c - Q i_m3) :=
            areaForm_cyclic_pos (areaForm_cyclic_pos
              (hord_area a c i_m3 (by simp [Fin.lt_def, a, c])
                (by simp [Fin.lt_def, c, i_m3]; omega)))
          exact angle_add_of_pos_areaForm hab_area hbc_area hac_area
      have hconv_sum : ∑ k : Fin (m + 2),
          ∠ (Q k.castSucc.castSucc) (Q i_m3) (Q k.succ.castSucc) =
          ∑ t ∈ Finset.range (m + 2),
            (if ht : t < m + 2 then
              ∠ (Q (⟨t, ht⟩ : Fin (m + 2)).castSucc.castSucc) (Q i_m3)
                (Q (⟨t, ht⟩ : Fin (m + 2)).succ.castSucc)
            else 0) := by
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [dite_eq_left k.isLt]
      rw [hconv_sum]
      exact hrec (m + 1) le_rfl
    let S_mid : Finset (Fin (m + 3)) := (Finset.univ.erase (Fin.last (m + 2))).erase 0
    have hsum_m2 : ∑ j ∈ (Finset.univ.erase i_m2).erase i_m3, ∠ (Q i_m2) (Q j) (Q i_m3) =
        ∠ (Q i_m2) (Q 0) (Q i_m3) +
        ∑ j ∈ S_mid, ∠ (Q i_m2) (Q j.castSucc) (Q i_m3) := by
      have h0_mem : (0 : Fin (m + 4)) ∈ (Finset.univ.erase i_m2).erase i_m3 := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [i_m3] at this,
          fun h ↦ by have := congrArg Fin.val h; simp [i_m2] at this⟩
      rw [← Finset.add_sum_erase _ _ h0_mem]
      congr 1
      refine (Finset.sum_bij (fun (j : Fin (m + 3)) _ ↦ j.castSucc) ?_ ?_ ?_
        (fun _ _ ↦ rfl)).symm
      · intro j hj
        simp only [S_mid, Finset.mem_erase, Finset.mem_univ, and_true] at hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨(Fin.castSucc_injective _).ne hj.1,
          (Fin.castSucc_lt_last j).ne, (Fin.castSucc_injective _).ne hj.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
        · refine ⟨j₀, ?_, rfl⟩
          simp only [S_mid, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h ↦ hj.1 (congrArg Fin.castSucc h),
            fun h ↦ hj.2.2 (congrArg Fin.castSucc h)⟩
        · exact (hj.2.1 rfl).elim
    have hsum_m3 : ∑ j ∈ (Finset.univ.erase i_m3).erase 0, ∠ (Q i_m3) (Q j) (Q 0) =
        ∠ (Q i_m3) (Q i_m2) (Q 0) +
        ∑ j ∈ S_mid, ∠ (Q i_m3) (Q j.castSucc) (Q 0) := by
      have hm2_mem : i_m2 ∈ (Finset.univ.erase i_m3).erase 0 := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [i_m2] at this,
          fun h ↦ by have := congrArg Fin.val h; simp [i_m2, i_m3] at this⟩
      rw [← Finset.add_sum_erase _ _ hm2_mem]
      congr 1
      refine (Finset.sum_bij (fun (j : Fin (m + 3)) _ ↦ j.castSucc) ?_ ?_ ?_
        (fun _ _ ↦ rfl)).symm
      · intro j hj
        simp only [S_mid, Finset.mem_erase, Finset.mem_univ, and_true] at hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨(Fin.castSucc_injective _).ne hj.2,
          (Fin.castSucc_injective _).ne hj.1, (Fin.castSucc_lt_last j).ne⟩
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
        · refine ⟨j₀, ?_, rfl⟩
          simp only [S_mid, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h ↦ hj.2.1 (congrArg Fin.castSucc h),
            fun h ↦ hj.1 (congrArg Fin.castSucc h)⟩
        · exact (hj.2.2 rfl).elim
    have hmid_add : ∀ j ∈ S_mid,
        ∠ (Q i_m2) (Q j.castSucc) (Q i_m3) + ∠ (Q i_m3) (Q j.castSucc) (Q 0) =
        ∠ (Q i_m2) (Q j.castSucc) (Q 0) := fun j hj ↦ by
      simp only [S_mid, Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hj0 : (0 : Fin (m + 4)) < j.castSucc := by
        rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun h ↦ hj.1 (Fin.ext h)
      have hj_m2 : j.castSucc < i_m2 :=
        Fin.castSucc_lt_castSucc_iff.mpr (lt_of_le_of_ne (Fin.le_last j) hj.2)
      have hm2_m3 : i_m2 < i_m3 := by simp [Fin.lt_def, i_m2, i_m3]
      have ha : 0 < Complex.orientation.areaForm (Q i_m2 - Q j.castSucc)
          (Q i_m3 - Q j.castSucc) := hord_area j.castSucc i_m2 i_m3 hj_m2 hm2_m3
      have hb : 0 < Complex.orientation.areaForm (Q i_m3 - Q j.castSucc)
          (Q 0 - Q j.castSucc) :=
        areaForm_cyclic_pos (hord_area 0 j.castSucc i_m3 hj0 (hj_m2.trans hm2_m3))
      have hc : 0 < Complex.orientation.areaForm (Q i_m2 - Q j.castSucc)
          (Q 0 - Q j.castSucc) := areaForm_cyclic_pos (hord_area 0 j.castSucc i_m2 hj0 hj_m2)
      exact angle_add_of_pos_areaForm ha hb hc
    have hear_sum : ∠ (Q 0) (Q i_m3) (Q i_m2) + ∠ (Q i_m2) (Q 0) (Q i_m3) +
        ∠ (Q i_m3) (Q i_m2) (Q 0) = π := by
      have hne_m3_0 : Q i_m3 ≠ Q 0 := hQ.injective.ne (by simp [Fin.ext_iff, i_m3])
      have htri := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (Q i_m2) hne_m3_0
      linarith [EuclideanGeometry.angle_comm (Q 0) (Q i_m3) (Q i_m2),
        EuclideanGeometry.angle_comm (Q i_m2) (Q 0) (Q i_m3),
        EuclideanGeometry.angle_comm (Q i_m3) (Q i_m2) (Q 0)]
    rw [hQ_outer, Finset.sum_congr rfl fun k _ ↦ hinner_k k, Finset.sum_add_distrib,
      htel_m3, hsum_m2, hsum_m3]
    have hcomb_mid : (∑ j ∈ S_mid, ∠ (Q i_m2) (Q j.castSucc) (Q i_m3)) +
        (∑ j ∈ S_mid, ∠ (Q i_m3) (Q j.castSucc) (Q 0)) =
        ∑ j ∈ S_mid, ∠ (Q i_m2) (Q j.castSucc) (Q 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hmid_add
    have hQ'_val : (∑ k : Fin (m + 2),
          ∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ,
            ∠ (Q k.castSucc.castSucc) (Q j.castSucc) (Q k.succ.castSucc)) +
        (∑ j ∈ S_mid, ∠ (Q i_m2) (Q j.castSucc) (Q 0)) = ((m : ℝ) + 1) * π := by
      rw [← hQ'_outer, ihQ']
      push_cast; rfl
    push_cast
    linarith [hcomb_mid, hQ'_val, hear_sum]

/-- For any strictly positively convex $(n + 1)$-gon $P$ in $\mathbb{C}$, the sum of all subtended
edge angles $\alpha_{i,j} = \angle (P_i)\,(P_j)\,(P_{i+1})$ ($j \neq i, i + 1$) equals
$(n - 1)\pi$ (`main.tex:386–390`). -/
theorem sum_edge_subtended_angles_eq {n : ℕ} {P : Polygon ℂ (n + 1)}
    (hP : P.IsStrictlyPosConvex Complex.orientation) :
    ∑ i : Fin (n + 1), ∑ j ∈ (Finset.univ.erase i).erase (finRotate (n + 1) i),
      ∠ (P i) (P j) (P (finRotate (n + 1) i)) = ((n : ℝ) - 1) * π := by
  have hn3 : 3 ≤ n + 1 := hP.three_le
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hres := sum_edge_subtended_angles_aux m P hP
  push_cast at hres ⊢
  linarith

/-- **Proposition 9** (`\label{Pangle}`, `main.tex:359–370`, repaired): let $n > 1$ and let
$P : \mathrm{Polygon}\,\mathbb{C}\,(n + 1)$ be a strictly positively convex $(n + 1)$-sided polygon
in counter-clockwise order (`P.IsStrictlyPosConvex Complex.orientation`) with vertex set
$K = P.\mathrm{vertexSet}$. For any $w \in \mathrm{conv}(K) \setminus K$, $w$ lies in the
$n$-polynomial hull $\mathcal{P}_n(K)$ if and only if for every $i \in \mathrm{Fin}(n + 1)$,
$$\angle (P_i)\,w\,(P_{i+1}) + \sum_{j \neq i,\, i+1} \angle (P_i)\,(P_j)\,(P_{i+1}) = \pi.$$ -/
theorem mem_polyHullDeg₁_convexPolygon_iff_angle_sum {n : ℕ} (hn : 1 < n)
    {P : Polygon ℂ (n + 1)} (hP : P.IsStrictlyPosConvex Complex.orientation)
    {w : ℂ} (hw_conv : w ∈ convexHull ℝ P.vertexSet) (hw_not : w ∉ P.vertexSet) :
    w ∈ polyHullDeg₁ (n : ℕ∞) P.vertexSet ↔
      ∀ i : Fin (n + 1),
        ∠ (P i) w (P (finRotate (n + 1) i)) +
          ∑ j ∈ (Finset.univ.erase i).erase (finRotate (n + 1) i),
            ∠ (P i) (P j) (P (finRotate (n + 1) i)) = π := by
  have hz : Function.Injective P := hP.injective
  have hrot_ne : ∀ i : Fin (n + 1), i ≠ finRotate (n + 1) i := fun i h ↦
    hP.isWeaklyPosConvex.hasNondegenerateEdges i (congrArg P h)
  have hj_pos : ∀ i : Fin (n + 1),
      ∀ j ∈ (Finset.univ.erase i).erase (finRotate (n + 1) i),
        0 < ((P j - P i) / (P (finRotate (n + 1) i) - P i)).im := fun i j hj ↦ by
    have hjr : j ≠ finRotate (n + 1) i := (Finset.mem_erase.mp hj).1
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
    exact im_div_edge_pos_of_isStrictlyPosConvex hP i j hji hjr
  constructor
  · intro hw_hull
    have hlag := (mem_polyHullDeg₁_range_iff_lagrange_pos hz hw_not).mp hw_hull
    have hw_comb : ∑ m : Fin (n + 1), (lagrangeEval P w m).re • P m = w := by
      have hpoly : Polynomial.X =
          Lagrange.interpolate Finset.univ P (fun m : Fin (n + 1) ↦ P m) := by
        refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hz.injOn ?_
          (Lagrange.degree_interpolate_lt _ hz.injOn) (fun m hm ↦ ?_)
        · rw [Polynomial.degree_X]
          exact WithBot.coe_lt_coe.mpr (by simp; omega)
        · rw [Polynomial.eval_X, Lagrange.eval_interpolate_at_node _ hz.injOn hm]
      have hev := congrArg (Polynomial.eval w) hpoly
      simp only [Polynomial.eval_X, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C] at hev
      conv_rhs => rw [hev]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_eq : lagrangeEval P w m = ((lagrangeEval P w m).re : ℂ) := by
        apply Complex.ext
        · rfl
        · simp only [Complex.ofReal_im]
          exact (hlag m).1
      rw [Complex.real_smul, ← hm_eq, mul_comm]
      rfl
    have hsum_wt : ∑ m : Fin (n + 1), (lagrangeEval P w m).re = 1 := by
      have := congrArg Complex.re (sum_lagrangeEval_eq_one hz w)
      simpa using this
    have hw_int : w ∈ interior (P.hull ℝ) := by
      rw [hP.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
      intro i
      rw [Polygon.mem_openEdgeHalfPlane_iff]
      have hw_sub : w -ᵥ P i =
          ∑ m : Fin (n + 1), (lagrangeEval P w m).re • (P m - P i) := by
        change w - P i = _
        have hrhs : ∑ m : Fin (n + 1), (lagrangeEval P w m).re • (P m - P i) =
            (∑ m : Fin (n + 1), (lagrangeEval P w m).re • P m) -
              (∑ m : Fin (n + 1), (lagrangeEval P w m).re) • P i := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ smul_sub _ _ _
        rw [hrhs, hw_comb, hsum_wt, one_smul]
      rw [hw_sub, map_sum]
      have hcard_er : 0 < ((Finset.univ.erase i).erase (finRotate (n + 1) i)).card := by
        rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨(hrot_ne i).symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp; omega
      obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hcard_er
      refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
      · rw [LinearMap.map_smul, smul_eq_mul]
        exact mul_nonneg (hlag m).2.le (Polygon.mem_closedEdgeHalfPlane_iff.mp
          (hP.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i m))
      · rw [LinearMap.map_smul, smul_eq_mul]
        have hm₀_r : m₀ ≠ finRotate (n + 1) i := (Finset.mem_erase.mp hm₀).1
        have hm₀_i : m₀ ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm₀)).1
        exact mul_pos (hlag m₀).2 (Polygon.mem_openEdgeHalfPlane_iff.mp
          (hP.vertex_mem_openEdgeHalfPlane i m₀ hm₀_i hm₀_r))
    have hw_open : ∀ i : Fin (n + 1), 0 < ((w - P i) / (P (finRotate (n + 1) i) - P i)).im :=
      fun i ↦ by
        have hnd : P.edgeVec i ≠ 0 :=
          vsub_ne_zero.mpr (hP.isWeaklyPosConvex.hasNondegenerateEdges i).symm
        have hm := mem_iInter.mp (hP.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hw_int) i
        rw [Polygon.mem_openEdgeHalfPlane_iff, areaForm_complex_pos_iff_im_div_pos hnd] at hm
        simpa [Polygon.edgeVec_def] using hm
    let s : Fin (n + 1) → ℝ := fun i ↦
      ∠ (P i) w (P (finRotate (n + 1) i)) +
        ∑ j ∈ (Finset.univ.erase i).erase (finRotate (n + 1) i),
          ∠ (P i) (P j) (P (finRotate (n + 1) i))
    have hs_pos : ∀ i : Fin (n + 1), 0 < s i := fun i ↦ by
      have hβ_pos : 0 < ∠ (P i) w (P (finRotate (n + 1) i)) := by
        have hw_im := (im_div_sub_pos_iff
          (hP.isWeaklyPosConvex.hasNondegenerateEdges i)).mpr (hw_open i)
        rw [angle_eq_arg_of_im_pos hw_im]
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw_im.le) fun h0 ↦ ?_
        exact hw_im.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
      have hsum_nn : 0 ≤ ∑ j ∈ (Finset.univ.erase i).erase (finRotate (n + 1) i),
          ∠ (P i) (P j) (P (finRotate (n + 1) i)) :=
        Finset.sum_nonneg fun _ _ ↦ EuclideanGeometry.angle_nonneg _ _ _
      linarith
    have hs_mod : ∀ i : Fin (n + 1), (s i : Real.Angle) = (π : Real.Angle) := fun i ↦ by
      have hrem := angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁ hz hw_hull hw_not
        (hrot_ne i) (hw_open i).ne' (fun j hj ↦ (hj_pos i j hj).ne')
      have hones : ∀ j ∈ (Finset.univ.erase i).erase (finRotate (n + 1) i),
          (if 0 < ((w - P i) / (P (finRotate (n + 1) i) - P i)).im *
              ((P j - P i) / (P (finRotate (n + 1) i) - P i)).im
            then (1 : ℝ) else -1) * ∠ (P i) (P j) (P (finRotate (n + 1) i)) =
          ∠ (P i) (P j) (P (finRotate (n + 1) i)) := fun j hj ↦ by
        rw [ite_eq_left (mul_pos (hw_open i) (hj_pos i j hj)), one_mul]
      rwa [Finset.sum_congr rfl hones] at hrem
    have hs_ge_pi : ∀ i : Fin (n + 1), π ≤ s i := fun i ↦ by
      by_contra hlt
      have hlt' : s i < π := lt_of_not_ge hlt
      have htor : (s i : Real.Angle).toReal = s i :=
        Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [hs_pos i, Real.pi_pos], hlt'.le⟩
      have hpi_tor : ((π : ℝ) : Real.Angle).toReal = π := Real.Angle.toReal_pi
      have heq_tor := congrArg Real.Angle.toReal (hs_mod i)
      rw [htor, hpi_tor] at heq_tor
      exact hlt'.ne heq_tor
    have hsum_s : ∑ i : Fin (n + 1), s i = ((n : ℝ) + 1) * π := by
      dsimp [s]
      rw [Finset.sum_add_distrib, sum_central_angles_eq_two_pi hP hw_int,
        sum_edge_subtended_angles_eq hP]
      ring
    have hsum_diff : ∑ i : Fin (n + 1), (s i - π) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    intro i
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sub_nonneg.mpr (hs_ge_pi m)).mp
      hsum_diff i (Finset.mem_univ i)
    linarith
  · intro hall
    have hw_int : w ∈ interior (P.hull ℝ) := by
      have hw_hull_poly : w ∈ P.hull ℝ := hw_conv
      by_contra hw_not_int
      have hw_front : w ∈ frontier (P.hull ℝ) := ⟨subset_closure hw_hull_poly, hw_not_int⟩
      rw [hP.frontier_hull_eq_boundary] at hw_front
      obtain ⟨i, t, ht, hw_eq⟩ := Polygon.mem_boundary_iff.mp hw_front
      change AffineMap.lineMap (P i) (P (finRotate (n + 1) i)) t = w at hw_eq
      have ht0 : t ≠ 0 := fun h0 ↦ hw_not ⟨i, by simpa [h0] using hw_eq⟩
      have ht1 : t ≠ 1 := fun h1 ↦ hw_not ⟨finRotate (n + 1) i, by simpa [h1] using hw_eq⟩
      have hsbtw : Sbtw ℝ (P i) w (P (finRotate (n + 1) i)) := by
        refine ⟨⟨t, ht, hw_eq⟩, fun h ↦ hw_not ⟨i, h.symm⟩,
          fun h ↦ hw_not ⟨finRotate (n + 1) i, h.symm⟩⟩
      have hβ_pi : ∠ (P i) w (P (finRotate (n + 1) i)) = π := hsbtw.angle₁₂₃_eq_pi
      have hcard_er : 0 < ((Finset.univ.erase i).erase (finRotate (n + 1) i)).card := by
        rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨(hrot_ne i).symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp; omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hcard_er
      have hj₀_im := (im_div_sub_pos_iff (hP.isWeaklyPosConvex.hasNondegenerateEdges i)).mpr
        (hj_pos i j₀ hj₀)
      have hα_pos : 0 < ∠ (P i) (P j₀) (P (finRotate (n + 1) i)) := by
        rw [angle_eq_arg_of_im_pos hj₀_im]
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hj₀_im.le) fun h0 ↦ ?_
        exact hj₀_im.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
      have hsum_ge : ∠ (P i) (P j₀) (P (finRotate (n + 1) i)) ≤
          ∑ j ∈ (Finset.univ.erase i).erase (finRotate (n + 1) i),
            ∠ (P i) (P j) (P (finRotate (n + 1) i)) :=
        Finset.single_le_sum (fun _ _ ↦ EuclideanGeometry.angle_nonneg _ _ _) hj₀
      linarith [hall i]
    have hw_open : ∀ i : Fin (n + 1), 0 < ((w - P i) / (P (finRotate (n + 1) i) - P i)).im :=
      fun i ↦ by
        have hnd : P.edgeVec i ≠ 0 :=
          vsub_ne_zero.mpr (hP.isWeaklyPosConvex.hasNondegenerateEdges i).symm
        have hm := mem_iInter.mp (hP.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hw_int) i
        rw [Polygon.mem_openEdgeHalfPlane_iff, areaForm_complex_pos_iff_im_div_pos hnd] at hm
        simpa [Polygon.edgeVec_def] using hm
    have hstep_ray : ∀ i : Fin (n + 1),
        SameRay ℝ (nodalProd P w (finRotate (n + 1) i)) (nodalProd P w i) := fun i ↦ by
      let k := finRotate (n + 1) i
      rw [sameRay_iff_div_pos_real (nodalProd_ne_zero hz hw_not k)
        (nodalProd_ne_zero hz hw_not i), ratio_nodalProd_eq hz hw_not i k (hrot_ne i)]
      have hzw_k : P k - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not ⟨k, h⟩
      have hzw_i : P i - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not ⟨i, h⟩
      have hdiv_w_ne : (P k - w) / (P i - w) ≠ 0 := div_ne_zero hzw_k hzw_i
      have hdiv_j_ne : ∀ j ∈ (Finset.univ.erase i).erase k, (P k - P j) / (P i - P j) ≠ 0 := by
        intro j hj
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hjk (hz h.symm))
          (sub_ne_zero.mpr fun h ↦ hji (hz h.symm))
      have hprod_ne : ∏ j ∈ (Finset.univ.erase i).erase k, ((P k - P j) / (P i - P j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr hdiv_j_ne
      have htot_ne : -((P k - w) / (P i - w)) *
          ∏ j ∈ (Finset.univ.erase i).erase k, ((P k - P j) / (P i - P j)) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hdiv_w_ne) hprod_ne
      rw [pos_real_iff_arg_coe_angle_eq_zero htot_ne,
        Complex.arg_mul_coe_angle (neg_ne_zero.mpr hdiv_w_ne) hprod_ne,
        Complex.arg_neg_coe_angle hdiv_w_ne,
        prod_arg_coe_angle _ _ hdiv_j_ne]
      have hw_im := (im_div_sub_pos_iff (hP.isWeaklyPosConvex.hasNondegenerateEdges i)).mpr
        (hw_open i)
      have hβ : ((P k - w) / (P i - w)).arg = ∠ (P i) w (P k) :=
        (angle_eq_arg_of_im_pos hw_im).symm
      have hα : ∀ j ∈ (Finset.univ.erase i).erase k,
          ((P k - P j) / (P i - P j)).arg = ∠ (P i) (P j) (P k) := fun j hj ↦
        (angle_eq_arg_of_im_pos ((im_div_sub_pos_iff
          (hP.isWeaklyPosConvex.hasNondegenerateEdges i)).mpr (hj_pos i j hj))).symm
      have hsum_arg : ∑ j ∈ (Finset.univ.erase i).erase k,
          (((P k - P j) / (P i - P j)).arg : Real.Angle) =
          ((∑ j ∈ (Finset.univ.erase i).erase k, ∠ (P i) (P j) (P k) : ℝ) : Real.Angle) := by
        simp_rw [← Real.Angle.coe_coeHom, map_sum]
        exact Finset.sum_congr rfl fun j hj ↦ congrArg _ (hα j hj)
      rw [hβ, hsum_arg]
      calc ((∠ (P i) w (P k) : Real.Angle) + (π : Real.Angle)) +
            ((∑ j ∈ (Finset.univ.erase i).erase k, ∠ (P i) (P j) (P k) : ℝ) : Real.Angle)
          = ((∠ (P i) w (P k) +
              ∑ j ∈ (Finset.univ.erase i).erase k, ∠ (P i) (P j) (P k) : ℝ) : Real.Angle) +
              (π : Real.Angle) := by rw [Real.Angle.coe_add]; abel
        _ = (π : Real.Angle) + (π : Real.Angle) := by rw [hall i]
        _ = 0 := Real.Angle.coe_pi_add_coe_pi
    rw [Polygon.vertexSet_def, mem_polyHullDeg₁_range_iff_sameRay hz hw_not]
    have hray0 : ∀ (m : ℕ) (hm : m < n + 1),
        SameRay ℝ (nodalProd P w ⟨m, hm⟩) (nodalProd P w 0) := by
      intro m
      induction m with
      | zero => intro _; exact SameRay.refl _
      | succ m ihm =>
        intro hm
        have hm' : m < n + 1 := by omega
        have hrot_m : finRotate (n + 1) ⟨m, hm'⟩ = ⟨m + 1, hm⟩ :=
          Fin.ext (Fin.coe_finRotate_of_add_one_lt hm)
        have h1 : SameRay ℝ (nodalProd P w ⟨m + 1, hm⟩) (nodalProd P w ⟨m, hm'⟩) := by
          rw [← hrot_m]; exact hstep_ray ⟨m, hm'⟩
        exact h1.trans (ihm hm') fun h0 ↦ (nodalProd_ne_zero hz hw_not ⟨m, hm'⟩ h0).elim
    intro i j
    exact (hray0 i.val i.isLt).trans (hray0 j.val j.isLt).symm
      fun h0 ↦ (nodalProd_ne_zero hz hw_not 0 h0).elim

/-- The regular counter-clockwise square $P = (1, i, -1, -i)$ in $\mathbb{C}$ ($n = 3$). -/
@[expose] def regularSquareCCW : Polygon ℂ 4 := ⟨![1, I, -1, -I]⟩

@[simp, grind =]
theorem regularSquareCCW_apply (i : Fin 4) : regularSquareCCW i = ![1, I, -1, -I] i :=
  rfl

private lemma regularSquareCCW_isStrictlyPosConvex :
    regularSquareCCW.IsStrictlyPosConvex Complex.orientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Complex.areaForm,
    starRingEnd_apply]
  fin_cases i <;> fin_cases k <;>
    simp [regularSquareCCW_apply, finRotate_apply] at hki hkr ⊢

/-- **Erratum 1 counterexample (index exclusion)** (`main.tex:363`, `arXiv:2403.14529v1`): on the
regular square $P = (1, i, -1, -i)$ ($n = 3$), $P$ is a strictly positively convex $4$-gon in
counter-clockwise order, $0 \in \mathrm{conv}(K) \setminus K$, and $0 \in \mathcal{P}_3(K)$, yet
at $i = 0$ the sum with the printed exclusion $j \neq i - 1, i, i + 1$ ($j \neq 3, 0, 1$) equals
$\frac{\pi}{2} + \frac{\pi}{4} = \frac{3\pi}{4} \neq \pi$. -/
theorem erratum1_square_counterexample :
    regularSquareCCW.IsStrictlyPosConvex Complex.orientation ∧
    (0 : ℂ) ∈ convexHull ℝ regularSquareCCW.vertexSet \ regularSquareCCW.vertexSet ∧
    (0 : ℂ) ∈ polyHullDeg₁ (3 : ℕ∞) regularSquareCCW.vertexSet ∧
    ∠ (regularSquareCCW 0) 0 (regularSquareCCW (finRotate 4 0)) +
      ∑ j ∈ ((Finset.univ.erase (0 : Fin 4)).erase (finRotate 4 0)).erase
          ((finRotate 4).symm 0),
        ∠ (regularSquareCCW 0) (regularSquareCCW j) (regularSquareCCW (finRotate 4 0)) ≠ π := by
  have hconv_poly := regularSquareCCW_isStrictlyPosConvex
  have h0_not : (0 : ℂ) ∉ regularSquareCCW.vertexSet := by
    rintro ⟨i, hi⟩
    fin_cases i <;> simp [regularSquareCCW_apply, Complex.ext_iff] at hi
  have h0_conv : (0 : ℂ) ∈ convexHull ℝ regularSquareCCW.vertexSet := by
    have hmid : (0 : ℂ) = midpoint ℝ (regularSquareCCW 0) (regularSquareCCW 2) := by
      simp [regularSquareCCW_apply, midpoint_eq_smul_add]
    rw [hmid]
    exact (convex_convexHull ℝ _).midpoint_mem
      (subset_convexHull ℝ _ (regularSquareCCW.apply_mem_vertexSet 0))
      (subset_convexHull ℝ _ (regularSquareCCW.apply_mem_vertexSet 2))
  have h0_hull : (0 : ℂ) ∈ polyHullDeg₁ ((3 : ℕ) : ℕ∞) regularSquareCCW.vertexSet := by
    rw [Polygon.vertexSet_def,
      mem_polyHullDeg₁_range_iff_sameRay (n := 3) hconv_poly.injective h0_not]
    have hnp : ∀ i : Fin 4, nodalProd regularSquareCCW 0 i = 4 := by
      intro i
      match i with
      | 0 =>
        have he : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
        rw [nodalProd_apply, he]
        simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          Finset.prod_singleton, regularSquareCCW_apply]
        apply Complex.ext <;> simp; norm_num
      | 1 =>
        have he : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
        rw [nodalProd_apply, he]
        simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          Finset.prod_singleton, regularSquareCCW_apply]
        apply Complex.ext <;> simp; norm_num
      | 2 =>
        have he : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
        rw [nodalProd_apply, he]
        simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          Finset.prod_singleton, regularSquareCCW_apply]
        apply Complex.ext <;> simp; norm_num
      | 3 =>
        have he : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
        rw [nodalProd_apply, he]
        simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
          Finset.prod_singleton, regularSquareCCW_apply]
        apply Complex.ext <;> simp; norm_num
    intro i j
    rw [hnp i, hnp j]
  refine ⟨hconv_poly, ⟨h0_conv, h0_not⟩, h0_hull, ?_⟩
  have hrot0 : finRotate 4 0 = 1 := by decide
  have hsymm0 : (finRotate 4).symm 0 = 3 := (finRotate 4).symm_apply_eq.mpr (by decide)
  rw [hrot0, hsymm0]
  have hset : (((Finset.univ.erase (0 : Fin 4)).erase 1).erase 3) = {2} := by decide
  rw [hset, Finset.sum_singleton]
  have hfull := (mem_polyHullDeg₁_convexPolygon_iff_angle_sum (by decide : 1 < 3)
    hconv_poly h0_conv h0_not).mp h0_hull 0
  rw [hrot0] at hfull
  have hset2 : (Finset.univ.erase (0 : Fin 4)).erase 1 = {2, 3} := by decide
  rw [hset2, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] at hfull
  have hα3_pos : 0 < ∠ (regularSquareCCW 0) (regularSquareCCW 3) (regularSquareCCW 1) := by
    have him : 0 < ((regularSquareCCW 1 - regularSquareCCW 3) /
        (regularSquareCCW 0 - regularSquareCCW 3)).im := by
      simp [regularSquareCCW_apply, Complex.div_im, Complex.normSq_apply]
    rw [angle_eq_arg_of_im_pos him]
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ ?_
    exact him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
  linarith

/-- **Erratum 1 counterexample (vertex exclusion)** (`main.tex:361–368`, `arXiv:2403.14529v1`):
on the regular square $P = (1, i, -1, -i)$ ($n = 3$), the vertex $w = 1 \in \mathrm{conv}(K) \cap
\mathcal{P}_3(K)$ satisfies $1 \in K$, yet at $i = 1$ all three non-degenerate angles
$\angle (P_1)\,1\,(P_2)$, $\angle (P_1)\,(P_0)\,(P_2)$, and $\angle (P_1)\,(P_3)\,(P_2)$ equal
$\frac{\pi}{4}$, so their sum is $\frac{3\pi}{4} \neq \pi$. -/
theorem erratum1_vertex_counterexample :
    regularSquareCCW.IsStrictlyPosConvex Complex.orientation ∧
    (1 : ℂ) ∈ regularSquareCCW.vertexSet ∧
    (1 : ℂ) ∈ convexHull ℝ regularSquareCCW.vertexSet ∧
    (1 : ℂ) ∈ polyHullDeg₁ (3 : ℕ∞) regularSquareCCW.vertexSet ∧
    ∠ (regularSquareCCW 1) (1 : ℂ) (regularSquareCCW (finRotate 4 1)) +
      ∑ j ∈ (Finset.univ.erase (1 : Fin 4)).erase (finRotate 4 1),
        ∠ (regularSquareCCW 1) (regularSquareCCW j) (regularSquareCCW (finRotate 4 1)) ≠ π := by
  have h1_mem : (1 : ℂ) ∈ regularSquareCCW.vertexSet := ⟨0, rfl⟩
  refine ⟨regularSquareCCW_isStrictlyPosConvex, h1_mem, subset_convexHull ℝ _ h1_mem,
    subset_polyHullDeg₁ _ _ h1_mem, ?_⟩
  have hrot1 : finRotate 4 1 = 2 := by decide
  have hset2 : (Finset.univ.erase (1 : Fin 4)).erase 2 = {0, 3} := by decide
  rw [hrot1, hset2, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)]
  have hiso : ∀ {x y : ℂ}, y ≠ 0 → ‖x‖ = ‖y‖ → ⟪x, y⟫ = 0 →
      InnerProductGeometry.angle x (x - y) = π / 4 := by
    intro x y hy hnorm hperp
    have hxy_pi2 : InnerProductGeometry.angle x y = π / 2 := by
      dsimp only [InnerProductGeometry.angle]
      rw [hperp, zero_div, Real.arccos_zero]
    have hsum := InnerProductGeometry.angle_add_angle_sub_add_angle_sub_eq_pi x hy
    have heq := InnerProductGeometry.angle_sub_eq_angle_sub_rev_of_norm_eq hnorm
    linarith
  have hr0 : regularSquareCCW 0 = 1 := rfl
  have hr1 : regularSquareCCW 1 = I := rfl
  have hr2 : regularSquareCCW 2 = -1 := rfl
  have hr3 : regularSquareCCW 3 = -I := rfl
  have h1 : ∠ (regularSquareCCW 1) (1 : ℂ) (regularSquareCCW 2) = π / 4 := by
    rw [hr1, hr2]
    have hy : (-1 - I : ℂ) ≠ 0 := by intro h; simp [Complex.ext_iff] at h
    have hnorm : ‖(1 - I : ℂ)‖ = ‖(-1 - I : ℂ)‖ := by
      rw [Complex.norm_def, Complex.norm_def]; congr 1
      simp [Complex.normSq_apply]
    have hperp : ⟪(1 - I : ℂ), (-1 - I : ℂ)⟫ = 0 := by
      rw [Complex.inner, starRingEnd_apply]; simp
    have ha := hiso hy hnorm hperp
    have hrewrite : ∠ (I : ℂ) 1 (-1) =
        InnerProductGeometry.angle (1 - I) ((1 - I) - (-1 - I)) := by
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
        ← InnerProductGeometry.angle_neg_neg (I - 1) ((-1) - 1)]
      congr 1 <;> ring
    rw [hrewrite, ha]
  have h0 : ∠ (regularSquareCCW 1) (regularSquareCCW 0) (regularSquareCCW 2) = π / 4 := by
    rwa [hr0]
  have h3 : ∠ (regularSquareCCW 1) (regularSquareCCW 3) (regularSquareCCW 2) = π / 4 := by
    rw [hr1, hr2, hr3]
    have hy : (1 + I : ℂ) ≠ 0 := by intro h; simp [Complex.ext_iff] at h
    have hnorm : ‖(1 - I : ℂ)‖ = ‖(1 + I : ℂ)‖ := by
      rw [Complex.norm_def, Complex.norm_def]; congr 1
      simp [Complex.normSq_apply]
    have hperp : ⟪(1 - I : ℂ), (1 + I : ℂ)⟫ = 0 := by
      rw [Complex.inner, starRingEnd_apply]; simp
    have ha := hiso hy hnorm hperp
    have hrewrite : ∠ (I : ℂ) (-I) (-1) =
        InnerProductGeometry.angle (1 - I) ((1 - I) - (1 + I)) := by
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle_comm,
        ← InnerProductGeometry.angle_neg_neg ((-1) - (-I)) (I - (-I))]
      congr 1 <;> ring
    rw [hrewrite, ha]
  rw [h1, h0, h3]
  linarith [Real.pi_pos]

/-- **Universal refutation of literal Proposition 9** (`main.tex:361–368`, `arXiv:2403.14529v1`):
for the printed vertex set $K$ in convex hull ($w \in \mathrm{conv}(K)$ without $w \notin K$) and
printed index exclusion $j \neq i - 1, i, i + 1$, the stated equivalence is false already for the
regular square $n = 3$. -/
theorem refute_proposition9_literal :
    ¬ ∀ (n : ℕ) (_hn : 1 < n) (P : Polygon ℂ (n + 1))
        (_hP : P.IsStrictlyPosConvex Complex.orientation)
        (w : ℂ) (_hw : w ∈ convexHull ℝ P.vertexSet),
      w ∈ polyHullDeg₁ (n : ℕ∞) P.vertexSet ↔
        ∀ i : Fin (n + 1),
          ∠ (P i) w (P (finRotate (n + 1) i)) +
            ∑ j ∈ ((Finset.univ.erase i).erase (finRotate (n + 1) i)).erase
                ((finRotate (n + 1)).symm i),
              ∠ (P i) (P j) (P (finRotate (n + 1) i)) = π := by
  intro h
  obtain ⟨hP, hw_sdiff, hw_hull, hne⟩ := erratum1_square_counterexample
  exact hne ((h 3 (by decide) regularSquareCCW hP 0 hw_sdiff.1).mp hw_hull 0)

end Papers.arxiv_2403_14529
