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

public import Papers.arxiv_2412_15053.GeodesicVisibility

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Covering Regions, Farthest Visible Boundary Points, and Boundary Rays

Formalizes Section 3 (vertex-visibility intersection, Lemma 2 geometric properties + degenerate
1-dimensional witness for `## Formalization Notes`, Lemma 3 farthest CCW/CW visible boundary
points) and Section 5's Lemma 4 (`on_ray_lemma`: every boundary ray of a maximal guard's covering
wedge in a non-star-shaped simple CCW polygon passes through at least one reflex vertex).

## Main definitions

* `Papers.arxiv_2412_15053.arcVertices`: endpoints and polygon vertices on `boundaryArc poly a b`.
* `Papers.arxiv_2412_15053.zTetrominoPoly`: explicit simple CCW 8-gon whose covering region on
  `boundaryArc zTetrominoPoly 0 5` is nonempty yet 1-dimensional (`interior = ∅`).
* `Papers.arxiv_2412_15053.farthestCCWParam`, `Papers.arxiv_2412_15053.farthestCWParam`:
  farthest CCW and CW boundary parameters coverable from a single guard (Lemma 3).

## Main results

* `Papers.arxiv_2412_15053.coveringRegion_boundaryArc_eq_arcVertices`: Observation 1 corollary
  (`main.tex:277`).
* `Papers.arxiv_2412_15053.path_covering_geometry`: Lemma 2 (`path-covering`, `main.tex:280-295`).
* `Papers.arxiv_2412_15053.coveringRegion_nonempty_not_simplePolygon`: Formalization Note
  witness showing `C(P, δ)` can be nonempty with empty interior (not a simple polygon).
* `Papers.arxiv_2412_15053.on_ray_lemma`: Lemma 4 (`on-ray-lemma`, `main.tex:376-382`).
* `Papers.arxiv_2412_15053.farthest_point_exists_and_characterized`: Lemma 3 (`farthest-lemma`,
  `main.tex:297-307`) existence, maximality, and ray-through-reflex characterization.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Topology

/-! ### Section 3: Vertex-visibility intersection and Lemma 2 (`path-covering`) -/

/-- The finite set of boundary endpoints and polygon vertices along the boundary arc from
parameter `a` to parameter `b`. -/
noncomputable def arcVertices {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (a b : ℝ) : Set ℂ :=
  {poly.boundaryParam a, poly.boundaryParam b} ∪
    {x | ∃ k : ℤ, a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b ∧ x = poly.boundaryParam (k : ℝ)}

theorem finite_arcVertices {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (a b : ℝ) :
    (arcVertices poly a b).Finite := by
  refine ((Set.finite_singleton _).insert _).union ?_
  have hsub : {x | ∃ k : ℤ, a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b ∧ x = poly.boundaryParam (k : ℝ)} ⊆
      (fun k : ℤ => poly.boundaryParam (k : ℝ)) '' Icc ⌈a⌉ ⌊b⌋ := by
    rintro x ⟨k, hak, hkb, rfl⟩
    exact ⟨k, ⟨Int.ceil_le.mpr hak, Int.le_floor.mpr hkb⟩, rfl⟩
  exact ((Set.finite_Icc ⌈a⌉ ⌊b⌋).image _).subset hsub

theorem arcVertices_subset_boundaryArc {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    {a b : ℝ} (hab : a ≤ b) :
    arcVertices poly a b ⊆ boundaryArc poly a b := by
  rintro x ((rfl | rfl) | ⟨k, hak, hkb, rfl⟩)
  · exact mem_boundaryArc_iff.mpr ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  · exact mem_boundaryArc_iff.mpr ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  · exact mem_boundaryArc_iff.mpr ⟨(k : ℝ), ⟨hak, hkb⟩, rfl⟩

/-- **Observation 1 vertex-intersection corollary (`main.tex:277`)**: the covering region
`C(P, δ)` of a boundary arc `δ = boundaryArc poly a b` (`a ≤ b`) equals the finite intersection
of visibility regions of the endpoints and vertices of `δ`. -/
theorem coveringRegion_boundaryArc_eq_arcVertices {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    {a b : ℝ} (hab : a ≤ b) :
    coveringRegion poly (boundaryArc poly a b) =
      ⋂ v ∈ arcVertices poly a b, visibilityRegion poly v := by
  ext g
  simp only [mem_coveringRegion_iff, mem_iInter, mem_visibilityRegion_iff]
  constructor
  · rintro ⟨_, hcov⟩ v hv
    exact (hcov v (arcVertices_subset_boundaryArc poly hab hv)).symm
  · intro hall
    have hg_a : Sees poly g (poly.boundaryParam a) :=
      (hall (poly.boundaryParam a) (Or.inl (Or.inl rfl))).symm
    refine ⟨hg_a.left_mem, ?_⟩
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
    set k : ℤ := ⌊t⌋
    have hkt1 : (k : ℝ) ≤ t := Int.floor_le t
    have hkt2 : t ≤ (k : ℝ) + 1 := (Int.lt_floor_add_one t).le
    set u₁ : ℝ := max a (k : ℝ)
    set u₂ : ℝ := min b ((k : ℝ) + 1)
    have hu₁_le_t : u₁ ≤ t := max_le ht.1 hkt1
    have ht_le_u₂ : t ≤ u₂ := le_min ht.2 hkt2
    have hu₁_Icc : u₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨le_max_right _ _, le_trans hu₁_le_t hkt2⟩
    have hu₂_Icc : u₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨le_trans hkt1 ht_le_u₂, min_le_right _ _⟩
    set e : Fin n := (ZMod.finEquiv n).symm k
    have hseg_eq : ∀ u ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        poly.boundaryParam u = (1 - (u - (k : ℝ))) • poly e + (u - (k : ℝ)) • poly (nextVertex e) :=
      fun u hu => by
        rw [poly.boundaryParam_eq_edgePath k hu]
        exact AffineMap.lineMap_apply_module _ _ _
    have hsub_edge : segment ℝ (poly.boundaryParam u₁) (poly.boundaryParam u₂) ⊆
        poly.edgeSet ℝ e := by
      have hmem : ∀ u ∈ Icc (k : ℝ) ((k : ℝ) + 1),
          poly.boundaryParam u ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun u hu =>
        ⟨1 - (u - (k : ℝ)), u - (k : ℝ), by linarith [hu.2], by linarith [hu.1], by ring,
          (hseg_eq u hu).symm⟩
      have hseg_to_edge : segment ℝ (poly e) (poly (nextVertex e)) ⊆ poly.edgeSet ℝ e := by
        rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
        rw [Polygon.edgeSet_eq_image_edgePath]
        refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
        have hline : poly.edgePath ℝ e β = (1 - β) • poly e + β • poly (nextVertex e) :=
          AffineMap.lineMap_apply_module _ _ _
        rw [hline]
        have hα1 : α = 1 - β := by linarith
        rw [hα1]
      exact ((convex_segment (poly e) (poly (nextVertex e))).segment_subset
        (hmem u₁ hu₁_Icc) (hmem u₂ hu₂_Icc)).trans hseg_to_edge
    have ht_seg : poly.boundaryParam t ∈
        segment ℝ (poly.boundaryParam u₁) (poly.boundaryParam u₂) := by
      rcases eq_or_lt_of_le (le_trans hu₁_le_t ht_le_u₂) with heq | hlt
      · have htu : t = u₁ := le_antisymm (heq ▸ ht_le_u₂) hu₁_le_t
        rw [htu]; exact left_mem_segment ℝ _ _
      · have hne : u₂ - u₁ ≠ 0 := by linarith
        refine ⟨(u₂ - t) / (u₂ - u₁), (t - u₁) / (u₂ - u₁),
          div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
          by field_simp [hne]; ring, ?_⟩
        rw [hseg_eq u₁ hu₁_Icc, hseg_eq u₂ hu₂_Icc, hseg_eq t ⟨hkt1, hkt2⟩]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; field_simp [hne]; ring
        · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [hne]; ring
    have hu₁_vert : poly.boundaryParam u₁ ∈ arcVertices poly a b := by
      dsimp only [u₁]
      rcases le_total (k : ℝ) a with h | h
      · rw [max_eq_left h]; exact Or.inl (Or.inl rfl)
      · rw [max_eq_right h]; exact Or.inr ⟨k, h, le_trans hkt1 ht.2, rfl⟩
    have hu₂_vert : poly.boundaryParam u₂ ∈ arcVertices poly a b := by
      dsimp only [u₂]
      rcases le_total b ((k : ℝ) + 1) with h | h
      · rw [min_eq_left h]; exact Or.inl (Or.inr rfl)
      · rw [min_eq_right h]
        exact Or.inr ⟨k + 1, le_trans ht.1 (by push_cast; exact hkt2), by push_cast; exact h,
          by push_cast; rfl⟩
    have hgu₁ : Sees poly g (poly.boundaryParam u₁) := (hall _ hu₁_vert).symm
    have hgu₂ : Sees poly g (poly.boundaryParam u₂) := (hall _ hu₂_vert).symm
    exact ((edge_covering_endpoints_obs_boundary
      (hsub_edge.trans (Set.subset_iUnion (poly.edgeSet ℝ) e))).mpr ⟨hgu₁, hgu₂⟩) _ ht_seg

/-- **Lemma 2 (`path-covering`, `main.tex:280-295`, geometric statement)**: for any simple CCW
polygon `poly` (`n ≥ 3`) and any boundary arc `δ = boundaryArc poly a b` (`a ≤ b`), the covering
region `C(P, δ)`:
1. equals the finite intersection of visibility polygons of the vertices/endpoints of `δ`,
2. is compact,
3. is simply-connected in the plane (`TauCeti.filledHull C = C`, i.e., has no holes),
4. is visibility-convex (every mutually visible pair in `C` has its segment in `C`), and
5. is path-connected whenever nonempty.

(As witnessed by `coveringRegion_nonempty_not_simplePolygon` below, `C(P, δ)` can be empty or
1-dimensional, so it need not be a 2-dimensional simple polygon; polynomial-time computability is
formalized in `PolyTimeAlgorithm.lean`.) -/
theorem path_covering_geometry {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {a b : ℝ} (hab : a ≤ b) :
    coveringRegion poly (boundaryArc poly a b) =
        (⋂ v ∈ arcVertices poly a b, visibilityRegion poly v) ∧
      IsCompact (coveringRegion poly (boundaryArc poly a b)) ∧
      TauCeti.filledHull (coveringRegion poly (boundaryArc poly a b)) =
        coveringRegion poly (boundaryArc poly a b) ∧
      (∀ p ∈ coveringRegion poly (boundaryArc poly a b),
        ∀ q ∈ coveringRegion poly (boundaryArc poly a b),
        Sees poly p q → segment ℝ p q ⊆ coveringRegion poly (boundaryArc poly a b)) ∧
      ((coveringRegion poly (boundaryArc poly a b)).Nonempty →
        IsPathConnected (coveringRegion poly (boundaryArc poly a b))) := by
  have hS : boundaryArc poly a b ⊆ polyRegion poly := fun x hx => by
    obtain ⟨t, _, rfl⟩ := mem_boundaryArc_iff.mp hx
    exact boundary_subset_polyRegion poly (poly.boundaryParam_mem_boundary t)
  refine ⟨coveringRegion_boundaryArc_eq_arcVertices poly hab,
    isCompact_coveringRegion hs _,
    filledHull_coveringRegion_eq_self hS,
    fun p hp q hq hpq => segment_subset_coveringRegion_of_sees hp hq hpq,
    fun ⟨p₀, hp₀⟩ => ?_⟩
  have hpath := (isPathConnected_coveringRegion hn hs hccw hS).2
  exact ⟨p₀, hp₀, fun q hq => hpath p₀ hp₀ q hq⟩

/-! ### Formalization Note witness for Lemma 2 (`main.tex:280-295`) -/

/-- An explicit simple CCW orthogonal 8-gon (a thickened Z-tetromino) whose covering region on the
proper 5-edge boundary arc `boundaryArc zTetrominoPoly 0 5` is the 1-dimensional segment
`[0, 1] × {0}` (nonempty, yet with empty interior). -/
def zTetrominoPoly : Polygon ℂ 8 where
  vertices
  | ⟨0, _⟩ => ⟨-1, 0⟩
  | ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩ => ⟨0, -1⟩
  | ⟨3, _⟩ => ⟨2, -1⟩
  | ⟨4, _⟩ => ⟨2, 0⟩
  | ⟨5, _⟩ => ⟨1, 0⟩
  | ⟨6, _⟩ => ⟨1, 1⟩
  | ⟨7, _⟩ => ⟨-1, 1⟩

private theorem zTetrominoPoly_edge_mem (i : Fin 8) {x : ℂ}
    (hx : x ∈ zTetrominoPoly.edgeSet ℝ i) :
    match i with
    | ⟨0, _⟩ => x.re ∈ Icc (-1) 0 ∧ x.im = 0
    | ⟨1, _⟩ => x.re = 0 ∧ x.im ∈ Icc (-1) 0
    | ⟨2, _⟩ => x.re ∈ Icc 0 2 ∧ x.im = -1
    | ⟨3, _⟩ => x.re = 2 ∧ x.im ∈ Icc (-1) 0
    | ⟨4, _⟩ => x.re ∈ Icc 1 2 ∧ x.im = 0
    | ⟨5, _⟩ => x.re = 1 ∧ x.im ∈ Icc 0 1
    | ⟨6, _⟩ => x.re ∈ Icc (-1) 1 ∧ x.im = 1
    | ⟨7, _⟩ => x.re = -1 ∧ x.im ∈ Icc 0 1 := by
  have hrot : ∀ k : Fin 8,
      finRotate 8 k = ⟨(k.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ :=
    fun k => by fin_cases k <;> decide
  rw [Polygon.edgeSet_eq_image_edgePath] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  have hl : ∀ k : Fin 8, zTetrominoPoly.edgePath ℝ k s =
      (1 - s) • zTetrominoPoly k + s • zTetrominoPoly (finRotate 8 k) :=
    fun k => AffineMap.lineMap_apply_module _ _ _
  fin_cases i <;>
    (dsimp only; rw [hl, hrot];
     simp only [zTetrominoPoly, Complex.add_re, Complex.add_im, Complex.smul_re,
       Complex.smul_im, smul_eq_mul])
  · exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩
  · exact ⟨by ring, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  · exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩
  · exact ⟨by ring, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring⟩
  · exact ⟨by ring, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring⟩
  · exact ⟨by ring, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩

theorem zTetrominoPoly_isSimple : zTetrominoPoly.IsSimple ℝ := by
  have hrot : ∀ k : Fin 8,
      finRotate 8 k = ⟨(k.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ :=
    fun k => by fin_cases k <;> decide
  refine ⟨fun i => ?_, fun i j x hne hx₁ hx₂ => ?_⟩
  · rw [hrot i]; fin_cases i <;> intro h
    · have := congrArg Complex.re h; norm_num [zTetrominoPoly] at this
    · have := congrArg Complex.im h; norm_num [zTetrominoPoly] at this
    · have := congrArg Complex.re h; norm_num [zTetrominoPoly] at this
    · have := congrArg Complex.im h; norm_num [zTetrominoPoly] at this
    · have := congrArg Complex.re h; norm_num [zTetrominoPoly] at this
    · have := congrArg Complex.im h; norm_num [zTetrominoPoly] at this
    · have := congrArg Complex.re h; norm_num [zTetrominoPoly] at this
    · have := congrArg Complex.im h; norm_num [zTetrominoPoly] at this
  · have h1 := zTetrominoPoly_edge_mem i hx₁
    have h2 := zTetrominoPoly_edge_mem j hx₂
    fin_cases i <;> fin_cases j <;>
      simp only [mem_Icc] at h1 h2 <;>
      first
      | exact False.elim (hne rfl)
      | exact Or.inl ⟨by decide, Complex.ext (by simp only [zTetrominoPoly]; linarith)
          (by simp only [zTetrominoPoly]; linarith)⟩
      | exact Or.inr ⟨by decide, Complex.ext (by simp only [zTetrominoPoly]; linarith)
          (by simp only [zTetrominoPoly]; linarith)⟩
      | (exfalso; linarith)

theorem zTetrominoPoly_isCCW : IsCCW zTetrominoPoly := by
  rw [isCCW_iff_signedArea_pos zTetrominoPoly_isSimple, signedArea_eq]
  simp only [cross_eq_re_im]
  rw [Fin.sum_univ_eight]
  have hnext : ∀ i : Fin 8,
      nextVertex i = ⟨(i.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ :=
    fun i => by fin_cases i <;> decide
  simp only [hnext, zTetrominoPoly]
  norm_num

/-- **Formalization Note witness for Lemma 2 (`main.tex:280-295`)**: on the simple CCW 8-gon
`zTetrominoPoly` and the proper 5-edge boundary arc `δ = boundaryArc zTetrominoPoly 0 5`, the
covering region `C(P, δ)` is nonempty (containing `0`), yet lies inside `{z | z.im = 0}` and
therefore has empty interior and cannot equal `polyRegion Q` for any simple polygon `Q`. -/
theorem coveringRegion_nonempty_not_simplePolygon :
    (0 : ℂ) ∈ coveringRegion zTetrominoPoly (boundaryArc zTetrominoPoly 0 5) ∧
    (∀ z ∈ coveringRegion zTetrominoPoly (boundaryArc zTetrominoPoly 0 5), z.im = 0) ∧
    ¬ ∃ (m : ℕ) (Q : Polygon ℂ m), Q.IsSimple ℝ ∧
        coveringRegion zTetrominoPoly (boundaryArc zTetrominoPoly 0 5) = polyRegion Q := by
  have hs := zTetrominoPoly_isSimple
  have hccw := zTetrominoPoly_isCCW
  -- Closed rectangles `R₁ = [-1, 1] × [0, 1]` and `R₂ = [0, 2] × [-1, 0]` lie in `polyRegion`.
  let R₁ : Set ℂ := {z | z.re ∈ Ioo (-1) 1 ∧ z.im ∈ Ioo 0 1}
  let R₂ : Set ℂ := {z | z.re ∈ Ioo 0 2 ∧ z.im ∈ Ioo (-1) 0}
  have hR₁_disj : Disjoint R₁ (zTetrominoPoly.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z hz hbd
    obtain ⟨i, hi⟩ := mem_iUnion.mp hbd
    have h := zTetrominoPoly_edge_mem i hi
    fin_cases i <;> simp only [mem_Icc] at h <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hR₂_disj : Disjoint R₂ (zTetrominoPoly.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z hz hbd
    obtain ⟨i, hi⟩ := mem_iUnion.mp hbd
    have h := zTetrominoPoly_edge_mem i hi
    fin_cases i <;> simp only [mem_Icc] at h <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hconv_Ioo : ∀ (l₁ u₁ l₂ u₂ : ℝ),
      Convex ℝ {z : ℂ | z.re ∈ Ioo l₁ u₁ ∧ z.im ∈ Ioo l₂ u₂} := by
    intro l₁ u₁ l₂ u₂ x hx y hy a b ha hb hab
    have hstep : ∀ {c d lo hi : ℝ}, lo < c → c < hi → lo < d → d < hi →
        lo < a * c + b * d ∧ a * c + b * d < hi := by
      intro c d lo hi hcl hch hdl hdh
      rcases eq_or_lt_of_le ha with rfl | hap
      · have hb1 : b = 1 := by linarith
        rw [hb1]; exact ⟨by linarith, by linarith⟩
      · have h1 := mul_lt_mul_of_pos_left hcl hap
        have h2 := mul_le_mul_of_nonneg_left hdl.le hb
        have h3 := mul_lt_mul_of_pos_left hch hap
        have h4 := mul_le_mul_of_nonneg_left hdh.le hb
        have hlo : lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
        have hhi : hi = a * hi + b * hi := by rw [← add_mul, hab, one_mul]
        exact ⟨by linarith, by linarith⟩
    exact ⟨by simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
              exact hstep hx.1.1 hx.1.2 hy.1.1 hy.1.2,
           by simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
              exact hstep hx.2.1 hx.2.2 hy.2.1 hy.2.2⟩
  have hR₁_conv : Convex ℝ R₁ := hconv_Ioo (-1) 1 0 1
  have hR₂_conv : Convex ℝ R₂ := hconv_Ioo 0 2 (-1) 0
  have hR₁_sub : R₁ ⊆ polyRegion zTetrominoPoly := by
    have ht : (1 / 2 : ℝ) ∈ Ioo ((0 : Fin 8).val : ℝ) (((0 : Fin 8).val : ℝ) + 1) := by norm_num
    obtain ⟨r, hr, hleft, _⟩ := exists_ball_edge_halfdisks hs hccw 0 ht
    have hbp : zTetrominoPoly.boundaryParam (1 / 2) = ⟨-1 / 2, 0⟩ := by
      have h := boundaryParam_eq_of_mem_Icc zTetrominoPoly 0 (Ioo_subset_Icc_self ht)
      rw [h]
      apply Complex.ext <;> simp [zTetrominoPoly, nextVertex_eq_finRotate]; norm_num
    rw [hbp] at hleft
    set δ := min (r / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    set z₀ : ℂ := ⟨-1 / 2, δ⟩
    have hz₀_R₁ : z₀ ∈ R₁ := ⟨⟨by norm_num, by norm_num⟩,
      ⟨hδ, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩⟩
    have hz₀_in : z₀ ∈ polyRegion zTetrominoPoly := by
      have hint : z₀ ∈ polyInterior zTetrominoPoly := hleft ⟨by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z₀ - (⟨-1 / 2, 0⟩ : ℂ) = ⟨0, δ⟩ := Complex.ext (by simp [z₀]) (by simp [z₀])
        rw [hsub]
        have hnorm : ‖(⟨0, δ⟩ : ℂ)‖ = δ := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [Real.sqrt_sq hδ.le]
        rw [hnorm]; linarith [min_le_left (r / 2) (1 / 2)], by
        simp only [cross_eq_re_im]
        have hnext0 : nextVertex (0 : Fin 8) = 1 := by decide
        rw [hnext0]; simp [zTetrominoPoly, z₀]; linarith⟩
      rw [polyInterior_eq] at hint; exact interior_subset hint
    rw [polyRegion_eq]
    exact hR₁_conv.isPreconnected.subset_filledHull hR₁_disj
      ⟨z₀, hz₀_R₁, by rwa [← polyRegion_eq]⟩
  have hR₂_sub : R₂ ⊆ polyRegion zTetrominoPoly := by
    have ht : (5 / 2 : ℝ) ∈ Ioo ((2 : Fin 8).val : ℝ) (((2 : Fin 8).val : ℝ) + 1) := by norm_num
    obtain ⟨r, hr, hleft, _⟩ := exists_ball_edge_halfdisks hs hccw 2 ht
    have hbp : zTetrominoPoly.boundaryParam (5 / 2) = ⟨1, -1⟩ := by
      have h := boundaryParam_eq_of_mem_Icc zTetrominoPoly 2 (Ioo_subset_Icc_self ht)
      rw [h]
      apply Complex.ext <;> simp [zTetrominoPoly, nextVertex_eq_finRotate]; norm_num
    rw [hbp] at hleft
    set δ := min (r / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    set z₀ : ℂ := ⟨1, -1 + δ⟩
    have hz₀_R₂ : z₀ ∈ R₂ := ⟨⟨by norm_num, by norm_num⟩,
      ⟨by linarith, by linarith [min_le_right (r / 2) (1 / 2)]⟩⟩
    have hz₀_in : z₀ ∈ polyRegion zTetrominoPoly := by
      have hint : z₀ ∈ polyInterior zTetrominoPoly := hleft ⟨by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z₀ - (⟨1, -1⟩ : ℂ) = ⟨0, δ⟩ :=
          Complex.ext (by simp [z₀]) (by simp [z₀])
        rw [hsub]
        have hnorm : ‖(⟨0, δ⟩ : ℂ)‖ = δ := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [Real.sqrt_sq hδ.le]
        rw [hnorm]; linarith [min_le_left (r / 2) (1 / 2)], by
        simp only [cross_eq_re_im]
        have hnext2 : nextVertex (2 : Fin 8) = 3 := by decide
        rw [hnext2]; simp [zTetrominoPoly, z₀]; linarith⟩
      rw [polyInterior_eq] at hint; exact interior_subset hint
    rw [polyRegion_eq]
    exact hR₂_conv.isPreconnected.subset_filledHull hR₂_disj
      ⟨z₀, hz₀_R₂, by rwa [← polyRegion_eq]⟩
  have hclR₁ : {z : ℂ | z.re ∈ Icc (-1) 1 ∧ z.im ∈ Icc 0 1} ⊆ polyRegion zTetrominoPoly := by
    intro z hz
    rw [← (isClosed_polyRegion hs).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    set t := min (1 / 2 : ℝ) (ε / (4 * (‖z - ⟨0, 1 / 2⟩‖ + 1)))
    have htpos : 0 < t := lt_min (by norm_num) (by positivity)
    have htle : t ≤ 1 / 2 := min_le_left _ _
    set w := (1 - t) • z + t • (⟨0, 1 / 2⟩ : ℂ)
    refine ⟨w, hR₁_sub ⟨⟨by
      simp only [w, Complex.add_re, Complex.smul_re, smul_eq_mul]; nlinarith [hz.1.1],
      by simp only [w, Complex.add_re, Complex.smul_re, smul_eq_mul]; nlinarith [hz.1.2]⟩,
      ⟨by simp only [w, Complex.add_im, Complex.smul_im, smul_eq_mul]; nlinarith [hz.2.1],
       by simp only [w, Complex.add_im, Complex.smul_im, smul_eq_mul]; nlinarith [hz.2.2]⟩⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : z - w = t • (z - ⟨0, 1 / 2⟩) := by dsimp only [w]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    have h1 : t ≤ ε / (4 * (‖z - ⟨0, 1 / 2⟩‖ + 1)) := min_le_right _ _
    have hden : 0 < ‖z - ⟨0, 1 / 2⟩‖ + 1 := by positivity
    have hmul : ε / (4 * (‖z - ⟨0, 1 / 2⟩‖ + 1)) * (‖z - ⟨0, 1 / 2⟩‖ + 1) = ε / 4 := by
      field_simp [hden.ne']
    have h2 : t * ‖z - ⟨0, 1 / 2⟩‖ ≤ t * (‖z - ⟨0, 1 / 2⟩‖ + 1) := by nlinarith
    have h3 : t * (‖z - ⟨0, 1 / 2⟩‖ + 1) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right h1 hden.le).trans hmul.le
    linarith
  have hclR₂ : {z : ℂ | z.re ∈ Icc 0 2 ∧ z.im ∈ Icc (-1) 0} ⊆ polyRegion zTetrominoPoly := by
    intro z hz
    rw [← (isClosed_polyRegion hs).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    set t := min (1 / 2 : ℝ) (ε / (4 * (‖z - ⟨1, -1 / 2⟩‖ + 1)))
    have htpos : 0 < t := lt_min (by norm_num) (by positivity)
    have htle : t ≤ 1 / 2 := min_le_left _ _
    set w := (1 - t) • z + t • (⟨1, -1 / 2⟩ : ℂ)
    refine ⟨w, hR₂_sub ⟨⟨by
      simp only [w, Complex.add_re, Complex.smul_re, smul_eq_mul]; nlinarith [hz.1.1],
      by simp only [w, Complex.add_re, Complex.smul_re, smul_eq_mul]; nlinarith [hz.1.2]⟩,
      ⟨by simp only [w, Complex.add_im, Complex.smul_im, smul_eq_mul]; nlinarith [hz.2.1],
       by simp only [w, Complex.add_im, Complex.smul_im, smul_eq_mul]; nlinarith [hz.2.2]⟩⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : z - w = t • (z - ⟨1, -1 / 2⟩) := by dsimp only [w]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    have h1 : t ≤ ε / (4 * (‖z - ⟨1, -1 / 2⟩‖ + 1)) := min_le_right _ _
    have hden : 0 < ‖z - ⟨1, -1 / 2⟩‖ + 1 := by positivity
    have hmul : ε / (4 * (‖z - ⟨1, -1 / 2⟩‖ + 1)) * (‖z - ⟨1, -1 / 2⟩‖ + 1) = ε / 4 := by
      field_simp [hden.ne']
    have h2 : t * ‖z - ⟨1, -1 / 2⟩‖ ≤ t * (‖z - ⟨1, -1 / 2⟩‖ + 1) := by nlinarith
    have h3 : t * (‖z - ⟨1, -1 / 2⟩‖ + 1) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right h1 hden.le).trans hmul.le
    linarith
  have hzero_mem : (0 : ℂ) ∈ coveringRegion zTetrominoPoly (boundaryArc zTetrominoPoly 0 5) := by
    rw [coveringRegion_boundaryArc_eq_arcVertices zTetrominoPoly (by norm_num)]
    simp only [mem_iInter, mem_visibilityRegion_iff]
    intro v hv
    have hsee_box1 : ∀ w : ℂ, w.re ∈ Icc (-1) 1 → w.im ∈ Icc 0 1 → Sees zTetrominoPoly w 0 :=
      fun w hw1 hw2 => sees_iff.mpr fun z ⟨a, b, ha, hb, hab, hz⟩ => by
        rw [← hz]; refine hclR₁ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
            Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, add_zero] <;>
          nlinarith [hw1.1, hw1.2, hw2.1, hw2.2]
    have hsee_box2 : ∀ w : ℂ, w.re ∈ Icc 0 2 → w.im ∈ Icc (-1) 0 → Sees zTetrominoPoly w 0 :=
      fun w hw1 hw2 => sees_iff.mpr fun z ⟨a, b, ha, hb, hab, hz⟩ => by
        rw [← hz]; refine hclR₂ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
            Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, add_zero] <;>
          nlinarith [hw1.1, hw1.2, hw2.1, hw2.2]
    have hsee_nat : ∀ k : Fin 6, Sees zTetrominoPoly (zTetrominoPoly.boundaryParam (k.val : ℝ)) 0 :=
      fun k => by
        have hbp : zTetrominoPoly.boundaryParam (k.val : ℝ) =
            zTetrominoPoly ⟨k.val, by omega⟩ := by
          simpa using zTetrominoPoly.boundaryParam_natCast ⟨k.val, by omega⟩
        rw [hbp]
        fin_cases k
        · exact hsee_box1 _ (by norm_num [zTetrominoPoly]) (by norm_num [zTetrominoPoly])
        · exact hsee_box2 _ (by norm_num [zTetrominoPoly]) (by norm_num [zTetrominoPoly])
        · exact hsee_box2 _ (by norm_num [zTetrominoPoly]) (by norm_num [zTetrominoPoly])
        · exact hsee_box2 _ (by norm_num [zTetrominoPoly]) (by norm_num [zTetrominoPoly])
        · exact hsee_box2 _ (by norm_num [zTetrominoPoly]) (by norm_num [zTetrominoPoly])
        · exact hsee_box2 _ (by norm_num [zTetrominoPoly]) (by norm_num [zTetrominoPoly])
    rcases hv with (rfl | rfl) | ⟨k, hk0, hk5, rfl⟩
    · simpa using hsee_nat 0
    · simpa using hsee_nat 5
    · have hk_ge : 0 ≤ k := by exact_mod_cast hk0
      have hk_le : k ≤ 5 := by exact_mod_cast hk5
      have hkn : k.toNat < 6 := by omega
      have hkeq : (k : ℝ) = (k.toNat : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hk_ge).symm
      rw [hkeq]; exact hsee_nat ⟨k.toNat, hkn⟩
  have him_zero :
      ∀ z ∈ coveringRegion zTetrominoPoly (boundaryArc zTetrominoPoly 0 5), z.im = 0 := by
    intro z hz
    obtain ⟨_, hcov⟩ := mem_coveringRegion_iff.mp hz
    have h0 : Sees zTetrominoPoly z (zTetrominoPoly.boundaryParam (1 / 2)) :=
      hcov _ (mem_boundaryArc_iff.mpr ⟨1 / 2, by norm_num, rfl⟩)
    have h4 : Sees zTetrominoPoly z (zTetrominoPoly.boundaryParam (9 / 2)) :=
      hcov _ (mem_boundaryArc_iff.mpr ⟨9 / 2, by norm_num, rfl⟩)
    have hc0 := sees_edgeInterior_implies_cross_nonneg hs hccw 0 (by norm_num) h0
    have hc4 := sees_edgeInterior_implies_cross_nonneg hs hccw 4 (by norm_num) h4
    simp only [cross_eq_re_im] at hc0 hc4
    have hn0 : nextVertex (0 : Fin 8) = 1 := by decide
    have hn4 : nextVertex (4 : Fin 8) = 5 := by decide
    rw [hn0] at hc0; rw [hn4] at hc4
    simp only [zTetrominoPoly, Complex.sub_re, Complex.sub_im] at hc0 hc4
    linarith
  refine ⟨hzero_mem, him_zero, ?_⟩
  rintro ⟨m, Q, hQs, hQeq⟩
  cases m with
  | zero =>
    have h0Q : (0 : ℂ) ∈ polyRegion Q := hQeq ▸ hzero_mem
    have hbd0 : Q.boundary ℝ = ∅ := by simp [Polygon.boundary]
    rw [polyRegion_eq, hbd0, TauCeti.filledHull_empty] at h0Q
    exact h0Q
  | succ k =>
    have hQne : (polyInterior Q).Nonempty := by
      rw [polyInterior_eq_sdiff hQs, polyRegion_eq]
      exact hQs.isJordanCurve_boundary.nonempty_filledHull_sdiff
    obtain ⟨w, hw⟩ := hQne
    rw [polyInterior_eq, ← hQeq] at hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    have hw_im : w.im = 0 := him_zero w (interior_subset hw)
    have hup : w + (⟨0, r / 2⟩ : ℂ) ∈ Metric.ball w r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hnorm : ‖(⟨0, r / 2⟩ : ℂ)‖ = r / 2 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [Real.sqrt_sq (by positivity : 0 ≤ r / 2)]
      rw [hnorm]; linarith
    have hup_im := him_zero _ (interior_subset (hball hup))
    simp [hw_im] at hup_im
    linarith

/-! ### Section 3: Farthest visible boundary parameters (Lemma 3) -/

/-- The farthest counter-clockwise boundary parameter `q ∈ [p, p + n]` such that the boundary arc
`boundaryArc poly p q` can be covered by a single guard. -/
noncomputable def farthestCCWParam {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℝ) : ℝ :=
  sSup {q : ℝ | p ≤ q ∧ q ≤ p + (n : ℝ) ∧
    (coveringRegion poly (boundaryArc poly p q)).Nonempty}

/-- The farthest clockwise boundary parameter `q ∈ [p - n, p]` such that the boundary arc
`boundaryArc poly q p` can be covered by a single guard. -/
noncomputable def farthestCWParam {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℝ) : ℝ :=
  sInf {q : ℝ | p - (n : ℝ) ≤ q ∧ q ≤ p ∧
    (coveringRegion poly (boundaryArc poly q p)).Nonempty}

theorem boundaryArc_add_period {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (a b : ℝ) :
    boundaryArc poly (a + (n : ℝ)) (b + (n : ℝ)) = boundaryArc poly a b := by
  ext x
  simp only [mem_boundaryArc_iff]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨t - (n : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    have := poly.periodic_boundaryParam (t - (n : ℝ))
    simpa [sub_add_cancel] using this.symm
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨t + (n : ℝ), ⟨by linarith, by linarith⟩, poly.periodic_boundaryParam t⟩

theorem boundaryArc_full_eq_boundary {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℝ) :
    boundaryArc poly p (p + (n : ℝ)) = poly.boundary ℝ := by
  ext x
  simp only [mem_boundaryArc_iff]
  constructor
  · rintro ⟨t, _, rfl⟩; exact poly.boundaryParam_mem_boundary t
  · intro hx
    rw [← poly.range_boundaryParam] at hx
    obtain ⟨t, rfl⟩ := hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    set k : ℤ := ⌊(t - p) / (n : ℝ)⌋
    refine ⟨t - (k : ℝ) * (n : ℝ), ⟨?_, ?_⟩, ?_⟩
    · have := Int.floor_le ((t - p) / (n : ℝ))
      have hmul := (le_div_iff₀ hn_pos).mp this
      linarith
    · have := Int.lt_floor_add_one ((t - p) / (n : ℝ))
      have hmul := (div_lt_iff₀ hn_pos).mp this
      linarith
    · have hper : ∀ m : ℤ, poly.boundaryParam (t - (m : ℝ) * (n : ℝ)) = poly.boundaryParam t := by
        intro m
        have h := poly.periodic_boundaryParam.int_mul (-m) t
        simpa [sub_eq_add_neg, neg_mul] using h
      exact hper k

theorem farthestCCWParam_mem {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (p : ℝ) :
    p ≤ farthestCCWParam poly p ∧
      farthestCCWParam poly p ≤ p + (n : ℝ) ∧
      (coveringRegion poly (boundaryArc poly p (farthestCCWParam poly p))).Nonempty := by
  let S := {q : ℝ | p ≤ q ∧ q ≤ p + (n : ℝ) ∧
    (coveringRegion poly (boundaryArc poly p q)).Nonempty}
  have hpS : p ∈ S := by
    refine ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) n], poly.boundaryParam p, ?_⟩
    rw [mem_coveringRegion_iff]
    have hpP : poly.boundaryParam p ∈ polyRegion poly :=
      boundary_subset_polyRegion poly (poly.boundaryParam_mem_boundary p)
    refine ⟨hpP, ?_⟩
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
    have : t = p := le_antisymm ht.2 ht.1
    rw [this]; exact sees_self_iff.mpr hpP
  have hSne : S.Nonempty := ⟨p, hpS⟩
  have hSbdd : BddAbove S := ⟨p + (n : ℝ), fun _ h => h.2.1⟩
  set qStar := farthestCCWParam poly p
  have hle1 : p ≤ qStar := le_csSup hSbdd hpS
  have hle2 : qStar ≤ p + (n : ℝ) := csSup_le hSne fun _ h => h.2.1
  refine ⟨hle1, hle2, ?_⟩
  -- Compactness extraction along `q_k → qStar`.
  have hseq : ∀ k : ℕ, ∃ q ∈ S, qStar - 1 / ((k : ℝ) + 1) < q := fun k =>
    exists_lt_of_lt_csSup hSne (show qStar - 1 / ((k : ℝ) + 1) < sSup S by
      change qStar - 1 / ((k : ℝ) + 1) < qStar
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith)
  choose qseq hqS hqgt using hseq
  choose gseq hgseq using fun k => (hqS k).2.2
  have hgP : ∀ k, gseq k ∈ polyRegion poly := fun k => (mem_coveringRegion_iff.mp (hgseq k)).1
  obtain ⟨g, hg_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_polyRegion hs).tendsto_subseq hgP
  refine ⟨g, mem_coveringRegion_iff.mpr ⟨hg_mem, ?_⟩⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
  have hsees_lt : ∀ u ∈ Ico p qStar, Sees poly g (poly.boundaryParam u) := by
    intro u hu
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hu.2)
    have hev : ∀ k ≥ K, gseq (φ k) ∈ visibilityRegion poly (poly.boundaryParam u) := by
      intro k hk
      have hφk : K ≤ φ k := le_trans hk (hφ_mono.id_le k)
      have hinv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hφk 1)
      have hu_le : u ≤ qseq (φ k) := by linarith [hqgt (φ k), hinv, hK]
      rw [mem_visibilityRegion_iff]
      exact ((mem_coveringRegion_iff.mp (hgseq (φ k))).2 _
        (mem_boundaryArc_iff.mpr ⟨u, ⟨hu.1, hu_le⟩, rfl⟩)).symm
    have hg_vis := (isClosed_visibilityRegion hs (poly.boundaryParam u)).mem_of_tendsto hφ_lim
      (Filter.eventually_atTop.mpr ⟨K, hev⟩)
    exact (mem_visibilityRegion_iff.mp hg_vis).symm
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rcases eq_or_lt_of_le hle1 with heq | hp_lt
    · have hev : ∀ k, gseq (φ k) ∈ visibilityRegion poly (poly.boundaryParam qStar) := fun k => by
        rw [mem_visibilityRegion_iff]
        exact ((mem_coveringRegion_iff.mp (hgseq (φ k))).2 _
          (mem_boundaryArc_iff.mpr ⟨p, ⟨le_rfl, (hqS (φ k)).1⟩, by rw [heq]⟩)).symm
      have hg_vis := (isClosed_visibilityRegion hs (poly.boundaryParam qStar)).mem_of_tendsto
        hφ_lim (Filter.Eventually.of_forall hev)
      exact (mem_visibilityRegion_iff.mp hg_vis).symm
    · -- Approximate `qStar` from the left in `Ico p qStar`.
      have hlim : Filter.Tendsto
          (fun k : ℕ => poly.boundaryParam (max p (qStar - 1 / ((k : ℝ) + 1))))
          Filter.atTop (𝓝 (poly.boundaryParam qStar)) := by
        refine (poly.continuous_boundaryParam.tendsto qStar).comp ?_
        have h1 :
            Filter.Tendsto (fun k : ℕ => qStar - 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 qStar) := by
          have hsub :=
            (tendsto_const_nhds (x := qStar)).sub tendsto_one_div_add_atTop_nhds_zero_nat
          rwa [sub_zero] at hsub
        have h2 := (tendsto_const_nhds (x := p)).max h1
        rwa [max_eq_right hp_lt.le] at h2
      have hmem : ∀ k : ℕ,
          poly.boundaryParam (max p (qStar - 1 / ((k : ℝ) + 1))) ∈ visibilityRegion poly g :=
        fun k => mem_visibilityRegion_iff.mpr
          (hsees_lt _ ⟨le_max_left _ _,
            max_lt hp_lt (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩)
      exact mem_visibilityRegion_iff.mp
        ((isClosed_visibilityRegion hs g).mem_of_tendsto hlim (Filter.Eventually.of_forall hmem))
  · exact hsees_lt t ⟨ht.1, hlt⟩

theorem farthestCWParam_mem {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (p : ℝ) :
    p - (n : ℝ) ≤ farthestCWParam poly p ∧
      farthestCWParam poly p ≤ p ∧
      (coveringRegion poly (boundaryArc poly (farthestCWParam poly p) p)).Nonempty := by
  let S := {q : ℝ | p - (n : ℝ) ≤ q ∧ q ≤ p ∧
    (coveringRegion poly (boundaryArc poly q p)).Nonempty}
  have hpS : p ∈ S := by
    refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl, poly.boundaryParam p, ?_⟩
    rw [mem_coveringRegion_iff]
    have hpP : poly.boundaryParam p ∈ polyRegion poly :=
      boundary_subset_polyRegion poly (poly.boundaryParam_mem_boundary p)
    refine ⟨hpP, ?_⟩
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
    have : t = p := le_antisymm ht.2 ht.1
    rw [this]; exact sees_self_iff.mpr hpP
  have hSne : S.Nonempty := ⟨p, hpS⟩
  have hSbdd : BddBelow S := ⟨p - (n : ℝ), fun _ h => h.1⟩
  set qStar := farthestCWParam poly p
  have hle1 : p - (n : ℝ) ≤ qStar := le_csInf hSne fun _ h => h.1
  have hle2 : qStar ≤ p := csInf_le hSbdd hpS
  refine ⟨hle1, hle2, ?_⟩
  have hseq : ∀ k : ℕ, ∃ q ∈ S, q < qStar + 1 / ((k : ℝ) + 1) := fun k =>
    exists_lt_of_csInf_lt hSne (show sInf S < qStar + 1 / ((k : ℝ) + 1) by
      change qStar < qStar + 1 / ((k : ℝ) + 1)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith)
  choose qseq hqS hqlt using hseq
  choose gseq hgseq using fun k => (hqS k).2.2
  have hgP : ∀ k, gseq k ∈ polyRegion poly := fun k => (mem_coveringRegion_iff.mp (hgseq k)).1
  obtain ⟨g, hg_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_polyRegion hs).tendsto_subseq hgP
  refine ⟨g, mem_coveringRegion_iff.mpr ⟨hg_mem, ?_⟩⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
  have hsees_gt : ∀ u ∈ Ioc qStar p, Sees poly g (poly.boundaryParam u) := by
    intro u hu
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hu.1)
    have hev : ∀ k ≥ K, gseq (φ k) ∈ visibilityRegion poly (poly.boundaryParam u) := by
      intro k hk
      have hφk : K ≤ φ k := le_trans hk (hφ_mono.id_le k)
      have hinv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hφk 1)
      have hu_ge : qseq (φ k) ≤ u := by linarith [hqlt (φ k), hinv, hK]
      rw [mem_visibilityRegion_iff]
      exact ((mem_coveringRegion_iff.mp (hgseq (φ k))).2 _
        (mem_boundaryArc_iff.mpr ⟨u, ⟨hu_ge, hu.2⟩, rfl⟩)).symm
    have hg_vis := (isClosed_visibilityRegion hs (poly.boundaryParam u)).mem_of_tendsto hφ_lim
      (Filter.eventually_atTop.mpr ⟨K, hev⟩)
    exact (mem_visibilityRegion_iff.mp hg_vis).symm
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rcases eq_or_lt_of_le hle2 with heq | hlt_p
    · have hev : ∀ k, gseq (φ k) ∈ visibilityRegion poly (poly.boundaryParam qStar) := fun k => by
        rw [mem_visibilityRegion_iff]
        exact ((mem_coveringRegion_iff.mp (hgseq (φ k))).2 _
          (mem_boundaryArc_iff.mpr ⟨p, ⟨(hqS (φ k)).2.1, le_rfl⟩, by rw [heq]⟩)).symm
      have hg_vis := (isClosed_visibilityRegion hs (poly.boundaryParam qStar)).mem_of_tendsto
        hφ_lim (Filter.Eventually.of_forall hev)
      exact (mem_visibilityRegion_iff.mp hg_vis).symm
    · have hlim : Filter.Tendsto
          (fun k : ℕ => poly.boundaryParam (min p (qStar + 1 / ((k : ℝ) + 1))))
          Filter.atTop (𝓝 (poly.boundaryParam qStar)) := by
        refine (poly.continuous_boundaryParam.tendsto qStar).comp ?_
        have h1 :
            Filter.Tendsto (fun k : ℕ => qStar + 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 qStar) := by
          have hadd :=
            (tendsto_const_nhds (x := qStar)).add tendsto_one_div_add_atTop_nhds_zero_nat
          rwa [add_zero] at hadd
        have h2 := (tendsto_const_nhds (x := p)).min h1
        rwa [min_eq_right hlt_p.le] at h2
      have hmem : ∀ k : ℕ,
          poly.boundaryParam (min p (qStar + 1 / ((k : ℝ) + 1))) ∈ visibilityRegion poly g :=
        fun k => mem_visibilityRegion_iff.mpr
          (hsees_gt _ ⟨lt_min hlt_p
            (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]), min_le_left _ _⟩)
      exact mem_visibilityRegion_iff.mp
        ((isClosed_visibilityRegion hs g).mem_of_tendsto hlim (Filter.Eventually.of_forall hmem))
  · exact hsees_gt t ⟨hgt, ht.2⟩

theorem farthestCCWParam_ge_of_nonempty {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {p q : ℝ} (hpq : p ≤ q) (hspan : q ≤ p + (n : ℝ))
    (hne : (coveringRegion poly (boundaryArc poly p q)).Nonempty) :
    q ≤ farthestCCWParam poly p :=
  le_csSup ⟨p + (n : ℝ), fun _ h => h.2.1⟩ ⟨hpq, hspan, hne⟩

theorem farthestCWParam_le_of_nonempty {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {p q : ℝ} (hspan : p - (n : ℝ) ≤ q) (hqp : q ≤ p)
    (hne : (coveringRegion poly (boundaryArc poly q p)).Nonempty) :
    farthestCWParam poly p ≤ q :=
  csInf_le ⟨p - (n : ℝ), fun _ h => h.1⟩ ⟨hspan, hqp, hne⟩

theorem farthestCCWParam_mono {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    {p₁ p₂ : ℝ} (h : p₁ ≤ p₂) :
    farthestCCWParam poly p₁ ≤ farthestCCWParam poly p₂ := by
  have hm₁ := farthestCCWParam_mem hs p₁
  have hm₂ := farthestCCWParam_mem hs p₂
  rcases le_total (farthestCCWParam poly p₁) p₂ with hle | hge
  · exact le_trans hle hm₂.1
  · refine farthestCCWParam_ge_of_nonempty hge (by linarith [hm₁.2.1]) ?_
    obtain ⟨g, hg⟩ := hm₁.2.2
    refine ⟨g, mem_coveringRegion_iff.mpr ⟨(mem_coveringRegion_iff.mp hg).1, ?_⟩⟩
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
    exact (mem_coveringRegion_iff.mp hg).2 _
      (mem_boundaryArc_iff.mpr ⟨t, ⟨le_trans h ht.1, ht.2⟩, rfl⟩)

theorem farthestCWParam_mono {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    {p₁ p₂ : ℝ} (h : p₁ ≤ p₂) :
    farthestCWParam poly p₁ ≤ farthestCWParam poly p₂ := by
  have hm₁ := farthestCWParam_mem hs p₁
  have hm₂ := farthestCWParam_mem hs p₂
  rcases le_total p₁ (farthestCWParam poly p₂) with hle | hge
  · exact le_trans hm₁.2.1 hle
  · refine farthestCWParam_le_of_nonempty (by linarith [hm₂.1]) hge ?_
    obtain ⟨g, hg⟩ := hm₂.2.2
    refine ⟨g, mem_coveringRegion_iff.mpr ⟨(mem_coveringRegion_iff.mp hg).1, ?_⟩⟩
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
    exact (mem_coveringRegion_iff.mp hg).2 _
      (mem_boundaryArc_iff.mpr ⟨t, ⟨ht.1, le_trans ht.2 h⟩, rfl⟩)

theorem farthestCCWParam_add_period {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p : ℝ) :
    farthestCCWParam poly (p + (n : ℝ)) = farthestCCWParam poly p + (n : ℝ) := by
  have hm1 := farthestCCWParam_mem hs p
  have hm2 := farthestCCWParam_mem hs (p + (n : ℝ))
  apply le_antisymm
  · have hsub : farthestCCWParam poly (p + (n : ℝ)) - (n : ℝ) ≤ farthestCCWParam poly p := by
      refine farthestCCWParam_ge_of_nonempty (by linarith [hm2.1]) (by linarith [hm2.2.1]) ?_
      have heq := boundaryArc_add_period poly p (farthestCCWParam poly (p + (n : ℝ)) - (n : ℝ))
      rw [sub_add_cancel] at heq
      rw [← heq]; exact hm2.2.2
    linarith
  · refine farthestCCWParam_ge_of_nonempty (by linarith [hm1.1]) (by linarith [hm1.2.1]) ?_
    rw [boundaryArc_add_period]
    exact hm1.2.2

theorem farthestCWParam_add_period {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p : ℝ) :
    farthestCWParam poly (p + (n : ℝ)) = farthestCWParam poly p + (n : ℝ) := by
  have hm1 := farthestCWParam_mem hs p
  have hm2 := farthestCWParam_mem hs (p + (n : ℝ))
  apply le_antisymm
  · refine farthestCWParam_le_of_nonempty (by linarith [hm1.1]) (by linarith [hm1.2.1]) ?_
    rw [boundaryArc_add_period]
    exact hm1.2.2
  · have hsub : farthestCWParam poly p ≤ farthestCWParam poly (p + (n : ℝ)) - (n : ℝ) := by
      refine farthestCWParam_le_of_nonempty (by linarith [hm2.1]) (by linarith [hm2.2.1]) ?_
      have heq := boundaryArc_add_period poly (farthestCWParam poly (p + (n : ℝ)) - (n : ℝ)) p
      rw [sub_add_cancel] at heq
      rw [← heq]; exact hm2.2.2
    linarith

theorem farthestCCWParam_eq_add_iff_isStarShaped {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p : ℝ) :
    farthestCCWParam poly p = p + (n : ℝ) ↔ IsStarShaped poly := by
  rw [isStarShaped_iff_sees_boundary hs]
  constructor
  · intro heq
    obtain ⟨g, hg⟩ := (farthestCCWParam_mem hs p).2.2
    rw [heq, boundaryArc_full_eq_boundary] at hg
    exact ⟨g, mem_coveringRegion_iff.mp hg⟩
  · rintro ⟨g, hgP, hbd⟩
    apply le_antisymm (farthestCCWParam_mem hs p).2.1
    refine farthestCCWParam_ge_of_nonempty
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl ?_
    rw [boundaryArc_full_eq_boundary]
    exact ⟨g, mem_coveringRegion_iff.mpr ⟨hgP, hbd⟩⟩

theorem farthestCWParam_eq_sub_iff_isStarShaped {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p : ℝ) :
    farthestCWParam poly p = p - (n : ℝ) ↔ IsStarShaped poly := by
  rw [isStarShaped_iff_sees_boundary hs]
  constructor
  · intro heq
    obtain ⟨g, hg⟩ := (farthestCWParam_mem hs p).2.2
    have hfull : boundaryArc poly (p - (n : ℝ)) p = poly.boundary ℝ := by
      have := boundaryArc_full_eq_boundary poly (p - (n : ℝ))
      rwa [sub_add_cancel] at this
    rw [heq, hfull] at hg
    exact ⟨g, mem_coveringRegion_iff.mp hg⟩
  · rintro ⟨g, hgP, hbd⟩
    apply le_antisymm _ (farthestCWParam_mem hs p).1
    refine farthestCWParam_le_of_nonempty le_rfl
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) ?_
    have hfull : boundaryArc poly (p - (n : ℝ)) p = poly.boundary ℝ := by
      have := boundaryArc_full_eq_boundary poly (p - (n : ℝ))
      rwa [sub_add_cancel] at this
    rw [hfull]
    exact ⟨g, mem_coveringRegion_iff.mpr ⟨hgP, hbd⟩⟩

theorem farthestCCWParam_gt {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (p : ℝ) :
    p < farthestCCWParam poly p := by
  set k : ℤ := ⌊p⌋
  have hlt : p < (k : ℝ) + 1 := Int.lt_floor_add_one p
  have hle : (k : ℝ) ≤ p := Int.floor_le p
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hspan : (k : ℝ) + 1 ≤ p + (n : ℝ) := by linarith
  have hcov : poly.boundaryParam p ∈ coveringRegion poly (boundaryArc poly p ((k : ℝ) + 1)) := by
    set e : Fin n := (ZMod.finEquiv n).symm k
    have hseg : ∀ u ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        poly.boundaryParam u ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun u hu => by
      rw [poly.boundaryParam_eq_edgePath k hu]
      have hl : poly.edgePath ℝ e (u - (k : ℝ)) =
          (1 - (u - (k : ℝ))) • poly e + (u - (k : ℝ)) • poly (nextVertex e) :=
        AffineMap.lineMap_apply_module _ _ _
      rw [hl]
      exact ⟨1 - (u - (k : ℝ)), u - (k : ℝ), by linarith [hu.2], by linarith [hu.1], by ring, rfl⟩
    have hsub_edge : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly := by
      refine Subset.trans ?_ (edgeSet_subset_polyRegion poly e)
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
      have hl : poly.edgePath ℝ e b = (1 - b) • poly e + b • poly (nextVertex e) :=
        AffineMap.lineMap_apply_module _ _ _
      rw [hl]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
    refine mem_coveringRegion_iff.mpr
      ⟨boundary_subset_polyRegion poly (poly.boundaryParam_mem_boundary p), ?_⟩
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
    exact sees_iff.mpr (((convex_segment (poly e) (poly (nextVertex e))).segment_subset
      (hseg p ⟨hle, hlt.le⟩) (hseg t ⟨le_trans hle ht.1, ht.2⟩)).trans hsub_edge)
  exact lt_of_lt_of_le hlt (farthestCCWParam_ge_of_nonempty hlt.le hspan ⟨_, hcov⟩)

theorem farthestCWParam_lt {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (p : ℝ) :
    farthestCWParam poly p < p := by
  set k : ℤ := ⌈p⌉ - 1
  have hlt : (k : ℝ) < p := by
    dsimp only [k]; push_cast; linarith [Int.ceil_lt_add_one p]
  have hle : p ≤ (k : ℝ) + 1 := by
    dsimp only [k]; push_cast; linarith [Int.le_ceil p]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hspan : p - (n : ℝ) ≤ (k : ℝ) := by linarith
  have hcov : poly.boundaryParam p ∈ coveringRegion poly (boundaryArc poly (k : ℝ) p) := by
    set e : Fin n := (ZMod.finEquiv n).symm k
    have hseg : ∀ u ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        poly.boundaryParam u ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun u hu => by
      rw [poly.boundaryParam_eq_edgePath k hu]
      have hl : poly.edgePath ℝ e (u - (k : ℝ)) =
          (1 - (u - (k : ℝ))) • poly e + (u - (k : ℝ)) • poly (nextVertex e) :=
        AffineMap.lineMap_apply_module _ _ _
      rw [hl]
      exact ⟨1 - (u - (k : ℝ)), u - (k : ℝ), by linarith [hu.2], by linarith [hu.1], by ring, rfl⟩
    have hsub_edge : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly := by
      refine Subset.trans ?_ (edgeSet_subset_polyRegion poly e)
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
      have hl : poly.edgePath ℝ e b = (1 - b) • poly e + b • poly (nextVertex e) :=
        AffineMap.lineMap_apply_module _ _ _
      rw [hl]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
    refine mem_coveringRegion_iff.mpr
      ⟨boundary_subset_polyRegion poly (poly.boundaryParam_mem_boundary p), ?_⟩
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
    exact sees_iff.mpr (((convex_segment (poly e) (poly (nextVertex e))).segment_subset
      (hseg p ⟨hlt.le, hle⟩) (hseg t ⟨ht.1, le_trans ht.2 hle⟩)).trans hsub_edge)
  exact lt_of_le_of_lt (farthestCWParam_le_of_nonempty hspan hlt.le ⟨_, hcov⟩) hlt

/-! ### Local non-reflex vertex cones and Lemma 4 (`on-ray-lemma`) -/

/-- **Local cone at a non-reflex vertex**: if `v : Fin n` is not a reflex vertex of a simple CCW
polygon `poly` (`0 ≤ orient (poly (prevVertex v)) (poly v) (poly (nextVertex v))`), then in a
sufficiently small ball around `poly v`, every point strictly on the right side of either incident
edge lies outside `polyRegion poly`. -/
theorem exists_ball_nonReflex_vertex_cone {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (v : Fin n)
    (hnonref : ¬ IsReflexVertex poly v) :
    ∃ r > 0,
      ∀ z ∈ Metric.ball (poly v) r,
        (cross (poly v - poly (prevVertex v)) (z - poly v) < 0 ∨
          cross (poly (nextVertex v) - poly v) (z - poly v) < 0) →
        z ∉ polyRegion poly := by
  set d₁ := poly v - poly (prevVertex v)
  set d₂ := poly (nextVertex v) - poly v
  have hd₁₂ : 0 ≤ cross d₁ d₂ := by
    simpa [isReflexVertex_iff, d₁, d₂] using hnonref
  have hd₁_ne : d₁ ≠ 0 := by
    have hnd : poly (prevVertex v) ≠ poly (finRotate n (prevVertex v)) :=
      hs.hasNondegenerateEdges (prevVertex v)
    have hrv : finRotate n (prevVertex v) = v := (finRotate n).apply_symm_apply v
    rw [hrv] at hnd
    exact sub_ne_zero.mpr hnd.symm
  have hd₂_ne : d₂ ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges v).symm
  -- Find a ball around `poly v` disjoint from every edge other than `prevVertex v` and `v`.
  let K : Set ℂ := ⋃ (j : Fin n) (_ : j ≠ prevVertex v ∧ j ≠ v), poly.edgeSet ℝ j
  have hK_closed : IsClosed K :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => by
      rw [Polygon.edgeSet_eq_image_edgePath]
      have hcont : Continuous (poly.edgePath ℝ j) := by
        have : (poly.edgePath ℝ j : ℝ → ℂ) =
            fun s => (1 - s) • poly j + s • poly (finRotate n j) :=
          funext fun s => AffineMap.lineMap_apply_module _ _ s
        rw [this]; fun_prop
      exact (isCompact_Icc.image hcont).isClosed
  have hv_notK : poly v ∉ K := by
    simp only [K, mem_iUnion]; rintro ⟨j, ⟨hj1, hj2⟩, hmem⟩
    have hrot : v ≠ finRotate n j := fun heq => hj1 (by
      have := congrArg (finRotate n).symm heq.symm
      simpa [prevVertex_eq_finRotate_symm] using this)
    exact hs.apply_notMem_edgeSet hj2.symm hrot hmem
  obtain ⟨r₀, hr₀, hball_r₀⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl _ hv_notK
  set r := min r₀ (min (‖d₁‖ / 2) (‖d₂‖ / 2))
  have hr : 0 < r :=
    lt_min hr₀ (lt_min (div_pos (norm_pos_iff.mpr hd₁_ne) two_pos)
      (div_pos (norm_pos_iff.mpr hd₂_ne) two_pos))
  refine ⟨r, hr, fun z hz hneg => ?_⟩
  have hconv_half : ∀ d : ℂ, Convex ℝ {w : ℂ | cross d (w - poly v) < 0} := fun d x hx y hy a b
      ha hb hab => by
    have hlin : a • x + b • y - poly v = a • (x - poly v) + b • (y - poly v) := by
      have : a • x + b • y - poly v = a • x + b • y - (a + b) • poly v := by rw [hab, one_smul]
      rw [this]; module
    rw [mem_ofPred_eq, hlin, cross_add_right, cross_smul_right, cross_smul_right]
    rcases eq_or_lt_of_le ha with rfl | hap
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hy
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hap hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
  -- Helper: any point in `ball (poly v) r` on edge `prevVertex v` or `v` has `cross d₁ ≥ 0` and
  -- `cross d₂ ≥ 0`.
  have hbd_nn : ∀ w ∈ Metric.ball (poly v) r, w ∈ poly.boundary ℝ →
      0 ≤ cross d₁ (w - poly v) ∧ 0 ≤ cross d₂ (w - poly v) := by
    intro w hw hbd
    obtain ⟨j, hj⟩ := mem_iUnion.mp hbd
    have hj_inc : j = prevVertex v ∨ j = v := by
      by_contra hnot; push Not at hnot
      exact hball_r₀ (Metric.ball_subset_ball (min_le_left _ _) hw)
        (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hnot, hj⟩⟩)
    rw [Polygon.edgeSet_eq_image_edgePath] at hj
    obtain ⟨s, hsI, rfl⟩ := hj
    have hl : poly.edgePath ℝ j s = (1 - s) • poly j + s • poly (nextVertex j) :=
      AffineMap.lineMap_apply_module _ _ _
    rw [hl]
    rcases hj_inc with hj_eq | hj_eq
    · rw [hj_eq, nextVertex_prevVertex]
      have hsub : (1 - s) • poly (prevVertex v) + s • poly v - poly v = -(1 - s) • d₁ := by
        dsimp only [d₁]; module
      rw [hsub, cross_smul_right, cross_self, mul_zero, cross_smul_right, cross_antisymm d₂ d₁]
      exact ⟨le_rfl, by nlinarith [hsI.2]⟩
    · rw [hj_eq]
      have hsub : (1 - s) • poly v + s • poly (nextVertex v) - poly v = s • d₂ := by
        dsimp only [d₂]; module
      rw [hsub, cross_smul_right, cross_smul_right, cross_self, mul_zero]
      exact ⟨mul_nonneg hsI.1 hd₁₂, le_rfl⟩
  rcases hneg with hneg₁ | hneg₂
  · let R₁ := Metric.ball (poly v) r ∩ {w | cross d₁ (w - poly v) < 0}
    have hR₁_disj : Disjoint R₁ (poly.boundary ℝ) := Set.disjoint_left.mpr fun w hw hbd =>
      not_lt.mpr (hbd_nn w hw.1 hbd).1 hw.2
    have hR₁_conn : IsPreconnected R₁ :=
      ((convex_ball (poly v) r).inter (hconv_half d₁)).isPreconnected
    -- Find a point of `R₁ ∩ (polyRegion poly)ᶜ` using `exists_ball_edge_halfdisks` on `prevVertex
    -- v`.
    set s₀ : ℝ := 1 - r / (4 * ‖d₁‖)
    have hdiv_lt : r / (4 * ‖d₁‖) < 1 / 4 := by
      have hrle : r ≤ ‖d₁‖ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hnp : 0 < ‖d₁‖ := norm_pos_iff.mpr hd₁_ne
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hdiv_pos : 0 < r / (4 * ‖d₁‖) :=
      div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hd₁_ne))
    have hs₀_Ioo : s₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp only [s₀]; linarith, by dsimp only [s₀]; linarith⟩
    have htIoo : ((prevVertex v).val : ℝ) + s₀ ∈
        Ioo ((prevVertex v).val : ℝ) (((prevVertex v).val : ℝ) + 1) :=
      ⟨by linarith [hs₀_Ioo.1], by linarith [hs₀_Ioo.2]⟩
    obtain ⟨ρ, hρ, _, hright⟩ := exists_ball_edge_halfdisks hs hccw (prevVertex v) htIoo
    have hbp : poly.boundaryParam (((prevVertex v).val : ℝ) + s₀) =
        poly v - (r / (4 * ‖d₁‖)) • d₁ := by
      rw [poly.boundaryParam_natCast_add (prevVertex v) (Ioo_subset_Icc_self hs₀_Ioo)]
      have hl : poly.edgePath ℝ (prevVertex v) s₀ =
          (1 - s₀) • poly (prevVertex v) + s₀ • poly (nextVertex (prevVertex v)) :=
        AffineMap.lineMap_apply_module _ _ _
      rw [hl, nextVertex_prevVertex]; dsimp only [s₀, d₁]; module
    rw [hbp] at hright
    set x₀ := poly v - (r / (4 * ‖d₁‖)) • d₁
    set δ := min (ρ / (2 * ‖d₁‖)) (r / (4 * ‖d₁‖))
    have hδ : 0 < δ := lt_min (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd₁_ne)))
      (div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hd₁_ne)))
    set w₀ := x₀ + δ • (-(Complex.I * d₁))
    have hw₀_ball_x₀ : w₀ ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w₀ - x₀ = δ • (-(Complex.I * d₁)) := by dsimp only [w₀]; module
      rw [hsub, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Real.norm_eq_abs, abs_of_pos hδ]
      have h1 : δ ≤ ρ / (2 * ‖d₁‖) := min_le_left _ _
      have hnp : 0 < ‖d₁‖ := norm_pos_iff.mpr hd₁_ne
      have hmul : ρ / (2 * ‖d₁‖) * ‖d₁‖ = ρ / 2 := by field_simp [hnp.ne']
      have h2 := (mul_le_mul_of_nonneg_right h1 hnp.le).trans hmul.le
      linarith
    have hw₀_neg : cross d₁ (w₀ - poly v) < 0 := by
      have hsub : w₀ - poly v = -(r / (4 * ‖d₁‖)) • d₁ + (-δ) • (Complex.I * d₁) := by
        dsimp only [w₀, x₀]; module
      rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add,
        cross_smul_right, cross_I_mul_right]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (Complex.normSq_pos.mpr hd₁_ne)
    have hw₀_out : w₀ ∉ polyRegion poly := by
      refine hright ⟨hw₀_ball_x₀, ?_⟩
      have hsub : w₀ - poly (prevVertex v) = (w₀ - poly v) + d₁ := by dsimp only [d₁]; abel
      rw [nextVertex_prevVertex]
      change cross d₁ (w₀ - poly (prevVertex v)) < 0
      rw [hsub, cross_add_right, cross_self, add_zero]
      exact hw₀_neg
    have hw₀_ball_v : w₀ ∈ Metric.ball (poly v) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w₀ - poly v = (-(r / (4 * ‖d₁‖)) • d₁) + (δ • (-(Complex.I * d₁))) := by
        dsimp only [w₀, x₀]; module
      rw [hsub]
      have htri := norm_add_le (-(r / (4 * ‖d₁‖)) • d₁) (δ • (-(Complex.I * d₁)))
      have hnp : 0 < ‖d₁‖ := norm_pos_iff.mpr hd₁_ne
      have hnorm1 : ‖-(r / (4 * ‖d₁‖)) • d₁‖ = r / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos hr (mul_pos (by norm_num) hnp))]
        field_simp [hnp.ne']
      have hnorm2 : ‖δ • (-(Complex.I * d₁))‖ ≤ r / 4 := by
        rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
          Real.norm_eq_abs, abs_of_pos hδ]
        have h1 : δ ≤ r / (4 * ‖d₁‖) := min_le_right _ _
        have hmul : r / (4 * ‖d₁‖) * ‖d₁‖ = r / 4 := by field_simp [hnp.ne']
        exact (mul_le_mul_of_nonneg_right h1 hnp.le).trans hmul.le
      linarith
    intro hzP
    have hsub := hR₁_conn.subset_filledHull hR₁_disj ⟨z, ⟨hz, hneg₁⟩, by rwa [← polyRegion_eq]⟩
    exact hw₀_out (by rw [polyRegion_eq]; exact hsub ⟨hw₀_ball_v, hw₀_neg⟩)
  · let R₂ := Metric.ball (poly v) r ∩ {w | cross d₂ (w - poly v) < 0}
    have hR₂_disj : Disjoint R₂ (poly.boundary ℝ) := Set.disjoint_left.mpr fun w hw hbd =>
      not_lt.mpr (hbd_nn w hw.1 hbd).2 hw.2
    have hR₂_conn : IsPreconnected R₂ :=
      ((convex_ball (poly v) r).inter (hconv_half d₂)).isPreconnected
    set s₀ : ℝ := r / (4 * ‖d₂‖)
    have hdiv_lt : s₀ < 1 / 4 := by
      have hrle : r ≤ ‖d₂‖ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hnp : 0 < ‖d₂‖ := norm_pos_iff.mpr hd₂_ne
      dsimp only [s₀]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hs₀_pos : 0 < s₀ := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hd₂_ne))
    have htIoo : (v.val : ℝ) + s₀ ∈ Ioo (v.val : ℝ) ((v.val : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨ρ, hρ, _, hright⟩ := exists_ball_edge_halfdisks hs hccw v htIoo
    have hbp : poly.boundaryParam ((v.val : ℝ) + s₀) = poly v + s₀ • d₂ := by
      rw [poly.boundaryParam_natCast_add v ⟨hs₀_pos.le, by linarith⟩]
      have hl : poly.edgePath ℝ v s₀ = (1 - s₀) • poly v + s₀ • poly (nextVertex v) :=
        AffineMap.lineMap_apply_module _ _ _
      rw [hl]; dsimp only [d₂]; module
    rw [hbp] at hright
    set x₀ := poly v + s₀ • d₂
    set δ := min (ρ / (2 * ‖d₂‖)) (r / (4 * ‖d₂‖))
    have hδ : 0 < δ := lt_min (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd₂_ne)))
      (div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hd₂_ne)))
    set w₀ := x₀ + δ • (-(Complex.I * d₂))
    have hw₀_ball_x₀ : w₀ ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w₀ - x₀ = δ • (-(Complex.I * d₂)) := by dsimp only [w₀]; module
      rw [hsub, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Real.norm_eq_abs, abs_of_pos hδ]
      have h1 : δ ≤ ρ / (2 * ‖d₂‖) := min_le_left _ _
      have hnp : 0 < ‖d₂‖ := norm_pos_iff.mpr hd₂_ne
      have hmul : ρ / (2 * ‖d₂‖) * ‖d₂‖ = ρ / 2 := by field_simp [hnp.ne']
      have h2 := (mul_le_mul_of_nonneg_right h1 hnp.le).trans hmul.le
      linarith
    have hw₀_neg : cross d₂ (w₀ - poly v) < 0 := by
      have hsub : w₀ - poly v = s₀ • d₂ + (-δ) • (Complex.I * d₂) := by
        dsimp only [w₀, x₀]; module
      rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add,
        cross_smul_right, cross_I_mul_right]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (Complex.normSq_pos.mpr hd₂_ne)
    have hw₀_out : w₀ ∉ polyRegion poly := hright ⟨hw₀_ball_x₀, hw₀_neg⟩
    have hw₀_ball_v : w₀ ∈ Metric.ball (poly v) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w₀ - poly v = (s₀ • d₂) + (δ • (-(Complex.I * d₂))) := by
        dsimp only [w₀, x₀]; module
      rw [hsub]
      have htri := norm_add_le (s₀ • d₂) (δ • (-(Complex.I * d₂)))
      have hnp : 0 < ‖d₂‖ := norm_pos_iff.mpr hd₂_ne
      have hnorm1 : ‖s₀ • d₂‖ = r / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₀_pos]
        dsimp only [s₀]; field_simp [hnp.ne']
      have hnorm2 : ‖δ • (-(Complex.I * d₂))‖ ≤ r / 4 := by
        rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
          Real.norm_eq_abs, abs_of_pos hδ]
        have h1 : δ ≤ r / (4 * ‖d₂‖) := min_le_right _ _
        have hmul : r / (4 * ‖d₂‖) * ‖d₂‖ = r / 4 := by field_simp [hnp.ne']
        exact (mul_le_mul_of_nonneg_right h1 hnp.le).trans hmul.le
      linarith
    intro hzP
    have hsub := hR₂_conn.subset_filledHull hR₂_disj ⟨z, ⟨hz, hneg₂⟩, by rwa [← polyRegion_eq]⟩
    exact hw₀_out (by rw [polyRegion_eq]; exact hsub ⟨hw₀_ball_v, hw₀_neg⟩)

/-- A non-reflex vertex `poly v` lies on `openSegment ℝ a b` for a visible pair `Sees poly a b`
only when both edges incident to `v` are collinear with `a` and `b`. -/
theorem nonReflex_notMem_openSegment_sees_unless_collinear {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {a b : ℂ} (hab : Sees poly a b) (v : Fin n) (hnonref : ¬ IsReflexVertex poly v)
    (hv : poly v ∈ openSegment ℝ a b) :
    orient a b (poly (prevVertex v)) = 0 ∧ orient a b (poly (nextVertex v)) = 0 := by
  obtain ⟨r, hr, hcone⟩ := exists_ball_nonReflex_vertex_cone hs hccw v hnonref
  obtain ⟨α, β, hα, hβ, hαβ, hv_eq⟩ := hv
  by_cases hab_eq : a = b
  · subst hab_eq; simp [orient_eq_cross]
  have hba_ne' : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab_eq)
  have hnorm_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hba_ne'
  set τ := min (min α β / 2) (r / (2 * ‖b - a‖))
  have hτ : 0 < τ := lt_min (by positivity) (div_pos hr (mul_pos two_pos hnorm_pos))
  have hstep_pos : poly v + τ • (b - a) ∈ polyRegion poly := by
    refine hab.segment_subset ⟨α - τ, β + τ, ?_, ?_, by linarith [hαβ], ?_⟩
    · have : τ ≤ α / 2 :=
        le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      linarith
    · linarith
    · rw [← hv_eq]; module
  have hstep_neg : poly v - τ • (b - a) ∈ polyRegion poly := by
    refine hab.segment_subset ⟨α + τ, β - τ, ?_, ?_, by linarith [hαβ], ?_⟩
    · linarith
    · have : τ ≤ β / 2 :=
        le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      linarith
    · rw [← hv_eq]; module
  have hball_pos : poly v + τ • (b - a) ∈ Metric.ball (poly v) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hτ]
    have h1 : τ ≤ r / (2 * ‖b - a‖) := min_le_right _ _
    have hmul : r / (2 * ‖b - a‖) * ‖b - a‖ = r / 2 := by field_simp [hnorm_pos.ne']
    have h2 := (mul_le_mul_of_nonneg_right h1 hnorm_pos.le).trans hmul.le
    linarith
  have hball_neg : poly v - τ • (b - a) ∈ Metric.ball (poly v) r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hτ]
    have h1 : τ ≤ r / (2 * ‖b - a‖) := min_le_right _ _
    have hmul : r / (2 * ‖b - a‖) * ‖b - a‖ = r / 2 := by field_simp [hnorm_pos.ne']
    have h2 := (mul_le_mul_of_nonneg_right h1 hnorm_pos.le).trans hmul.le
    linarith
  have hnn1 : 0 ≤ cross (poly v - poly (prevVertex v)) (b - a) := by
    by_contra hlt; push Not at hlt
    refine hcone _ hball_pos (Or.inl ?_) hstep_pos
    rw [add_sub_cancel_left, cross_smul_right]; exact mul_neg_of_pos_of_neg hτ hlt
  have hnp1 : cross (poly v - poly (prevVertex v)) (b - a) ≤ 0 := by
    by_contra hgt; push Not at hgt
    refine hcone _ hball_neg (Or.inl ?_) hstep_neg
    have hsub : poly v - τ • (b - a) - poly v = (-τ) • (b - a) := by module
    rw [hsub, cross_smul_right]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hτ) hgt
  have hnn2 : 0 ≤ cross (poly (nextVertex v) - poly v) (b - a) := by
    by_contra hlt; push Not at hlt
    refine hcone _ hball_pos (Or.inr ?_) hstep_pos
    rw [add_sub_cancel_left, cross_smul_right]; exact mul_neg_of_pos_of_neg hτ hlt
  have hnp2 : cross (poly (nextVertex v) - poly v) (b - a) ≤ 0 := by
    by_contra hgt; push Not at hgt
    refine hcone _ hball_neg (Or.inr ?_) hstep_neg
    have hsub : poly v - τ • (b - a) - poly v = (-τ) • (b - a) := by module
    rw [hsub, cross_smul_right]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hτ) hgt
  have hz1 : cross (poly v - poly (prevVertex v)) (b - a) = 0 := le_antisymm hnp1 hnn1
  have hz2 : cross (poly (nextVertex v) - poly v) (b - a) = 0 := le_antisymm hnp2 hnn2
  have hva : poly v - a = β • (b - a) := by
    rw [← hv_eq]
    have hα1 : α = 1 - β := by linarith
    rw [hα1]; module
  constructor
  · simp only [orient_eq_cross]
    have hsub : poly (prevVertex v) - a = (poly v - a) - (poly v - poly (prevVertex v)) := by abel
    rw [hsub, cross_sub_right, hva, cross_smul_right, cross_self, mul_zero, zero_sub,
      cross_antisymm (b - a), hz1, neg_zero, neg_zero]
  · simp only [orient_eq_cross]
    have hsub : poly (nextVertex v) - a = (poly v - a) + (poly (nextVertex v) - poly v) := by abel
    rw [hsub, cross_add_right, hva, cross_smul_right, cross_self, mul_zero, zero_add,
      cross_antisymm (b - a), hz2, neg_zero]

end Papers.arxiv_2412_15053
