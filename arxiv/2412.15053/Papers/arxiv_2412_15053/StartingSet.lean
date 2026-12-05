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
public import Papers.arxiv_2412_15053.GreedyAlgorithm
public import Mathlib.Data.Set.Card
import Papers.arxiv_2412_15053.PlanarGeometry
import Papers.arxiv_2412_15053.BoundaryRays
import Papers.arxiv_2412_15053.CyclicGuardings
import Papers.arxiv_2412_15053.AngleOptimization
import Papers.arxiv_2412_15053.ChordTopology
import Papers.arxiv_2412_15053.GuardSliding
import Papers.arxiv_2412_15053.StructuralTheorem
import Mathlib.Tactic

/-!
# Candidate Guard Set `Q`, Starting Set `S`, and Polynomial Cardinality Bounds

This module connects Lemma 6 (`structural_thr`), Observation 2 (`endpoint_obs`), Lemma 4
(`on_ray_lemma`), and Corollary 1 (`optimal_cor`) to establish the geometric correctness and
polynomial cardinality bounds of the candidate sets `Q` and `S` from Section 5 of
*Contiguous Boundary Guarding* (`arXiv:2412.15053`, `main.tex:408-433`):

## Main results

* `maximal_guard_firstEndpoint_mem_potentialFirstEndpoints`: for any non-star-shaped simple CCW
  polygon and maximal contiguous guard `g`, `g.firstEndpoint ∈ potentialFirstEndpoints poly g.pos`.
* `exists_startingSetS_optimal_greedy`: for every non-star-shaped simple CCW polygon, some
  parameter `t₀ ∈ [0, n)` with `poly.boundaryParam t₀ ∈ startingSetS poly` makes the greedy
  algorithm return an optimal guarding (`greedyGuardCount poly t₀ = optGuardNumber poly`).
* `candidateSetQ_finite_card_bound`: `(candidateSetQ poly).Finite` and
  `(candidateSetQ poly).ncard ≤ 17 * n ^ 4`.
* `startingSetS_finite_card_bound`: `(startingSetS poly).Finite` and
  `(startingSetS poly).ncard ≤ 34 * n ^ 5`.
* `candidateSetQ_subset_vertexLineInters` and `potentialFirstEndpoints_subset_lineInters`:
  line-intersection characterizations showing that every point of `Q` and `S` is either a polygon
  vertex or a non-parallel intersection of vertex-pair / guard-vertex lines.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Metric TauCeti

/-! ### Ray-Extent and Flat-Vertex Helpers -/

private theorem rayExtent_bddAbove {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p : ℂ) {d : ℂ} (hd : d ≠ 0) :
    BddAbove {t : ℝ | 0 ≤ t ∧ Sees poly p (p + t • d)} := by
  have hbdd : Bornology.IsBounded (polyRegion poly) := by
    rw [polyRegion_eq]
    exact TauCeti.isBounded_filledHull.mpr hs.isJordanCurve_boundary.isCompact.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall p
  refine ⟨R / ‖d‖, fun t ht => ?_⟩
  have hmem : p + t • d ∈ polyRegion poly := sees_iff.mp ht.2 (right_mem_segment ℝ _ _)
  have hdist : dist (p + t • d) p ≤ R := mem_closedBall.mp (hR hmem)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hdist
  exact (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr hdist

private theorem sees_rayExtent_of_mem {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {p d : ℂ} (hp : p ∈ polyRegion poly) (hd : d ≠ 0) :
    0 ≤ rayExtent poly p d ∧ Sees poly p (p + rayExtent poly p d • d) := by
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ Sees poly p (p + t • d)}
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, by
    rw [zero_smul, add_zero, sees_iff, segment_same]; exact singleton_subset_iff.mpr hp⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove S := rayExtent_bddAbove hs p hd
  have hge : 0 ≤ rayExtent poly p d := by rw [rayExtent_eq]; exact le_csSup hbdd h0
  have hcl : rayExtent poly p d ∈ closure S := by
    rw [rayExtent_eq]; exact csSup_mem_closure hne hbdd
  have hvis_cl : IsClosed {t : ℝ | Sees poly p (p + t • d)} := by
    have heq : {t : ℝ | Sees poly p (p + t • d)} =
        (fun t : ℝ => p + t • d) ⁻¹' visibilityRegion poly p := by
      ext t; simp [mem_visibilityRegion_iff]
    rw [heq]
    exact (isClosed_visibilityRegion hs p).preimage (by fun_prop)
  exact ⟨hge, hvis_cl.closure_subset_iff.mpr
    (show S ⊆ {t : ℝ | Sees poly p (p + t • d)} from fun t ht => ht.2) hcl⟩

private theorem rayExtent_mem_boundary {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {p d : ℂ} (hp : p ∈ polyRegion poly) (hd : d ≠ 0) :
    p + rayExtent poly p d • d ∈ poly.boundary ℝ := by
  obtain ⟨hge, hsees⟩ := sees_rayExtent_of_mem hs hp hd
  set q := p + rayExtent poly p d • d
  have hqP : q ∈ polyRegion poly := sees_iff.mp hsees (right_mem_segment ℝ _ _)
  by_contra hnotbd
  have hq_int : q ∈ polyInterior poly := by
    rw [polyInterior_eq_sdiff hs]; exact ⟨hqP, hnotbd⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_polyInterior poly) q hq_int
  set ε := r / (2 * ‖d‖)
  have hε_pos : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hd))
  have hsees_ext : Sees poly p (p + (rayExtent poly p d + ε) • d) := by
    refine sees_iff.mpr fun z hz => ?_
    rw [segment_eq_image'] at hz
    obtain ⟨s, hsI, rfl⟩ := hz
    set u := s * (rayExtent poly p d + ε)
    have hu_eq : p + s • (p + (rayExtent poly p d + ε) • d - p) = p + u • d := by
      dsimp only [u]; module
    dsimp only; rw [hu_eq]
    rcases le_or_gt u (rayExtent poly p d) with hle | hgt
    · rcases eq_or_lt_of_le hge with h0 | hpos
      · have hu0 : u = 0 := le_antisymm (by linarith) (mul_nonneg hsI.1 (by linarith))
        rw [hu0, zero_smul, add_zero]; exact hp
      · refine sees_iff.mp hsees ⟨1 - u / rayExtent poly p d, u / rayExtent poly p d,
          by rw [sub_nonneg, div_le_one hpos]; exact hle,
          div_nonneg (mul_nonneg hsI.1 (by linarith)) hpos.le, by ring, ?_⟩
        have hsc : (u / rayExtent poly p d) * rayExtent poly p d = u :=
          div_mul_cancel₀ u hpos.ne'
        have h1 : (1 - u / rayExtent poly p d) • p +
            (u / rayExtent poly p d) • (p + rayExtent poly p d • d) =
            p + ((u / rayExtent poly p d) * rayExtent poly p d) • d := by module
        rw [h1, hsc]
    · apply polyInterior_subset_polyRegion poly
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p + u • d - q = (u - rayExtent poly p d) • d := by dsimp only [q]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hu_le : u - rayExtent poly p d ≤ ε := by
        have : u ≤ rayExtent poly p d + ε :=
          mul_le_of_le_one_left (by linarith) hsI.2
        linarith
      have hmul := mul_le_mul_of_nonneg_right hu_le (norm_nonneg d)
      have hEq : ε * ‖d‖ = r / 2 := by dsimp only [ε]; field_simp [(norm_pos_iff.mpr hd).ne']
      linarith
  have hle := le_csSup (rayExtent_bddAbove hs p hd)
    (show rayExtent poly p d + ε ∈ {t : ℝ | 0 ≤ t ∧ Sees poly p (p + t • d)} from
      ⟨by linarith, hsees_ext⟩)
  rw [← rayExtent_eq] at hle
  linarith

private theorem rayExtent_not_open_edge_of_collinear {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {p d : ℂ} (hp : p ∈ polyRegion poly) (hd : d ≠ 0)
    (e : Fin n) (hpar : cross d (poly (nextVertex e) - poly e) = 0)
    (hmem : p + rayExtent poly p d • d ∈ poly.edgeSet ℝ e) :
    p + rayExtent poly p d • d = poly e ∨ p + rayExtent poly p d • d = poly (nextVertex e) := by
  obtain ⟨hge, hsees⟩ := sees_rayExtent_of_mem hs hp hd
  set q := p + rayExtent poly p d • d
  set de := poly (nextVertex e) - poly e
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  rw [Polygon.edgeSet_eq_image_edgePath] at hmem
  obtain ⟨s, hsI, hs_eq⟩ := hmem
  rcases eq_or_lt_of_le hsI.1 with rfl | hs_pos
  · left; rw [← hs_eq]; simp [Polygon.edgePath]
  rcases eq_or_lt_of_le hsI.2 with rfl | hs_lt1
  · right
    have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (1 : ℝ)
    change poly.edgePath ℝ e 1 = _ at hl
    rw [← hs_eq, hl]; simp
  -- Otherwise `s ∈ (0, 1)`, so extending along `+d` stays on `edge e`, contradicting `sSup`.
  exfalso
  obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hde_ne
    (by rw [cross_antisymm, hpar, neg_zero])
  have hlam_ne : lam ≠ 0 := fun h0 => hd (by rw [hlam, h0, zero_smul])
  set ε := min (s / (2 * |lam|)) ((1 - s) / (2 * |lam|))
  have hε_pos : 0 < ε := lt_min
    (div_pos hs_pos (mul_pos two_pos (abs_pos.mpr hlam_ne)))
    (div_pos (by linarith) (mul_pos two_pos (abs_pos.mpr hlam_ne)))
  have hstep_edge : ∀ δ ∈ Icc (0 : ℝ) ε, q + δ • d ∈ poly.edgeSet ℝ e := fun δ hδ => by
    rw [Polygon.edgeSet_eq_image_edgePath]
    have hbd1 : |δ * lam| ≤ min (s / 2) ((1 - s) / 2) := by
      rw [abs_mul, abs_of_nonneg hδ.1]
      refine le_min ?_ ?_
      · have hle : δ ≤ s / (2 * |lam|) := le_trans hδ.2 (min_le_left _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
        have hEq : s / (2 * |lam|) * |lam| = s / 2 := by
          field_simp [(abs_pos.mpr hlam_ne).ne']
        linarith
      · have hle : δ ≤ (1 - s) / (2 * |lam|) := le_trans hδ.2 (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
        have hEq : (1 - s) / (2 * |lam|) * |lam| = (1 - s) / 2 := by
          field_simp [(abs_pos.mpr hlam_ne).ne']
        linarith
    have habs := abs_le.mp hbd1
    refine ⟨s + δ * lam, ⟨by linarith [min_le_left (s / 2) ((1 - s) / 2)],
      by linarith [min_le_right (s / 2) ((1 - s) / 2)]⟩, ?_⟩
    have hl1 := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s + δ * lam)
    have hl0 := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
    change poly.edgePath ℝ e (s + δ * lam) = _ at hl1
    change poly.edgePath ℝ e s = _ at hl0
    rw [hl1, ← hs_eq, hl0, hlam]; dsimp only [de]; module
  have hsees_ext : Sees poly p (p + (rayExtent poly p d + ε) • d) := by
    refine sees_iff.mpr fun z hz => ?_
    rw [segment_eq_image'] at hz; obtain ⟨θ, hθ, rfl⟩ := hz
    set u := θ * (rayExtent poly p d + ε)
    have hu_eq : p + θ • (p + (rayExtent poly p d + ε) • d - p) = p + u • d := by
      dsimp only [u]; module
    dsimp only; rw [hu_eq]
    rcases le_or_gt u (rayExtent poly p d) with hle | hgt
    · rcases eq_or_lt_of_le hge with h0 | hpos
      · have hu0 : u = 0 := le_antisymm (by linarith) (mul_nonneg hθ.1 (by linarith))
        rw [hu0, zero_smul, add_zero]; exact hp
      · refine sees_iff.mp hsees ⟨1 - u / rayExtent poly p d, u / rayExtent poly p d,
          by rw [sub_nonneg, div_le_one hpos]; exact hle,
          div_nonneg (mul_nonneg hθ.1 (by linarith)) hpos.le, by ring, ?_⟩
        have hsc : (u / rayExtent poly p d) * rayExtent poly p d = u :=
          div_mul_cancel₀ u hpos.ne'
        have h1 : (1 - u / rayExtent poly p d) • p +
            (u / rayExtent poly p d) • (p + rayExtent poly p d • d) =
            p + ((u / rayExtent poly p d) * rayExtent poly p d) • d := by module
        rw [h1, hsc]
    · have hu_le : u - rayExtent poly p d ≤ ε := by
        have : u ≤ rayExtent poly p d + ε := mul_le_of_le_one_left (by linarith) hθ.2
        linarith
      have hq_shift : p + u • d = q + (u - rayExtent poly p d) • d := by dsimp only [q]; module
      rw [hq_shift]
      exact boundary_subset_polyRegion poly
        (mem_iUnion.mpr ⟨e, hstep_edge (u - rayExtent poly p d) ⟨by linarith, hu_le⟩⟩)
  have hle := le_csSup (rayExtent_bddAbove hs p hd)
    (show rayExtent poly p d + ε ∈ {t : ℝ | 0 ≤ t ∧ Sees poly p (p + t • d)} from
      ⟨by linarith, hsees_ext⟩)
  rw [← rayExtent_eq] at hle
  linarith

/-- Near a flat (`180°`) vertex `poly e` (`cross d₁ de = 0`), every point in a sufficiently small
ball on the negative side `cross de (z - poly e) < 0` lies outside `polyRegion poly`. -/
private theorem exists_ball_flat_vertex_outside {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (e : Fin n)
    (hflat : cross (poly e - poly (prevVertex e)) (poly (nextVertex e) - poly e) = 0) :
    ∃ ρ > 0, ∀ z ∈ Metric.ball (poly e) ρ,
      cross (poly (nextVertex e) - poly e) (z - poly e) < 0 → z ∉ polyRegion poly := by
  set d₁ := poly e - poly (prevVertex e)
  set de := poly (nextVertex e) - poly e
  have hd₁_ne : d₁ ≠ 0 := by
    have hnd := hs.hasNondegenerateEdges (prevVertex e)
    change poly (prevVertex e) ≠ poly (nextVertex (prevVertex e)) at hnd
    rw [nextVertex_prevVertex] at hnd; exact sub_ne_zero.mpr hnd.symm
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  obtain ⟨μ, hμ⟩ :=
    exists_smul_of_cross_eq_zero hde_ne (by rw [cross_antisymm de d₁, hflat, neg_zero])
  have hμ_pos : 0 < μ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hμ_neg
    · exact hd₁_ne (by simpa using hμ)
    · set t_ov := min (1 / 2 : ℝ) ((-μ) / 2)
      have ht_pos : 0 < t_ov := lt_min (by norm_num) (by linarith)
      have hpt_e : poly e + t_ov • de ∈ poly.edgeSet ℝ e := by
        rw [Polygon.edgeSet_eq_image_edgePath]
        refine ⟨t_ov, ⟨ht_pos.le, le_trans (min_le_left _ _) (by norm_num)⟩, ?_⟩
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) t_ov
        change poly.edgePath ℝ e t_ov = _ at hl; rw [hl]; dsimp only [de]; module
      have hpt_p : poly e + t_ov • de ∈ poly.edgeSet ℝ (prevVertex e) := by
        rw [Polygon.edgeSet_eq_image_edgePath]
        set s_p := 1 + t_ov / μ
        refine ⟨s_p, ⟨by
            dsimp only [s_p]
            have : -1 ≤ t_ov / μ := by
              rw [le_div_iff_of_neg hμ_neg]; linarith [min_le_right (1 / 2 : ℝ) ((-μ) / 2)]
            linarith,
          by dsimp only [s_p]; linarith [div_neg_of_pos_of_neg ht_pos hμ_neg]⟩, ?_⟩
        have hl := AffineMap.lineMap_apply_module (poly (prevVertex e))
          (poly (nextVertex (prevVertex e))) s_p
        change poly.edgePath ℝ (prevVertex e) s_p = _ at hl
        rw [nextVertex_prevVertex] at hl; rw [hl]
        have h1 : (1 - s_p) • poly (prevVertex e) + s_p • poly e =
            poly e + (s_p - 1) • d₁ := by dsimp only [d₁]; module
        rw [h1, hμ]; dsimp only [s_p]
        have hsc : (1 + t_ov / μ - 1) * μ = t_ov := by field_simp [hμ_neg.ne]; ring
        rw [smul_smul, hsc]
      have hne_idx : prevVertex e ≠ e := fun heq => by
        have hnd := hs.hasNondegenerateEdges e
        have : e = nextVertex e := by
          have := congrArg nextVertex heq; rwa [nextVertex_prevVertex] at this
        exact hnd (congrArg poly this)
      rcases hs.eq_vertex_of_mem_edgeSet hne_idx hpt_p hpt_e with ⟨_, hxv⟩ | ⟨_, hxv⟩
      · have : t_ov • de = 0 := by
          have : poly e + t_ov • de - poly e = t_ov • de := by abel
          rw [← this, hxv, sub_self]
        rcases smul_eq_zero.mp this with h1 | h2
        · linarith
        · exact hde_ne h2
      · have : (t_ov + μ) • de = 0 := by
          have h1 : (poly e + t_ov • de) - poly (prevVertex e) = t_ov • de + d₁ := by
            dsimp only [d₁]; abel
          rw [hxv, sub_self, hμ] at h1
          have h2 : t_ov • de + μ • de = (t_ov + μ) • de := by module
          rw [← h2]; exact h1.symm
        rcases smul_eq_zero.mp this with h1 | h2
        · linarith [min_le_right (1 / 2 : ℝ) ((-μ) / 2)]
        · exact hde_ne h2
  -- Closed union `K` of all edges other than `prevVertex e` and `e` misses `poly e`.
  let K : Set ℂ := ⋃ (j : Fin n) (_ : j ≠ prevVertex e ∧ j ≠ e), poly.edgeSet ℝ j
  have hK_closed : IsClosed K := by
    refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => ?_
    rw [Polygon.edgeSet_eq_image_edgePath]
    have hcont : Continuous (poly.edgePath ℝ j) := by
      have hlin : (poly.edgePath ℝ j : ℝ → ℂ) =
          fun s => (1 - s) • poly j + s • poly (nextVertex j) := by
        funext s; exact AffineMap.lineMap_apply_module _ _ _
      rw [hlin]; fun_prop
    exact (isCompact_Icc.image hcont).isClosed
  have he_notK : poly e ∉ K := by
    simp only [K, mem_iUnion]
    rintro ⟨j, ⟨hj1, hj2⟩, hje⟩
    have he_ee : poly e ∈ poly.edgeSet ℝ e := poly.apply_mem_edgeSet_self ℝ e
    rcases hs.eq_vertex_of_mem_edgeSet hj2 hje he_ee with ⟨hrot, _⟩ | ⟨hrot, hxv⟩
    · apply hj1
      have := congrArg (finRotate n).symm hrot.symm
      simpa [prevVertex_eq_finRotate_symm] using this
    · have : poly (nextVertex e) = poly e := by
        change poly (finRotate n e) = poly e; rw [← hrot]; exact hxv.symm
      exact hde_ne (sub_eq_zero.mpr this)
  obtain ⟨ρ₀, hρ₀, hball_K⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl (poly e) he_notK
  set ρ := min ρ₀ (‖de‖ / 2)
  have hρ_pos : 0 < ρ := lt_min hρ₀ (div_pos (norm_pos_iff.mpr hde_ne) two_pos)
  set H : Set ℂ := {z : ℂ | z ∈ Metric.ball (poly e) ρ ∧ cross de (z - poly e) < 0}
  have hH_conn : IsPreconnected H := by
    have hconv : Convex ℝ H := by
      intro z₁ hz₁ z₂ hz₂ s₁ s₂ hs₁ hs₂ hs12
      refine ⟨(convex_ball (poly e) ρ) hz₁.1 hz₂.1 hs₁ hs₂ hs12, ?_⟩
      have hsub : (s₁ • z₁ + s₂ • z₂) - poly e = s₁ • (z₁ - poly e) + s₂ • (z₂ - poly e) := by
        have : poly e = (s₁ + s₂) • poly e := by rw [hs12, one_smul]
        (conv_lhs => rw [this]); module
      rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
      · have hs₂1 : s₂ = 1 := by linarith
        rw [hs₂1]; linarith [hz₂.2]
      · nlinarith only [hs₁p, hs₂, hz₁.2, hz₂.2]
    exact hconv.isPreconnected
  have hH_disj : Disjoint H (poly.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z hz hbd
    rw [Polygon.boundary, mem_iUnion] at hbd
    obtain ⟨j, hzj⟩ := hbd
    by_cases hje : j = e
    · rw [hje] at hzj
      rw [Polygon.edgeSet_eq_image_edgePath] at hzj
      obtain ⟨s, _, rfl⟩ := hzj
      have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
      change poly.edgePath ℝ e s = _ at hl
      have hsub : poly.edgePath ℝ e s - poly e = s • de := by rw [hl]; dsimp only [de]; module
      have : cross de (poly.edgePath ℝ e s - poly e) = 0 := by
        rw [hsub, cross_smul_right, cross_self, mul_zero]
      linarith [hz.2]
    · by_cases hjp : j = prevVertex e
      · rw [hjp] at hzj
        rw [Polygon.edgeSet_eq_image_edgePath] at hzj
        obtain ⟨s, _, rfl⟩ := hzj
        have hl := AffineMap.lineMap_apply_module (poly (prevVertex e))
          (poly (nextVertex (prevVertex e))) s
        change poly.edgePath ℝ (prevVertex e) s = _ at hl
        rw [nextVertex_prevVertex] at hl
        have hsub : poly.edgePath ℝ (prevVertex e) s - poly e = (s - 1) • d₁ := by
          rw [hl]; dsimp only [d₁]; module
        have : cross de (poly.edgePath ℝ (prevVertex e) s - poly e) = 0 := by
          rw [hsub, hμ, smul_smul, cross_smul_right, cross_self, mul_zero]
        linarith [hz.2]
      · exact hball_K (Metric.ball_subset_ball (min_le_left _ _) hz.1)
          (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨hjp, hje⟩, hzj⟩⟩)
  -- Pick an exterior witness in `H` near `poly e + (ρ / (4 * ‖de‖)) • de` using edge halfdisks.
  set s_m := ρ / (4 * ‖de‖)
  have hsm_pos : 0 < s_m := div_pos hρ_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hde_ne))
  have hsm_lt1 : s_m < 1 := by
    dsimp only [s_m]; rw [div_lt_one (mul_pos (by norm_num) (norm_pos_iff.mpr hde_ne))]
    have hle : ρ ≤ ‖de‖ / 2 := min_le_right _ _
    linarith [norm_pos_iff.mpr hde_ne]
  have hbp_m : poly.boundaryParam ((e.val : ℝ) + s_m) = poly e + s_m • de := by
    rw [poly.boundaryParam_eq_edgePath (e.val : ℤ) ⟨by push_cast; linarith,
      by push_cast; linarith⟩]
    have hidx : (ZMod.finEquiv n).symm ((e.val : ℤ) : ZMod n) = e := by
      rw [Int.cast_natCast, ← zmod_finEquiv_eq_natCast]; exact (ZMod.finEquiv n).symm_apply_apply e
    rw [hidx, Int.cast_natCast, add_sub_cancel_left]
    have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s_m
    change poly.edgePath ℝ e s_m = _ at hl; rw [hl]; dsimp only [de]; module
  obtain ⟨r_e, hr_e, _, hout_e⟩ := exists_ball_edge_halfdisks hs hccw e
    (show (e.val : ℝ) + s_m ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) from ⟨by linarith, by linarith⟩)
  set η := min (r_e / (2 * ‖de‖)) (ρ / (4 * ‖de‖))
  have hη_pos : 0 < η := lt_min
    (div_pos hr_e (mul_pos two_pos (norm_pos_iff.mpr hde_ne)))
    (div_pos hρ_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hde_ne)))
  set wOut := (poly e + s_m • de) - η • (Complex.I * de)
  have hI_de : cross de (Complex.I * de) = ‖de‖ ^ 2 := by
    simp only [cross_eq_re_im]; simp only [Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.mul_im,
      zero_mul, one_mul, zero_sub, zero_add]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hwOut_H : wOut ∈ H := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show wOut - poly e = s_m • de + (-η) • (Complex.I * de) by dsimp only [wOut]; module]
      have hn1 : ‖s_m • de‖ = ρ / 4 := by
        rw [norm_smul, Real.norm_of_nonneg hsm_pos.le]; dsimp only [s_m]
        field_simp [(norm_pos_iff.mpr hde_ne).ne']
      have hn2 : ‖(-η) • (Complex.I * de)‖ ≤ ρ / 4 := by
        rw [norm_smul, Real.norm_of_nonpos (by linarith), neg_neg,
          norm_mul, Complex.norm_I, one_mul]
        have hle : η ≤ ρ / (4 * ‖de‖) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg de)
        have hEq : ρ / (4 * ‖de‖) * ‖de‖ = ρ / 4 := by
          field_simp [(norm_pos_iff.mpr hde_ne).ne']
        linarith
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    · rw [show wOut - poly e = s_m • de + (-η) • (Complex.I * de) by dsimp only [wOut]; module,
        cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add, cross_smul_right, hI_de]
      have hsq : 0 < ‖de‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hde_ne)
      nlinarith only [hη_pos, hsq]
  have hwOut_notP : wOut ∉ polyRegion poly := by
    apply hout_e
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, hbp_m,
        show wOut - (poly e + s_m • de) = (-η) • (Complex.I * de) by dsimp only [wOut]; module,
        norm_smul, Real.norm_of_nonpos (by linarith), neg_neg, norm_mul, Complex.norm_I, one_mul]
      have hle : η ≤ r_e / (2 * ‖de‖) := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg de)
      have hEq : r_e / (2 * ‖de‖) * ‖de‖ = r_e / 2 := by
        field_simp [(norm_pos_iff.mpr hde_ne).ne']
      linarith
    · rw [show wOut - poly e = s_m • de + (-η) • (Complex.I * de) by dsimp only [wOut]; module,
        cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add, cross_smul_right, hI_de]
      have hsq : 0 < ‖de‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hde_ne)
      nlinarith only [hη_pos, hsq]
  refine ⟨ρ, hρ_pos, fun z hz hcr hzP => ?_⟩
  have hsub := hH_conn.subset_filledHull hH_disj ⟨z, ⟨hz, hcr⟩, by rwa [← polyRegion_eq]⟩
  exact hwOut_notP (by rw [polyRegion_eq]; exact hsub hwOut_H)

/-! ### Starting-Point Optimality (`potentialFirstEndpoints` and `startingSetS`) -/

/-- For every maximal contiguous guard `g` of a non-star-shaped simple CCW polygon `poly`, its
first boundary endpoint `g.firstEndpoint` belongs to `potentialFirstEndpoints poly g.pos`. -/
theorem maximal_guard_firstEndpoint_mem_potentialFirstEndpoints {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    (hnotStar : ¬ IsStarShaped poly) (g : ContiguousGuard poly) (hmax : g.IsMaximal) :
    g.firstEndpoint ∈ potentialFirstEndpoints poly g.pos := by
  obtain ⟨⟨hf_ne, r, hr_ref, hr_ne, hr_seg, _⟩, _⟩ := on_ray_lemma hs hccw hnotStar g hmax
  have hf_bd : g.firstEndpoint ∈ poly.boundary ℝ := by
    rw [ContiguousGuard.firstEndpoint_eq]; exact poly.boundaryParam_mem_boundary g.startParam
  have hsees_f : Sees poly g.pos g.firstEndpoint := by
    rw [ContiguousGuard.firstEndpoint_eq]; exact g.covers g.startParam ⟨le_rfl, g.param_le⟩
  have hsees_r : Sees poly g.pos (poly r) :=
    sees_iff.mpr (((convex_segment g.pos g.firstEndpoint).segment_subset
      (left_mem_segment ℝ _ _) hr_seg).trans (sees_iff.mp hsees_f))
  rw [mem_potentialFirstEndpoints_iff]
  refine ⟨hf_bd, ?_⟩
  by_cases hfr : g.firstEndpoint = poly r
  · exact ⟨r, hr_ref, hsees_r, Or.inl hfr⟩
  -- Otherwise `poly r ∈ openSegment g.pos g.firstEndpoint`; write `g.firstEndpoint = g.pos + t₀•d`.
  obtain ⟨α₀, α, hα₀, hα, hα_sum, hα_comb⟩ := hr_seg
  have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 => hr_ne (by
    have hα₀1 : α₀ = 1 := by linarith
    rw [← h0, hα₀1, zero_smul, one_smul, add_zero] at hα_comb; exact hα_comb.symm)
  have hα_lt1 : α < 1 := lt_of_le_of_ne (by linarith) fun h1 => hfr (by
    have hα₀0 : α₀ = 0 := by linarith
    rw [h1, hα₀0, zero_smul, one_smul, zero_add] at hα_comb; exact hα_comb)
  set d := poly r - g.pos
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hr_ne
  set t₀ := 1 / α
  have ht₀_pos : 0 < t₀ := div_pos one_pos hα_pos
  have hf_vec : g.firstEndpoint = g.pos + t₀ • d := by
    have hr_v : d = α • (g.firstEndpoint - g.pos) := by
      dsimp only [d]; rw [← hα_comb, show α₀ = 1 - α by linarith]; module
    rw [hr_v, smul_smul]; dsimp only [t₀]
    rw [one_div_mul_cancel hα_pos.ne', one_smul, add_sub_cancel]
  -- If `g.firstEndpoint` equals a reflex vertex `poly e`, the left disjunct holds directly.
  set a := g.startParam
  set kf : ℤ := ⌊a⌋
  set s₀ : ℝ := a - (kf : ℝ)
  have hs₀_nn : 0 ≤ s₀ := sub_nonneg.mpr (Int.floor_le a)
  have hs₀_lt1 : s₀ < 1 := by linarith [Int.lt_floor_add_one a]
  set e : Fin n := (ZMod.finEquiv n).symm (kf : ZMod n)
  set de := poly (nextVertex e) - poly e
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  by_cases hfe_ref : g.firstEndpoint = poly e ∧ IsReflexVertex poly e
  · exact ⟨e, hfe_ref.2, hfe_ref.1 ▸ hsees_f, Or.inl hfe_ref.1⟩
  -- Otherwise we prove `t₀ = rayExtent poly g.pos d`.
  refine ⟨r, hr_ref, hsees_r, Or.inr ⟨hr_ne, ?_⟩⟩
  have hle_ray : t₀ ≤ rayExtent poly g.pos d := by
    rw [rayExtent_eq]
    exact le_csSup (rayExtent_bddAbove hs g.pos hd_ne) ⟨ht₀_pos.le, hf_vec ▸ hsees_f⟩
  suffices hge_ray : rayExtent poly g.pos d ≤ t₀ by
    rw [le_antisymm hge_ray hle_ray, hf_vec]
  by_contra hlt_ray; push Not at hlt_ray
  -- Since `t₀ < rayExtent poly g.pos d`, there exists `t₁ > t₀` with `Sees g.pos (g.pos + t₁ • d)`.
  have hsees_ray : Sees poly g.pos (g.pos + rayExtent poly g.pos d • d) :=
    (sees_rayExtent_of_mem hs g.pos_mem hd_ne).2
  set t₁ := rayExtent poly g.pos d
  have hsees_Icc : ∀ s ∈ Icc (0 : ℝ) t₁, Sees poly g.pos (g.pos + s • d) := fun s hsI => by
    have hseg_pt : g.pos + s • d ∈ segment ℝ g.pos (g.pos + t₁ • d) := by
      refine ⟨1 - s / t₁, s / t₁, by rw [sub_nonneg, div_le_one (by linarith)]; exact hsI.2,
        div_nonneg hsI.1 (by linarith), by ring, ?_⟩
      have hsc : (s / t₁) * t₁ = s := div_mul_cancel₀ s (by linarith)
      have h1 : (1 - s / t₁) • g.pos + (s / t₁) • (g.pos + t₁ • d) =
          g.pos + ((s / t₁) * t₁) • d := by module
      rw [h1, hsc]
    exact sees_iff.mpr (((convex_segment g.pos (g.pos + t₁ • d)).segment_subset
      (left_mem_segment ℝ _ _) hseg_pt).trans (sees_iff.mp hsees_ray))
  have hspan_lt : g.endParam - g.startParam < (n : ℝ) := by
    refine lt_of_le_of_ne g.span_le fun heq => hnotStar ?_
    rw [isStarShaped_iff_sees_boundary hs]
    refine ⟨g.pos, g.pos_mem, fun x hx => ?_⟩
    rw [← boundaryArc_full_eq_boundary poly g.startParam, ← heq, add_sub_cancel] at hx
    exact g.sees_of_mem_arc (by rw [ContiguousGuard.arc_eq]; exact hx)
  have hlmax := (ContiguousGuard.isMaximal_iff.mp hmax).1
  rcases eq_or_lt_of_le hs₀_nn with hs₀_zero | hs₀_pos
  · -- `g.firstEndpoint = poly e` (non-reflex vertex).
    have hfe_e : g.firstEndpoint = poly e := by
      rw [ContiguousGuard.firstEndpoint_eq,
        poly.boundaryParam_eq_edgePath kf ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩]
      change poly.edgePath ℝ e s₀ = poly e
      rw [← hs₀_zero]; simp [Polygon.edgePath]
    have hnot_ref : ¬ IsReflexVertex poly e := fun href => hfe_ref ⟨hfe_e, href⟩
    rw [isReflexVertex_iff] at hnot_ref; push Not at hnot_ref
    set d₁ := poly e - poly (prevVertex e)
    have hd₁_ne : d₁ ≠ 0 := by
      have hnd := hs.hasNondegenerateEdges (prevVertex e)
      change poly (prevVertex e) ≠ poly (nextVertex (prevVertex e)) at hnd
      rw [nextVertex_prevVertex] at hnd; exact sub_ne_zero.mpr hnd.symm
    rcases eq_or_lt_of_le hnot_ref with hflat | hconv
    · -- Flat `180°` vertex: either `d ∥ d₁` (extend CW along `prevVertex e`, contradicting `hlmax`)
      -- or `d ∦ de` (`g.firstEndpoint ± ε • d` enters exterior half-disk).
      by_cases hcr : cross d₁ d = 0
      · obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hd_ne
          (by rw [cross_antisymm, hcr, neg_zero])
        have hlam_ne : lam ≠ 0 := fun h0 => hd₁_ne (by rw [hlam, h0, zero_smul])
        set η := min (1 / 2 : ℝ) (min ((g.startParam + (n : ℝ) - g.endParam) / 2)
          (min (t₀ / (2 * |lam|)) ((t₁ - t₀) / (2 * |lam|))))
        have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by linarith)
          (lt_min (div_pos ht₀_pos (mul_pos two_pos (abs_pos.mpr hlam_ne)))
            (div_pos (by linarith) (mul_pos two_pos (abs_pos.mpr hlam_ne)))))
        have hη_le1 : η ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        have ha_eq_e : poly.boundaryParam a = poly e := by
          rw [← ContiguousGuard.firstEndpoint_eq, hfe_e]
        refine hlmax (a - η) (by linarith) (by
          have : η ≤ (g.startParam + (n : ℝ) - g.endParam) / 2 :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          linarith) (fun τ hτ => ?_)
        rcases le_or_gt a τ with hge_a | hlt_a
        · exact g.covers τ ⟨hge_a, hτ.2⟩
        · have hδ_nn : 0 ≤ a - τ := by linarith
          have hδ_leη : a - τ ≤ η := by linarith [hτ.1]
          have hbp := (boundaryParam_sub_of_vertex hs ha_eq_e hδ_nn
            (le_trans hδ_leη hη_le1)).2
          have hτ_eq : poly.boundaryParam τ = g.pos + (t₀ - (a - τ) * lam) • d := by
            have h1 : τ = a - (a - τ) := by ring
            rw [h1, hbp]
            change poly e - (a - τ) • d₁ = g.pos + (t₀ - (a - (a - (a - τ))) * lam) • d
            rw [hlam, ← hfe_e, hf_vec]; module
          rw [hτ_eq]
          have hbd : |(a - τ) * lam| ≤ min (t₀ / 2) ((t₁ - t₀) / 2) := by
            rw [abs_mul, abs_of_nonneg hδ_nn]
            refine le_min ?_ ?_
            · have hle : a - τ ≤ t₀ / (2 * |lam|) :=
                le_trans hδ_leη (le_trans (min_le_right _ _)
                  (le_trans (min_le_right _ _) (min_le_left _ _)))
              have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
              have hEq : t₀ / (2 * |lam|) * |lam| = t₀ / 2 := by
                field_simp [(abs_pos.mpr hlam_ne).ne']
              linarith
            · have hle : a - τ ≤ (t₁ - t₀) / (2 * |lam|) :=
                le_trans hδ_leη (le_trans (min_le_right _ _)
                  (le_trans (min_le_right _ _) (min_le_right _ _)))
              have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
              have hEq : (t₁ - t₀) / (2 * |lam|) * |lam| = (t₁ - t₀) / 2 := by
                field_simp [(abs_pos.mpr hlam_ne).ne']
              linarith
          have habs := abs_le.mp hbd
          exact hsees_Icc _ ⟨by linarith [min_le_left (t₀ / 2) ((t₁ - t₀) / 2)],
            by linarith [min_le_right (t₀ / 2) ((t₁ - t₀) / 2)]⟩
      · obtain ⟨ρ, hρ, hout⟩ := exists_ball_flat_vertex_outside hs hccw e hflat.symm
        obtain ⟨μ, hμ⟩ := exists_smul_of_cross_eq_zero hde_ne
          (by rw [cross_antisymm de d₁, ← hflat, neg_zero])
        have hcr_de : cross de d ≠ 0 := fun h0 => hcr (by rw [hμ, cross_smul_left, h0, mul_zero])
        set ε := min (min (t₀ / 2) ((t₁ - t₀) / 2)) (ρ / (2 * ‖d‖))
        have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith))
          (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd_ne)))
        have hε_ball : ∀ s : ℝ, |s| ≤ ε → poly e + s • d ∈ Metric.ball (poly e) ρ := fun s hs' => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hle : |s| ≤ ρ / (2 * ‖d‖) := le_trans hs' (min_le_right _ _)
          have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg d)
          have hEq : ρ / (2 * ‖d‖) * ‖d‖ = ρ / 2 := by field_simp [(norm_pos_iff.mpr hd_ne).ne']
          linarith
        have hplusP : poly e + ε • d ∈ polyRegion poly := by
          have : poly e + ε • d = g.pos + (t₀ + ε) • d := by rw [← hfe_e, hf_vec]; module
          rw [this]
          exact sees_iff.mp (hsees_Icc (t₀ + ε) ⟨by linarith, by
            have : ε ≤ (t₁ - t₀) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
            linarith⟩) (right_mem_segment ℝ _ _)
        have hminusP : poly e + (-ε) • d ∈ polyRegion poly := by
          have : poly e + (-ε) • d = g.pos + (t₀ - ε) • d := by rw [← hfe_e, hf_vec]; module
          rw [this]
          exact sees_iff.mp (hsees_Icc (t₀ - ε) ⟨by
            have : ε ≤ t₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
            linarith, by linarith⟩) (right_mem_segment ℝ _ _)
        rcases lt_or_gt_of_ne hcr_de with hneg | hpos
        · exact hout (poly e + ε • d) (hε_ball ε (by rw [abs_of_pos hε_pos]))
            (by rw [add_sub_cancel_left, cross_smul_right]; exact mul_neg_of_pos_of_neg hε_pos hneg)
            hplusP
        · exact hout (poly e + (-ε) • d) (hε_ball (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
            (by rw [add_sub_cancel_left, cross_smul_right]; nlinarith only [hε_pos, hpos])
            hminusP
    · -- Strictly convex vertex `e`: `exists_ball_convex_vertex_outside` forbids `poly e ± ε • d`.
      obtain ⟨ρ, hρ, hout⟩ := exists_ball_convex_vertex_outside hs hccw e hconv
      set ε := min (min (t₀ / 2) ((t₁ - t₀) / 2)) (ρ / (2 * ‖d‖))
      have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith))
        (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd_ne)))
      have hε_ball : ∀ s : ℝ, |s| ≤ ε → poly e + s • d ∈ Metric.ball (poly e) ρ := fun s hs' => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hle : |s| ≤ ρ / (2 * ‖d‖) := le_trans hs' (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg d)
        have hEq : ρ / (2 * ‖d‖) * ‖d‖ = ρ / 2 := by field_simp [(norm_pos_iff.mpr hd_ne).ne']
        linarith
      have hplusP : poly e + ε • d ∈ polyRegion poly := by
        have : poly e + ε • d = g.pos + (t₀ + ε) • d := by rw [← hfe_e, hf_vec]; module
        rw [this]
        exact sees_iff.mp (hsees_Icc (t₀ + ε) ⟨by linarith, by
          have : ε ≤ (t₁ - t₀) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith⟩) (right_mem_segment ℝ _ _)
      have hminusP : poly e + (-ε) • d ∈ polyRegion poly := by
        have : poly e + (-ε) • d = g.pos + (t₀ - ε) • d := by rw [← hfe_e, hf_vec]; module
        rw [this]
        exact sees_iff.mp (hsees_Icc (t₀ - ε) ⟨by
          have : ε ≤ t₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith, by linarith⟩) (right_mem_segment ℝ _ _)
      have hcd1 : cross d₁ d = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · exact hout (poly e + ε • d) (hε_ball ε (by rw [abs_of_pos hε_pos]))
            (Or.inl (by rw [add_sub_cancel_left, cross_smul_right]
                        exact mul_neg_of_pos_of_neg hε_pos hneg)) hplusP
        · exact hout (poly e + (-ε) • d) (hε_ball (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
            (Or.inl (by rw [add_sub_cancel_left, cross_smul_right]; nlinarith only [hε_pos, hpos]))
            hminusP
      have hcde : cross de d = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · exact hout (poly e + ε • d) (hε_ball ε (by rw [abs_of_pos hε_pos]))
            (Or.inr (by rw [add_sub_cancel_left, cross_smul_right]
                        exact mul_neg_of_pos_of_neg hε_pos hneg)) hplusP
        · exact hout (poly e + (-ε) • d) (hε_ball (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
            (Or.inr (by rw [add_sub_cancel_left, cross_smul_right]; nlinarith only [hε_pos, hpos]))
            hminusP
      obtain ⟨lam₁, hlam₁⟩ := exists_smul_of_cross_eq_zero hd_ne
        (by rw [cross_antisymm, hcd1, neg_zero])
      obtain ⟨lam₂, hlam₂⟩ := exists_smul_of_cross_eq_zero hd_ne
        (by rw [cross_antisymm, hcde, neg_zero])
      have : cross d₁ de = 0 := by
        rw [hlam₁, hlam₂, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
      linarith
  · -- `s₀ ∈ (0, 1)`: `g.firstEndpoint` lies in the open interior of edge `e`.
    have hbp_e : ∀ τ ∈ Icc (kf : ℝ) ((kf : ℝ) + 1),
        poly.boundaryParam τ = poly e + (τ - (kf : ℝ)) • de := fun τ hτ => by
      rw [poly.boundaryParam_eq_edgePath kf hτ]
      have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (τ - (kf : ℝ))
      change poly.edgePath ℝ e (τ - (kf : ℝ)) = _ at hl; rw [hl]; dsimp only [de]; module
    have hfe_eq : g.firstEndpoint = poly e + s₀ • de := by
      rw [ContiguousGuard.firstEndpoint_eq, hbp_e a ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩]
    by_cases hcr : cross de d = 0
    · obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hd_ne
        (by rw [cross_antisymm, hcr, neg_zero])
      have hlam_ne : lam ≠ 0 := fun h0 => hde_ne (by rw [hlam, h0, zero_smul])
      set η := min (s₀ / 2) (min ((g.startParam + (n : ℝ) - g.endParam) / 2)
        (min (t₀ / (2 * |lam|)) ((t₁ - t₀) / (2 * |lam|))))
      have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith)
        (lt_min (div_pos ht₀_pos (mul_pos two_pos (abs_pos.mpr hlam_ne)))
          (div_pos (by linarith) (mul_pos two_pos (abs_pos.mpr hlam_ne)))))
      refine hlmax (a - η) (by linarith) (by
        have : η ≤ (g.startParam + (n : ℝ) - g.endParam) / 2 :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        linarith) (fun τ hτ => ?_)
      rcases le_or_gt a τ with hge_a | hlt_a
      · exact g.covers τ ⟨hge_a, hτ.2⟩
      · have hδ_nn : 0 ≤ a - τ := by linarith
        have hδ_leη : a - τ ≤ η := by linarith [hτ.1]
        have hτ_I : τ ∈ Icc (kf : ℝ) ((kf : ℝ) + 1) :=
          ⟨by have : η ≤ s₀ / 2 := min_le_left _ _; dsimp only [s₀] at this; linarith [hτ.1],
           by linarith [Int.lt_floor_add_one a]⟩
        have hτ_eq : poly.boundaryParam τ = g.pos + (t₀ - (a - τ) * lam) • d := by
          rw [hbp_e τ hτ_I]
          have h1 : poly e + (τ - (kf : ℝ)) • de = g.firstEndpoint - (a - τ) • de := by
            rw [hfe_eq]; dsimp only [s₀]; module
          rw [h1, hf_vec, hlam]; module
        rw [hτ_eq]
        have hbd : |(a - τ) * lam| ≤ min (t₀ / 2) ((t₁ - t₀) / 2) := by
          rw [abs_mul, abs_of_nonneg hδ_nn]
          refine le_min ?_ ?_
          · have hle : a - τ ≤ t₀ / (2 * |lam|) :=
              le_trans hδ_leη (le_trans (min_le_right _ _)
                (le_trans (min_le_right _ _) (min_le_left _ _)))
            have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
            have hEq : t₀ / (2 * |lam|) * |lam| = t₀ / 2 := by
              field_simp [(abs_pos.mpr hlam_ne).ne']
            linarith
          · have hle : a - τ ≤ (t₁ - t₀) / (2 * |lam|) :=
              le_trans hδ_leη (le_trans (min_le_right _ _)
                (le_trans (min_le_right _ _) (min_le_right _ _)))
            have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
            have hEq : (t₁ - t₀) / (2 * |lam|) * |lam| = (t₁ - t₀) / 2 := by
              field_simp [(abs_pos.mpr hlam_ne).ne']
            linarith
        have habs := abs_le.mp hbd
        exact hsees_Icc _ ⟨by linarith [min_le_left (t₀ / 2) ((t₁ - t₀) / 2)],
          by linarith [min_le_right (t₀ / 2) ((t₁ - t₀) / 2)]⟩
    · have hbp_es : poly.boundaryParam ((e.val : ℝ) + s₀) = g.firstEndpoint := by
        rw [poly.boundaryParam_eq_edgePath (e.val : ℤ) ⟨by push_cast; linarith,
          by push_cast; linarith⟩]
        have hidx : (ZMod.finEquiv n).symm ((e.val : ℤ) : ZMod n) = e := by
          rw [Int.cast_natCast, ← zmod_finEquiv_eq_natCast]
          exact (ZMod.finEquiv n).symm_apply_apply e
        rw [hidx, Int.cast_natCast, add_sub_cancel_left]
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s₀
        change poly.edgePath ℝ e s₀ = _ at hl; rw [hl, hfe_eq]; dsimp only [de]; module
      obtain ⟨ρ, hρ, _, hout⟩ := exists_ball_edge_halfdisks hs hccw e
        (show (e.val : ℝ) + s₀ ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) from
          ⟨by linarith, by linarith⟩)
      set ε := min (min (t₀ / 2) ((t₁ - t₀) / 2)) (ρ / (2 * ‖d‖))
      have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith))
        (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd_ne)))
      have hε_ball : ∀ s : ℝ, |s| ≤ ε →
          g.firstEndpoint + s • d ∈ Metric.ball (poly.boundaryParam ((e.val : ℝ) + s₀)) ρ := by
        intro s hs'
        rw [hbp_es, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hle : |s| ≤ ρ / (2 * ‖d‖) := le_trans hs' (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg d)
        have hEq : ρ / (2 * ‖d‖) * ‖d‖ = ρ / 2 := by field_simp [(norm_pos_iff.mpr hd_ne).ne']
        linarith
      have hplusP : g.firstEndpoint + ε • d ∈ polyRegion poly := by
        have : g.firstEndpoint + ε • d = g.pos + (t₀ + ε) • d := by rw [hf_vec]; module
        rw [this]
        exact sees_iff.mp (hsees_Icc (t₀ + ε) ⟨by linarith, by
          have : ε ≤ (t₁ - t₀) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith⟩) (right_mem_segment ℝ _ _)
      have hminusP : g.firstEndpoint + (-ε) • d ∈ polyRegion poly := by
        have : g.firstEndpoint + (-ε) • d = g.pos + (t₀ - ε) • d := by rw [hf_vec]; module
        rw [this]
        exact sees_iff.mp (hsees_Icc (t₀ - ε) ⟨by
          have : ε ≤ t₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith, by linarith⟩) (right_mem_segment ℝ _ _)
      have hcr_shift : ∀ s : ℝ,
          cross de (g.firstEndpoint + s • d - poly e) = s * cross de d := fun s => by
        rw [show g.firstEndpoint + s • d - poly e = s₀ • de + s • d by rw [hfe_eq]; abel,
          cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add, cross_smul_right]
      rcases lt_or_gt_of_ne hcr with hneg | hpos
      · exact hout ⟨hε_ball ε (by rw [abs_of_pos hε_pos]),
          by rw [hcr_shift]; exact mul_neg_of_pos_of_neg hε_pos hneg⟩ hplusP
      · exact hout ⟨hε_ball (-ε) (by rw [abs_neg, abs_of_pos hε_pos]),
          by rw [hcr_shift]; nlinarith only [hε_pos, hpos]⟩ hminusP

/-- **Starting-Set Optimality (Section 5)**: for every non-star-shaped simple CCW polygon `poly`,
there exists a starting parameter `t₀ ∈ [0, n)` whose boundary point lies in `startingSetS poly`
such that the greedy algorithm starting from `t₀` achieves `optGuardNumber poly`. -/
theorem exists_startingSetS_optimal_greedy {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly) :
    ∃ t₀ ∈ Ico (0 : ℝ) (n : ℝ),
      poly.boundaryParam t₀ ∈ startingSetS poly ∧
      greedyGuardCount poly t₀ = optGuardNumber poly := by
  obtain ⟨m, Γ, hopt, i, hiQ⟩ := structural_thr hs hccw hnotStar
  have hm : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · obtain ⟨j, _⟩ := Γ.covers_boundary (poly 0)
          (mem_iUnion.mpr ⟨0, poly.apply_mem_edgeSet_self ℝ 0⟩)
        exact Fin.elim0 j
      · exact hpos
    have hm1 : m = 1 := by omega
    subst hm1
    apply hnotStar; rw [isStarShaped_iff_sees_boundary hs]
    refine ⟨(Γ.guards 0).pos, (Γ.guards 0).pos_mem, fun x hx => ?_⟩
    obtain ⟨j, hj⟩ := Γ.covers_boundary x hx
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    exact (Γ.guards 0).sees_of_mem_arc hj
  let g_max := maximizeGuard hs (Γ.guards i)
  have hg_pos : g_max.pos = (Γ.guards i).pos := maximizeGuard_pos hs (Γ.guards i)
  have hg_max : g_max.IsMaximal := maximizeGuard_isMaximal hs (Γ.guards i)
  obtain ⟨Γ', hΓ'_opt, hΓ'_i, _⟩ := guarding_replace_guard_isOptimal hopt i g_max
    (fun x hx => Or.inl (maximizeGuard_arc_subset hs (Γ.guards i) hx))
  have hΓ'_min : Γ'.IsMinimal := isMinimal_of_isOptimal hΓ'_opt
  obtain ⟨σ, hσ⟩ := endpoint_obs hs hm Γ' hΓ'_min
  set k := σ.symm i
  have hσk : σ k = i := σ.apply_symm_apply i
  have hprev_ne : σ (prevVertex k) ≠ i := by
    intro heq
    have hk : prevVertex k = k := σ.injective (heq.trans hσk.symm)
    have hrot : finRotate m k = k := by
      have h1 := congrArg nextVertex hk
      rw [nextVertex_prevVertex] at h1
      exact h1.symm
    cases m with
    | zero => omega
    | succ m' =>
      have hval := congrArg Fin.val hrot
      rw [finRotate_apply, Fin.val_add_one] at hval
      split_ifs at hval with hlast
      · have := congrArg Fin.val hlast; simp only [Fin.val_last] at this; omega
      · omega
  have hcov_two : g_max.firstEndpoint ∈ (Γ'.guards i).arc ∧
      g_max.firstEndpoint ∈ (Γ'.guards (σ (prevVertex k))).arc := by
    have h := (hσ k).1
    rw [hσk] at h
    exact ⟨by rw [← hΓ'_i]; exact h.1, by rw [← hΓ'_i]; exact h.2⟩
  have hf_in_S : g_max.firstEndpoint ∈ startingSetS poly := by
    rw [mem_startingSetS_iff]
    exact ⟨g_max.pos, hg_pos ▸ hiQ,
      maximal_guard_firstEndpoint_mem_potentialFirstEndpoints hs hccw hnotStar g_max hg_max⟩
  obtain ⟨t₀, ht₀_Ico, ht₀_eq⟩ := exists_mem_Ico_boundaryParam_eq poly 0 g_max.startParam
  rw [zero_add] at ht₀_Ico
  rw [← ContiguousGuard.firstEndpoint_eq] at ht₀_eq
  refine ⟨t₀, ht₀_Ico, ht₀_eq ▸ hf_in_S, ?_⟩
  have hopt_g := optimal_cor hs
    ⟨m, Γ', hΓ'_opt, i, σ (prevVertex k), hprev_ne.symm, ht₀_eq ▸ hcov_two.1, ht₀_eq ▸ hcov_two.2⟩
  exact ContiguousGuarding.isOptimal_iff.mp hopt_g

/-- Starting-set optimality extended to all simple CCW polygons (including star-shaped polygons,
where starting at parameter `0` yields `1 = optGuardNumber poly`). -/
theorem exists_startingSetS_or_zero_optimal_greedy {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) :
    ∃ t₀ ∈ Ico (0 : ℝ) (n : ℝ),
      (poly.boundaryParam t₀ ∈ startingSetS poly ∨ t₀ = 0) ∧
      greedyGuardCount poly t₀ = optGuardNumber poly := by
  by_cases hstar : IsStarShaped poly
  · refine ⟨0, ⟨le_rfl, Nat.cast_pos.mpr (NeZero.pos n)⟩, Or.inr rfl, ?_⟩
    rw [isStarShaped_iff_sees_boundary hs] at hstar
    obtain ⟨q, hqP, hq_cov⟩ := hstar
    have hcov_full : (coveringRegion poly (boundaryArc poly 0 (0 + (n : ℝ)))).Nonempty := by
      refine ⟨q, mem_coveringRegion_iff.mpr ⟨hqP, fun x hx => ?_⟩⟩
      rw [boundaryArc_full_eq_boundary] at hx; exact hq_cov x hx
    have hfar : farthestCCWParam poly 0 = 0 + (n : ℝ) :=
      le_antisymm (farthestCCWParam_mem hs 0).2.1
        (farthestCCWParam_ge_of_nonempty (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl
          hcov_full)
    have hreach : greedySeq poly 0 0 + (n : ℝ) ≤ greedySeq poly 0 1 := by
      have h0 : greedySeq poly 0 0 ≤ 0 := greedySeq_zero_le hs 0
      rw [greedySeq_succ_eq_iterate, Nat.zero_add, Function.iterate_one, hfar]; linarith
    have hle1 : greedyGuardCount poly 0 ≤ 1 := greedyGuardCount_le hs le_rfl hreach
    have hge_opt : optGuardNumber poly ≤ greedyGuardCount poly 0 := (greedy_thr hs 0).1
    have hpos : 1 ≤ optGuardNumber poly := by
      obtain ⟨Γ, hΓ⟩ := exists_optimal_guarding hs
      rcases Nat.eq_zero_or_pos (optGuardNumber poly) with h0 | hpos
      · exfalso
        let Γ0 : ContiguousGuarding poly 0 := h0 ▸ Γ
        obtain ⟨j, _⟩ := Γ0.covers_boundary (poly 0)
          (mem_iUnion.mpr ⟨0, poly.apply_mem_edgeSet_self ℝ 0⟩)
        exact Fin.elim0 j
      · exact hpos
    omega
  · obtain ⟨t₀, ht₀, hS, hopt⟩ := exists_startingSetS_optimal_greedy hs hccw hstar
    exact ⟨t₀, ht₀, Or.inl hS, hopt⟩

/-! ### Polynomial Cardinality Bounds (`|Q| = O(n⁴)`, `|S| = O(n⁵)`) -/

/-- The family `allExtensions poly` is finite with at most `3 * n ^ 2` extension segments. -/
theorem allExtensions_finite_ncard_le {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    (allExtensions poly).Finite ∧ (allExtensions poly).ncard ≤ 3 * n ^ 2 := by
  let S₁ : Set (Set ℂ) := (fun p : Fin n × Bool => edgeExtensionSeg poly p.1 p.2) '' univ
  let S₂ : Set (Set ℂ) := (fun p : Fin n × Fin n => vertexExtensionSeg poly p.1 p.2) '' univ
  have hsub : allExtensions poly ⊆ S₁ ∪ S₂ := by
    intro s hs_ext
    rw [mem_allExtensions_iff] at hs_ext
    rcases hs_ext with ⟨r, dir, _, rfl⟩ | ⟨r₁, r₂, _, _, _, _, rfl⟩
    · exact Or.inl ⟨(r, dir), mem_univ _, rfl⟩
    · exact Or.inr ⟨(r₁, r₂), mem_univ _, rfl⟩
  have hfin₁ : S₁.Finite := Set.finite_univ.image _
  have hfin₂ : S₂.Finite := Set.finite_univ.image _
  have hfin : (allExtensions poly).Finite := (hfin₁.union hfin₂).subset hsub
  have hc₁ : S₁.ncard ≤ 2 * n := by
    calc S₁.ncard ≤ (univ : Set (Fin n × Bool)).ncard := Set.ncard_image_le Set.finite_univ
      _ = 2 * n := by simp [Set.ncard_univ]; ring
  have hc₂ : S₂.ncard ≤ n ^ 2 := by
    calc S₂.ncard ≤ (univ : Set (Fin n × Fin n)).ncard := Set.ncard_image_le Set.finite_univ
      _ = n ^ 2 := by simp [Set.ncard_univ, sq]
  have hn : 1 ≤ n := NeZero.one_le
  have hcard : (allExtensions poly).ncard ≤ 3 * n ^ 2 := by
    calc (allExtensions poly).ncard ≤ (S₁ ∪ S₂).ncard := Set.ncard_le_ncard hsub (hfin₁.union hfin₂)
      _ ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
      _ ≤ 2 * n + n ^ 2 := Nat.add_le_add hc₁ hc₂
      _ ≤ 3 * n ^ 2 := by nlinarith
  exact ⟨hfin, hcard⟩

/-- The candidate guard set `candidateSetQ poly` is finite with `|Q| ≤ 17 * n ^ 4` (`O(n⁴)`). -/
theorem candidateSetQ_finite_card_bound {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    (candidateSetQ poly).Finite ∧ (candidateSetQ poly).ncard ≤ 17 * n ^ 4 := by
  classical
  obtain ⟨hE_fin, hE_card⟩ := allExtensions_finite_ncard_le poly
  let Q₁ : Set ℂ := (fun i : Fin n => poly i) '' univ
  let Q₂ : Set ℂ := (fun p : Fin n × Bool =>
    let u := if p.2 then poly (prevVertex p.1) else poly (nextVertex p.1)
    poly p.1 + rayExtent poly (poly p.1) (poly p.1 - u) • (poly p.1 - u)) '' univ
  let Q₃ : Set ℂ := (fun p : Fin n × Fin n × Bool =>
    if p.2.2 then
      poly p.1 + rayExtent poly (poly p.1) (-(poly p.2.1 - poly p.1)) • (-(poly p.2.1 - poly p.1))
    else
      poly p.2.1 + rayExtent poly (poly p.2.1) (poly p.2.1 - poly p.1) • (poly p.2.1 - poly p.1)) ''
    univ
  let pickInter : Set ℂ → Set ℂ → ℂ := fun s₁ s₂ =>
    if h : ∃ x : ℂ, s₁ ∩ s₂ = {x} then h.choose else 0
  have hpick_eq : ∀ {s₁ s₂ : Set ℂ} {q : ℂ}, IsProperSegInter s₁ s₂ q → pickInter s₁ s₂ = q := by
    intro s₁ s₂ q hq
    have hq' : s₁ ∩ s₂ = {q} := isProperSegInter_iff.mp hq
    have hex : ∃ x : ℂ, s₁ ∩ s₂ = {x} := ⟨q, hq'⟩
    have hch : pickInter s₁ s₂ = hex.choose := by dsimp only [pickInter]; split_ifs; rfl
    rw [hch]
    have hspec : s₁ ∩ s₂ = {hex.choose} := hex.choose_spec
    have hsing : ({hex.choose} : Set ℂ) = {q} := hspec.symm.trans hq'
    exact Set.singleton_eq_singleton_iff.mp hsing
  let Q₄ : Set ℂ := (fun p : Set ℂ × Fin n => pickInter p.1 (poly.edgeSet ℝ p.2)) ''
    (allExtensions poly ×ˢ (univ : Set (Fin n)))
  let Q₅ : Set ℂ := (fun p : Set ℂ × Set ℂ => pickInter p.1 p.2) ''
    (allExtensions poly ×ˢ allExtensions poly)
  have hsub : candidateSetQ poly ⊆ Q₁ ∪ (Q₂ ∪ (Q₃ ∪ (Q₄ ∪ Q₅))) := by
    intro q hq
    rw [mem_candidateSetQ_iff] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨r, dir, _, rfl⟩ | ⟨r₁, r₂, _, _, _, _, hq3⟩ |
      ⟨s, hs, i, hpi⟩ | ⟨s₁, hs₁, s₂, hs₂, hpi⟩
    · exact Or.inl ⟨i, mem_univ _, rfl⟩
    · exact Or.inr (Or.inl ⟨(r, dir), mem_univ _, rfl⟩)
    · rcases hq3 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨(r₁, r₂, true), mem_univ _, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨(r₁, r₂, false), mem_univ _, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(s, i), ⟨hs, mem_univ _⟩, hpick_eq hpi⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, hpick_eq hpi⟩)))
  have hf₁ : Q₁.Finite := Set.finite_univ.image _
  have hf₂ : Q₂.Finite := Set.finite_univ.image _
  have hf₃ : Q₃.Finite := Set.finite_univ.image _
  have hf₄ : Q₄.Finite := (hE_fin.prod Set.finite_univ).image _
  have hf₅ : Q₅.Finite := (hE_fin.prod hE_fin).image _
  have hfU : (Q₁ ∪ (Q₂ ∪ (Q₃ ∪ (Q₄ ∪ Q₅)))).Finite :=
    hf₁.union (hf₂.union (hf₃.union (hf₄.union hf₅)))
  have hc₁ : Q₁.ncard ≤ n := by
    calc Q₁.ncard ≤ (univ : Set (Fin n)).ncard := Set.ncard_image_le Set.finite_univ
      _ = n := by simp
  have hc₂ : Q₂.ncard ≤ 2 * n := by
    calc Q₂.ncard ≤ (univ : Set (Fin n × Bool)).ncard := Set.ncard_image_le Set.finite_univ
      _ = 2 * n := by simp [Fintype.card_prod]; ring
  have hc₃ : Q₃.ncard ≤ 2 * n ^ 2 := by
    calc Q₃.ncard ≤ (univ : Set (Fin n × Fin n × Bool)).ncard := Set.ncard_image_le Set.finite_univ
      _ = 2 * n ^ 2 := by simp [Fintype.card_prod, sq]; ring
  have hc₄ : Q₄.ncard ≤ 3 * n ^ 3 := by
    calc Q₄.ncard ≤ (allExtensions poly ×ˢ (univ : Set (Fin n))).ncard :=
          Set.ncard_image_le (hE_fin.prod Set.finite_univ)
      _ = (allExtensions poly).ncard * (univ : Set (Fin n)).ncard := Set.ncard_prod
      _ ≤ (3 * n ^ 2) * n := by
          simp only [Set.ncard_univ, Nat.card_fin]
          exact Nat.mul_le_mul_right n hE_card
      _ = 3 * n ^ 3 := by ring
  have hc₅ : Q₅.ncard ≤ 9 * n ^ 4 := by
    calc Q₅.ncard ≤ (allExtensions poly ×ˢ allExtensions poly).ncard :=
          Set.ncard_image_le (hE_fin.prod hE_fin)
      _ = (allExtensions poly).ncard * (allExtensions poly).ncard := Set.ncard_prod
      _ ≤ (3 * n ^ 2) * (3 * n ^ 2) := Nat.mul_le_mul hE_card hE_card
      _ = 9 * n ^ 4 := by ring
  have hn : 1 ≤ n := NeZero.one_le
  have h1 : n ≤ n ^ 4 := by
    have : n ^ 1 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by decide)
    simpa using this
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by decide)
  have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by decide)
  have hcard : (candidateSetQ poly).ncard ≤ 17 * n ^ 4 := by
    calc (candidateSetQ poly).ncard
        ≤ (Q₁ ∪ (Q₂ ∪ (Q₃ ∪ (Q₄ ∪ Q₅)))).ncard := Set.ncard_le_ncard hsub hfU
      _ ≤ Q₁.ncard + (Q₂.ncard + (Q₃.ncard + (Q₄.ncard + Q₅.ncard))) := by
          have u1 := Set.ncard_union_le Q₁ (Q₂ ∪ (Q₃ ∪ (Q₄ ∪ Q₅)))
          have u2 := Set.ncard_union_le Q₂ (Q₃ ∪ (Q₄ ∪ Q₅))
          have u3 := Set.ncard_union_le Q₃ (Q₄ ∪ Q₅)
          have u4 := Set.ncard_union_le Q₄ Q₅
          omega
      _ ≤ n + (2 * n + (2 * n ^ 2 + (3 * n ^ 3 + 9 * n ^ 4))) := by omega
      _ ≤ 17 * n ^ 4 := by omega
  exact ⟨hfU.subset hsub, hcard⟩

/-- For each guard point `q`, `potentialFirstEndpoints poly q` is finite with at most `2 * n`
points. -/
theorem potentialFirstEndpoints_finite_ncard_le {n : ℕ} (poly : Polygon ℂ n) (q : ℂ) :
    (potentialFirstEndpoints poly q).Finite ∧
      (potentialFirstEndpoints poly q).ncard ≤ 2 * n := by
  let F : Set ℂ := (fun p : Fin n × Bool =>
    if p.2 then poly p.1 else q + rayExtent poly q (poly p.1 - q) • (poly p.1 - q)) '' univ
  have hsub : potentialFirstEndpoints poly q ⊆ F := by
    intro x hx
    rw [mem_potentialFirstEndpoints_iff] at hx
    obtain ⟨_, r, _, _, rfl | ⟨_, rfl⟩⟩ := hx
    · exact ⟨(r, true), mem_univ _, rfl⟩
    · exact ⟨(r, false), mem_univ _, rfl⟩
  have hfin : F.Finite := Set.finite_univ.image _
  have hc : F.ncard ≤ 2 * n := by
    calc F.ncard ≤ (univ : Set (Fin n × Bool)).ncard := Set.ncard_image_le Set.finite_univ
      _ = 2 * n := by simp [Fintype.card_prod]; ring
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hc⟩

/-- The starting point set `startingSetS poly` is finite with `|S| ≤ 34 * n ^ 5` (`O(n⁵)`). -/
theorem startingSetS_finite_card_bound {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    (startingSetS poly).Finite ∧ (startingSetS poly).ncard ≤ 34 * n ^ 5 := by
  obtain ⟨hQ_fin, hQ_card⟩ := candidateSetQ_finite_card_bound poly
  have hS_eq : startingSetS poly = ⋃ q ∈ hQ_fin.toFinset, potentialFirstEndpoints poly q := by
    ext x; simp [mem_startingSetS_iff, hQ_fin.mem_toFinset]
  have hfin : (startingSetS poly).Finite := by
    rw [hS_eq]
    exact hQ_fin.toFinset.finite_toSet.biUnion fun q _ =>
      (potentialFirstEndpoints_finite_ncard_le poly q).1
  have hcard : (startingSetS poly).ncard ≤ 34 * n ^ 5 := by
    have hsum : ∀ F : Finset ℂ,
        (⋃ q ∈ F, potentialFirstEndpoints poly q).ncard ≤
          ∑ q ∈ F, (potentialFirstEndpoints poly q).ncard := by
      classical
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hu : (⋃ q ∈ insert a s, potentialFirstEndpoints poly q) =
            potentialFirstEndpoints poly a ∪ ⋃ q ∈ s, potentialFirstEndpoints poly q := by
          ext x; simp
        rw [hu]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hbound : ∑ q ∈ hQ_fin.toFinset, (potentialFirstEndpoints poly q).ncard ≤
        ∑ _q ∈ hQ_fin.toFinset, (2 * n) :=
      Finset.sum_le_sum fun q _ => (potentialFirstEndpoints_finite_ncard_le poly q).2
    have hconst : ∑ _q ∈ hQ_fin.toFinset, (2 * n) = hQ_fin.toFinset.card * (2 * n) := by
      simp
    have htofin : hQ_fin.toFinset.card = (candidateSetQ poly).ncard :=
      (Set.ncard_eq_toFinset_card _ hQ_fin).symm
    calc (startingSetS poly).ncard ≤ hQ_fin.toFinset.card * (2 * n) := by
          rw [hS_eq]; exact (hsum hQ_fin.toFinset).trans (hbound.trans_eq hconst)
      _ = (candidateSetQ poly).ncard * (2 * n) := by rw [htofin]
      _ ≤ (17 * n ^ 4) * (2 * n) := Nat.mul_le_mul_right (2 * n) hQ_card
      _ = 34 * n ^ 5 := by ring
  exact ⟨hfin, hcard⟩

/-! ### Line-Intersection Superset Characterizations (for Exact Rational Computation) -/

/-- Every point on a collinear singleton intersection of two segments must be an endpoint of one
of the two segments. -/
private theorem eq_endpoint_of_collinear_singleton_inter {a₁ b₁ a₂ b₂ q : ℂ}
    (hpar : cross (b₁ - a₁) (b₂ - a₂) = 0)
    (hinter : segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ = {q}) :
    q = a₁ ∨ q = b₁ ∨ q = a₂ ∨ q = b₂ := by
  by_contra hnot; push Not at hnot
  obtain ⟨hqa1, hqb1, hqa2, hqb2⟩ := hnot
  have hq_mem : q ∈ segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ := hinter ▸ mem_singleton q
  have hne1 : b₁ - a₁ ≠ 0 := fun h0 => by
    have heq : a₁ = b₁ := (sub_eq_zero.mp h0).symm
    have := hq_mem.1; rw [← heq, segment_same] at this; exact hqa1 this
  have hne2 : b₂ - a₂ ≠ 0 := fun h0 => by
    have heq : a₂ = b₂ := (sub_eq_zero.mp h0).symm
    have := hq_mem.2; rw [← heq, segment_same] at this; exact hqa2 this
  have hq_open1 : q ∈ openSegment ℝ a₁ b₁ := by
    obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩ := hq_mem.1
    refine ⟨s₁, s₂, lt_of_le_of_ne hs₁ fun h0 => hqb1 ?_,
      lt_of_le_of_ne hs₂ fun h0 => hqa1 ?_, hs12, hcomb⟩
    · have : s₂ = 1 := by linarith
      rw [← h0, this, zero_smul, one_smul, zero_add] at hcomb; exact hcomb.symm
    · have : s₁ = 1 := by linarith
      rw [← h0, this, zero_smul, one_smul, add_zero] at hcomb; exact hcomb.symm
  have hq_open2 : q ∈ openSegment ℝ a₂ b₂ := by
    obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩ := hq_mem.2
    refine ⟨s₁, s₂, lt_of_le_of_ne hs₁ fun h0 => hqb2 ?_,
      lt_of_le_of_ne hs₂ fun h0 => hqa2 ?_, hs12, hcomb⟩
    · have : s₂ = 1 := by linarith
      rw [← h0, this, zero_smul, one_smul, zero_add] at hcomb; exact hcomb.symm
    · have : s₁ = 1 := by linarith
      rw [← h0, this, zero_smul, one_smul, add_zero] at hcomb; exact hcomb.symm
  obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb1⟩ := hq_open1
  obtain ⟨d₁, d₂, hd₁, hd₂, hd12, hcomb2⟩ := hq_open2
  obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hne1 hpar
  have hlam_ne : lam ≠ 0 := fun h0 => hne2 (by rw [hlam, h0, zero_smul])
  set ε := min (min c₁ c₂ / 2) (min d₁ d₂ * |lam| / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  set q' := q + ε • (b₁ - a₁)
  have hq'_1 : q' ∈ segment ℝ a₁ b₁ := by
    refine ⟨c₁ - ε, c₂ + ε, by
        have : ε ≤ c₁ / 2 := le_trans (min_le_left _ _)
          (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        linarith,
      by linarith, by linarith, ?_⟩
    dsimp only [q']; rw [← hcomb1]; module
  have hq'_2 : q' ∈ segment ℝ a₂ b₂ := by
    set δ := ε / lam
    have hδ_abs : |δ| ≤ min d₁ d₂ / 2 := by
      dsimp only [δ]; rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ (abs_pos.mpr hlam_ne)]
      have hle : ε ≤ min d₁ d₂ * |lam| / 2 := min_le_right _ _
      linarith
    have habs := abs_le.mp hδ_abs
    refine ⟨d₁ - δ, d₂ + δ, by linarith [min_le_left d₁ d₂],
      by linarith [min_le_right d₁ d₂], by linarith, ?_⟩
    have hq'_rew : q' = q + δ • (b₂ - a₂) := by
      dsimp only [q', δ]; rw [hlam, smul_smul, div_mul_cancel₀ ε hlam_ne]
    rw [hq'_rew, ← hcomb2]; module
  have hq'_eq : q' = q := by
    have : q' ∈ ({q} : Set ℂ) := hinter ▸ ⟨hq'_1, hq'_2⟩
    exact mem_singleton_iff.mp this
  have : ε • (b₁ - a₁) = 0 := by
    have : q' - q = ε • (b₁ - a₁) := by dsimp only [q']; abel
    rw [← this, hq'_eq, sub_self]
  rcases smul_eq_zero.mp this with h0 | h0
  · linarith
  · exact hne1 h0

private theorem rayExtent_vertex_or_transverse {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {i j : Fin n} (hij : poly i ≠ poly j) :
    let q := poly j + rayExtent poly (poly j) (poly j - poly i) • (poly j - poly i)
    (∃ k : Fin n, q = poly k) ∨
      ∃ i₁ j₁ i₂ j₂ : Fin n, poly i₁ ≠ poly j₁ ∧ poly i₂ ≠ poly j₂ ∧
        cross (poly j₁ - poly i₁) (poly j₂ - poly i₂) ≠ 0 ∧
        cross (poly j₁ - poly i₁) (q - poly i₁) = 0 ∧
        cross (poly j₂ - poly i₂) (q - poly i₂) = 0 := by
  intro q
  have hd_ne : poly j - poly i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hq_bd : q ∈ poly.boundary ℝ := rayExtent_mem_boundary hs (vertex_mem_polyRegion poly j) hd_ne
  rw [Polygon.boundary, mem_iUnion] at hq_bd
  obtain ⟨e, hqe⟩ := hq_bd
  by_cases hpar : cross (poly j - poly i) (poly (nextVertex e) - poly e) = 0
  · rcases rayExtent_not_open_edge_of_collinear hs (vertex_mem_polyRegion poly j) hd_ne e hpar hqe
      with h1 | h2
    · exact Or.inl ⟨e, h1⟩
    · exact Or.inl ⟨nextVertex e, h2⟩
  · right
    refine ⟨i, j, e, nextVertex e, hij, hs.hasNondegenerateEdges e, hpar, ?_, ?_⟩
    · dsimp only [q]
      have : poly j + rayExtent poly (poly j) (poly j - poly i) • (poly j - poly i) - poly i =
          (1 + rayExtent poly (poly j) (poly j - poly i)) • (poly j - poly i) := by module
      rw [this, cross_smul_right, cross_self, mul_zero]
    · rw [Polygon.edgeSet_eq_image_edgePath] at hqe
      obtain ⟨s, _, hs_eq⟩ := hqe
      have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
      change poly.edgePath ℝ e s = _ at hl
      have : q - poly e = s • (poly (nextVertex e) - poly e) := by rw [← hs_eq, hl]; module
      rw [this, cross_smul_right, cross_self, mul_zero]

/-- Every candidate guard `q ∈ candidateSetQ poly` of a simple polygon is either a vertex of `poly`
or the unique intersection of two non-parallel lines determined by pairs of vertices of `poly`. -/
theorem candidateSetQ_subset_vertexLineInters {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {q : ℂ} (hq : q ∈ candidateSetQ poly) :
    (∃ k : Fin n, q = poly k) ∨
      ∃ i₁ j₁ i₂ j₂ : Fin n, poly i₁ ≠ poly j₁ ∧ poly i₂ ≠ poly j₂ ∧
        cross (poly j₁ - poly i₁) (poly j₂ - poly i₂) ≠ 0 ∧
        cross (poly j₁ - poly i₁) (q - poly i₁) = 0 ∧
        cross (poly j₂ - poly i₂) (q - poly i₂) = 0 := by
  have hext_line : ∀ s ∈ allExtensions poly,
      (∃ (a b : ℂ) (i j : Fin n), s = segment ℝ a b ∧ poly i ≠ poly j ∧
        (∀ z ∈ s, cross (poly j - poly i) (z - poly i) = 0) ∧
        (∃ c : ℝ, c ≠ 0 ∧ b - a = c • (poly j - poly i))) ∨
      (∃ (a b : ℂ) (i j : Fin n), s = segment ℝ a b ∧ poly i ≠ poly j ∧ a = b) := by
    intro s hs_ext
    rw [mem_allExtensions_iff] at hs_ext
    rcases hs_ext with ⟨r, dir, _, rfl⟩ | ⟨r₁, r₂, hne, _, _, _, rfl⟩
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
      by_cases ht0 : t = 0
      · right
        exact ⟨poly r, poly r + t • (poly r - poly uIdx), uIdx, r, hs_eq, hne_ur, by simp [ht0]⟩
      · left
        refine ⟨poly r, poly r + t • (poly r - poly uIdx), uIdx, r, hs_eq, hne_ur, ?_,
          ⟨t, ht0, by abel⟩⟩
        intro z hz; rw [hs_eq, segment_eq_image'] at hz; obtain ⟨θ, _, rfl⟩ := hz
        have : poly r + θ • (poly r + t • (poly r - poly uIdx) - poly r) - poly uIdx =
            (1 + θ * t) • (poly r - poly uIdx) := by module
        rw [this, cross_smul_right, cross_self, mul_zero]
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
      have ht₁_nn : 0 ≤ t₁ := (sees_rayExtent_of_mem hs (vertex_mem_polyRegion poly r₁)
        (neg_ne_zero.mpr (sub_ne_zero.mpr hne_12.symm))).1
      have ht₂_nn : 0 ≤ t₂ := (sees_rayExtent_of_mem hs (vertex_mem_polyRegion poly r₂)
        (sub_ne_zero.mpr hne_12.symm)).1
      have hs_eq : vertexExtensionSeg poly r₁ r₂ =
          segment ℝ (poly r₁ + t₁ • (-d)) (poly r₂ + t₂ • d) := vertexExtensionSeg_eq poly r₁ r₂
      left
      refine ⟨poly r₁ + t₁ • (-d), poly r₂ + t₂ • d, r₁, r₂, hs_eq, hne_12, ?_,
        ⟨1 + t₁ + t₂, by linarith, by dsimp only [d]; module⟩⟩
      intro z hz; rw [hs_eq, segment_eq_image'] at hz; obtain ⟨θ, _, rfl⟩ := hz
      have hsub : poly r₁ + t₁ • (-d) +
          θ • (poly r₂ + t₂ • d - (poly r₁ + t₁ • (-d))) - poly r₁ =
          (-t₁ + θ * (1 + t₁ + t₂)) • d := by dsimp only [d]; module
      rw [hsub, cross_smul_right, cross_self, mul_zero]
  have hext_ends : ∀ s ∈ allExtensions poly, ∀ a b : ℂ, s = segment ℝ a b →
      ∀ z : ℂ, (z = a ∨ z = b) →
      (∃ k : Fin n, z = poly k) ∨
        ∃ i₁ j₁ i₂ j₂ : Fin n, poly i₁ ≠ poly j₁ ∧ poly i₂ ≠ poly j₂ ∧
          cross (poly j₁ - poly i₁) (poly j₂ - poly i₂) ≠ 0 ∧
          cross (poly j₁ - poly i₁) (z - poly i₁) = 0 ∧
          cross (poly j₂ - poly i₂) (z - poly i₂) = 0 := by
    intro s hs_ext a b hs_eq z hz
    have hmem_ext : ∀ (p₁ p₂ : ℂ), segment ℝ a b = segment ℝ p₁ p₂ → z = p₁ ∨ z = p₂ := by
      intro p₁ p₂ hseg
      have hsub1 : ({a, b} : Set ℂ) ⊆ segment ℝ p₁ p₂ := by
        rw [← hseg]; intro w hw; rcases hw with hw | hw
        · rw [hw]; exact left_mem_segment ℝ a b
        · rw [hw]; exact right_mem_segment ℝ a b
      have hsub2 : ({p₁, p₂} : Set ℂ) ⊆ segment ℝ a b := by
        rw [hseg]; intro w hw; rcases hw with hw | hw
        · rw [hw]; exact left_mem_segment ℝ p₁ p₂
        · rw [hw]; exact right_mem_segment ℝ p₁ p₂
      by_cases hab : a = b
      · rw [hab, segment_same] at hseg
        have hp1 : p₁ = b := mem_singleton_iff.mp (hseg.symm ▸ left_mem_segment ℝ p₁ p₂)
        have hzb : z = b := by rcases hz with rfl | rfl <;> simp [hab]
        exact Or.inl (hzb.trans hp1.symm)
      · -- Express `p₁, p₂` via `a, b`; extremes `{0, 1}` force `{a, b} = {p₁, p₂}`.
        rw [segment_eq_image'] at hsub2
        obtain ⟨u₁, hu₁, hp1_eq⟩ := hsub2 (mem_insert _ _)
        obtain ⟨u₂, hu₂, hp2_eq⟩ := hsub2 (mem_insert_of_mem _ (mem_singleton _))
        dsimp only at hp1_eq hp2_eq
        have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
        have hlin_inj : ∀ s t : ℝ, a + s • (b - a) = a + t • (b - a) → s = t := fun s t h => by
          have : (s - t) • (b - a) = 0 := by
            have h' : (a + s • (b - a)) - (a + t • (b - a)) = (s - t) • (b - a) := by module
            rw [← h', h, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hba)
        have ha_in : a ∈ segment ℝ p₁ p₂ := hsub1 (mem_insert _ _)
        have hb_in : b ∈ segment ℝ p₁ p₂ := hsub1 (mem_insert_of_mem _ (mem_singleton _))
        rw [segment_eq_image'] at ha_in hb_in
        obtain ⟨s_a, hsa, ha_eq⟩ := ha_in
        obtain ⟨s_b, hsb, hb_eq⟩ := hb_in
        dsimp only at ha_eq hb_eq
        have ha0 : (1 - s_a) * u₁ + s_a * u₂ = 0 := by
          apply hlin_inj _ 0
          calc a + ((1 - s_a) * u₁ + s_a * u₂) • (b - a)
              = p₁ + s_a • (p₂ - p₁) := by rw [← hp1_eq, ← hp2_eq]; module
            _ = a := ha_eq
            _ = a + (0 : ℝ) • (b - a) := by simp
        have hb1 : (1 - s_b) * u₁ + s_b * u₂ = 1 := by
          apply hlin_inj _ 1
          calc a + ((1 - s_b) * u₁ + s_b * u₂) • (b - a)
              = p₁ + s_b • (p₂ - p₁) := by rw [← hp1_eq, ← hp2_eq]; module
            _ = b := hb_eq
            _ = a + (1 : ℝ) • (b - a) := by simp
        have h0_ex : u₁ = 0 ∨ u₂ = 0 := by
          by_contra hnot; push Not at hnot
          have : 0 < (1 - s_a) * u₁ + s_a * u₂ := by
            have hu1p : 0 < u₁ := lt_of_le_of_ne hu₁.1 hnot.1.symm
            have hu2p : 0 < u₂ := lt_of_le_of_ne hu₂.1 hnot.2.symm
            rcases eq_or_lt_of_le hsa.1 with rfl | hsp
            · linarith
            · nlinarith only [hsp, hsa.2, hu1p, hu2p]
          linarith
        have h1_ex : u₁ = 1 ∨ u₂ = 1 := by
          by_contra hnot; push Not at hnot
          have : (1 - s_b) * u₁ + s_b * u₂ < 1 := by
            have hu1l : u₁ < 1 := lt_of_le_of_ne hu₁.2 hnot.1
            have hu2l : u₂ < 1 := lt_of_le_of_ne hu₂.2 hnot.2
            rcases eq_or_lt_of_le hsb.1 with rfl | hsp
            · linarith
            · nlinarith only [hsp, hsb.2, hu1l, hu2l]
          linarith
        rcases hz with rfl | rfl
        · rcases h0_ex with h0 | h0
          · left; rw [← hp1_eq, h0, zero_smul, add_zero]
          · right; rw [← hp2_eq, h0, zero_smul, add_zero]
        · rcases h1_ex with h1 | h1
          · left; rw [← hp1_eq, h1, one_smul, add_sub_cancel]
          · right; rw [← hp2_eq, h1, one_smul, add_sub_cancel]
    rw [mem_allExtensions_iff] at hs_ext
    rcases hs_ext with ⟨r, dir, _, rfl⟩ | ⟨r₁, r₂, hne, _, _, _, rfl⟩
    · set uIdx := if dir then prevVertex r else nextVertex r
      have hne_ur : poly uIdx ≠ poly r := by
        dsimp only [uIdx]; split_ifs
        · have hnd := hs.hasNondegenerateEdges (prevVertex r)
          change poly (prevVertex r) ≠ poly (nextVertex (prevVertex r)) at hnd
          rwa [nextVertex_prevVertex] at hnd
        · exact (hs.hasNondegenerateEdges r).symm
      have hseg : segment ℝ a b =
          segment ℝ (poly r) (poly r + rayExtent poly (poly r) (poly r - poly uIdx) •
            (poly r - poly uIdx)) := by
        rw [← hs_eq, edgeExtensionSeg_eq, rayExtensionSeg_eq]; dsimp only [uIdx]; split_ifs <;> rfl
      rcases hmem_ext _ _ hseg with rfl | rfl
      · exact Or.inl ⟨r, rfl⟩
      · exact rayExtent_vertex_or_transverse hs hne_ur
    · have hne_12 : poly r₁ ≠ poly r₂ := fun heq => by
        have h1 : poly.boundaryParam (r₁.val : ℝ) = poly.boundaryParam (r₂.val : ℝ) := by
          rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact heq
        have := hs.injOn_boundaryParam
          (show (r₁.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₁.isLt⟩)
          (show (r₂.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₂.isLt⟩) h1
        exact hne (Fin.ext (by exact_mod_cast this))
      have hseg := hs_eq.symm.trans (vertexExtensionSeg_eq poly r₁ r₂)
      rcases hmem_ext _ _ hseg with rfl | rfl
      · have hrew : -(poly r₂ - poly r₁) = poly r₁ - poly r₂ := by abel
        rw [hrew]; exact rayExtent_vertex_or_transverse hs hne_12.symm
      · exact rayExtent_vertex_or_transverse hs hne_12
  rw [mem_candidateSetQ_iff] at hq
  rcases hq with ⟨i, rfl⟩ | ⟨r, dir, _, rfl⟩ | ⟨r₁, r₂, hne, _, _, _, hq3⟩ |
    ⟨s, hs_ext, i, hpi⟩ | ⟨s₁, hs₁, s₂, hs₂, hpi⟩
  · exact Or.inl ⟨i, rfl⟩
  · set uIdx := if dir then prevVertex r else nextVertex r
    have hne_ur : poly uIdx ≠ poly r := by
      dsimp only [uIdx]; split_ifs
      · have hnd := hs.hasNondegenerateEdges (prevVertex r)
        change poly (prevVertex r) ≠ poly (nextVertex (prevVertex r)) at hnd
        rwa [nextVertex_prevVertex] at hnd
      · exact (hs.hasNondegenerateEdges r).symm
    have hq_eq : (let u := if dir then poly (prevVertex r) else poly (nextVertex r)
        poly r + rayExtent poly (poly r) (poly r - u) • (poly r - u)) =
        poly r + rayExtent poly (poly r) (poly r - poly uIdx) • (poly r - poly uIdx) := by
      dsimp only [uIdx]; split_ifs <;> rfl
    rw [hq_eq]; exact rayExtent_vertex_or_transverse hs hne_ur
  · have hne_12 : poly r₁ ≠ poly r₂ := fun heq => by
      have h1 : poly.boundaryParam (r₁.val : ℝ) = poly.boundaryParam (r₂.val : ℝ) := by
        rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact heq
      have := hs.injOn_boundaryParam
        (show (r₁.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₁.isLt⟩)
        (show (r₂.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₂.isLt⟩) h1
      exact hne (Fin.ext (by exact_mod_cast this))
    rcases hq3 with rfl | rfl
    · have hrew : -(poly r₂ - poly r₁) = poly r₁ - poly r₂ := by abel
      rw [hrew]; exact rayExtent_vertex_or_transverse hs hne_12.symm
    · exact rayExtent_vertex_or_transverse hs hne_12
  · have hpi_eq : s ∩ poly.edgeSet ℝ i = {q} := isProperSegInter_iff.mp hpi
    have hq_mem : q ∈ s ∩ poly.edgeSet ℝ i := hpi_eq ▸ mem_singleton q
    have hedge_seg : poly.edgeSet ℝ i = segment ℝ (poly i) (poly (nextVertex i)) := by
      ext z; rw [Polygon.edgeSet_eq_image_edgePath, segment_eq_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hl := AffineMap.lineMap_apply_module (poly i) (poly (nextVertex i)) t
        change poly.edgePath ℝ i t = _ at hl
        exact ⟨t, ht, hl.symm⟩
      · rintro ⟨t, ht, rfl⟩
        have hl := AffineMap.lineMap_apply_module (poly i) (poly (nextVertex i)) t
        change poly.edgePath ℝ i t = _ at hl
        exact ⟨t, ht, hl⟩
    rcases hext_line s hs_ext with ⟨a, b, i₁, j₁, hs_eq, hne1, hline1, c, hc, hba⟩ |
      ⟨a, b, _, _, hs_eq, _, hab⟩
    · by_cases hpar : cross (poly j₁ - poly i₁) (poly (nextVertex i) - poly i) = 0
      · have hpar_ab : cross (b - a) (poly (nextVertex i) - poly i) = 0 := by
          rw [hba, cross_smul_left, hpar, mul_zero]
        have hpi' : segment ℝ a b ∩ segment ℝ (poly i) (poly (nextVertex i)) = {q} := by
          rw [← hs_eq, ← hedge_seg]; exact hpi_eq
        rcases eq_endpoint_of_collinear_singleton_inter hpar_ab hpi' with h1 | h2 | h3 | h4
        · exact hext_ends s hs_ext a b hs_eq q (Or.inl h1)
        · exact hext_ends s hs_ext a b hs_eq q (Or.inr h2)
        · exact Or.inl ⟨i, h3⟩
        · exact Or.inl ⟨nextVertex i, h4⟩
      · right
        refine ⟨i₁, j₁, i, nextVertex i, hne1, hs.hasNondegenerateEdges i, hpar,
          hline1 q hq_mem.1, ?_⟩
        have hqe := hq_mem.2; rw [hedge_seg, segment_eq_image'] at hqe
        obtain ⟨t, _, rfl⟩ := hqe
        rw [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]
    · have hqa : q = a := by
        have := hq_mem.1; rw [hs_eq, ← hab, segment_same] at this; exact this
      exact hext_ends s hs_ext a b hs_eq q (Or.inl hqa)
  · have hpi_eq : s₁ ∩ s₂ = {q} := isProperSegInter_iff.mp hpi
    have hq_mem : q ∈ s₁ ∩ s₂ := hpi_eq ▸ mem_singleton q
    rcases hext_line s₁ hs₁ with ⟨a₁, b₁, i₁, j₁, hs1_eq, hne1, hline1, c₁, hc₁, hba1⟩ |
      ⟨a₁, b₁, _, _, hs1_eq, _, hab1⟩
    · rcases hext_line s₂ hs₂ with ⟨a₂, b₂, i₂, j₂, hs2_eq, hne2, hline2, c₂, hc₂, hba2⟩ |
        ⟨a₂, b₂, _, _, hs2_eq, _, hab2⟩
      · by_cases hpar : cross (poly j₁ - poly i₁) (poly j₂ - poly i₂) = 0
        · have hpar_ab : cross (b₁ - a₁) (b₂ - a₂) = 0 := by
            rw [hba1, hba2, cross_smul_left, cross_smul_right, hpar, mul_zero, mul_zero]
          have hpi' : segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ = {q} := by
            rw [← hs1_eq, ← hs2_eq]; exact hpi_eq
          rcases eq_endpoint_of_collinear_singleton_inter hpar_ab hpi' with h1 | h2 | h3 | h4
          · exact hext_ends s₁ hs₁ a₁ b₁ hs1_eq q (Or.inl h1)
          · exact hext_ends s₁ hs₁ a₁ b₁ hs1_eq q (Or.inr h2)
          · exact hext_ends s₂ hs₂ a₂ b₂ hs2_eq q (Or.inl h3)
          · exact hext_ends s₂ hs₂ a₂ b₂ hs2_eq q (Or.inr h4)
        · exact Or.inr ⟨i₁, j₁, i₂, j₂, hne1, hne2, hpar, hline1 q hq_mem.1, hline2 q hq_mem.2⟩
      · have hqa : q = a₂ := by
          have := hq_mem.2; rw [hs2_eq, ← hab2, segment_same] at this; exact this
        exact hext_ends s₂ hs₂ a₂ b₂ hs2_eq q (Or.inl hqa)
    · have hqa : q = a₁ := by
        have := hq_mem.1; rw [hs1_eq, ← hab1, segment_same] at this; exact this
      exact hext_ends s₁ hs₁ a₁ b₁ hs1_eq q (Or.inl hqa)

/-- Every potential first endpoint `x ∈ potentialFirstEndpoints poly q` (for `q ∈ polyRegion poly`)
is either a polygon vertex or the unique transverse intersection of a ray `line(q, poly r)` with
an edge `e` of `poly`. -/
theorem potentialFirstEndpoints_subset_lineInters {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {q x : ℂ} (hq : q ∈ polyRegion poly)
    (hx : x ∈ potentialFirstEndpoints poly q) :
    (∃ k : Fin n, x = poly k) ∨
      ∃ r e : Fin n, poly r ≠ q ∧ x ∈ poly.edgeSet ℝ e ∧
        cross (poly r - q) (poly (nextVertex e) - poly e) ≠ 0 ∧
        cross (poly r - q) (x - q) = 0 := by
  rw [mem_potentialFirstEndpoints_iff] at hx
  obtain ⟨hx_bd, r, _, _, rfl | ⟨hr_ne, rfl⟩⟩ := hx
  · exact Or.inl ⟨r, rfl⟩
  · rw [Polygon.boundary, mem_iUnion] at hx_bd
    obtain ⟨e, hxe⟩ := hx_bd
    by_cases hpar : cross (poly r - q) (poly (nextVertex e) - poly e) = 0
    · rcases rayExtent_not_open_edge_of_collinear hs hq (sub_ne_zero.mpr hr_ne) e hpar hxe
        with h1 | h2
      · exact Or.inl ⟨e, h1⟩
      · exact Or.inl ⟨nextVertex e, h2⟩
    · right
      refine ⟨r, e, hr_ne, hxe, hpar, ?_⟩
      rw [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]

end Papers.arxiv_2412_15053
