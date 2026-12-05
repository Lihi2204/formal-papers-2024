module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Subpath
public import Papers.arxiv_2409_16279.Defs

import PaperLib.Topology.Path.Arc

/-!
# Planarisation of 1-Planar Drawings and Concrete Intended-Domain Witnesses

Constructs the planarised 1-plane graph `PlanarizedOnePlane G` from any 1-planar topological
drawing `IsOnePlanarDrawing G ν γ` by replacing each crossing point with a degree-4 dummy vertex
and subdividing its two crossed edge arcs via `Path.subpath`, proving planarity and transferring
local transverse separation onto the four incident half-edges, all under standard Lean axioms. Also
exhibits concrete non-degenerate intended-domain witnesses with actual transverse crossings: a
1-planar drawing of `K₄` in $\hat{\mathcal{G}}$ whose planarisation already has all kite edges, and
a connected 7-vertex 1-planar graph with exactly one $\times$-crossing.

## Main declarations

- Canonical crossing data and planarisation construction:
  `CrossingPair`, `exists_crossingQuad_and_params`, `crossingQuad`, `crossingQuad_adj_one`,
  `crossingQuad_adj_two`, `crossingQuad_edgePair`, `exists_crossingParams`, `crossingParam₁`,
  `crossingParam₂`, `crossingParam₁_mem_Ioo`, `crossingParam₂_mem_Ioo`, `crossingPt`,
  `crossingPt_def`, `crossingPt_eq_one`, `crossingPt_eq_two`, `crossingPt_mem_inter`,
  `crossingPt_eq_of_mem_inter`, `crossingPt_injective`, `crossingPt_ne_vertex`,
  `crossingQuad_unique_of_isOpposite`, `halfEdgePath`, `planarizedGraph`, `planarizedPos`,
  `planarizedArc`, `planarizedGraph_isPlanar`, `planarizedGraph_transverse_at`,
  `planarizedOfDrawing`, `planarizedOfDrawing_C`, `planarizedOfDrawing_quad`,
  `planarizedOfDrawing_quad_edgePair`, `planarizedOfDrawing_ν_inl`, `planarizedOfDrawing_ν_inr`,
  `planarizedOfDrawing_pGraph_adj_inl_iff`, `planarizedOfDrawing_pGraph_adj_inl_iff_uncrossed`,
  `hasConsecutiveEdge_iff_planarizedOfDrawing`,
  `isXCrossing_iff_not_exists_consecutive_planarizedOfDrawing`,
  `not_isXCrossing_iff_exists_consecutive_planarizedOfDrawing`,
  `hasConsecutiveEdge_planarizedOfDrawing`, `xCrossingCount_eq_ncard_planarizedOfDrawing`.
- Concrete non-degenerate intended-domain witnesses:
  `witnessK4Pos`, `witnessK4Arc`, `isOnePlanarDrawing_witnessK4`, `edgePairCrosses_witnessK4`,
  `isXCrossingFree_witnessK4`, `inGHat_completeGraph_fin4`,
  `hasAllKiteEdges_planarized_witnessK4`, `witnessOneXGraph`, `witnessOneXPos`, `witnessOneXArc`,
  `connected_witnessOneXGraph`, `isOnePlanarDrawing_witnessOneXGraph`,
  `xCrossingCount_witnessOneXGraph`, `hasAtMostGammaXCrossings_witnessOneXGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16279

open Complex Function Set SimpleGraph
open scoped unitInterval

universe u

/-! ### 1. Planarised 1-Plane Graph from a 1-Planar Topological Drawing -/

section PlanarisationConstruction

variable {V : Type u} {G : SimpleGraph V} {ν : V → ℂ}
  {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}

/-- The subtype of unordered edge pairs of `G` that cross in the drawing `(ν, γ)`. -/
abbrev CrossingPair (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Type u :=
  {p : Sym2 (Sym2 V) // G.EdgePairCrosses ν γ p}

/-- Every crossing edge pair in a 1-planar drawing admits a `CrossingQuad` of four pairwise
distinct endpoints together with interior crossing parameters on both edge arcs. -/
theorem exists_crossingQuad_and_params (hD : IsOnePlanarDrawing G ν γ)
    (c : CrossingPair G ν γ) :
    ∃ (q : CrossingQuad V),
      G.Adj q.u₁ q.v₁ ∧ G.Adj q.u₂ q.v₂ ∧ q.edgePair = c.1 ∧
        ∃ t₁ t₂ : I, t₁ ∈ Ioo (0 : I) 1 ∧ t₂ ∈ Ioo (0 : I) 1 ∧
          ∀ (h₁ : G.Adj q.u₁ q.v₁) (h₂ : G.Adj q.u₂ q.v₂), γ h₁ t₁ = γ h₂ t₂ := by
  obtain ⟨u₁, v₁, u₂, v₂, h₁, h₂, hp, -, z, ⟨t₁, ht₁, hz₁⟩, ⟨t₂, ht₂, hz₂⟩⟩ := c.2
  have hdisj := hD.isGoodDrawing.disjoint_of_edgePairCrosses (hp ▸ c.2)
  let q : CrossingQuad V :=
    { u₁ := u₁, v₁ := v₁, u₂ := u₂, v₂ := v₂
      ne_u₁_v₁ := h₁.ne, ne_u₂_v₂ := h₂.ne
      ne_u₁_u₂ := fun e ↦ hdisj u₁ ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
      ne_u₁_v₂ := fun e ↦ hdisj u₁ ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_right _ _⟩
      ne_v₁_u₂ := fun e ↦ hdisj v₁ ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_left _ _⟩
      ne_v₁_v₂ := fun e ↦ hdisj v₁ ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_right _ _⟩ }
  exact ⟨q, h₁, h₂, hp.symm, t₁, t₂, ht₁, ht₂, fun _ _ ↦ hz₁.trans hz₂.symm⟩

/-- Canonical crossing quadruple extracted from a crossing edge pair `c : CrossingPair G ν γ`. -/
noncomputable def crossingQuad (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    CrossingQuad V :=
  (exists_crossingQuad_and_params hD c).choose

/-- The first opposite pair of `crossingQuad hD c` is an edge of `G`. -/
theorem crossingQuad_adj_one (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    G.Adj (crossingQuad hD c).u₁ (crossingQuad hD c).v₁ :=
  (exists_crossingQuad_and_params hD c).choose_spec.1

/-- The second opposite pair of `crossingQuad hD c` is an edge of `G`. -/
theorem crossingQuad_adj_two (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    G.Adj (crossingQuad hD c).u₂ (crossingQuad hD c).v₂ :=
  (exists_crossingQuad_and_params hD c).choose_spec.2.1

/-- The unordered edge pair of `crossingQuad hD c` recovers `c.1`. -/
theorem crossingQuad_edgePair (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    (crossingQuad hD c).edgePair = c.1 :=
  (exists_crossingQuad_and_params hD c).choose_spec.2.2.1

private lemma crossingQuad_edges_ne (q : CrossingQuad V) :
    s(q.u₁, q.v₁) ≠ s(q.u₂, q.v₂) := fun heq ↦
  (Sym2.eq_iff.mp heq).elim (fun h ↦ q.ne_u₁_u₂ h.1) (fun h ↦ q.ne_u₁_v₂ h.1)

/-- Existence of interior crossing parameters along the two canonical crossed edges of `c`. -/
theorem exists_crossingParams (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    ∃ t₁ t₂ : I, t₁ ∈ Ioo (0 : I) 1 ∧ t₂ ∈ Ioo (0 : I) 1 ∧
      γ (crossingQuad_adj_one hD c) t₁ = γ (crossingQuad_adj_two hD c) t₂ := by
  obtain ⟨t₁, t₂, ht₁, ht₂, heq⟩ := (exists_crossingQuad_and_params hD c).choose_spec.2.2.2
  exact ⟨t₁, t₂, ht₁, ht₂, heq (crossingQuad_adj_one hD c) (crossingQuad_adj_two hD c)⟩

/-- Unique interior crossing parameter along the first crossed edge of `crossingQuad hD c`. -/
noncomputable def crossingParam₁ (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) : I :=
  (exists_crossingParams hD c).choose

/-- Unique interior crossing parameter along the second crossed edge of `crossingQuad hD c`. -/
noncomputable def crossingParam₂ (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) : I :=
  (exists_crossingParams hD c).choose_spec.choose

/-- `crossingParam₁ hD c` lies strictly in `(0, 1)`. -/
theorem crossingParam₁_mem_Ioo (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    crossingParam₁ hD c ∈ Ioo (0 : I) 1 :=
  (exists_crossingParams hD c).choose_spec.choose_spec.1

/-- `crossingParam₂ hD c` lies strictly in `(0, 1)`. -/
theorem crossingParam₂_mem_Ioo (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    crossingParam₂ hD c ∈ Ioo (0 : I) 1 :=
  (exists_crossingParams hD c).choose_spec.choose_spec.2.1

/-- The unique interior crossing point in `ℂ` of the crossing edge pair `c`. -/
noncomputable def crossingPt (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) : ℂ :=
  γ (crossingQuad_adj_one hD c) (crossingParam₁ hD c)

/-- Definitional expansion of `crossingPt`. -/
theorem crossingPt_def (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    crossingPt hD c = γ (crossingQuad_adj_one hD c) (crossingParam₁ hD c) := rfl

/-- Evaluation of `crossingPt hD c` along the first crossed edge. -/
theorem crossingPt_eq_one (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    crossingPt hD c = γ (crossingQuad_adj_one hD c) (crossingParam₁ hD c) := rfl

/-- Evaluation of `crossingPt hD c` along the second crossed edge. -/
theorem crossingPt_eq_two (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    crossingPt hD c = γ (crossingQuad_adj_two hD c) (crossingParam₂ hD c) :=
  (exists_crossingParams hD c).choose_spec.choose_spec.2.2

/-- `crossingPt hD c` lies in the open interior intersection of the two crossed edge arcs. -/
theorem crossingPt_mem_inter (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) :
    crossingPt hD c ∈ (γ (crossingQuad_adj_one hD c) '' Ioo (0 : I) 1) ∩
      (γ (crossingQuad_adj_two hD c) '' Ioo (0 : I) 1) :=
  ⟨⟨crossingParam₁ hD c, crossingParam₁_mem_Ioo hD c, rfl⟩,
    ⟨crossingParam₂ hD c, crossingParam₂_mem_Ioo hD c, (crossingPt_eq_two hD c).symm⟩⟩

/-- Any interior point shared by the two edges of `c` equals `crossingPt hD c`. -/
theorem crossingPt_eq_of_mem_inter (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {z : ℂ}
    (hp : s(s(u₁, v₁), s(u₂, v₂)) = c.1)
    (hz : z ∈ (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)) :
    z = crossingPt hD c := by
  have h1 := crossingQuad_adj_one hD c; have h2 := crossingQuad_adj_two hD c
  have hz' : z ∈ (γ h1 '' Ioo (0 : I) 1) ∩ (γ h2 '' Ioo (0 : I) 1) := by
    rcases Sym2.eq_iff.mp ((crossingQuad_edgePair hD c).trans hp.symm) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rwa [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h1 h₁ ha,
        hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h2 h₂ hb]
    · rw [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h1 h₂ ha,
        hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h2 h₁ hb, inter_comm]
      exact hz
  exact hD.subsingleton_inter_image_Ioo h1 h2 (crossingQuad_edges_ne _) hz'
    (crossingPt_mem_inter hD c)

/-- Distinct crossing edge pairs in a 1-planar drawing have distinct crossing points. -/
theorem crossingPt_injective (hD : IsOnePlanarDrawing G ν γ) : Injective (crossingPt hD) := by
  intro c₁ c₂ heq
  apply Subtype.ext
  rw [← crossingQuad_edgePair hD c₁, ← crossingQuad_edgePair hD c₂]
  exact hD.edgePair_eq_of_mem_inter (crossingQuad_adj_one hD c₁) (crossingQuad_adj_two hD c₁)
    (crossingQuad_adj_one hD c₂) (crossingQuad_adj_two hD c₂)
    (crossingQuad_edges_ne _) (crossingQuad_edges_ne _)
    (crossingPt_mem_inter hD c₁) (heq ▸ crossingPt_mem_inter hD c₂)

/-- No crossing point coincides with any placed original vertex. -/
theorem crossingPt_ne_vertex (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ) (v : V) :
    crossingPt hD c ≠ ν v := fun heq ↦
  hD.isGoodDrawing.vertex_notMem_image_Ioo (crossingQuad_adj_one hD c) v
    (heq ▸ (crossingPt_mem_inter hD c).1)

/-- In a 1-planar drawing, each edge of `G` belongs to at most one crossing quadruple. -/
theorem crossingQuad_unique_of_isOpposite (hD : IsOnePlanarDrawing G ν γ)
    {c₁ c₂ : CrossingPair G ν γ} {a b : V}
    (h₁ : (crossingQuad hD c₁).IsOpposite a b) (h₂ : (crossingQuad hD c₂).IsOpposite a b) :
    c₁ = c₂ := by
  have hstep : ∀ (c : CrossingPair G ν γ), (crossingQuad hD c).IsOpposite a b →
      ∃ (hab : G.Adj a b) (x y : V) (hxy : G.Adj x y),
        c.1 = s(s(a, b), s(x, y)) ∧ s(a, b) ≠ s(x, y) ∧
        crossingPt hD c ∈ (γ hab '' Ioo (0 : I) 1) ∩ (γ hxy '' Ioo (0 : I) 1) := by
    intro c hopp
    set q := crossingQuad hD c
    have he₁ := crossingQuad_adj_one hD c; have he₂ := crossingQuad_adj_two hD c
    have hne := crossingQuad_edges_ne q; have hmem := crossingPt_mem_inter hD c
    rcases (q.isOpposite_iff_mk_eq a b).mp hopp with heq | heq
    · have hab : G.Adj a b := (Sym2.eq_iff.mp heq).elim
        (fun ⟨r, s⟩ ↦ r ▸ s ▸ he₁) (fun ⟨r, s⟩ ↦ r ▸ s ▸ he₁.symm)
      refine ⟨hab, q.u₂, q.v₂, he₂,
        by rw [← crossingQuad_edgePair hD c, CrossingQuad.edgePair_def, heq],
        heq.symm ▸ hne, by rwa [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq hab he₁ heq]⟩
    · have hab : G.Adj a b := (Sym2.eq_iff.mp heq).elim
        (fun ⟨r, s⟩ ↦ r ▸ s ▸ he₂) (fun ⟨r, s⟩ ↦ r ▸ s ▸ he₂.symm)
      refine ⟨hab, q.u₁, q.v₁, he₁,
        by rw [← crossingQuad_edgePair hD c, CrossingQuad.edgePair_def, heq, Sym2.eq_swap],
        heq.symm ▸ hne.symm, ?_⟩
      rw [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq hab he₂ heq]; exact ⟨hmem.2, hmem.1⟩
  obtain ⟨hab, x₁, y₁, hxy₁, hc₁, hne₁, hpt₁⟩ := hstep c₁ h₁
  obtain ⟨_, x₂, y₂, hxy₂, hc₂, hne₂, hpt₂⟩ := hstep c₂ h₂
  have hxy_eq := (hD.unique_crossing hab hxy₁ hxy₂ hne₁ hne₂ hpt₁ hpt₂).1
  exact Subtype.ext (hc₁.trans (by rw [hxy_eq]; exact hc₂.symm))

private lemma subpath_zero_image_Ioo {x y : ℂ} {α : _root_.Path x y} (hα : Injective α)
    {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    (α.subpath t₀ 0) '' Ioo (0 : I) 1 = α '' Ioo (0 : I) t₀ := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
      ((_root_.Path.injective_subpath_iff hα t₀ 0).mpr ht₀.1.ne'),
    _root_.Path.range_subpath_of_ge _ _ _ (unitInterval.nonneg t₀)]
  ext z
  simp only [mem_sdiff, mem_image, mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨⟨s, ⟨h0, ht⟩, rfl⟩, hn₁, hn₂⟩
    exact ⟨s, ⟨lt_of_le_of_ne h0 fun h ↦ hn₂ (congrArg α h.symm),
      lt_of_le_of_ne ht fun h ↦ hn₁ (congrArg α h)⟩, rfl⟩
  · rintro ⟨s, ⟨h0, ht⟩, rfl⟩
    exact ⟨⟨s, ⟨h0.le, ht.le⟩, rfl⟩, fun h ↦ ht.ne (hα h), fun h ↦ h0.ne' (hα h)⟩

private lemma subpath_one_image_Ioo {x y : ℂ} {α : _root_.Path x y} (hα : Injective α)
    {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    (α.subpath t₀ 1) '' Ioo (0 : I) 1 = α '' Ioo t₀ (1 : I) := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
      ((_root_.Path.injective_subpath_iff hα t₀ 1).mpr ht₀.2.ne),
    _root_.Path.range_subpath_of_le _ _ _ (unitInterval.le_one t₀)]
  ext z
  simp only [mem_sdiff, mem_image, mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨⟨s, ⟨ht, h1⟩, rfl⟩, hn₁, hn₂⟩
    exact ⟨s, ⟨lt_of_le_of_ne ht fun h ↦ hn₁ (congrArg α h.symm),
      lt_of_le_of_ne h1 fun h ↦ hn₂ (congrArg α h)⟩, rfl⟩
  · rintro ⟨s, ⟨ht, h1⟩, rfl⟩
    exact ⟨⟨s, ⟨ht.le, h1.le⟩, rfl⟩, fun h ↦ ht.ne' (hα h), fun h ↦ h1.ne (hα h)⟩

private lemma image_Ioo_sub_sdiff {x y : ℂ} {α : _root_.Path x y} (hα : Injective α)
    {t₀ : I} {S : Set I} (hS : S ⊆ Ioo (0 : I) 1) (ht : t₀ ∉ S) :
    α '' S ⊆ (α '' Ioo (0 : I) 1) \ {α t₀} :=
  fun _ ⟨s, hs, hse⟩ ↦ ⟨⟨s, hS hs, hse⟩, fun heq ↦ ht (hα (hse.trans heq) ▸ hs)⟩

private lemma exitsBallAt_subpath_zero {x y z₀ : ℂ} {ε : ℝ} {α : _root_.Path x y}
    {s_l t₀ s_r : I} (hs_l_pos : 0 < s_l) (hs_l_lt : s_l < t₀) (ht₀_lt : t₀ < s_r)
    (hsrc : z₀ = α t₀) (hball : ∀ t : I, t ∈ Ioo s_l s_r ↔ α t ∈ Metric.ball z₀ ε)
    (hsph : α s_l ∈ Metric.sphere z₀ ε)
    (hout : ∀ t : I, t ∉ Icc s_l s_r → α t ∉ Metric.closedBall z₀ ε) :
    ∃ u : I, ExitsBallAt z₀ ε ((α.subpath t₀ 0).cast hsrc α.source.symm) u ∧
      ((α.subpath t₀ 0).cast hsrc α.source.symm) u = α s_l := by
  have hsl_r : (0 : ℝ) < s_l := hs_l_pos; have hlt_r : (s_l : ℝ) < t₀ := hs_l_lt
  have htr_r : (t₀ : ℝ) < s_r := ht₀_lt; have ht₀_pos : (0 : ℝ) < t₀ := hsl_r.trans hlt_r
  let u_val : ℝ := ((t₀ : ℝ) - s_l) / t₀
  have hu_pos : 0 < u_val := div_pos (sub_pos.mpr hlt_r) ht₀_pos
  have hu_lt : u_val < 1 := (div_lt_one ht₀_pos).mpr (by linarith)
  let u : I := ⟨u_val, hu_pos.le, hu_lt.le⟩
  have hcomb : ∀ r : I, ((Icc.convexComb t₀ 0 r : I) : ℝ) = (1 - (r : ℝ)) * t₀ := fun r ↦ by
    simp [Icc.coe_convexComb]
  have hcomb_u : Icc.convexComb t₀ 0 u = s_l := by
    apply Subtype.ext; rw [hcomb u]; dsimp only [u, u_val]
    have : (t₀ : ℝ) ≠ 0 := ht₀_pos.ne'; field_simp; ring
  have h1 : (1 - u_val) * (t₀ : ℝ) = s_l := by rw [← hcomb u, hcomb_u]
  refine ⟨u, ⟨⟨hu_pos, hu_lt⟩, by change α _ ∈ _; rwa [hcomb_u], fun r hr ↦ ?_, fun r hr ↦ ?_⟩,
    by change α _ = _; rw [hcomb_u]⟩
  · change α (Icc.convexComb t₀ 0 r) ∈ Metric.ball z₀ ε; rw [← hball]
    have hr_val : (r : ℝ) < u_val := hr
    exact ⟨show (s_l : ℝ) < _ by rw [hcomb r]; nlinarith,
      show _ < (s_r : ℝ) by rw [hcomb r]; nlinarith [unitInterval.nonneg r]⟩
  · change α (Icc.convexComb t₀ 0 r) ∉ Metric.closedBall z₀ ε
    refine hout _ fun hmem ↦ ?_
    have hle : (s_l : ℝ) ≤ ((Icc.convexComb t₀ 0 r : I) : ℝ) := hmem.1
    have hr_val : u_val < (r : ℝ) := hr; rw [hcomb r] at hle; nlinarith

private lemma exitsBallAt_subpath_one {x y z₀ : ℂ} {ε : ℝ} {α : _root_.Path x y}
    {s_l t₀ s_r : I} (hs_l_lt : s_l < t₀) (ht₀_lt : t₀ < s_r) (hs_r_lt : s_r < 1)
    (hsrc : z₀ = α t₀) (hball : ∀ t : I, t ∈ Ioo s_l s_r ↔ α t ∈ Metric.ball z₀ ε)
    (hsph : α s_r ∈ Metric.sphere z₀ ε)
    (hout : ∀ t : I, t ∉ Icc s_l s_r → α t ∉ Metric.closedBall z₀ ε) :
    ∃ u : I, ExitsBallAt z₀ ε ((α.subpath t₀ 1).cast hsrc α.target.symm) u ∧
      ((α.subpath t₀ 1).cast hsrc α.target.symm) u = α s_r := by
  have hsl_r : (s_l : ℝ) < t₀ := hs_l_lt; have htr_r : (t₀ : ℝ) < s_r := ht₀_lt
  have hsr1_r : (s_r : ℝ) < 1 := hs_r_lt; have h1t₀_pos : (0 : ℝ) < 1 - t₀ := by linarith
  let u_val : ℝ := ((s_r : ℝ) - t₀) / (1 - t₀)
  have hu_pos : 0 < u_val := div_pos (sub_pos.mpr htr_r) h1t₀_pos
  have hu_lt : u_val < 1 := (div_lt_one h1t₀_pos).mpr (by linarith)
  let u : I := ⟨u_val, hu_pos.le, hu_lt.le⟩
  have hcomb : ∀ r : I, ((Icc.convexComb t₀ 1 r : I) : ℝ) = (t₀ : ℝ) + (r : ℝ) * (1 - t₀) :=
    fun r ↦ by simp [Icc.coe_convexComb]; ring
  have hcomb_u : Icc.convexComb t₀ 1 u = s_r := by
    apply Subtype.ext; rw [hcomb u]; dsimp only [u, u_val]
    have : 1 - (t₀ : ℝ) ≠ 0 := h1t₀_pos.ne'; field_simp; ring
  have h1 : (t₀ : ℝ) + u_val * (1 - t₀) = s_r := by rw [← hcomb u, hcomb_u]
  refine ⟨u, ⟨⟨hu_pos, hu_lt⟩, by change α _ ∈ _; rwa [hcomb_u], fun r hr ↦ ?_, fun r hr ↦ ?_⟩,
    by change α _ = _; rw [hcomb_u]⟩
  · change α (Icc.convexComb t₀ 1 r) ∈ Metric.ball z₀ ε; rw [← hball]
    have hr_val : (r : ℝ) < u_val := hr
    exact ⟨show (s_l : ℝ) < _ by rw [hcomb r]; nlinarith [unitInterval.nonneg r],
      show _ < (s_r : ℝ) by rw [hcomb r]; nlinarith⟩
  · change α (Icc.convexComb t₀ 1 r) ∉ Metric.closedBall z₀ ε
    refine hout _ fun hmem ↦ ?_
    have hle : ((Icc.convexComb t₀ 1 r : I) : ℝ) ≤ s_r := hmem.2
    have hr_val : u_val < (r : ℝ) := hr; rw [hcomb r] at hle; nlinarith

/-- Half-edge arc from the dummy vertex `crossingPt hD c` to an endpoint `v` of
`crossingQuad hD c`, obtained as the corresponding `Path.subpath` of the crossed edge arc. -/
noncomputable def halfEdgePath (hD : IsOnePlanarDrawing G ν γ)
    (c : CrossingPair G ν γ) (v : V) (hv : v ∈ (crossingQuad hD c).endpoints) :
    _root_.Path (crossingPt hD c) (ν v) :=
  let q := crossingQuad hD c
  let h₁ := crossingQuad_adj_one hD c; let h₂ := crossingQuad_adj_two hD c
  let t₁ := crossingParam₁ hD c; let t₂ := crossingParam₂ hD c
  @dite _ (v = q.u₁) (Classical.propDecidable _)
    (fun h ↦ ((γ h₁).subpath t₁ 0).cast (crossingPt_eq_one hD c) (by rw [h, (γ h₁).source]))
    (fun h ↦ @dite _ (v = q.v₁) (Classical.propDecidable _)
      (fun h' ↦ ((γ h₁).subpath t₁ 1).cast (crossingPt_eq_one hD c) (by rw [h', (γ h₁).target]))
      (fun h' ↦ @dite _ (v = q.u₂) (Classical.propDecidable _)
        (fun h'' ↦ ((γ h₂).subpath t₂ 0).cast (crossingPt_eq_two hD c)
          (by rw [h'', (γ h₂).source]))
        (fun h'' ↦
          have hv₂ : v = q.v₂ := by
            rcases CrossingQuad.mem_endpoints_iff.mp hv with rfl | rfl | rfl | rfl
            · exact (h rfl).elim
            · exact (h' rfl).elim
            · exact (h'' rfl).elim
            · rfl
          ((γ h₂).subpath t₂ 1).cast (crossingPt_eq_two hD c) (by rw [hv₂, (γ h₂).target]))))

private lemma halfEdgePath_u₁ (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ)
    (hv : (crossingQuad hD c).u₁ ∈ (crossingQuad hD c).endpoints) :
    halfEdgePath hD c (crossingQuad hD c).u₁ hv =
      ((γ (crossingQuad_adj_one hD c)).subpath (crossingParam₁ hD c) 0).cast
        (crossingPt_eq_one hD c) (γ (crossingQuad_adj_one hD c)).source.symm := by
  simp [halfEdgePath]

private lemma halfEdgePath_v₁ (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ)
    (hv : (crossingQuad hD c).v₁ ∈ (crossingQuad hD c).endpoints) :
    halfEdgePath hD c (crossingQuad hD c).v₁ hv =
      ((γ (crossingQuad_adj_one hD c)).subpath (crossingParam₁ hD c) 1).cast
        (crossingPt_eq_one hD c) (γ (crossingQuad_adj_one hD c)).target.symm := by
  simp [halfEdgePath, (crossingQuad hD c).ne_u₁_v₁.symm]

private lemma halfEdgePath_u₂ (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ)
    (hv : (crossingQuad hD c).u₂ ∈ (crossingQuad hD c).endpoints) :
    halfEdgePath hD c (crossingQuad hD c).u₂ hv =
      ((γ (crossingQuad_adj_two hD c)).subpath (crossingParam₂ hD c) 0).cast
        (crossingPt_eq_two hD c) (γ (crossingQuad_adj_two hD c)).source.symm := by
  simp [halfEdgePath, (crossingQuad hD c).ne_u₁_u₂.symm, (crossingQuad hD c).ne_v₁_u₂.symm]

private lemma halfEdgePath_v₂ (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ)
    (hv : (crossingQuad hD c).v₂ ∈ (crossingQuad hD c).endpoints) :
    halfEdgePath hD c (crossingQuad hD c).v₂ hv =
      ((γ (crossingQuad_adj_two hD c)).subpath (crossingParam₂ hD c) 1).cast
        (crossingPt_eq_two hD c) (γ (crossingQuad_adj_two hD c)).target.symm := by
  simp [halfEdgePath, (crossingQuad hD c).ne_u₁_v₂.symm, (crossingQuad hD c).ne_v₁_v₂.symm,
    (crossingQuad hD c).ne_u₂_v₂.symm]

private lemma halfEdgePath_injective (hD : IsOnePlanarDrawing G ν γ)
    (c : CrossingPair G ν γ) (v : V) (hv : v ∈ (crossingQuad hD c).endpoints) :
    Injective (halfEdgePath hD c v hv) := by
  rcases CrossingQuad.mem_endpoints_iff.mp hv with rfl | rfl | rfl | rfl
  · rw [halfEdgePath_u₁]; exact (_root_.Path.injective_subpath_iff
      (hD.isGoodDrawing.injective_arc _) _ _).mpr (crossingParam₁_mem_Ioo hD c).1.ne'
  · rw [halfEdgePath_v₁]; exact (_root_.Path.injective_subpath_iff
      (hD.isGoodDrawing.injective_arc _) _ _).mpr (crossingParam₁_mem_Ioo hD c).2.ne
  · rw [halfEdgePath_u₂]; exact (_root_.Path.injective_subpath_iff
      (hD.isGoodDrawing.injective_arc _) _ _).mpr (crossingParam₂_mem_Ioo hD c).1.ne'
  · rw [halfEdgePath_v₂]; exact (_root_.Path.injective_subpath_iff
      (hD.isGoodDrawing.injective_arc _) _ _).mpr (crossingParam₂_mem_Ioo hD c).2.ne

private lemma halfEdgePath_image_Ioo_subset_edge (hD : IsOnePlanarDrawing G ν γ)
    (c : CrossingPair G ν γ) (v : V) (hv : v ∈ (crossingQuad hD c).endpoints) :
    ∃ (a b : V) (hab : G.Adj a b), (crossingQuad hD c).IsOpposite a b ∧
      range (halfEdgePath hD c v hv) ⊆ range (γ hab) ∧
      halfEdgePath hD c v hv '' Ioo (0 : I) 1 ⊆
        (γ hab '' Ioo (0 : I) 1) \ {crossingPt hD c} := by
  set q := crossingQuad hD c
  have h₁ := crossingQuad_adj_one hD c; have h₂ := crossingQuad_adj_two hD c
  have ht₁ := crossingParam₁_mem_Ioo hD c; have ht₂ := crossingParam₂_mem_Ioo hD c
  have hi₁ := hD.isGoodDrawing.injective_arc h₁; have hi₂ := hD.isGoodDrawing.injective_arc h₂
  rcases CrossingQuad.mem_endpoints_iff.mp hv with rfl | rfl | rfl | rfl
  · refine ⟨q.u₁, q.v₁, h₁, Or.inl ⟨rfl, rfl⟩,
      by rw [halfEdgePath_u₁]; change range ((γ h₁).subpath _ 0) ⊆ _
         rw [_root_.Path.range_subpath]; exact image_subset_range _ _,
      by rw [halfEdgePath_u₁]; change ((γ h₁).subpath _ 0) '' _ ⊆ _
         rw [subpath_zero_image_Ioo hi₁ ht₁]
         exact image_Ioo_sub_sdiff hi₁ (fun _ hs ↦ ⟨hs.1, hs.2.trans ht₁.2⟩) (fun h ↦ h.2.false)⟩
  · refine ⟨q.u₁, q.v₁, h₁, Or.inl ⟨rfl, rfl⟩,
      by rw [halfEdgePath_v₁]; change range ((γ h₁).subpath _ 1) ⊆ _
         rw [_root_.Path.range_subpath]; exact image_subset_range _ _,
      by rw [halfEdgePath_v₁]; change ((γ h₁).subpath _ 1) '' _ ⊆ _
         rw [subpath_one_image_Ioo hi₁ ht₁]
         exact image_Ioo_sub_sdiff hi₁ (fun _ hs ↦ ⟨ht₁.1.trans hs.1, hs.2⟩) (fun h ↦ h.1.false)⟩
  · refine ⟨q.u₂, q.v₂, h₂, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      by rw [halfEdgePath_u₂]; change range ((γ h₂).subpath _ 0) ⊆ _
         rw [_root_.Path.range_subpath]; exact image_subset_range _ _,
      by rw [halfEdgePath_u₂]; change ((γ h₂).subpath _ 0) '' _ ⊆ _
         rw [subpath_zero_image_Ioo hi₂ ht₂, crossingPt_eq_two]
         exact image_Ioo_sub_sdiff hi₂ (fun _ hs ↦ ⟨hs.1, hs.2.trans ht₂.2⟩) (fun h ↦ h.2.false)⟩
  · refine ⟨q.u₂, q.v₂, h₂, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      by rw [halfEdgePath_v₂]; change range ((γ h₂).subpath _ 1) ⊆ _
         rw [_root_.Path.range_subpath]; exact image_subset_range _ _,
      by rw [halfEdgePath_v₂]; change ((γ h₂).subpath _ 1) '' _ ⊆ _
         rw [subpath_one_image_Ioo hi₂ ht₂, crossingPt_eq_two]
         exact image_Ioo_sub_sdiff hi₂ (fun _ hs ↦ ⟨ht₂.1.trans hs.1, hs.2⟩) (fun h ↦ h.1.false)⟩

private lemma halfEdgePath_disjoint_same_crossing (hD : IsOnePlanarDrawing G ν γ)
    (c : CrossingPair G ν γ) {v v' : V} (hv : v ∈ (crossingQuad hD c).endpoints)
    (hv' : v' ∈ (crossingQuad hD c).endpoints) (hne : v ≠ v') :
    Disjoint (halfEdgePath hD c v hv '' Ioo (0 : I) 1)
      (halfEdgePath hD c v' hv' '' Ioo (0 : I) 1) := by
  have h₁ := crossingQuad_adj_one hD c; have h₂ := crossingQuad_adj_two hD c
  have ht₁ := crossingParam₁_mem_Ioo hD c; have ht₂ := crossingParam₂_mem_Ioo hD c
  have hi₁ := hD.isGoodDrawing.injective_arc h₁; have hi₂ := hD.isGoodDrawing.injective_arc h₂
  have hsub := hD.subsingleton_inter_image_Ioo h₁ h₂ (crossingQuad_edges_ne _)
  have hsplit : ∀ {x y : ℂ} {α : _root_.Path x y} (hα : Injective α) (t : I),
      Disjoint (α '' Ioo (0 : I) t) (α '' Ioo t (1 : I)) := fun hα t ↦
    Set.disjoint_left.mpr fun _ ⟨_, hs₁, h1⟩ ⟨_, hs₂, h2⟩ ↦
      lt_asymm hs₁.2 (hα (h1.trans h2.symm) ▸ hs₂.1)
  have hcross : ∀ {S₁ S₂ : Set ℂ}, S₁ ⊆ (γ h₁ '' Ioo (0 : I) 1) \ {crossingPt hD c} →
      S₂ ⊆ (γ h₂ '' Ioo (0 : I) 1) \ {crossingPt hD c} → Disjoint S₁ S₂ := fun hS₁ hS₂ ↦
    Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦
      (hS₁ hz₁).2 (hsub ⟨(hS₁ hz₁).1, (hS₂ hz₂).1⟩ (crossingPt_mem_inter hD c))
  have hs₁l : γ h₁ '' Ioo (0 : I) (crossingParam₁ hD c) ⊆
      (γ h₁ '' Ioo (0 : I) 1) \ {crossingPt hD c} :=
    image_Ioo_sub_sdiff hi₁ (fun _ hs ↦ ⟨hs.1, hs.2.trans ht₁.2⟩) (fun h ↦ h.2.false)
  have hs₁r : γ h₁ '' Ioo (crossingParam₁ hD c) (1 : I) ⊆
      (γ h₁ '' Ioo (0 : I) 1) \ {crossingPt hD c} :=
    image_Ioo_sub_sdiff hi₁ (fun _ hs ↦ ⟨ht₁.1.trans hs.1, hs.2⟩) (fun h ↦ h.1.false)
  have hs₂l : γ h₂ '' Ioo (0 : I) (crossingParam₂ hD c) ⊆
      (γ h₂ '' Ioo (0 : I) 1) \ {crossingPt hD c} := by
    rw [crossingPt_eq_two]
    exact image_Ioo_sub_sdiff hi₂ (fun _ hs ↦ ⟨hs.1, hs.2.trans ht₂.2⟩) (fun h ↦ h.2.false)
  have hs₂r : γ h₂ '' Ioo (crossingParam₂ hD c) (1 : I) ⊆
      (γ h₂ '' Ioo (0 : I) 1) \ {crossingPt hD c} := by
    rw [crossingPt_eq_two]
    exact image_Ioo_sub_sdiff hi₂ (fun _ hs ↦ ⟨ht₂.1.trans hs.1, hs.2⟩) (fun h ↦ h.1.false)
  have hu1 : halfEdgePath hD c (crossingQuad hD c).u₁ (crossingQuad hD c).u₁_mem_endpoints ''
      Ioo (0 : I) 1 = γ h₁ '' Ioo (0 : I) (crossingParam₁ hD c) := by
    rw [halfEdgePath_u₁]; exact subpath_zero_image_Ioo hi₁ ht₁
  have hv1 : halfEdgePath hD c (crossingQuad hD c).v₁ (crossingQuad hD c).v₁_mem_endpoints ''
      Ioo (0 : I) 1 = γ h₁ '' Ioo (crossingParam₁ hD c) (1 : I) := by
    rw [halfEdgePath_v₁]; exact subpath_one_image_Ioo hi₁ ht₁
  have hu2 : halfEdgePath hD c (crossingQuad hD c).u₂ (crossingQuad hD c).u₂_mem_endpoints ''
      Ioo (0 : I) 1 = γ h₂ '' Ioo (0 : I) (crossingParam₂ hD c) := by
    rw [halfEdgePath_u₂]; exact subpath_zero_image_Ioo hi₂ ht₂
  have hv2 : halfEdgePath hD c (crossingQuad hD c).v₂ (crossingQuad hD c).v₂_mem_endpoints ''
      Ioo (0 : I) 1 = γ h₂ '' Ioo (crossingParam₂ hD c) (1 : I) := by
    rw [halfEdgePath_v₂]; exact subpath_one_image_Ioo hi₂ ht₂
  rcases CrossingQuad.mem_endpoints_iff.mp hv with rfl | rfl | rfl | rfl <;>
    rcases CrossingQuad.mem_endpoints_iff.mp hv' with rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · rw [hu1, hv1]; exact hsplit hi₁ _
  · rw [hu1, hu2]; exact hcross hs₁l hs₂l
  · rw [hu1, hv2]; exact hcross hs₁l hs₂r
  · rw [hv1, hu1]; exact (hsplit hi₁ _).symm
  · exact (hne rfl).elim
  · rw [hv1, hu2]; exact hcross hs₁r hs₂l
  · rw [hv1, hv2]; exact hcross hs₁r hs₂r
  · rw [hu2, hu1]; exact (hcross hs₁l hs₂l).symm
  · rw [hu2, hv1]; exact (hcross hs₁r hs₂l).symm
  · exact (hne rfl).elim
  · rw [hu2, hv2]; exact hsplit hi₂ _
  · rw [hv2, hu1]; exact (hcross hs₁l hs₂r).symm
  · rw [hv2, hv1]; exact (hcross hs₁r hs₂r).symm
  · rw [hv2, hu2]; exact (hsplit hi₂ _).symm
  · exact (hne rfl).elim

private lemma path_symm_image_Ioo {x y : ℂ} (α : _root_.Path x y) :
    α.symm '' Ioo (0 : I) 1 = α '' Ioo (0 : I) 1 := by
  ext z; simp only [mem_image, mem_Ioo, _root_.Path.symm_apply]
  exact ⟨fun ⟨t, ⟨h0, h1⟩, ht⟩ ↦ ⟨σ t, ⟨unitInterval.symm_one ▸ unitInterval.strictAnti_symm h1,
      unitInterval.symm_zero ▸ unitInterval.strictAnti_symm h0⟩, ht⟩,
    fun ⟨t, ⟨h0, h1⟩, ht⟩ ↦ ⟨σ t, ⟨unitInterval.symm_one ▸ unitInterval.strictAnti_symm h1,
      unitInterval.symm_zero ▸ unitInterval.strictAnti_symm h0⟩, by simpa using ht⟩⟩

private lemma uncrossed_disjoint (hD : IsOnePlanarDrawing G ν γ) {u v a b : V}
    (h : G.Adj u v) (h' : G.Adj a b)
    (hunc : ∀ c : CrossingPair G ν γ, ¬ (crossingQuad hD c).IsOpposite u v)
    (hne : s(u, v) ≠ s(a, b)) :
    Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := by
  refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
  let c : CrossingPair G ν γ := ⟨s(s(u, v), s(a, b)), ⟨u, v, a, b, h, h', rfl, hne, z, hz, hz'⟩⟩
  refine hunc c (((crossingQuad hD c).isOpposite_iff_mk_eq u v).mpr ?_)
  rcases Sym2.eq_iff.mp (crossingQuad_edgePair hD c) with ⟨ha, _⟩ | ⟨_, hb⟩
  · exact Or.inl ha.symm
  · exact Or.inr hb.symm

private lemma crossing_other_edge (hD : IsOnePlanarDrawing G ν γ) (c : CrossingPair G ν γ)
    {a b : V} (hopp : (crossingQuad hD c).IsOpposite a b) :
    ∃ (x y : V) (hxy : G.Adj x y),
      s(a, b) ≠ s(x, y) ∧ crossingPt hD c ∈ γ hxy '' Ioo (0 : I) 1 := by
  set q := crossingQuad hD c; have hne := crossingQuad_edges_ne q
  rcases (q.isOpposite_iff_mk_eq a b).mp hopp with heq | heq
  · exact ⟨q.u₂, q.v₂, crossingQuad_adj_two hD c, heq.symm ▸ hne, (crossingPt_mem_inter hD c).2⟩
  · exact ⟨q.u₁, q.v₁, crossingQuad_adj_one hD c, heq.symm ▸ hne.symm,
      (crossingPt_mem_inter hD c).1⟩

private lemma crossingPt_mem_edge_of_isOpposite (hD : IsOnePlanarDrawing G ν γ)
    (c : CrossingPair G ν γ) {a b : V} (hab : G.Adj a b)
    (hopp : (crossingQuad hD c).IsOpposite a b) :
    crossingPt hD c ∈ γ hab '' Ioo (0 : I) 1 := by
  rcases ((crossingQuad hD c).isOpposite_iff_mk_eq a b).mp hopp with heq | heq
  · rw [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq hab (crossingQuad_adj_one hD c) heq]
    exact (crossingPt_mem_inter hD c).1
  · rw [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq hab (crossingQuad_adj_two hD c) heq]
    exact (crossingPt_mem_inter hD c).2

/-- Underlying planarised simple graph `G^×` on `V ⊕ CrossingPair G ν γ`. -/
def planarizedGraph (hD : IsOnePlanarDrawing G ν γ) :
    SimpleGraph (V ⊕ CrossingPair G ν γ) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => G.Adj u v ∧ ∀ c : CrossingPair G ν γ, ¬ (crossingQuad hD c).IsOpposite u v
    | .inr c, .inl v => v ∈ (crossingQuad hD c).endpoints
    | .inl v, .inr c => v ∈ (crossingQuad hD c).endpoints
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact ⟨h.1.symm, fun c hc ↦ h.2 c hc.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x hx ↦ by
    cases x with
    | inl v => exact G.loopless.irrefl v hx.1
    | inr _ => exact hx⟩

/-- Vertex placement of `planarizedGraph hD` in `ℂ`. -/
noncomputable def planarizedPos (hD : IsOnePlanarDrawing G ν γ) :
    V ⊕ CrossingPair G ν γ → ℂ
  | .inl v => ν v
  | .inr c => crossingPt hD c

/-- Edge arcs of `planarizedGraph hD` in `ℂ`. -/
noncomputable def planarizedArc (hD : IsOnePlanarDrawing G ν γ) :
    ∀ ⦃x y : V ⊕ CrossingPair G ν γ⦄, (planarizedGraph hD).Adj x y →
      _root_.Path (planarizedPos hD x) (planarizedPos hD y)
  | .inl _, .inl _, h => γ h.1
  | .inr c, .inl v, h => halfEdgePath hD c v h
  | .inl v, .inr c, h => (halfEdgePath hD c v h).symm
  | .inr _, .inr _, h => h.elim

private lemma planarizedArc_image_Ioo_cases (hD : IsOnePlanarDrawing G ν γ)
    {x y : V ⊕ CrossingPair G ν γ} (h : (planarizedGraph hD).Adj x y) :
    (∃ (u v : V) (huv : (planarizedGraph hD).Adj (.inl u) (.inl v)),
      s(x, y) = s(.inl u, .inl v) ∧
      planarizedArc hD h '' Ioo (0 : I) 1 = γ huv.1 '' Ioo (0 : I) 1) ∨
    (∃ (c : CrossingPair G ν γ) (v : V) (hv : v ∈ (crossingQuad hD c).endpoints),
      s(x, y) = s(.inr c, .inl v) ∧
      planarizedArc hD h '' Ioo (0 : I) 1 = halfEdgePath hD c v hv '' Ioo (0 : I) 1) := by
  rcases x with u | c <;> rcases y with v | c'
  · exact Or.inl ⟨u, v, h, rfl, rfl⟩
  · exact Or.inr ⟨c', u, h, Sym2.eq_swap, path_symm_image_Ioo _⟩
  · exact Or.inr ⟨c, v, h, rfl, rfl⟩
  · exact h.elim

/-- The planarised graph `(planarizedGraph hD, planarizedPos hD, planarizedArc hD)` is a
topological planar drawing. -/
theorem planarizedGraph_isPlanar (hD : IsOnePlanarDrawing G ν γ) :
    (planarizedGraph hD).IsPlanarDrawing (planarizedPos hD) (planarizedArc hD) := by
  refine SimpleGraph.isPlanarDrawing_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y heq; cases x <;> cases y
    · exact congrArg Sum.inl (hD.isGoodDrawing.injective_vertex heq)
    · exact ((crossingPt_ne_vertex hD _ _) heq.symm).elim
    · exact ((crossingPt_ne_vertex hD _ _) heq).elim
    · exact congrArg Sum.inr (crossingPt_injective hD heq)
  · intro x y h; cases x <;> cases y
    · exact hD.isGoodDrawing.injective_arc h.1
    · exact (_root_.Path.injective_symm_iff _).mpr (halfEdgePath_injective hD _ _ h)
    · exact halfEdgePath_injective hD _ _ h
    · exact h.elim
  · intro x y h; cases x <;> cases y
    · exact hD.isGoodDrawing.range_symm h.1
    · exact (_root_.Path.symm_range _).symm
    · exact _root_.Path.symm_range _
    · exact h.elim
  · intro x y h w hw
    rcases planarizedArc_image_Ioo_cases hD h with ⟨u, v, huv, -, heq⟩ | ⟨c, v, hv, -, heq⟩ <;>
      rw [heq] at hw
    · cases w with
      | inl w₀ => exact hD.isGoodDrawing.vertex_notMem_image_Ioo huv.1 w₀ hw
      | inr c =>
        have hne₁ : s(u, v) ≠ s((crossingQuad hD c).u₁, (crossingQuad hD c).v₁) := fun e ↦
          huv.2 c (((crossingQuad hD c).isOpposite_iff_mk_eq u v).mpr (Or.inl e))
        exact Set.disjoint_left.mp
          (uncrossed_disjoint hD huv.1 (crossingQuad_adj_one hD c) huv.2 hne₁)
          hw (crossingPt_mem_inter hD c).1
    · obtain ⟨a, b, hab, hopp, -, hsub⟩ := halfEdgePath_image_Ioo_subset_edge hD c v hv
      cases w with
      | inl w₀ => exact hD.isGoodDrawing.vertex_notMem_image_Ioo hab w₀ (hsub hw).1
      | inr c' =>
        by_cases hcc : c' = c
        · exact (hsub hw).2 (by rw [hcc]; rfl)
        · have hne₁ : s(a, b) ≠ s((crossingQuad hD c').u₁, (crossingQuad hD c').v₁) := fun e ↦
            hcc (crossingQuad_unique_of_isOpposite hD
              (((crossingQuad hD c').isOpposite_iff_mk_eq a b).mpr (Or.inl e)) hopp)
          obtain ⟨p, q', hpq, hne_pq, hpt_pq⟩ := crossing_other_edge hD c hopp
          exact hcc (crossingPt_injective hD (hD.unique_crossing hab (crossingQuad_adj_one hD c')
            hpq hne₁ hne_pq ⟨(hsub hw).1, (crossingPt_mem_inter hD c').1⟩
            ⟨crossingPt_mem_edge_of_isOpposite hD c hab hopp, hpt_pq⟩).2)
  · intro x y x' y' h h' hne
    have h_unc_half : ∀ {u v w : V} {c : CrossingPair G ν γ}
        (huv : (planarizedGraph hD).Adj (.inl u) (.inl v))
        (hcw : w ∈ (crossingQuad hD c).endpoints),
        Disjoint (γ huv.1 '' Ioo (0 : I) 1) (halfEdgePath hD c w hcw '' Ioo (0 : I) 1) := by
      intro u v w c huv hcw
      obtain ⟨a, b, hab, hopp, -, hsub⟩ := halfEdgePath_image_Ioo_subset_edge hD c w hcw
      have hne_e : s(u, v) ≠ s(a, b) := fun e ↦ huv.2 c (((crossingQuad hD c).isOpposite_iff_mk_eq
        u v).mpr (e ▸ ((crossingQuad hD c).isOpposite_iff_mk_eq a b).mp hopp))
      exact (uncrossed_disjoint hD huv.1 hab huv.2 hne_e).mono_right (hsub.trans sdiff_subset)
    rcases planarizedArc_image_Ioo_cases hD h with ⟨u, v, huv, hs₁, heq₁⟩ | ⟨c, v, hv, hs₁, heq₁⟩
    · rcases planarizedArc_image_Ioo_cases hD h' with
        ⟨u', v', huv', hs₂, heq₂⟩ | ⟨c', v', hv', hs₂, heq₂⟩
      · rw [heq₁, heq₂]
        exact uncrossed_disjoint hD huv.1 huv'.1 huv.2 fun e ↦ hne <| by
          rw [hs₁, hs₂]; rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
      · rw [heq₁, heq₂]; exact h_unc_half huv hv'
    · rcases planarizedArc_image_Ioo_cases hD h' with
        ⟨u', v', huv', hs₂, heq₂⟩ | ⟨c', v', hv', hs₂, heq₂⟩
      · rw [heq₁, heq₂]; exact (h_unc_half huv' hv).symm
      · rw [heq₁, heq₂]
        by_cases hcc : c = c'
        · subst hcc
          exact halfEdgePath_disjoint_same_crossing hD c hv hv' fun e ↦ hne (by rw [hs₁, hs₂, e])
        · obtain ⟨a, b, hab, hopp, -, hsub⟩ := halfEdgePath_image_Ioo_subset_edge hD c v hv
          obtain ⟨a', b', hab', hopp', -, hsub'⟩ := halfEdgePath_image_Ioo_subset_edge hD c' v' hv'
          have hne_e : s(a, b) ≠ s(a', b') := fun e ↦ hcc <| crossingQuad_unique_of_isOpposite hD
            hopp (((crossingQuad hD c').isOpposite_iff_mk_eq a b).mpr
              (e ▸ ((crossingQuad hD c').isOpposite_iff_mk_eq a' b').mp hopp'))
          obtain ⟨p, q', hpq, hne_pq, hpt_pq⟩ := crossing_other_edge hD c hopp
          refine Set.disjoint_left.mpr fun z hz hz' ↦ (hsub hz).2 ?_
          exact (hD.unique_crossing hab hab' hpq hne_e hne_pq ⟨(hsub hz).1, (hsub' hz').1⟩
            ⟨crossingPt_mem_edge_of_isOpposite hD c hab hopp, hpt_pq⟩).2

/-- Local transverse separation around every dummy crossing vertex in `planarizedGraph hD`. -/
theorem planarizedGraph_transverse_at (hD : IsOnePlanarDrawing G ν γ)
    (c : CrossingPair G ν γ) :
    ∃ (ε : ℝ) (t_u₁ t_v₁ t_u₂ t_v₂ : I),
      0 < ε ∧
      (∀ x : V ⊕ CrossingPair G ν γ, x ≠ .inr c →
        planarizedPos hD x ∉ Metric.closedBall (planarizedPos hD (.inr c)) ε) ∧
      (∀ ⦃x y : V ⊕ CrossingPair G ν γ⦄ (h : (planarizedGraph hD).Adj x y),
        x ≠ .inr c → y ≠ .inr c →
        Disjoint (range (planarizedArc hD h)) (Metric.closedBall (planarizedPos hD (.inr c)) ε)) ∧
      let q := crossingQuad hD c
      let e_u₁ : (planarizedGraph hD).Adj (.inr c) (.inl q.u₁) := q.u₁_mem_endpoints
      let e_v₁ : (planarizedGraph hD).Adj (.inr c) (.inl q.v₁) := q.v₁_mem_endpoints
      let e_u₂ : (planarizedGraph hD).Adj (.inr c) (.inl q.u₂) := q.u₂_mem_endpoints
      let e_v₂ : (planarizedGraph hD).Adj (.inr c) (.inl q.v₂) := q.v₂_mem_endpoints
      ExitsBallAt (planarizedPos hD (.inr c)) ε (planarizedArc hD e_u₁) t_u₁ ∧
      ExitsBallAt (planarizedPos hD (.inr c)) ε (planarizedArc hD e_v₁) t_v₁ ∧
      ExitsBallAt (planarizedPos hD (.inr c)) ε (planarizedArc hD e_u₂) t_u₂ ∧
      ExitsBallAt (planarizedPos hD (.inr c)) ε (planarizedArc hD e_v₂) t_v₂ ∧
      TauCeti.CurveSeparates (Metric.sphere (planarizedPos hD (.inr c)) ε)
        (planarizedArc hD e_u₁ t_u₁) (planarizedArc hD e_v₁ t_v₁)
        (planarizedArc hD e_u₂ t_u₂) (planarizedArc hD e_v₂ t_v₂) := by
  set q := crossingQuad hD c
  have h₁ := crossingQuad_adj_one hD c; have h₂ := crossingQuad_adj_two hD c
  obtain ⟨t₁', t₂', ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r, hs₂₁,
    ht₁', ht₂', hball₁, hsph₁l, hsph₁r, hout₁, hball₂, hsph₂l, hsph₂r, hout₂, hvert, hdisj, hsep⟩ :=
    hD.transverse h₁ h₂ (crossingQuad_edges_ne q) (crossingPt_mem_inter hD c)
  have ht₁_eq : t₁' = crossingParam₁ hD c :=
    hD.isGoodDrawing.injective_arc h₁ (ht₁'.trans (crossingPt_eq_one hD c))
  have ht₂_eq : t₂' = crossingParam₂ hD c :=
    hD.isGoodDrawing.injective_arc h₂ (ht₂'.trans (crossingPt_eq_two hD c))
  subst ht₁_eq; subst ht₂_eq
  obtain ⟨t_u₁, hex_u₁, hev_u₁⟩ :=
    exitsBallAt_subpath_zero hs₁₀ hs₁l hs₁r (crossingPt_eq_one hD c) hball₁ hsph₁l hout₁
  obtain ⟨t_v₁, hex_v₁, hev_v₁⟩ :=
    exitsBallAt_subpath_one hs₁l hs₁r hs₁₁ (crossingPt_eq_one hD c) hball₁ hsph₁r hout₁
  obtain ⟨t_u₂, hex_u₂, hev_u₂⟩ :=
    exitsBallAt_subpath_zero hs₂₀ hs₂l hs₂r (crossingPt_eq_two hD c) hball₂ hsph₂l hout₂
  obtain ⟨t_v₂, hex_v₂, hev_v₂⟩ :=
    exitsBallAt_subpath_one hs₂l hs₂r hs₂₁ (crossingPt_eq_two hD c) hball₂ hsph₂r hout₂
  have hne_c_edge : ∀ {c' : CrossingPair G ν γ} {a b : V}, c' ≠ c →
      (crossingQuad hD c').IsOpposite a b →
      s(a, b) ≠ s(q.u₁, q.v₁) ∧ s(a, b) ≠ s(q.u₂, q.v₂) := fun hne hopp ↦
    ⟨fun e ↦ hne (crossingQuad_unique_of_isOpposite hD hopp
        ((q.isOpposite_iff_mk_eq _ _).mpr (Or.inl e))),
      fun e ↦ hne (crossingQuad_unique_of_isOpposite hD hopp
        ((q.isOpposite_iff_mk_eq _ _).mpr (Or.inr e)))⟩
  refine ⟨ε, t_u₁, t_v₁, t_u₂, t_v₂, hε, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    cases x with
    | inl w => exact hvert w
    | inr c' =>
      have hne_e := hne_c_edge (fun e ↦ hx (congrArg Sum.inr e)) (Or.inl ⟨rfl, rfl⟩)
      exact Set.disjoint_left.mp (hdisj (crossingQuad_adj_one hD c') hne_e.1 hne_e.2)
        (mem_range_self _)
  · intro x y h hx hy
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        exact hdisj h.1 (fun e ↦ h.2 c ((q.isOpposite_iff_mk_eq u v).mpr (Or.inl e)))
          (fun e ↦ h.2 c ((q.isOpposite_iff_mk_eq u v).mpr (Or.inr e)))
      | inr c' =>
        obtain ⟨_, _, hab, hopp, hsub, -⟩ := halfEdgePath_image_Ioo_subset_edge hD c' u h
        have hne_e := hne_c_edge (fun e ↦ hy (congrArg Sum.inr e)) hopp
        change Disjoint (range (halfEdgePath hD c' u h).symm) _
        rw [_root_.Path.symm_range]; exact (hdisj hab hne_e.1 hne_e.2).mono_left hsub
    | inr c' =>
      cases y with
      | inl v =>
        obtain ⟨_, _, hab, hopp, hsub, -⟩ := halfEdgePath_image_Ioo_subset_edge hD c' v h
        have hne_e := hne_c_edge (fun e ↦ hx (congrArg Sum.inr e)) hopp
        exact (hdisj hab hne_e.1 hne_e.2).mono_left hsub
      | inr _ => exact h.elim
  · change ExitsBallAt _ _ (halfEdgePath hD c q.u₁ q.u₁_mem_endpoints) t_u₁; rwa [halfEdgePath_u₁]
  · change ExitsBallAt _ _ (halfEdgePath hD c q.v₁ q.v₁_mem_endpoints) t_v₁; rwa [halfEdgePath_v₁]
  · change ExitsBallAt _ _ (halfEdgePath hD c q.u₂ q.u₂_mem_endpoints) t_u₂; rwa [halfEdgePath_u₂]
  · change ExitsBallAt _ _ (halfEdgePath hD c q.v₂ q.v₂_mem_endpoints) t_v₂; rwa [halfEdgePath_v₂]
  · change TauCeti.CurveSeparates _ (halfEdgePath hD c q.u₁ q.u₁_mem_endpoints t_u₁)
      (halfEdgePath hD c q.v₁ q.v₁_mem_endpoints t_v₁)
      (halfEdgePath hD c q.u₂ q.u₂_mem_endpoints t_u₂)
      (halfEdgePath hD c q.v₂ q.v₂_mem_endpoints t_v₂)
    rw [halfEdgePath_u₁, halfEdgePath_v₁, halfEdgePath_u₂, halfEdgePath_v₂,
      hev_u₁, hev_v₁, hev_u₂, hev_v₂]
    exact hsep

/-- The planarised 1-plane graph `G^×` associated to a 1-planar topological drawing
`hD : IsOnePlanarDrawing G ν γ`. -/
noncomputable def planarizedOfDrawing (hD : IsOnePlanarDrawing G ν γ) : PlanarizedOnePlane G where
  C := CrossingPair G ν γ
  quad := crossingQuad hD
  pGraph := planarizedGraph hD
  ν := planarizedPos hD
  γ := planarizedArc hD
  isPlanar := planarizedGraph_isPlanar hD
  orig_adj_imp := fun h ↦ h.1
  dummy_adj_iff := fun _ _ ↦ Iff.rfl
  no_dummy_dummy := fun _ _ ↦ not_false
  quad_adj_one := crossingQuad_adj_one hD
  quad_adj_two := crossingQuad_adj_two hD
  crossed_edge_unique := crossingQuad_unique_of_isOpposite hD
  edge_covered := fun {u v} h ↦ by
    by_cases hcross : ∃ c : CrossingPair G ν γ, (crossingQuad hD c).IsOpposite u v
    · exact Or.inr hcross
    · push Not at hcross; exact Or.inl ⟨h, hcross⟩
  transverse_at := planarizedGraph_transverse_at hD

/-- The dummy vertex type of `planarizedOfDrawing hD` is `CrossingPair G ν γ`. -/
theorem planarizedOfDrawing_C (hD : IsOnePlanarDrawing G ν γ) :
    (planarizedOfDrawing hD).C = CrossingPair G ν γ := rfl

/-- The crossing quadruple of `c` in `planarizedOfDrawing hD` is `crossingQuad hD c`. -/
@[simp]
theorem planarizedOfDrawing_quad (hD : IsOnePlanarDrawing G ν γ)
    (c : (planarizedOfDrawing hD).C) :
    (planarizedOfDrawing hD).quad c = crossingQuad hD c := rfl

/-- The edge pair of `(planarizedOfDrawing hD).quad c` equals `c.1`. -/
theorem planarizedOfDrawing_quad_edgePair (hD : IsOnePlanarDrawing G ν γ)
    (c : (planarizedOfDrawing hD).C) :
    ((planarizedOfDrawing hD).quad c).edgePair = c.1 :=
  crossingQuad_edgePair hD c

/-- Original vertices keep their original positions in `planarizedOfDrawing hD`. -/
@[simp]
theorem planarizedOfDrawing_ν_inl (hD : IsOnePlanarDrawing G ν γ) (v : V) :
    (planarizedOfDrawing hD).ν (.inl v) = ν v := rfl

/-- Dummy vertices sit at their unique crossing points in `planarizedOfDrawing hD`. -/
@[simp]
theorem planarizedOfDrawing_ν_inr (hD : IsOnePlanarDrawing G ν γ)
    (c : (planarizedOfDrawing hD).C) :
    (planarizedOfDrawing hD).ν (.inr c) = crossingPt hD c := rfl

/-- Adjacency between two original vertices in `(planarizedOfDrawing hD).pGraph`. -/
theorem planarizedOfDrawing_pGraph_adj_inl_iff (hD : IsOnePlanarDrawing G ν γ) {u v : V} :
    (planarizedOfDrawing hD).pGraph.Adj (.inl u) (.inl v) ↔
      G.Adj u v ∧ ∀ c : CrossingPair G ν γ, ¬ (crossingQuad hD c).IsOpposite u v := Iff.rfl

/-- An edge `h : G.Adj u v` survives uncrossed in `(planarizedOfDrawing hD).pGraph` iff its open
interior is disjoint from every distinct edge's open interior. -/
theorem planarizedOfDrawing_pGraph_adj_inl_iff_uncrossed (hD : IsOnePlanarDrawing G ν γ)
    {u v : V} (h : G.Adj u v) :
    (planarizedOfDrawing hD).pGraph.Adj (.inl u) (.inl v) ↔
      ∀ ⦃a b : V⦄ (h' : G.Adj a b), s(u, v) ≠ s(a, b) →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := by
  refine ⟨fun hadj _ _ h' hne ↦ uncrossed_disjoint hD h h' hadj.2 hne,
    fun hdisj ↦ ⟨h, fun c hopp ↦ ?_⟩⟩
  obtain ⟨_, _, hxy, hne_xy, hpt_xy⟩ := crossing_other_edge hD c hopp
  exact Set.disjoint_left.mp (hdisj hxy hne_xy)
    (crossingPt_mem_edge_of_isOpposite hD c h hopp) hpt_xy

/-- A crossing `c` of `planarizedOfDrawing hD` has a consecutive edge in `G` iff some consecutive
pair of `(planarizedOfDrawing hD).quad c` is adjacent in `G`. -/
theorem hasConsecutiveEdge_iff_planarizedOfDrawing (hD : IsOnePlanarDrawing G ν γ)
    (c : (planarizedOfDrawing hD).C) :
    HasConsecutiveEdge G c.1 ↔
      ∃ a b : V, ((planarizedOfDrawing hD).quad c).IsConsecutive a b ∧ G.Adj a b := by
  rw [← planarizedOfDrawing_quad_edgePair hD c, CrossingQuad.hasConsecutiveEdge_iff]

/-- A dummy vertex `c : (planarizedOfDrawing hD).C` represents an $\times$-crossing in `(ν, γ)` iff
no consecutive pair of `(planarizedOfDrawing hD).quad c` is adjacent in `G`. -/
theorem isXCrossing_iff_not_exists_consecutive_planarizedOfDrawing (hD : IsOnePlanarDrawing G ν γ)
    (c : (planarizedOfDrawing hD).C) :
    IsXCrossing G ν γ c.1 ↔
      ¬ ∃ a b : V, ((planarizedOfDrawing hD).quad c).IsConsecutive a b ∧ G.Adj a b := by
  rw [isXCrossing_iff, and_iff_right c.2, hasConsecutiveEdge_iff_planarizedOfDrawing]

/-- A dummy vertex `c : (planarizedOfDrawing hD).C` is not an $\times$-crossing iff some
consecutive pair of `(planarizedOfDrawing hD).quad c` is adjacent in `G`. -/
theorem not_isXCrossing_iff_exists_consecutive_planarizedOfDrawing (hD : IsOnePlanarDrawing G ν γ)
    (c : (planarizedOfDrawing hD).C) :
    ¬ IsXCrossing G ν γ c.1 ↔
      ∃ a b : V, ((planarizedOfDrawing hD).quad c).IsConsecutive a b ∧ G.Adj a b := by
  rw [isXCrossing_iff_not_exists_consecutive_planarizedOfDrawing, not_not]

/-- In the planarisation of an $\times$-crossing-free 1-planar drawing, every dummy crossing vertex
admits a pair of consecutive endpoints adjacent in `G`. -/
theorem hasConsecutiveEdge_planarizedOfDrawing (hX : IsXCrossingFreeOnePlanarDrawing G ν γ)
    (c : (planarizedOfDrawing hX.1).C) :
    ∃ a b : V, ((planarizedOfDrawing hX.1).quad c).IsConsecutive a b ∧ G.Adj a b :=
  (not_isXCrossing_iff_exists_consecutive_planarizedOfDrawing hX.1 c).mp (hX.2 c.1)

/-- The $\times$-crossing count of `(ν, γ)` equals the number of dummy vertices of
`planarizedOfDrawing hD` whose underlying crossing pair is an $\times$-crossing. -/
theorem xCrossingCount_eq_ncard_planarizedOfDrawing (hD : IsOnePlanarDrawing G ν γ) :
    xCrossingCount G ν γ = {c : (planarizedOfDrawing hD).C | IsXCrossing G ν γ c.1}.ncard := by
  rw [xCrossingCount_def]
  change {p : Sym2 (Sym2 V) | IsXCrossing G ν γ p}.ncard =
    {c : CrossingPair G ν γ | IsXCrossing G ν γ c.1}.ncard
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext p
  exact ⟨fun hp ↦ ⟨⟨p, hp.1⟩, hp, rfl⟩, fun ⟨_, hc, h⟩ ↦ h ▸ hc⟩

end PlanarisationConstruction

/-! ### 2. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

private noncomputable def sqCenter : ℂ := ⟨1 / 2, 1 / 2⟩
private noncomputable def sqVec : ℂ := ⟨1 / 4, 1 / 4⟩
private noncomputable def sqRadius : ℝ := ‖sqVec‖

private lemma sqVec_ne_zero : sqVec ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; norm_num [sqVec] at this

private lemma sqRadius_pos : 0 < sqRadius := norm_pos_iff.mpr sqVec_ne_zero

private lemma sqRadius_sq : sqRadius ^ 2 = 1 / 8 := by
  rw [sqRadius, Complex.sq_norm, Complex.normSq_apply]; norm_num [sqVec]

private lemma notMem_closedBall_sqCenter {z : ℂ}
    (hz : z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im) :
    z ∉ Metric.closedBall sqCenter sqRadius := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le]
  have hsq : sqRadius ^ 2 < ‖z - sqCenter‖ ^ 2 := by
    rw [sqRadius_sq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, sqCenter]
    rcases hz with h | h | h | h <;>
      nlinarith [mul_self_nonneg (z.re - 1 / 2), mul_self_nonneg (z.im - 1 / 2)]
  nlinarith [norm_nonneg (z - sqCenter), sqRadius_pos]

private lemma segment_re_im (p q : ℂ) (t : I) :
    (_root_.Path.segment p q t).re = (1 - (t : ℝ)) * p.re + (t : ℝ) * q.re ∧
    (_root_.Path.segment p q t).im = (1 - (t : ℝ)) * p.im + (t : ℝ) * q.im := by
  simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]

private lemma segment_range_outside_sq {p q : ℂ}
    (h : (p.re ≤ 0 ∧ q.re ≤ 0) ∨ (1 ≤ p.re ∧ 1 ≤ q.re) ∨
         (p.im ≤ 0 ∧ q.im ≤ 0) ∨ (1 ≤ p.im ∧ 1 ≤ q.im))
    {z : ℂ} (hz : z ∈ range (_root_.Path.segment p q)) :
    z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im := by
  obtain ⟨t, rfl⟩ := hz
  have ⟨hre, him⟩ := segment_re_im p q t
  have h0 : (0 : ℝ) ≤ t := unitInterval.nonneg t
  have h1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (Or.inl (by nlinarith)))
  · exact Or.inr (Or.inr (Or.inr (by nlinarith)))

private lemma segment_mem_Ioo_iff (p q z : ℂ) :
    z ∈ _root_.Path.segment p q '' Ioo (0 : I) 1 ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) * p.re + t * q.re = z.re ∧
        (1 - t) * p.im + t * q.im = z.im :=
  ⟨fun ⟨t, ⟨h0, h1⟩, ht⟩ ↦ ⟨(t : ℝ), h0, h1,
      (segment_re_im p q t).1.symm.trans (congrArg Complex.re ht),
      (segment_re_im p q t).2.symm.trans (congrArg Complex.im ht)⟩,
    fun ⟨t, h0, h1, hre, him⟩ ↦ ⟨⟨t, h0.le, h1.le⟩, ⟨h0, h1⟩, Complex.ext
      ((segment_re_im p q ⟨t, h0.le, h1.le⟩).1.trans hre)
      ((segment_re_im p q ⟨t, h0.le, h1.le⟩).2.trans him)⟩⟩

private lemma segment_image_Ioo_eq_of_mk_eq {V : Type*} {ν : V → ℂ} {u v a b : V}
    (heq : s(u, v) = s(a, b)) :
    _root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1 =
      _root_.Path.segment (ν a) (ν b) '' Ioo (0 : I) 1 := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [← _root_.Path.segment_symm, path_symm_image_Ioo]

private lemma segment_range_eq_of_mk_eq {V : Type*} {ν : V → ℂ} {u v a b : V}
    (heq : s(u, v) = s(a, b)) :
    range (_root_.Path.segment (ν u) (ν v)) = range (_root_.Path.segment (ν a) (ν b)) := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [← _root_.Path.segment_symm, _root_.Path.symm_range]

private lemma curveSeparates_sqSphere :
    TauCeti.CurveSeparates (Metric.sphere sqCenter sqRadius)
      (_root_.Path.segment (0 : ℂ) (1 + Complex.I) ⟨1 / 4, by norm_num, by norm_num⟩)
      (_root_.Path.segment (0 : ℂ) (1 + Complex.I) ⟨3 / 4, by norm_num, by norm_num⟩)
      (_root_.Path.segment (1 : ℂ) Complex.I ⟨1 / 4, by norm_num, by norm_num⟩)
      (_root_.Path.segment (1 : ℂ) Complex.I ⟨3 / 4, by norm_num, by norm_num⟩) := by
  let e : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ sqVec sqVec_ne_zero).trans (Homeomorph.addLeft sqCenter)
  have he_apply : ∀ z : ℂ, e z = sqCenter + sqVec * z := fun _ ↦ rfl
  have himg : e '' Metric.sphere (0 : ℂ) 1 = Metric.sphere sqCenter sqRadius := by
    ext z; simp only [mem_image, Metric.mem_sphere, dist_eq_norm, sub_zero, he_apply]
    refine ⟨fun ⟨w, hw, h⟩ ↦ by rw [← h]; simp [sqRadius, hw], fun hz ↦ ⟨sqVec⁻¹ * (z - sqCenter),
      by rw [norm_mul, norm_inv, hz]; exact inv_mul_cancel₀ sqRadius_pos.ne',
      by rw [← mul_assoc, mul_inv_cancel₀ sqVec_ne_zero, one_mul, add_sub_cancel]⟩⟩
  have h1 : e (-1) =
      _root_.Path.segment (0 : ℂ) (1 + Complex.I) ⟨1 / 4, by norm_num, by norm_num⟩ := by
    apply Complex.ext <;> simp [he_apply, sqCenter, sqVec, _root_.Path.segment_apply,
      AffineMap.lineMap_apply_module] <;> norm_num
  have h2 : e 1 =
      _root_.Path.segment (0 : ℂ) (1 + Complex.I) ⟨3 / 4, by norm_num, by norm_num⟩ := by
    apply Complex.ext <;> simp [he_apply, sqCenter, sqVec, _root_.Path.segment_apply,
      AffineMap.lineMap_apply_module] <;> norm_num
  have h3 : e (-Complex.I) =
      _root_.Path.segment (1 : ℂ) Complex.I ⟨1 / 4, by norm_num, by norm_num⟩ := by
    apply Complex.ext <;> simp [he_apply, sqCenter, sqVec, _root_.Path.segment_apply,
      AffineMap.lineMap_apply_module] <;> norm_num
  have h4 : e Complex.I =
      _root_.Path.segment (1 : ℂ) Complex.I ⟨3 / 4, by norm_num, by norm_num⟩ := by
    apply Complex.ext <;> simp [he_apply, sqCenter, sqVec, _root_.Path.segment_apply,
      AffineMap.lineMap_apply_module] <;> norm_num
  have hsep := TauCeti.curveSeparates_sphere_neg_one_one_neg_I_I.image_homeomorph e
  rwa [himg, h1, h2, h3, h4] at hsep

private lemma hasTransverseCrossingAt_sqDiags {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hu₁ : ν u₁ = 0) (hv₁ : ν v₁ = 1 + Complex.I) (hu₂ : ν u₂ = 1) (hv₂ : ν v₂ = Complex.I)
    (hvert : ∀ w : V, (ν w).re ≤ 0 ∨ 1 ≤ (ν w).re ∨ (ν w).im ≤ 0 ∨ 1 ≤ (ν w).im)
    (hother : ∀ ⦃a b : V⦄, G.Adj a b →
      s(a, b) ≠ s(u₁, v₁) → s(a, b) ≠ s(u₂, v₂) →
      ∀ z ∈ range (_root_.Path.segment (ν a) (ν b)),
        z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im) :
    HasTransverseCrossingAt G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)) h₁ h₂ sqCenter := by
  let tmid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let tl : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let tr : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have h_ball : ∀ {p q : ℂ}, (∀ t : I, ‖_root_.Path.segment p q t - sqCenter‖ ^ 2 =
      2 * ((t : ℝ) - 1 / 2) ^ 2) → ∀ t : I,
      t ∈ Ioo tl tr ↔ _root_.Path.segment p q t ∈ Metric.ball sqCenter sqRadius :=
    fun {p q} hd t ↦ by
      rw [Metric.mem_ball, dist_eq_norm, mem_Ioo]
      have h1 := hd t; have h2 := sqRadius_sq
      have h3 := norm_nonneg (_root_.Path.segment p q t - sqCenter); have h4 := sqRadius_pos
      exact ⟨fun ⟨ha, hb⟩ ↦ by
          have : (1 / 4 : ℝ) < t := ha; have : (t : ℝ) < 3 / 4 := hb; nlinarith,
        fun _ ↦ ⟨show (1 / 4 : ℝ) < t by nlinarith, show (t : ℝ) < 3 / 4 by nlinarith⟩⟩
  have h_sph : ∀ {p q : ℂ}, (∀ t : I, ‖_root_.Path.segment p q t - sqCenter‖ ^ 2 =
      2 * ((t : ℝ) - 1 / 2) ^ 2) → ∀ {t : I}, ((t : ℝ) = 1 / 4 ∨ (t : ℝ) = 3 / 4) →
      _root_.Path.segment p q t ∈ Metric.sphere sqCenter sqRadius :=
    fun {p q} hd {t} ht ↦ by
      rw [Metric.mem_sphere, dist_eq_norm]
      have h1 := hd t; have h2 := sqRadius_sq
      have h3 := norm_nonneg (_root_.Path.segment p q t - sqCenter); have h4 := sqRadius_pos
      rcases ht with h | h <;> nlinarith
  have h_out : ∀ {p q : ℂ}, (∀ t : I, ‖_root_.Path.segment p q t - sqCenter‖ ^ 2 =
      2 * ((t : ℝ) - 1 / 2) ^ 2) → ∀ t : I, t ∉ Icc tl tr →
      _root_.Path.segment p q t ∉ Metric.closedBall sqCenter sqRadius :=
    fun {p q} hd t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le]
      have h1 := hd t; have h2 := sqRadius_sq
      have h3 := norm_nonneg (_root_.Path.segment p q t - sqCenter); have h4 := sqRadius_pos
      have hnot : (t : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < t := by
        by_contra h; push Not at h; exact ht ⟨h.1, h.2⟩
      rcases hnot with h | h <;> nlinarith
  have hd₁ : ∀ t : I, ‖_root_.Path.segment (ν u₁) (ν v₁) t - sqCenter‖ ^ 2 =
      2 * ((t : ℝ) - 1 / 2) ^ 2 := fun t ↦ by
    rw [hu₁, hv₁, Complex.sq_norm, Complex.normSq_apply]
    simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, sqCenter]; ring
  have hd₂ : ∀ t : I, ‖_root_.Path.segment (ν u₂) (ν v₂) t - sqCenter‖ ^ 2 =
      2 * ((t : ℝ) - 1 / 2) ^ 2 := fun t ↦ by
    rw [hu₂, hv₂, Complex.sq_norm, Complex.normSq_apply]
    simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, sqCenter]; ring
  have hseg : ∀ {a b a' b' : ℂ}, a = a' → b = b' → ∀ t : I,
      _root_.Path.segment a b t = _root_.Path.segment a' b' t := by
    rintro _ _ _ _ rfl rfl _; rfl
  refine ⟨tmid, tmid, sqRadius, tl, tr, tl, tr, sqRadius_pos,
    by change (0 : ℝ) < 1 / 4; norm_num, by change (1 / 4 : ℝ) < 1 / 2; norm_num,
    by change (1 / 2 : ℝ) < 3 / 4; norm_num, by change (3 / 4 : ℝ) < 1; norm_num,
    by change (0 : ℝ) < 1 / 4; norm_num, by change (1 / 4 : ℝ) < 1 / 2; norm_num,
    by change (1 / 2 : ℝ) < 3 / 4; norm_num, by change (3 / 4 : ℝ) < 1; norm_num,
    by apply Complex.ext <;> simp [hu₁, hv₁, sqCenter, tmid, _root_.Path.segment_apply,
        AffineMap.lineMap_apply_module],
    by apply Complex.ext <;> simp [hu₂, hv₂, sqCenter, tmid, _root_.Path.segment_apply,
        AffineMap.lineMap_apply_module]; norm_num,
    h_ball hd₁, h_sph hd₁ (Or.inl rfl), h_sph hd₁ (Or.inr rfl), h_out hd₁,
    h_ball hd₂, h_sph hd₂ (Or.inl rfl), h_sph hd₂ (Or.inr rfl), h_out hd₂,
    fun w ↦ notMem_closedBall_sqCenter (hvert w),
    fun a b h' hne₁ hne₂ ↦ Set.disjoint_left.mpr fun z hz ↦
      notMem_closedBall_sqCenter (hother h' hne₁ hne₂ z hz), ?_⟩
  change TauCeti.CurveSeparates (Metric.sphere sqCenter sqRadius)
    (_root_.Path.segment (ν u₁) (ν v₁) tl) (_root_.Path.segment (ν u₁) (ν v₁) tr)
    (_root_.Path.segment (ν u₂) (ν v₂) tl) (_root_.Path.segment (ν u₂) (ν v₂) tr)
  rw [hseg hu₁ hv₁, hseg hu₁ hv₁, hseg hu₂ hv₂, hseg hu₂ hv₂]
  exact curveSeparates_sqSphere

private lemma isOnePlanarDrawing_of_unique_sqDiag {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hu₁ : ν u₁ = 0) (hv₁ : ν v₁ = 1 + Complex.I) (hu₂ : ν u₂ = 1) (hv₂ : ν v₂ = Complex.I)
    (hGood : G.IsGoodDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    (hinter : ∀ ⦃a b a' b' : V⦄, G.Adj a b → G.Adj a' b' → s(a, b) ≠ s(a', b') →
      ∀ {z : ℂ}, z ∈ _root_.Path.segment (ν a) (ν b) '' Ioo (0 : I) 1 →
        z ∈ _root_.Path.segment (ν a') (ν b') '' Ioo (0 : I) 1 →
        s(s(a, b), s(a', b')) = s(s(u₁, v₁), s(u₂, v₂)) ∧ z = sqCenter)
    (hvert : ∀ w : V, (ν w).re ≤ 0 ∨ 1 ≤ (ν w).re ∨ (ν w).im ≤ 0 ∨ 1 ≤ (ν w).im)
    (hother : ∀ ⦃a b : V⦄, G.Adj a b → s(a, b) ≠ s(u₁, v₁) → s(a, b) ≠ s(u₂, v₂) →
      ∀ z ∈ range (_root_.Path.segment (ν a) (ν b)),
        z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im) :
    IsOnePlanarDrawing G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)) := by
  refine ⟨hGood, ?_, ?_⟩
  · intro u v a₁ b₁ a₂ b₂ h ha hb z₁ z₂ hne₁ hne₂ hz₁ hz₂
    obtain ⟨hp₁, rfl⟩ := hinter h ha hne₁ hz₁.1 hz₁.2
    obtain ⟨hp₂, rfl⟩ := hinter h hb hne₂ hz₂.1 hz₂.2
    rcases Sym2.eq_iff.mp (hp₁.trans hp₂.symm) with ⟨_, h12⟩ | ⟨h1, _⟩
    · exact ⟨h12, rfl⟩
    · exact (hne₂ h1).elim
  · intro a₁ b₁ a₂ b₂ ha hb c hne hc
    obtain ⟨hp, rfl⟩ := hinter ha hb hne hc.1 hc.2
    have hbase := hasTransverseCrossingAt_sqDiags h₁ h₂ hu₁ hv₁ hu₂ hv₂ hvert hother
    rcases Sym2.eq_iff.mp hp.symm with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rcases Sym2.eq_iff.mp hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbase
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood hbase
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood hbase
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood
          (IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood hbase)
    · rcases Sym2.eq_iff.mp hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbase.swap
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood hbase.swap
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood hbase.swap
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood
          (IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood hbase.swap)

private lemma edgePairCrosses_sqDiags {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hu₁ : ν u₁ = 0) (hv₁ : ν v₁ = 1 + Complex.I) (hu₂ : ν u₂ = 1) (hv₂ : ν v₂ = Complex.I) :
    G.EdgePairCrosses ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)) s(s(u₁, v₁), s(u₂, v₂)) := by
  refine ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, sqCenter, ?_, ?_⟩
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨by change (0 : ℝ) < 1 / 2; norm_num,
      by change (1 / 2 : ℝ) < 1; norm_num⟩, Complex.ext ?_ ?_⟩ <;>
      simp [hu₁, hv₁, sqCenter, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨by change (0 : ℝ) < 1 / 2; norm_num,
      by change (1 / 2 : ℝ) < 1; norm_num⟩, Complex.ext
      (by simp [hu₂, hv₂, sqCenter, _root_.Path.segment_apply,
        AffineMap.lineMap_apply_module]; norm_num)
      (by simp [hu₂, hv₂, sqCenter, _root_.Path.segment_apply,
        AffineMap.lineMap_apply_module])⟩

/-! #### 2.1. Square Drawing of `K₄` in $\hat{\mathcal{G}}$ -/

/-- Vertex placement of `K₄` at the four corners of the unit square `[0, 1]² ⊆ ℂ`:
`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1 + Complex.I`, `3 ↦ Complex.I`. -/
def witnessK4Pos : Fin 4 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => 1 + Complex.I
  | 3 => Complex.I

/-- Straight-line segment arcs for the square drawing of `K₄`. -/
noncomputable def witnessK4Arc :
    ∀ ⦃u v : Fin 4⦄, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      _root_.Path (witnessK4Pos u) (witnessK4Pos v) :=
  fun u v _ ↦ _root_.Path.segment (witnessK4Pos u) (witnessK4Pos v)

private lemma witnessK4Pos_injective : Injective witnessK4Pos := by
  classical
  let inv : ℂ → Fin 4 := fun z ↦
    if z.im = 0 then (if z.re = 0 then 0 else 1) else (if z.re = 0 then 3 else 2)
  exact Function.LeftInverse.injective (g := inv) fun u ↦ by
    fin_cases u <;> simp [inv, witnessK4Pos]

private lemma witnessK4_edge_cases {u v : Fin 4} (h : (⊤ : SimpleGraph (Fin 4)).Adj u v) :
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) := by
  have hne : u ≠ v := h; fin_cases u <;> fin_cases v <;> simp_all

private noncomputable def sqBox (z : ℂ) : Fin 5 :=
  @ite _ (z.im = 0) (Classical.propDecidable _) 0
    (@ite _ (z.re = 1) (Classical.propDecidable _) 1
      (@ite _ (z.im = 1) (Classical.propDecidable _) 2
        (@ite _ (z.re = 0) (Classical.propDecidable _) 3 4)))

private lemma witnessK4Pos_re_im :
    (witnessK4Pos 0).re = 0 ∧ (witnessK4Pos 0).im = 0 ∧ (witnessK4Pos 1).re = 1 ∧
    (witnessK4Pos 1).im = 0 ∧ (witnessK4Pos 2).re = 1 ∧ (witnessK4Pos 2).im = 1 ∧
    (witnessK4Pos 3).re = 0 ∧ (witnessK4Pos 3).im = 1 := by simp [witnessK4Pos]

private lemma witnessK4_box_spec {u v : Fin 4} (h : (⊤ : SimpleGraph (Fin 4)).Adj u v) {z : ℂ}
    (hz : z ∈ witnessK4Arc h '' Ioo (0 : I) 1) :
    ((0 < z.re ∧ z.re < 1) ∨ (0 < z.im ∧ z.im < 1)) ∧
    ((sqBox z = 0 ∧ s(u, v) = s(0, 1)) ∨ (sqBox z = 1 ∧ s(u, v) = s(1, 2)) ∨
     (sqBox z = 2 ∧ s(u, v) = s(2, 3)) ∨ (sqBox z = 3 ∧ s(u, v) = s(3, 0)) ∨
     (sqBox z = 4 ∧
       ((s(u, v) = s(0, 2) ∧ z.re = z.im) ∨ (s(u, v) = s(1, 3) ∧ z.re + z.im = 1)))) := by
  dsimp only [witnessK4Arc] at hz
  obtain ⟨r0, i0, r1, i1, r2, i2, r3, i3⟩ := witnessK4Pos_re_im
  rcases witnessK4_edge_cases h with he | he | he | he | he | he <;>
    (rw [segment_image_Ioo_eq_of_mk_eq he, segment_mem_Ioo_iff] at hz;
     obtain ⟨t, h0, h1, hre, him⟩ := hz)
  · rw [r0, r1] at hre; rw [i0, i1] at him
    exact ⟨Or.inl ⟨by linarith, by linarith⟩,
      Or.inl ⟨by simp [sqBox, show z.im = 0 by linarith], he⟩⟩
  · rw [r1, r2] at hre; rw [i1, i2] at him
    have hne : z.im ≠ 0 := by linarith
    exact ⟨Or.inr ⟨by linarith, by linarith⟩,
      Or.inr (Or.inl ⟨by simp [sqBox, hne, show z.re = 1 by linarith], he⟩)⟩
  · rw [r2, r3] at hre; rw [i2, i3] at him
    have hne2 : z.re ≠ 1 := by linarith
    exact ⟨Or.inl ⟨by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inl ⟨by simp [sqBox, hne2, show z.im = 1 by linarith], he⟩))⟩
  · rw [r3, r0] at hre; rw [i3, i0] at him
    have hne1 : z.im ≠ 0 := by linarith
    have hne3 : z.im ≠ 1 := by linarith
    exact ⟨Or.inr ⟨by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp [sqBox, hne1, hne3, show z.re = 0 by linarith], he⟩)))⟩
  · rw [r0, r2] at hre; rw [i0, i2] at him
    have h1' : z.im ≠ 0 := by linarith
    have h2' : z.re ≠ 1 := by linarith
    have h3' : z.im ≠ 1 := by linarith
    have h4' : z.re ≠ 0 := by linarith
    exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by simp [sqBox, h1', h2', h3', h4'], Or.inl ⟨he, by linarith⟩⟩)))⟩
  · rw [r1, r3] at hre; rw [i1, i3] at him
    have h1' : z.im ≠ 0 := by linarith
    have h2' : z.re ≠ 1 := by linarith
    have h3' : z.im ≠ 1 := by linarith
    have h4' : z.re ≠ 0 := by linarith
    exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by simp [sqBox, h1', h2', h3', h4'], Or.inr ⟨he, by linarith⟩⟩)))⟩

private lemma witnessK4_inter_eq {u v u' v' : Fin 4}
    (h : (⊤ : SimpleGraph (Fin 4)).Adj u v) (h' : (⊤ : SimpleGraph (Fin 4)).Adj u' v')
    (hne : s(u, v) ≠ s(u', v')) {z : ℂ}
    (hz₁ : z ∈ witnessK4Arc h '' Ioo (0 : I) 1) (hz₂ : z ∈ witnessK4Arc h' '' Ioo (0 : I) 1) :
    s(s(u, v), s(u', v')) = s(s(0, 2), s(1, 3)) ∧ z = sqCenter := by
  have hb₁ := (witnessK4_box_spec h hz₁).2; have hb₂ := (witnessK4_box_spec h' hz₂).2
  rcases hb₁ with ⟨h0, he₁⟩ | ⟨h0, he₁⟩ | ⟨h0, he₁⟩ | ⟨h0, he₁⟩ | ⟨h0, hd₁⟩ <;>
    (rw [h0] at hb₂; simp only [Fin.reduceEq, false_and, or_false, false_or, true_and] at hb₂)
  · exact (hne (he₁.trans hb₂.symm)).elim
  · exact (hne (he₁.trans hb₂.symm)).elim
  · exact (hne (he₁.trans hb₂.symm)).elim
  · exact (hne (he₁.trans hb₂.symm)).elim
  · rcases hd₁ with ⟨he₁, hre₁⟩ | ⟨he₁, hre₁⟩ <;> rcases hb₂ with ⟨he₂, hre₂⟩ | ⟨he₂, hre₂⟩
    · exact (hne (he₁.trans he₂.symm)).elim
    · exact ⟨by rw [he₁, he₂], Complex.ext (by simp [sqCenter]; linarith)
        (by simp [sqCenter]; linarith)⟩
    · exact ⟨by rw [he₁, he₂, Sym2.eq_swap], Complex.ext (by simp [sqCenter]; linarith)
        (by simp [sqCenter]; linarith)⟩
    · exact (hne (he₁.trans he₂.symm)).elim

private lemma witnessK4_isGoodDrawing :
    (⊤ : SimpleGraph (Fin 4)).IsGoodDrawing witnessK4Pos witnessK4Arc := by
  refine SimpleGraph.isGoodDrawing_iff.mpr ⟨witnessK4Pos_injective,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (witnessK4Pos_injective.ne h.ne),
    fun _ _ _ ↦ by
      dsimp only [witnessK4Arc]; rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
    fun _ _ h w hw ↦ ?_,
    fun _ _ _ _ h h' hne ⟨w, hw₁, hw₂⟩ ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  · have hb := (witnessK4_box_spec h hw).1
    fin_cases w <;> simp [witnessK4Pos] at hb
  · rcases Sym2.eq_iff.mp (witnessK4_inter_eq h h' hne hz₁ hz₂).1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      (rw [ha] at hw₁; rw [hb] at hw₂; fin_cases w <;> simp at hw₁ hw₂)

/-- The square straight-line drawing of `K₄` is a 1-planar topological drawing. -/
theorem isOnePlanarDrawing_witnessK4 :
    IsOnePlanarDrawing (⊤ : SimpleGraph (Fin 4)) witnessK4Pos witnessK4Arc :=
  isOnePlanarDrawing_of_unique_sqDiag (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 3) rfl rfl rfl rfl witnessK4_isGoodDrawing
    (fun _ _ _ _ h h' hne _ hz₁ hz₂ ↦ witnessK4_inter_eq h h' hne hz₁ hz₂)
    (fun w ↦ by fin_cases w <;> simp [witnessK4Pos])
    (fun _ _ h' hne02 hne13 _ hz ↦ by
      rcases witnessK4_edge_cases h' with he | he | he | he | he | he
      · exact segment_range_outside_sq (by simp [witnessK4Pos]) (segment_range_eq_of_mk_eq he ▸ hz)
      · exact segment_range_outside_sq (by simp [witnessK4Pos]) (segment_range_eq_of_mk_eq he ▸ hz)
      · exact segment_range_outside_sq (by simp [witnessK4Pos]) (segment_range_eq_of_mk_eq he ▸ hz)
      · exact segment_range_outside_sq (by simp [witnessK4Pos]) (segment_range_eq_of_mk_eq he ▸ hz)
      · exact (hne02 he).elim
      · exact (hne13 he).elim)

/-- The two diagonals `0 ~ 2` and `1 ~ 3` genuinely cross in the square drawing of `K₄`. -/
theorem edgePairCrosses_witnessK4 :
    (⊤ : SimpleGraph (Fin 4)).EdgePairCrosses witnessK4Pos witnessK4Arc s(s(0, 2), s(1, 3)) :=
  edgePairCrosses_sqDiags (by decide) (by decide) (by decide) rfl rfl rfl rfl

/-- The square drawing of `K₄` is an $\times$-crossing-free 1-planar drawing. -/
theorem isXCrossingFree_witnessK4 :
    IsXCrossingFreeOnePlanarDrawing (⊤ : SimpleGraph (Fin 4)) witnessK4Pos witnessK4Arc := by
  refine ⟨isOnePlanarDrawing_witnessK4, fun p hp ↦ ?_⟩
  obtain ⟨_, _, _, _, h, h', rfl, hne, _, hz₁, hz₂⟩ := hp.1
  apply hp.2; rw [(witnessK4_inter_eq h h' hne hz₁ hz₂).1, hasConsecutiveEdge_mk_iff]
  exact Or.inl (by decide)

/-- The complete graph `K₄` belongs to $\hat{\mathcal{G}}$ via a drawing with an active transverse
crossing. -/
theorem inGHat_completeGraph_fin4 : InGHat (⊤ : SimpleGraph (Fin 4)) :=
  ⟨witnessK4Pos, witnessK4Arc, isXCrossingFree_witnessK4⟩

/-- In the planarisation of the square drawing of `K₄`, every crossing already has an uncrossed
kite edge. -/
theorem hasAllKiteEdges_planarized_witnessK4 :
    (planarizedOfDrawing isOnePlanarDrawing_witnessK4).HasAllKiteEdges := by
  intro c
  have hc_eq : ∀ d : CrossingPair (⊤ : SimpleGraph (Fin 4)) witnessK4Pos witnessK4Arc,
      d.1 = s(s(0, 2), s(1, 3)) := fun d ↦ by
    obtain ⟨_, _, _, _, h, h', hp, hne, _, hz₁, hz₂⟩ := d.2
    exact hp.trans (witnessK4_inter_eq h h' hne hz₁ hz₂).1
  have hcons : ((planarizedOfDrawing isOnePlanarDrawing_witnessK4).quad c).IsConsecutive 0 1 := by
    set q := (planarizedOfDrawing isOnePlanarDrawing_witnessK4).quad c
    have hqp : s(s(q.u₁, q.v₁), s(q.u₂, q.v₂)) = s(s(0, 2), s(1, 3)) :=
      (planarizedOfDrawing_quad_edgePair isOnePlanarDrawing_witnessK4 c).trans (hc_eq c)
    rcases Sym2.eq_iff.mp hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases Sym2.eq_iff.mp h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases Sym2.eq_iff.mp h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      simp [CrossingQuad.isConsecutive_iff, h1a, h1b, h2a, h2b]
  have hadj : (planarizedOfDrawing isOnePlanarDrawing_witnessK4).pGraph.Adj (.inl 0) (.inl 1) := by
    refine ⟨by decide, fun d hopp ↦ ?_⟩
    set q := crossingQuad isOnePlanarDrawing_witnessK4 d
    have hqp : s(s(q.u₁, q.v₁), s(q.u₂, q.v₂)) = s(s(0, 2), s(1, 3)) :=
      (crossingQuad_edgePair isOnePlanarDrawing_witnessK4 d).trans (hc_eq d)
    have hmk := (q.isOpposite_iff_mk_eq 0 1).mp hopp
    rcases Sym2.eq_iff.mp hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hmk with h | h <;> rw [h1, h2] at * <;> revert h <;> decide
  exact ⟨0, 1, hcons, hadj⟩

/-! #### 2.2. Connected 7-Vertex 1-Planar Witness with Exactly One $\times$-Crossing -/

/-- Connected 7-vertex graph consisting of a square `{0, 1, 2, 3}` with crossing diagonals
`0 ~ 2` and `1 ~ 3`, joined externally by degree-2 vertices `4, 5, 6` along `0 ~ 4 ~ 1`,
`1 ~ 5 ~ 2`, and `2 ~ 6 ~ 3`. -/
def witnessOneXGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 1) ∨
    s(u, v) = s(1, 5) ∨ s(u, v) = s(5, 2) ∨ s(u, v) = s(2, 6) ∨ s(u, v) = s(6, 3)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun v hv ↦ by fin_cases v <;> simp at hv⟩

/-- Vertex placement of `witnessOneXGraph` in `ℂ`, placing `0, 1, 2, 3` on the unit square and
`4, 5, 6` strictly outside three distinct sides. -/
noncomputable def witnessOneXPos : Fin 7 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => 1 + Complex.I
  | 3 => Complex.I
  | 4 => ⟨1 / 2, -1⟩
  | 5 => ⟨2, 1 / 2⟩
  | 6 => ⟨1 / 2, 2⟩

/-- Straight-line segment arcs for the 1-planar drawing of `witnessOneXGraph`. -/
noncomputable def witnessOneXArc :
    ∀ ⦃u v : Fin 7⦄, witnessOneXGraph.Adj u v →
      _root_.Path (witnessOneXPos u) (witnessOneXPos v) :=
  fun u v _ ↦ _root_.Path.segment (witnessOneXPos u) (witnessOneXPos v)

/-- `witnessOneXGraph` is connected (along the spanning path `0 - 4 - 1 - 5 - 2 - 6 - 3`). -/
theorem connected_witnessOneXGraph : witnessOneXGraph.Connected := by
  have hr4 : witnessOneXGraph.Reachable 0 4 :=
    (show witnessOneXGraph.Adj 0 4 by simp [witnessOneXGraph]).reachable
  have hr1 : witnessOneXGraph.Reachable 0 1 :=
    hr4.trans (show witnessOneXGraph.Adj 4 1 by simp [witnessOneXGraph]).reachable
  have hr5 : witnessOneXGraph.Reachable 0 5 :=
    hr1.trans (show witnessOneXGraph.Adj 1 5 by simp [witnessOneXGraph]).reachable
  have hr2 : witnessOneXGraph.Reachable 0 2 :=
    hr5.trans (show witnessOneXGraph.Adj 5 2 by simp [witnessOneXGraph]).reachable
  have hr6 : witnessOneXGraph.Reachable 0 6 :=
    hr2.trans (show witnessOneXGraph.Adj 2 6 by simp [witnessOneXGraph]).reachable
  have hr3 : witnessOneXGraph.Reachable 0 3 :=
    hr6.trans (show witnessOneXGraph.Adj 6 3 by simp [witnessOneXGraph]).reachable
  have h0 : ∀ w : Fin 7, witnessOneXGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact .rfl
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
    · exact hr5
    · exact hr6
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private lemma witnessOneXPos_injective : Injective witnessOneXPos := by
  classical
  let inv : ℂ → Fin 7 := fun z ↦
    if z.im = -1 then 4 else if z.im = 2 then 6 else if z.re = 2 then 5
    else if z.im = 0 then (if z.re = 0 then 0 else 1) else (if z.re = 0 then 3 else 2)
  exact Function.LeftInverse.injective (g := inv) fun u ↦ by
    fin_cases u <;> simp [inv, witnessOneXPos] <;> norm_num

private noncomputable def oneXBox (z : ℂ) : Fin 7 :=
  @ite _ (z.im < 0) (Classical.propDecidable _)
    (@ite _ (z.re < 1 / 2) (Classical.propDecidable _) 1 2)
    (@ite _ (1 < z.im) (Classical.propDecidable _)
      (@ite _ (z.re < 1 / 2) (Classical.propDecidable _) 6 5)
      (@ite _ (1 < z.re) (Classical.propDecidable _)
        (@ite _ (z.im < 1 / 2) (Classical.propDecidable _) 3 4) 0))

private lemma witnessOneXPos_re_im :
    (witnessOneXPos 0).re = 0 ∧ (witnessOneXPos 0).im = 0 ∧
    (witnessOneXPos 1).re = 1 ∧ (witnessOneXPos 1).im = 0 ∧
    (witnessOneXPos 2).re = 1 ∧ (witnessOneXPos 2).im = 1 ∧
    (witnessOneXPos 3).re = 0 ∧ (witnessOneXPos 3).im = 1 ∧
    (witnessOneXPos 4).re = 1 / 2 ∧ (witnessOneXPos 4).im = -1 ∧
    (witnessOneXPos 5).re = 2 ∧ (witnessOneXPos 5).im = 1 / 2 ∧
    (witnessOneXPos 6).re = 1 / 2 ∧ (witnessOneXPos 6).im = 2 := by simp [witnessOneXPos]

private lemma witnessOneX_box_spec {u v : Fin 7} (h : witnessOneXGraph.Adj u v) {z : ℂ}
    (hz : z ∈ witnessOneXArc h '' Ioo (0 : I) 1) :
    (z.im ≠ 0 ∧ z.im ≠ 1 ∧ z.im ≠ -1 ∧ z.im ≠ 2 ∧ z.re ≠ 2) ∧
    ((oneXBox z = 0 ∧
        ((s(u, v) = s(0, 2) ∧ z.re = z.im) ∨ (s(u, v) = s(1, 3) ∧ z.re + z.im = 1))) ∨
     (oneXBox z = 1 ∧ s(u, v) = s(0, 4)) ∨ (oneXBox z = 2 ∧ s(u, v) = s(4, 1)) ∨
     (oneXBox z = 3 ∧ s(u, v) = s(1, 5)) ∨ (oneXBox z = 4 ∧ s(u, v) = s(5, 2)) ∨
     (oneXBox z = 5 ∧ s(u, v) = s(2, 6)) ∨ (oneXBox z = 6 ∧ s(u, v) = s(6, 3))) := by
  dsimp only [witnessOneXArc] at hz
  obtain ⟨r0, i0, r1, i1, r2, i2, r3, i3, r4, i4, r5, i5, r6, i6⟩ := witnessOneXPos_re_im
  rcases h with he | he | he | he | he | he | he | he <;>
    (rw [segment_image_Ioo_eq_of_mk_eq he, segment_mem_Ioo_iff] at hz;
     obtain ⟨t, h0, h1, hre, him⟩ := hz)
  · rw [r0, r2] at hre; rw [i0, i2] at him
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      Or.inl ⟨by simp only [oneXBox, show ¬ z.im < 0 by linarith, show ¬ 1 < z.im by linarith,
        show ¬ 1 < z.re by linarith, ↓reduceIte], Or.inl ⟨he, by linarith⟩⟩⟩
  · rw [r1, r3] at hre; rw [i1, i3] at him
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      Or.inl ⟨by simp only [oneXBox, show ¬ z.im < 0 by linarith, show ¬ 1 < z.im by linarith,
        show ¬ 1 < z.re by linarith, ↓reduceIte], Or.inr ⟨he, by linarith⟩⟩⟩
  · rw [r0, r4] at hre; rw [i0, i4] at him
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      Or.inr (Or.inl ⟨by simp only [oneXBox, show z.im < 0 by linarith,
        show z.re < 1 / 2 by linarith, ↓reduceIte], he⟩)⟩
  · rw [r4, r1] at hre; rw [i4, i1] at him
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inl ⟨by simp only [oneXBox, show z.im < 0 by linarith,
        show ¬ z.re < 1 / 2 by linarith, ↓reduceIte], he⟩))⟩
  · rw [r1, r5] at hre; rw [i1, i5] at him
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [oneXBox, show ¬ z.im < 0 by linarith,
        show ¬ 1 < z.im by linarith, show 1 < z.re by linarith,
        show z.im < 1 / 2 by linarith, ↓reduceIte], he⟩)))⟩
  · rw [r5, r2] at hre; rw [i5, i2] at him
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [oneXBox, show ¬ z.im < 0 by linarith,
        show ¬ 1 < z.im by linarith, show 1 < z.re by linarith,
        show ¬ z.im < 1 / 2 by linarith, ↓reduceIte], he⟩))))⟩
  · rw [r2, r6] at hre; rw [i2, i6] at him
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [oneXBox,
        show ¬ z.im < 0 by linarith, show 1 < z.im by linarith,
        show ¬ z.re < 1 / 2 by linarith, ↓reduceIte], he⟩)))))⟩
  · rw [r6, r3] at hre; rw [i6, i3] at him
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp only [oneXBox,
        show ¬ z.im < 0 by linarith, show 1 < z.im by linarith,
        show z.re < 1 / 2 by linarith, ↓reduceIte], he⟩)))))⟩

private lemma witnessOneX_inter_eq {u v u' v' : Fin 7}
    (h : witnessOneXGraph.Adj u v) (h' : witnessOneXGraph.Adj u' v')
    (hne : s(u, v) ≠ s(u', v')) {z : ℂ}
    (hz₁ : z ∈ witnessOneXArc h '' Ioo (0 : I) 1)
    (hz₂ : z ∈ witnessOneXArc h' '' Ioo (0 : I) 1) :
    s(s(u, v), s(u', v')) = s(s(0, 2), s(1, 3)) ∧ z = sqCenter := by
  have hb₁ := (witnessOneX_box_spec h hz₁).2; have hb₂ := (witnessOneX_box_spec h' hz₂).2
  rcases hb₁ with ⟨h0, hd₁⟩ | ⟨h0, he₁⟩ | ⟨h0, he₁⟩ | ⟨h0, he₁⟩ | ⟨h0, he₁⟩ | ⟨h0, he₁⟩ |
    ⟨h0, he₁⟩ <;>
    (rw [h0] at hb₂; simp only [Fin.reduceEq, false_and, or_false, false_or, true_and] at hb₂)
  · rcases hd₁ with ⟨he₁, hre₁⟩ | ⟨he₁, hre₁⟩ <;> rcases hb₂ with ⟨he₂, hre₂⟩ | ⟨he₂, hre₂⟩
    · exact (hne (he₁.trans he₂.symm)).elim
    · exact ⟨by rw [he₁, he₂], Complex.ext (by simp [sqCenter]; linarith)
        (by simp [sqCenter]; linarith)⟩
    · exact ⟨by rw [he₁, he₂, Sym2.eq_swap], Complex.ext (by simp [sqCenter]; linarith)
        (by simp [sqCenter]; linarith)⟩
    · exact (hne (he₁.trans he₂.symm)).elim
  · exact (hne (he₁.trans hb₂.symm)).elim
  · exact (hne (he₁.trans hb₂.symm)).elim
  · exact (hne (he₁.trans hb₂.symm)).elim
  · exact (hne (he₁.trans hb₂.symm)).elim
  · exact (hne (he₁.trans hb₂.symm)).elim
  · exact (hne (he₁.trans hb₂.symm)).elim

private lemma witnessOneX_isGoodDrawing :
    witnessOneXGraph.IsGoodDrawing witnessOneXPos witnessOneXArc := by
  refine SimpleGraph.isGoodDrawing_iff.mpr ⟨witnessOneXPos_injective,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (witnessOneXPos_injective.ne h.ne),
    fun _ _ _ ↦ by
      dsimp only [witnessOneXArc]; rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
    fun _ _ h w hw ↦ ?_,
    fun _ _ _ _ h h' hne ⟨w, hw₁, hw₂⟩ ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  · have havoid := (witnessOneX_box_spec h hw).1
    fin_cases w <;> simp [witnessOneXPos] at havoid
  · rcases Sym2.eq_iff.mp (witnessOneX_inter_eq h h' hne hz₁ hz₂).1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      (rw [ha] at hw₁; rw [hb] at hw₂; fin_cases w <;> simp at hw₁ hw₂)

/-- The straight-line drawing `(witnessOneXPos, witnessOneXArc)` is a 1-planar drawing of
`witnessOneXGraph`. -/
theorem isOnePlanarDrawing_witnessOneXGraph :
    IsOnePlanarDrawing witnessOneXGraph witnessOneXPos witnessOneXArc :=
  isOnePlanarDrawing_of_unique_sqDiag (by simp [witnessOneXGraph] : witnessOneXGraph.Adj 0 2)
    (by simp [witnessOneXGraph] : witnessOneXGraph.Adj 1 3) rfl rfl rfl rfl
    witnessOneX_isGoodDrawing
    (fun _ _ _ _ h h' hne _ hz₁ hz₂ ↦ witnessOneX_inter_eq h h' hne hz₁ hz₂)
    (fun w ↦ by fin_cases w <;> simp [witnessOneXPos])
    (fun _ _ h' hne02 hne13 _ hz ↦ by
      rcases h' with he | he | he | he | he | he | he | he
      · exact (hne02 he).elim
      · exact (hne13 he).elim
      · exact segment_range_outside_sq (by simp [witnessOneXPos])
          (segment_range_eq_of_mk_eq he ▸ hz)
      · exact segment_range_outside_sq (by simp [witnessOneXPos])
          (segment_range_eq_of_mk_eq he ▸ hz)
      · exact segment_range_outside_sq (by simp [witnessOneXPos])
          (segment_range_eq_of_mk_eq he ▸ hz)
      · exact segment_range_outside_sq (by simp [witnessOneXPos])
          (segment_range_eq_of_mk_eq he ▸ hz)
      · exact segment_range_outside_sq (by simp [witnessOneXPos])
          (segment_range_eq_of_mk_eq he ▸ hz)
      · exact segment_range_outside_sq (by simp [witnessOneXPos])
          (segment_range_eq_of_mk_eq he ▸ hz))

/-- The drawing `(witnessOneXPos, witnessOneXArc)` has exactly one $\times$-crossing, namely the
diagonal pair `s(s(0, 2), s(1, 3))`. -/
theorem xCrossingCount_witnessOneXGraph :
    xCrossingCount witnessOneXGraph witnessOneXPos witnessOneXArc = 1 := by
  have hset : {p : Sym2 (Sym2 (Fin 7)) |
      IsXCrossing witnessOneXGraph witnessOneXPos witnessOneXArc p} = {s(s(0, 2), s(1, 3))} := by
    ext p; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · obtain ⟨_, _, _, _, h, h', rfl, hne, _, hz₁, hz₂⟩ := hp.1
      exact (witnessOneX_inter_eq h h' hne hz₁ hz₂).1
    · rintro rfl
      refine ⟨edgePairCrosses_sqDiags (by simp [witnessOneXGraph]) (by simp [witnessOneXGraph])
        (by decide) rfl rfl rfl rfl, ?_⟩
      rw [hasConsecutiveEdge_mk_iff]
      rintro (h | h | h | h) <;> simp [witnessOneXGraph] at h
  rw [xCrossingCount_def, hset, Set.ncard_singleton]

/-- `witnessOneXGraph` admits a 1-planar drawing with at most `1` $\times$-crossing. -/
theorem hasAtMostGammaXCrossings_witnessOneXGraph :
    HasAtMostGammaXCrossings witnessOneXGraph 1 :=
  ⟨witnessOneXPos, witnessOneXArc, isOnePlanarDrawing_witnessOneXGraph,
    xCrossingCount_witnessOneXGraph.le⟩

end ConcreteWitnesses

end Papers.arxiv_2409_16279

end
