module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycle
public import Papers.arxiv_2412_18595.PlanarizationCells

import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Convex.PathConnected

/-!
# Skirt Walks, Poppies, and Full Crossings in $1$-Plane Drawings

This module formalizes skirt walks, crossing poppies (`CrossingPoppy`), poppy $1$-plane and
$1$-planar graphs, and full crossings (`IsFullCrossing`) for `arXiv:2412.18595v1`
(*The basis number of 1-planar graphs*, Section 4.1) under standard Lean axioms:

* **Skeleton faces and surrounding cycles**: `skeletonArc`, `skeletonFaceOfCrossing`,
  `skirtCycleList`, `CrossingPoppy`, `CrossingPoppy.surroundingCycle`,
  `CrossingPoppy.isSimpleCycle_surroundingCycle`, `CrossingPoppy.faceSet_skeletonFaceOfCrossing_eq`,
  `CrossingPoppy.frontier_skeletonFaceOfCrossing_eq`,
  `CrossingPoppy.edgeInterior_inter_frontier_skeletonFaceOfCrossing_iff`, and
  `CrossingPoppy.cellIncidentCrossings_eq_singleton`.
* **Poppy and full-crossing $1$-planar graphs**: `CrossingPoppy.poppySubgraph`, `IsPoppyCrossing`,
  `IsPoppyOnePlaneDrawing`, `IsPoppyOnePlanar`,
  `IsPoppyOnePlaneDrawing.skeletonFaceOfCrossing_injective`, `IsFullCrossing`,
  `IsFullCrossingOnePlaneDrawing`, and `IsFullCrossingOnePlanar`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.1
L734–815 and Definition 4.2 L760–763).
-/

@[expose] public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Skeleton Faces, Poppies, and Full Crossings -/

section PoppiesAndFullCrossings

variable {V : Type*}

/-- Restriction of an edge-arc assignment `γ` of `G` to the uncrossed spanning subgraph
`skeleton G ν γ`. -/
abbrev skeletonArc {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    ∀ ⦃u v : V⦄, (skeleton G ν γ).Adj u v → _root_.Path (ν u) (ν v) :=
  fun _ _ h ↦ γ h.1

/-- No crossing point of a $1$-plane drawing lies on the planar drawing trace of
`skeleton G ν γ`. -/
theorem crossingPoint_notMem_skeleton_planarDrawingSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) :
    crossingPoint hD x ∉ (skeleton G ν γ).planarDrawingSet ν (skeletonArc γ) := by
  rw [mem_planarDrawingSet_iff]
  rintro (⟨w, hw⟩ | ⟨a, b, hsk, hz⟩)
  · exact crossingPoint_ne_vertex hD x w hw.symm
  · have hzioo : crossingPoint hD x ∈ γ hsk.1 '' Ioo (0 : I) 1 := by
      rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.isGoodDrawing.injective_arc hsk.1)]
      exact ⟨hz, fun hm ↦ hm.elim (crossingPoint_ne_vertex hD x a)
        (crossingPoint_ne_vertex hD x b)⟩
    obtain ⟨u₀, u₂, u₁, u₃, h02, h13, hx_eq, _, _⟩ := x.2
    have hz_inter := crossingPoint_mem_inter hD x h02 h13 hx_eq
    have hne : s(a, b) ≠ s(u₀, u₂) := fun hEq ↦
      hsk.2 ⟨s(u₁, u₃), hEq ▸ hx_eq ▸ x.2⟩
    exact hsk.2 ⟨s(u₀, u₂), a, b, u₀, u₂, hsk.1, h02, rfl, hne,
      ⟨crossingPoint hD x, hzioo, hz_inter.1⟩⟩

/-- The face of `skeleton G ν γ` containing `crossingPoint hD x`. -/
noncomputable def skeletonFaceOfCrossing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) :
    ConnectedComponents ↥((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ))ᶜ :=
  ConnectedComponents.mk ⟨crossingPoint hD x,
    crossingPoint_notMem_skeleton_planarDrawingSet hD x⟩

/-- `crossingPoint hD x` belongs to the open face set of `skeletonFaceOfCrossing hD x`. -/
theorem crossingPoint_mem_faceSet_skeletonFaceOfCrossing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) :
    crossingPoint hD x ∈
      faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ))
        (skeletonFaceOfCrossing hD x) := by
  have hmem := crossingPoint_notMem_skeleton_planarDrawingSet hD x
  rw [skeletonFaceOfCrossing, faceSet_mk hmem]
  exact mem_connectedComponentIn hmem

/-- Concatenated vertex list `(skirt 0).support.dropLast ++ ... ++ (skirt 3).support.dropLast`
obtained from four walks connecting `u 0 → u 1 → u 2 → u 3 → u 0`. -/
def skirtCycleList {G : SimpleGraph V} {u : Fin 4 → V}
    (skirt : ∀ i : Fin 4, G.Walk (u i) (u (i + 1))) : List V :=
  (skirt 0).support.dropLast ++ (skirt 1).support.dropLast ++
    (skirt 2).support.dropLast ++ (skirt 3).support.dropLast

/-- Definitional expansion of `skirtCycleList`. -/
theorem skirtCycleList_def {G : SimpleGraph V} {u : Fin 4 → V}
    (skirt : ∀ i : Fin 4, G.Walk (u i) (u (i + 1))) :
    skirtCycleList skirt =
      (skirt 0).support.dropLast ++ (skirt 1).support.dropLast ++
        (skirt 2).support.dropLast ++ (skirt 3).support.dropLast := rfl

/-- A **poppy** at crossing `x : Crossing G ν γ` in a $1$-plane drawing `hD`: an ordering
`u : Fin 4 → V` of the four crossing endpoints (`s(u 0, u 2)` crossing `s(u 1, u 3)`) together with
four simple skirt paths `skirt i : (skeleton G ν γ).Walk (u i) (u (i + 1))` whose union is a simple
cycle `skirtCycleList skirt` in `skeleton G ν γ` surrounding `x` with no vertices or non-`x` edges
inside its complementary region containing `crossingPoint hD x`. -/
structure CrossingPoppy {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) where
  /-- Cyclic ordering `u 0, u 1, u 2, u 3` of the four endpoints of crossing `x`. -/
  u : Fin 4 → V
  /-- The four crossing endpoints are pairwise distinct. -/
  u_inj : Injective u
  /-- Adjacency of the first crossing edge `s(u 0, u 2)` in `G`. -/
  adj_02 : G.Adj (u 0) (u 2)
  /-- Adjacency of the second crossing edge `s(u 1, u 3)` in `G`. -/
  adj_13 : G.Adj (u 1) (u 3)
  /-- Identification of `x.1` with the unordered pair `{s(u 0, u 2), s(u 1, u 3)}`. -/
  crossing_eq : x.1 = s(s(u 0, u 2), s(u 1, u 3))
  /-- The four skirt walks in `skeleton G ν γ` connecting `u i` to `u (i + 1)`. -/
  skirt : ∀ i : Fin 4, (skeleton G ν γ).Walk (u i) (u (i + 1))
  /-- Each skirt walk is a simple path in `skeleton G ν γ`. -/
  skirt_isPath : ∀ i : Fin 4, (skirt i).IsPath
  /-- The union of the four skirt walks has no repeated vertices, forming a simple cycle. -/
  nodup_surroundingCycle : (skirtCycleList skirt).Nodup
  /-- No placed vertex of `G` lies inside the region bounded by the surrounding cycle containing
  `crossingPoint hD x`. -/
  vertex_notMem_region :
    ∀ w : V, ν w ∉ connectedComponentIn
      (ChenYuPlanar.cycleCurve ν (skeletonArc γ) (skirtCycleList skirt))ᶜ
      (crossingPoint hD x)
  /-- No edge of `G` outside `x.1` meets the region bounded by the surrounding cycle containing
  `crossingPoint hD x` in its open interior. -/
  edge_disjoint_region :
    ∀ ⦃a b : V⦄ (hab : G.Adj a b), s(a, b) ∉ x.1 →
      Disjoint (γ hab '' Ioo (0 : I) 1)
        (connectedComponentIn
          (ChenYuPlanar.cycleCurve ν (skeletonArc γ) (skirtCycleList skirt))ᶜ
          (crossingPoint hD x))

/-- The surrounding simple-cycle vertex list of a `CrossingPoppy`. -/
def CrossingPoppy.surroundingCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) : List V :=
  skirtCycleList P.skirt

/-- The closed walk in `skeleton G ν γ` formed by concatenating the four skirt walks of `P`. -/
def CrossingPoppy.closedWalk {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    (skeleton G ν γ).Walk (P.u 0) (P.u 0) :=
  ((P.skirt 0).append (P.skirt 1)).append ((P.skirt 2).append (P.skirt 3))

private lemma support_dropLast_append_walk {H : SimpleGraph V} {a b c : V}
    (p : H.Walk a b) (q : H.Walk b c) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  have hp : p.support = p.support.dropLast ++ [b] := by
    have := List.dropLast_append_getLast (Walk.support_ne_nil p)
    rw [Walk.getLast_support] at this; exact this.symm
  cases hq : q.support with
  | nil => exact (Walk.support_ne_nil q hq).elim
  | cons d t =>
    have hd : d = b := by simpa [hq] using Walk.head_support q
    subst hd; rw [Walk.support_append, hq, List.tail_cons]
    by_cases ht : t = []
    · subst ht; simp
    · rw [List.dropLast_append_of_ne_nil ht, List.dropLast_cons_of_ne_nil ht]
      conv_lhs => rw [hp]
      rw [List.append_assoc, List.singleton_append]

/-- `(P.closedWalk).support.dropLast` coincides with `P.surroundingCycle`. -/
theorem CrossingPoppy.support_dropLast_closedWalk {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    P.closedWalk.support.dropLast = P.surroundingCycle := by
  dsimp only [CrossingPoppy.closedWalk, CrossingPoppy.surroundingCycle, skirtCycleList]
  simp only [support_dropLast_append_walk, List.append_assoc]

/-- Each skirt walk of a `CrossingPoppy` has length at least `1`. -/
theorem CrossingPoppy.one_le_length_skirt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (i : Fin 4) :
    1 ≤ (P.skirt i).length := by
  by_contra hlt
  have h0 : (P.skirt i).length = 0 := by omega
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  exact P.u_inj.ne hne (Walk.eq_of_length_eq_zero h0)

/-- The surrounding cycle of a `CrossingPoppy` has length equal to the sum of the four skirt
lengths, hence at least `4`. -/
theorem CrossingPoppy.four_le_length_surroundingCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    4 ≤ P.surroundingCycle.length := by
  rw [← P.support_dropLast_closedWalk, List.length_dropLast, Walk.length_support]
  dsimp only [CrossingPoppy.closedWalk]
  simp only [Walk.length_append]
  have := P.one_le_length_skirt 0; have := P.one_le_length_skirt 1
  have := P.one_le_length_skirt 2; have := P.one_le_length_skirt 3; omega

private lemma walk_edges_getElem {H : SimpleGraph V} :
    ∀ {a b : V} (w : H.Walk a b) (i : ℕ) (hi : i < w.edges.length),
      w.edges[i]'hi =
        s(w.support[i]'(by rw [Walk.length_support]; rw [Walk.length_edges] at hi; omega),
          w.support[i + 1]'(by rw [Walk.length_support]; rw [Walk.length_edges] at hi; omega))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ q, 0, _ => by cases q <;> simp
  | _, _, .cons _ q, i + 1, hi => by simpa using walk_edges_getElem q i (by simpa using hi)

private lemma closedWalk_edges_getElem {H : SimpleGraph V} {u₀ : V} (W : H.Walk u₀ u₀)
    (hpos : 0 < W.length) {i : ℕ} (hi : i < W.edges.length) :
    W.edges[i]'hi =
      s(W.support.dropLast[i]'(by
          rw [List.length_dropLast, Walk.length_support]; rw [Walk.length_edges] at hi; omega),
        W.support.dropLast[(i + 1) % W.length]'(by
          rw [List.length_dropLast, Walk.length_support]; exact Nat.mod_lt _ hpos)) := by
  have hiW : i < W.length := by rwa [Walk.length_edges] at hi
  rw [walk_edges_getElem W i hi, List.getElem_dropLast]
  by_cases hi1 : i + 1 < W.length
  · simp [Nat.mod_eq_of_lt hi1, List.getElem_dropLast]
  · have hi_eq : i + 1 = W.length := by omega
    have h0 : W.support.dropLast[0]'(by rw [List.length_dropLast, Walk.length_support]; omega) =
        u₀ := by rw [List.getElem_dropLast]; simp
    simp [hi_eq, h0]

/-- `P.closedWalk` is a combinatorial `Walk.IsCycle` in `skeleton G ν γ`. -/
theorem CrossingPoppy.isCycle_closedWalk {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    P.closedWalk.IsCycle := by
  let W := P.closedWalk
  have hnodup : W.support.dropLast.Nodup := P.support_dropLast_closedWalk ▸ P.nodup_surroundingCycle
  have hlen4 : 4 ≤ W.length := by
    have h4 := P.four_le_length_surroundingCycle
    rw [← P.support_dropLast_closedWalk, List.length_dropLast, Walk.length_support] at h4
    change 4 ≤ P.closedWalk.length; omega
  have htail_nodup : W.support.tail.Nodup := by
    have hsupp : W.support = W.support.dropLast ++ [P.u 0] := by
      have := List.dropLast_append_getLast (Walk.support_ne_nil W)
      rw [Walk.getLast_support] at this; exact this.symm
    cases hs : W.support.dropLast with
    | nil =>
      have : W.support.dropLast.length = 0 := by simp [hs]
      rw [List.length_dropLast, Walk.length_support] at this; omega
    | cons c t =>
      have hW : W.support = c :: (t ++ [P.u 0]) := by rw [hsupp, hs]; rfl
      have hc : c = P.u 0 := by simpa [hW] using Walk.head_support W
      subst hc
      have htail : W.support.tail = (P.u 0 :: t).rotate 1 := by simp [hW]
      rw [htail, ← hs]; exact List.nodup_rotate.mpr hnodup
  have hedges_nodup : W.edges.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    simp only [Fin.mk.injEq]
    have hiW : i < W.length := by rwa [Walk.length_edges] at hi
    have hjW : j < W.length := by rwa [Walk.length_edges] at hj
    change W.edges[i]'hi = W.edges[j]'hj at hEq
    rw [closedWalk_edges_getElem W (by omega) hi, closedWalk_edges_getElem W (by omega) hj] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact (List.Nodup.getElem_inj_iff hnodup).mp h1
    · have ha := (List.Nodup.getElem_inj_iff hnodup).mp h1
      have hb := (List.Nodup.getElem_inj_iff hnodup).mp h2
      by_cases hi1 : i + 1 < W.length <;> by_cases hj1 : j + 1 < W.length
      · rw [Nat.mod_eq_of_lt hi1] at hb; rw [Nat.mod_eq_of_lt hj1] at ha; omega
      · have : j + 1 = W.length := by omega
        rw [this, Nat.mod_self] at ha; rw [Nat.mod_eq_of_lt hi1] at hb; omega
      · have : i + 1 = W.length := by omega
        rw [this, Nat.mod_self] at hb; rw [Nat.mod_eq_of_lt hj1] at ha; omega
      · omega
  refine Walk.IsCycle.mk (.mk (.mk hedges_nodup) fun hnil ↦ ?_) htail_nodup
  have : W.length = 0 := by change P.closedWalk.length = 0; rw [hnil]; rfl
  omega

/-- `P.surroundingCycle` is a `ChenYuPlanar.IsSimpleCycle` in `skeleton G ν γ`. -/
theorem CrossingPoppy.isSimpleCycle_surroundingCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    ChenYuPlanar.IsSimpleCycle (skeleton G ν γ) P.surroundingCycle := by
  rw [← P.support_dropLast_closedWalk]
  exact ChenYuPlanar.IsSimpleCycle.of_isCycle P.isCycle_closedWalk

/-- Every crossing endpoint `P.u i` belongs to `P.surroundingCycle`. -/
theorem CrossingPoppy.u_mem_surroundingCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (i : Fin 4) :
    P.u i ∈ P.surroundingCycle := by
  have h1 := P.one_le_length_skirt i
  have hpos : 0 < (P.skirt i).support.dropLast.length := by
    rw [List.length_dropLast, Walk.length_support]; omega
  have hmem : P.u i ∈ (P.skirt i).support.dropLast :=
    List.mem_iff_getElem.mpr ⟨0, hpos, by rw [List.getElem_dropLast]; simp⟩
  dsimp only [CrossingPoppy.surroundingCycle, skirtCycleList]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hmem ⊢ <;> simp [hmem]

/-- A vertex belongs to `P.surroundingCycle` if and only if it belongs to one of the four skirt
walks `(P.skirt i).support`. -/
theorem CrossingPoppy.mem_surroundingCycle_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (v : V) :
    v ∈ P.surroundingCycle ↔ ∃ i : Fin 4, v ∈ (P.skirt i).support := by
  constructor
  · intro hv
    dsimp only [CrossingPoppy.surroundingCycle, skirtCycleList] at hv
    simp only [List.mem_append] at hv
    rcases hv with ((h | h) | h) | h
    · exact ⟨0, List.dropLast_subset _ h⟩
    · exact ⟨1, List.dropLast_subset _ h⟩
    · exact ⟨2, List.dropLast_subset _ h⟩
    · exact ⟨3, List.dropLast_subset _ h⟩
  · rintro ⟨i, hv⟩
    by_cases hlast : v = P.u (i + 1)
    · exact hlast ▸ P.u_mem_surroundingCycle (i + 1)
    · have hconcat : (P.skirt i).support = (P.skirt i).support.dropLast ++ [P.u (i + 1)] := by
        have := List.dropLast_append_getLast (Walk.support_ne_nil (P.skirt i))
        rw [Walk.getLast_support] at this; exact this.symm
      rw [hconcat, List.mem_append, List.mem_singleton] at hv
      have hdl := hv.resolve_right hlast
      dsimp only [CrossingPoppy.surroundingCycle, skirtCycleList]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hdl <;> simp [hdl]

/-- An undirected edge belongs to `ChenYuPlanar.cycleEdgeSet P.surroundingCycle` if and only if it
belongs to one of the four skirt walks `(P.skirt i).edges`. -/
theorem CrossingPoppy.mem_cycleEdgeSet_surroundingCycle_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (e : Sym2 V) :
    e ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle ↔ ∃ i : Fin 4, e ∈ (P.skirt i).edges := by
  let W := P.closedWalk
  have hlen4 : 4 ≤ W.length := by
    have h4 := P.four_le_length_surroundingCycle
    rw [← P.support_dropLast_closedWalk, List.length_dropLast, Walk.length_support] at h4
    change 4 ≤ P.closedWalk.length; omega
  have hW_edges : e ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle ↔ e ∈ W.edges := by
    rw [← P.support_dropLast_closedWalk, List.mem_iff_getElem]
    change e ∈ ChenYuPlanar.cycleEdgeSet W.support.dropLast ↔ _
    have hlen_dl : W.support.dropLast.length = W.length := by simp [Walk.length_support]
    constructor
    · rintro ⟨i, hi, heq⟩
      have hi' : i < W.edges.length := by rw [Walk.length_edges, ← hlen_dl]; exact hi
      refine ⟨i, hi', (closedWalk_edges_getElem W (by omega) hi').trans ?_⟩
      simpa only [hlen_dl] using heq.symm
    · rintro ⟨i, hi, heq⟩
      have hi' : i < W.support.dropLast.length := by rwa [hlen_dl, ← Walk.length_edges]
      refine ⟨i, hi', heq.symm.trans ?_⟩
      simpa only [hlen_dl] using closedWalk_edges_getElem W (by omega) hi
  rw [hW_edges]
  dsimp only [W, CrossingPoppy.closedWalk]
  simp only [Walk.edges_append, List.mem_append]
  refine ⟨fun h ↦ by rcases h with ((h | h) | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩],
    fun ⟨i, hi⟩ ↦ ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> simp [hi]

/-- Distinct skirt walks of a `CrossingPoppy` are pairwise edge-disjoint. -/
theorem CrossingPoppy.disjoint_edges_skirt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {i j : Fin 4} (hij : i ≠ j)
    {e : Sym2 V} (hei : e ∈ (P.skirt i).edges) : e ∉ (P.skirt j).edges := by
  have hnd := P.isCycle_closedWalk.edges_nodup
  dsimp only [CrossingPoppy.closedWalk] at hnd
  simp only [Walk.edges_append, List.nodup_append] at hnd
  intro hej
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hei hej
  all_goals first
    | exact hnd.1.2.2 e hei e hej rfl | exact hnd.1.2.2 e hej e hei rfl
    | exact hnd.2.1.2.2 e hei e hej rfl | exact hnd.2.1.2.2 e hej e hei rfl
    | exact hnd.2.2 e (List.mem_append.mpr (Or.inl hei)) e (List.mem_append.mpr (Or.inl hej)) rfl
    | exact hnd.2.2 e (List.mem_append.mpr (Or.inl hei)) e (List.mem_append.mpr (Or.inr hej)) rfl
    | exact hnd.2.2 e (List.mem_append.mpr (Or.inr hei)) e (List.mem_append.mpr (Or.inl hej)) rfl
    | exact hnd.2.2 e (List.mem_append.mpr (Or.inr hei)) e (List.mem_append.mpr (Or.inr hej)) rfl
    | exact hnd.2.2 e (List.mem_append.mpr (Or.inl hej)) e (List.mem_append.mpr (Or.inl hei)) rfl
    | exact hnd.2.2 e (List.mem_append.mpr (Or.inl hej)) e (List.mem_append.mpr (Or.inr hei)) rfl
    | exact hnd.2.2 e (List.mem_append.mpr (Or.inr hej)) e (List.mem_append.mpr (Or.inl hei)) rfl
    | exact hnd.2.2 e (List.mem_append.mpr (Or.inr hej)) e (List.mem_append.mpr (Or.inr hei)) rfl

/-- In `skeleton G ν γ`, the open face containing `crossingPoint hD x` is precisely the
complementary component of `cycleCurve ν (skeletonArc γ) P.surroundingCycle` containing
`crossingPoint hD x`. -/
theorem CrossingPoppy.faceSet_skeletonFaceOfCrossing_eq {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ)) (skeletonFaceOfCrossing hD x) =
      connectedComponentIn
        (ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle)ᶜ
        (crossingPoint hD x) := by
  let D_sk := (skeleton G ν γ).planarDrawingSet ν (skeletonArc γ)
  let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle
  have hz_sk := crossingPoint_notMem_skeleton_planarDrawingSet hD x
  rw [skeletonFaceOfCrossing, faceSet_mk hz_sk]
  have hΓ_sub : Γ ⊆ D_sk := fun z hz ↦ by
    obtain ⟨a, b, hab, _, hzab⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hz
    exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzab⟩)
  have hW_sub : connectedComponentIn Γᶜ (crossingPoint hD x) ⊆ D_skᶜ := by
    intro z hz hmem
    rw [mem_planarDrawingSet_iff] at hmem
    rcases hmem with ⟨w, rfl⟩ | ⟨a, b, hsk, hzab⟩
    · exact P.vertex_notMem_region w hz
    · by_cases hza : z = ν a
      · exact P.vertex_notMem_region a (hza ▸ hz)
      · by_cases hzb : z = ν b
        · exact P.vertex_notMem_region b (hzb ▸ hz)
        · have hzioo : z ∈ γ hsk.1 '' Ioo (0 : I) 1 := by
            rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
              (hD.isGoodDrawing.injective_arc hsk.1)]
            exact ⟨hzab, fun hm ↦ hm.elim hza hzb⟩
          have hnot_x : s(a, b) ∉ x.1 := fun hx_ab ↦
            let ⟨e', hx_eq⟩ := Sym2.mem_iff_exists.mp hx_ab; hsk.2 ⟨e', hx_eq ▸ x.2⟩
          exact Set.disjoint_left.mp (P.edge_disjoint_region hsk.1 hnot_x) hzioo hz
  exact Subset.antisymm (connectedComponentIn_mono _ (compl_subset_compl.mpr hΓ_sub))
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (compl_subset_compl.mpr hΓ_sub hz_sk)) hW_sub)

/-- The frontier of `faceSet D_sk (skeletonFaceOfCrossing hD x)` equals the Jordan curve trace
`ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle`. -/
theorem CrossingPoppy.frontier_skeletonFaceOfCrossing_eq {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    frontier (faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ))
      (skeletonFaceOfCrossing hD x)) =
      ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle := by
  let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle
  have hJ : TauCeti.IsJordanCurve Γ :=
    ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD.isPlanarDrawing_skeleton
      P.isSimpleCycle_surroundingCycle
  rw [P.faceSet_skeletonFaceOfCrossing_eq]
  have hzΓ : crossingPoint hD x ∈ Γᶜ := fun hz ↦ by
    obtain ⟨a, b, hab, _, hzab⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hz
    exact crossingPoint_notMem_skeleton_planarDrawingSet hD x
      (mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzab⟩))
  have htri : Γᶜ = TauCeti.jordanInside Γ ∪ TauCeti.jordanOutside Γ :=
    (TauCeti.jordanInside_union_jordanOutside Γ).symm
  have hstep : ∀ {S : Set ℂ}, IsOpen S → IsPreconnected S → S ⊆ Γᶜ → frontier S = Γ →
      crossingPoint hD x ∈ S → frontier (connectedComponentIn Γᶜ (crossingPoint hD x)) = Γ := by
    intro S hSo hSp hSsub hSfr hxS
    have hEq : connectedComponentIn Γᶜ (crossingPoint hD x) = S :=
      Subset.antisymm
        (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hSo
          ⟨_, mem_connectedComponentIn hzΓ, hxS⟩ fun z ⟨hzcl, hzc⟩ ↦ by
          rw [closure_eq_self_union_frontier, hSfr] at hzcl
          exact hzcl.resolve_right (connectedComponentIn_subset _ _ hzc))
        (hSp.subset_connectedComponentIn hxS hSsub)
    rw [hEq, hSfr]
  rcases (htri ▸ hzΓ : crossingPoint hD x ∈ TauCeti.jordanInside Γ ∪ TauCeti.jordanOutside Γ) with
    h | h
  · exact hstep hJ.isOpen_jordanInside hJ.isConnected_jordanInside.isPreconnected
      (htri ▸ subset_union_left) hJ.frontier_jordanInside h
  · exact hstep hJ.isOpen_jordanOutside hJ.isConnected_jordanOutside.isPreconnected
      (htri ▸ subset_union_right) hJ.frontier_jordanOutside h

/-- For every edge `e` of `skeleton G ν γ`, its open edge interior meets the frontier of
`skeletonFaceOfCrossing hD x` if and only if `e ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle`. -/
theorem CrossingPoppy.edgeInterior_inter_frontier_skeletonFaceOfCrossing_iff
    {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {e : Sym2 V}
    (he : e ∈ (skeleton G ν γ).edgeSet) :
    (edgeInterior (skeletonArc γ) e ∩
      frontier (faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ))
        (skeletonFaceOfCrossing hD x))).Nonempty ↔
      e ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle := by
  induction e using Sym2.ind with | _ a b =>
  have hab : (skeleton G ν γ).Adj a b := he
  rw [P.frontier_skeletonFaceOfCrossing_eq, hD.isPlanarDrawing_skeleton.edgeInterior_mk hab]
  refine ⟨fun hne ↦ by_contra fun hnot ↦ Set.disjoint_left.mp
      (ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve
        hD.isPlanarDrawing_skeleton hab hnot) hne.choose_spec.1 hne.choose_spec.2, fun hmem ↦ ?_⟩
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨skeletonArc γ hab mid,
    ⟨mid, ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, rfl⟩,
    ChenYuPlanar.edge_range_subset_cycleCurve hab hmem (mem_range_self mid)⟩

/-- Any edge `e` of `G` belongs to at most one crossing `y : Crossing G ν γ` in a $1$-plane
drawing. -/
theorem crossing_eq_of_mem {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {e : Sym2 V} {y₁ y₂ : Crossing G ν γ} (h1 : e ∈ y₁.1) (h2 : e ∈ y₂.1) : y₁ = y₂ := by
  obtain ⟨e₁, hy₁⟩ := Sym2.mem_iff_exists.mp h1
  obtain ⟨e₂, hy₂⟩ := Sym2.mem_iff_exists.mp h2
  have huniq := hD.existsUnique_partner_and_point ⟨e₁, hy₁ ▸ y₁.2⟩
  have hpt : ∀ (y : Crossing G ν γ) (e' : Sym2 V) (hy : y.1 = s(e, e')),
      (e', crossingPoint hD y) = huniq.choose := fun y e' hy ↦ huniq.choose_spec.2 _
    ⟨hy ▸ y.2, fun a b c d hab hcd he1 he2 ↦ by
      dsimp only at he2; exact crossingPoint_mem_inter hD y hab hcd (hy.trans (by rw [he1, he2]))⟩
  exact crossingPoint_injective hD (congrArg Prod.snd ((hpt y₁ e₁ hy₁).trans (hpt y₂ e₂ hy₂).symm))

/-- No crossing `y ≠ x` has its crossing point in `closure` of the skeleton face surrounding a
poppy crossing `x`. -/
theorem CrossingPoppy.crossingPoint_notMem_closure_skeletonFace {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x y : Crossing G ν γ} (P : CrossingPoppy hD x) (hne : y ≠ x) :
    crossingPoint hD y ∉
      closure (faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ))
        (skeletonFaceOfCrossing hD x)) := by
  rw [closure_eq_self_union_frontier, P.frontier_skeletonFaceOfCrossing_eq,
    P.faceSet_skeletonFaceOfCrossing_eq]
  rintro (hW | hΓ)
  · obtain ⟨a, b, c, d, hab, hcd, hy_eq, _, _⟩ := y.2
    have hnot_x : s(a, b) ∉ x.1 := fun hx_ab ↦
      hne (crossing_eq_of_mem hD (hy_eq ▸ Sym2.mem_mk_left _ _) hx_ab)
    exact Set.disjoint_left.mp (P.edge_disjoint_region hab hnot_x)
      (crossingPoint_mem_inter hD y hab hcd hy_eq).1 hW
  · obtain ⟨a, b, hab, _, hzab⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hΓ
    exact crossingPoint_notMem_skeleton_planarDrawingSet hD y
      (mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzab⟩))

/-- Every local quadrant cell `C.quadrantCell i` around a poppy crossing `x` is incident **only**
to `x` (`cellIncidentCrossings hD (C.quadrantCell i) = {x}`). -/
theorem CrossingPoppy.cellIncidentCrossings_quadrantCell_eq_singleton {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    (C : LocalCrossingChart hD x) (i : Fin 4) :
    cellIncidentCrossings hD (C.quadrantCell i) = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (singleton_subset_iff.mpr (C.quadrant_subset_and_incident i).2)
  rw [mem_singleton_iff]; by_contra hyx
  let D_sk := (skeleton G ν γ).planarDrawingSet ν (skeletonArc γ)
  let F_x := faceSet D_sk (skeletonFaceOfCrossing hD x)
  have hFx_open : IsOpen F_x := by
    change IsOpen (faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ)) _)
    rw [P.faceSet_skeletonFaceOfCrossing_eq]
    exact (ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD.isPlanarDrawing_skeleton
      P.isSimpleCycle_surroundingCycle).isCompact.isClosed.isOpen_compl.connectedComponentIn
  have h0_mem : (C.φ.symm ⟨0, by simp⟩ : ℂ) ∈ F_x := by
    have hsymm : C.φ.symm ⟨0, by simp⟩ = ⟨crossingPoint hD x, C.mem_U⟩ :=
      C.φ.injective (Subtype.ext (by simp [C.map_crossingPoint]))
    simpa [hsymm] using crossingPoint_mem_faceSet_skeletonFaceOfCrossing hD x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    ((hFx_open.preimage continuous_subtype_val).preimage C.φ.symm.continuous) ⟨0, by simp⟩ h0_mem
  let r := min (ε / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let wr := crossingBallQuadrantSample i r hr0 hr1
  have hwr_Fx : (C.φ.symm wr : ℂ) ∈ F_x := hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
    have hsq : ‖(wr : ℂ)‖ ^ 2 = r ^ 2 / 2 := norm_sq_crossingBallQuadrantSample i hr0 hr1
    have hr_lt : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    by_contra! hge; nlinarith [norm_nonneg (wr : ℂ)])
  have hwr_cell : (C.φ.symm wr : ℂ) ∈ cellSet hD (C.quadrantCell i) :=
    (C.quadrant_subset_and_incident i).1 ⟨wr, crossingBallQuadrantSample_mem i hr0 hr1, rfl⟩
  have hcell_sub_Dsk : cellSet hD (C.quadrantCell i) ⊆ D_skᶜ :=
    (faceSet_subset_compl _).trans (compl_subset_compl.mpr
      (hD.planarDrawingSet_planarization ▸ planarDrawingSet_mono skeleton_le))
  obtain ⟨z₀, _, _, hcell_eq⟩ := exists_faceSet_eq_connectedComponentIn (C.quadrantCell i)
  have hFx_eq : F_x = connectedComponentIn D_skᶜ (crossingPoint hD x) :=
    faceSet_mk (crossingPoint_notMem_skeleton_planarDrawingSet hD x)
  have hcell_sub_Fx : cellSet hD (C.quadrantCell i) ⊆ F_x := by
    have hwr_cc : (C.φ.symm wr : ℂ) ∈ connectedComponentIn D_skᶜ (crossingPoint hD x) :=
      hFx_eq ▸ hwr_Fx
    have hcc_eq : connectedComponentIn D_skᶜ (crossingPoint hD x) =
        connectedComponentIn D_skᶜ (C.φ.symm wr : ℂ) :=
      connectedComponentIn_eq hwr_cc
    change faceSet _ _ ⊆ F_x
    rw [hcell_eq, hFx_eq, hcc_eq]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (by change (C.φ.symm wr : ℂ) ∈ faceSet _ _ at hwr_cell; rwa [hcell_eq] at hwr_cell)
      (hcell_eq ▸ hcell_sub_Dsk)
  exact P.crossingPoint_notMem_closure_skeletonFace hyx (closure_mono hcell_sub_Fx hy)

/-- The **poppy subgraph** of `G` at a `CrossingPoppy`: the subgraph formed by the surrounding
cycle `P.surroundingCycle` together with the two crossing edges `s(P.u 0, P.u 2)` and
`s(P.u 1, P.u 3)`. -/
def CrossingPoppy.poppySubgraph {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    (ChenYuPlanar.cycleEdgeSet P.surroundingCycle ∪ {e : Sym2 V | e ∈ x.1})

/-- Every poppy subgraph is a spanning subgraph of `G` (`P.poppySubgraph ≤ G`). -/
theorem CrossingPoppy.poppySubgraph_le {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) : P.poppySubgraph ≤ G := by
  intro a b hab
  rw [CrossingPoppy.poppySubgraph, SimpleGraph.fromEdgeSet_adj] at hab
  rcases hab.1 with hcyc | hx_ab
  · exact skeleton_le (P.isSimpleCycle_surroundingCycle.adj_of_mem_cycleEdgeSet hcyc)
  · rw [P.crossing_eq] at hx_ab
    rcases Sym2.mem_iff.mp hx_ab with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [P.adj_02, P.adj_02.symm, P.adj_13, P.adj_13.symm]

/-- A crossing `x` in `hD` **forms a poppy** if `CrossingPoppy hD x` is nonempty. -/
def IsPoppyCrossing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) : Prop :=
  Nonempty (CrossingPoppy hD x)

/-- A **poppy $1$-plane drawing** of `G`: a $1$-plane drawing in which every crossing forms a
poppy. -/
def IsPoppyOnePlaneDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  ∃ hD : IsOnePlaneDrawing G ν γ, ∀ x : Crossing G ν γ, IsPoppyCrossing hD x

/-- A **poppy $1$-planar graph**: a graph admitting a poppy $1$-plane drawing. -/
def IsPoppyOnePlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsPoppyOnePlaneDrawing G ν γ

/-- Every poppy $1$-planar graph is $1$-planar. -/
theorem IsPoppyOnePlanar.isOnePlanar {G : SimpleGraph V} (h : IsPoppyOnePlanar G) :
    IsOnePlanar G :=
  let ⟨ν, γ, hD, _⟩ := h; ⟨ν, γ, hD⟩

/-- In a poppy $1$-plane drawing, distinct crossings lie in distinct faces of `skeleton G ν γ`. -/
theorem IsPoppyOnePlaneDrawing.skeletonFaceOfCrossing_injective {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (hP : ∀ x : Crossing G ν γ, IsPoppyCrossing hD x) :
    Injective (skeletonFaceOfCrossing hD) := by
  intro x y hEq
  by_contra hne
  obtain ⟨P⟩ := hP x
  have hy_mem : crossingPoint hD y ∈
      faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ))
        (skeletonFaceOfCrossing hD x) :=
    hEq ▸ crossingPoint_mem_faceSet_skeletonFaceOfCrossing hD y
  exact P.crossingPoint_notMem_closure_skeletonFace (Ne.symm hne) (subset_closure hy_mem)

/-- In a finite poppy $1$-plane drawing, every cell of $G^\times$ is incident to **at most one**
crossing (`(cellIncidentCrossings hD c).Subsingleton`). -/
theorem IsPoppyOnePlaneDrawing.subsingleton_cellIncidentCrossings [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (hP : ∀ x : Crossing G ν γ, IsPoppyCrossing hD x)
    (c : Cell hD) :
    (cellIncidentCrossings hD c).Subsingleton := by
  intro x hx y hy
  obtain ⟨P⟩ := hP x
  obtain ⟨C⟩ := hD.exists_localCrossingChart x
  obtain ⟨i, rfl⟩ := (C.mem_cellIncidentCrossings_iff_exists_quadrant c).mp hx
  rw [P.cellIncidentCrossings_quadrantCell_eq_singleton C i] at hy
  exact hy.symm

/-- A crossing `x` in `hD` is **full** if it forms a poppy in which each of the four skirt walks is
a single uncrossed edge (`length = 1`). -/
def IsFullCrossing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) : Prop :=
  ∃ P : CrossingPoppy hD x, ∀ i : Fin 4, (P.skirt i).length = 1

/-- Every full crossing is a poppy crossing. -/
theorem IsFullCrossing.isPoppyCrossing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (h : IsFullCrossing hD x) : IsPoppyCrossing hD x :=
  let ⟨P, _⟩ := h; ⟨P⟩

/-- A **full-crossing $1$-plane drawing** of `G`: a $1$-plane drawing in which every crossing is
full. -/
def IsFullCrossingOnePlaneDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  ∃ hD : IsOnePlaneDrawing G ν γ, ∀ x : Crossing G ν γ, IsFullCrossing hD x

/-- A **full-crossing $1$-planar graph**: a graph admitting a full-crossing $1$-plane drawing. -/
def IsFullCrossingOnePlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsFullCrossingOnePlaneDrawing G ν γ

/-- Every full-crossing $1$-plane drawing is a poppy $1$-plane drawing. -/
theorem IsFullCrossingOnePlaneDrawing.isPoppyOnePlaneDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsFullCrossingOnePlaneDrawing G ν γ) : IsPoppyOnePlaneDrawing G ν γ :=
  let ⟨hD, hF⟩ := h; ⟨hD, fun x ↦ (hF x).isPoppyCrossing⟩

/-- Every full-crossing $1$-planar graph is poppy $1$-planar. -/
theorem IsFullCrossingOnePlanar.isPoppyOnePlanar {G : SimpleGraph V}
    (h : IsFullCrossingOnePlanar G) : IsPoppyOnePlanar G :=
  let ⟨ν, γ, hF⟩ := h; ⟨ν, γ, hF.isPoppyOnePlaneDrawing⟩

end PoppiesAndFullCrossings

end Papers.arxiv_2412_18595
