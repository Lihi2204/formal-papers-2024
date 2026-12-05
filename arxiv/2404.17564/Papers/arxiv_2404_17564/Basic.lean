module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v1),
   https://arxiv.org/abs/2404.17564v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import Mathlib.Tactic.FinCases

/-!
# Preliminaries and Shortest-Path Linkage for Monophonic Half-Space Separation

This module formalizes Sections 2 and 3.1 (excluding polynomial-time complexity of the monophonic
hull operator) of Mohammed Elaroussi, Lhouari Nourine, and Simon Vilmin, *"Half-space separation
in monophonic convexity"* (`arXiv:2404.17564v1`), on canonical `SimpleGraph` carriers under
standard Lean axioms:

1. **Cited monophonic convexity preliminaries (`content.tex` §2)**:
   - `dourado_convex_iff`: Dourado–Protti–Szwarcfiter clique-frontier characterization of
     monophonically convex sets (generalized to arbitrary simple graphs without requiring
     connectivity).
   - `gonzalez_clique_separator_convex`: Gonzalez et al. clique-separator convexity lemma.
   - `monophonicConvex_connected`: connectedness of induced subgraphs of nonempty monophonically
     convex sets in connected graphs.
   - `duchet_caratheodory_number`: Duchet's Carathéodory theorem (`1` for complete graphs, `2`
     otherwise).
2. **Linkage relation and `Fin` benchmark witnesses (`content.tex` §3.1)**:
   - `IsLinked`, `isLinked_def`, `isLinked_iff`, symmetry, commutativity, monotonicity,
     nonemptiness, closed-neighborhood and walk-adjacency criteria, and concrete witnesses on
     `completeGraph (Fin 2)` and `pathGraph 3`.
3. **Shortest-path splitting and linkage (`content.tex` §3.1)**:
   - `exists_shortest_walk_between`: existence of a shortest walk between nonempty vertex sets in
     a connected graph.
   - `isInducedPath_split_of_isMonophonicConvex`, `ab_shortestPath_split`, and
     `ab_shortestPath_split_support`: splitting of an induced or shortest `a`–`b` path across a
     monophonic half-space separating `a` and `b`.
   - `areMonophonicHalfSpaceSeparable_iff_exists_split` and `isLinked_split_hull`: reduction of
     half-space separability to linked, nonempty, monophonically convex hulls along a shortest
     `a`–`b` path.

## Main declarations

- `Papers.arxiv_2404_17564.dourado_convex_iff`
- `Papers.arxiv_2404_17564.gonzalez_clique_separator_convex`
- `Papers.arxiv_2404_17564.monophonicConvex_connected`
- `Papers.arxiv_2404_17564.duchet_caratheodory_number`
- `Papers.arxiv_2404_17564.IsLinked`
- `Papers.arxiv_2404_17564.exists_shortest_walk_between`
- `Papers.arxiv_2404_17564.isInducedPath_split_of_isMonophonicConvex`
- `Papers.arxiv_2404_17564.ab_shortestPath_split`
- `Papers.arxiv_2404_17564.ab_shortestPath_split_support`
- `Papers.arxiv_2404_17564.areMonophonicHalfSpaceSeparable_iff_exists_split`
- `Papers.arxiv_2404_17564.isLinked_split_hull`

## Source correspondence

Corresponds to `content.tex` (§2 lines 119–135, §3.1 lines
195–236):
- `\label{thm:dourado-convex}`: `Papers.arxiv_2404_17564.dourado_convex_iff` (standing
  connectedness hypothesis omitted as unnecessary).
- `\label{lem:gonzales-separator}`: `Papers.arxiv_2404_17564.gonzalez_clique_separator_convex`.
- `\label{obs:connected}`: `Papers.arxiv_2404_17564.monophonicConvex_connected` (with explicit
  nonemptiness `C.Nonempty` required by `SimpleGraph.Connected`).
- `\label{thm:duchet-cara}`: `Papers.arxiv_2404_17564.duchet_caratheodory_number`.
- Linkage definition (`content.tex` line 223): `Papers.arxiv_2404_17564.IsLinked`.
- `\label{prop:ab-path}`: `Papers.arxiv_2404_17564.ab_shortestPath_split`,
  `Papers.arxiv_2404_17564.ab_shortestPath_split_support`.
- `\label{lem:linked}`: `Papers.arxiv_2404_17564.areMonophonicHalfSpaceSeparable_iff_exists_split`
  (omitting redundant standing hypotheses `G.Connected`, `Disjoint A B`, and convexity of `A, B`),
  together with `Papers.arxiv_2404_17564.isLinked_split_hull`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

/-! ### 1. Preliminaries on Monophonic Convexity -/

section Preliminaries

/-- Dourado–Protti–Szwarcfiter clique-frontier characterization of monophonic convexity: for any
simple graph `G` and vertex subset `C : Set V`, `C` is monophonically convex in `G` if and only if
for every connected component `c` of `G - C`, the inner frontier of `C` with respect to `c` is a
clique in `G`. -/
theorem dourado_convex_iff {V : Type*} (G : SimpleGraph V) (C : Set V) :
    G.IsMonophonicConvex C ↔
      ∀ c : (G.induce Cᶜ).ConnectedComponent,
        G.IsClique (G.innerFrontier C
          {v : V | ∃ hv : v ∉ C, (G.induce Cᶜ).connectedComponentMk ⟨v, hv⟩ = c}) :=
  G.isMonophonicConvex_iff_forall_component_isClique_innerFrontier C

/-- Gonzalez et al. separator convexity lemma: for any clique `K : Set V` in `G` and any
collection `ℱ` of connected components of `G - K`, the union of `K` with the vertices belonging to
components in `ℱ` is monophonically convex in `G`. -/
theorem gonzalez_clique_separator_convex {V : Type*} {G : SimpleGraph V} {K : Set V}
    (hK : G.IsClique K) (ℱ : Set (G.induce Kᶜ).ConnectedComponent) :
    G.IsMonophonicConvex
      ({v : V | ∃ hv : v ∉ K, (G.induce Kᶜ).connectedComponentMk ⟨v, hv⟩ ∈ ℱ} ∪ K) :=
  hK.isMonophonicConvex_biUnion_components ℱ

/-- In a connected simple graph `G`, every nonempty monophonically convex subset `C : Set V`
induces a connected subgraph `G.induce C`. -/
theorem monophonicConvex_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {C : Set V} (hC : G.IsMonophonicConvex C) (hCne : C.Nonempty) :
    (G.induce C).Connected :=
  hC.connected_induce hG hCne

/-- Duchet's Carathéodory theorem for monophonic convexity: in any connected simple graph `G`, the
Carathéodory number of `G.monophonicConvexity` is `1` if `G` is a clique (`G.IsClique Set.univ`)
and `2` otherwise. -/
theorem duchet_caratheodory_number {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    (G.IsClique Set.univ →
        Set.IsCaratheodoryNumber G.monophonicConvexity 1 ∧
          Set.caratheodoryNumber G.monophonicConvexity = 1) ∧
      (¬ G.IsClique Set.univ →
        Set.IsCaratheodoryNumber G.monophonicConvexity 2 ∧
          Set.caratheodoryNumber G.monophonicConvexity = 2) := by
  classical
  refine ⟨fun hcli ↦ ?_, fun hncli ↦ ?_⟩
  · have h := hG.isCaratheodoryNumber_monophonicConvexity
    rw [ite_eq_left_iff.mpr fun h' ↦ (h' hcli).elim] at h
    exact ⟨h, h.eq_caratheodoryNumber⟩
  · have h := hG.isCaratheodoryNumber_monophonicConvexity
    rw [ite_eq_right_iff.mpr fun h' ↦ (hncli h').elim] at h
    exact ⟨h, h.eq_caratheodoryNumber⟩

end Preliminaries

/-! ### 2. Linked Vertex Subsets -/

section Linkage

/-- Two vertex subsets `A` and `B` of a simple graph `G` are *linked* if there exist `a ∈ A` and
`b ∈ B` such that `a` and `b` are adjacent in `G`. -/
def IsLinked {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

/-- Definitional equality for `IsLinked`. -/
lemma isLinked_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    IsLinked G A B = ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  rfl

@[simp]
theorem isLinked_iff {V : Type*} {G : SimpleGraph V} {A B : Set V} :
    IsLinked G A B ↔ ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  rfl

/-- Symmetry of `IsLinked`. -/
theorem IsLinked.symm {V : Type*} {G : SimpleGraph V} {A B : Set V} (h : IsLinked G A B) :
    IsLinked G B A :=
  let ⟨a, ha, b, hb, hab⟩ := h
  ⟨b, hb, a, ha, hab.symm⟩

/-- Commutativity of `IsLinked`. -/
theorem isLinked_comm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    IsLinked G A B ↔ IsLinked G B A :=
  ⟨IsLinked.symm, IsLinked.symm⟩

/-- Monotonicity of `IsLinked` under set inclusion on both sides. -/
theorem IsLinked.mono {V : Type*} {G : SimpleGraph V} {A B A' B' : Set V}
    (h : IsLinked G A B) (hA : A ⊆ A') (hB : B ⊆ B') :
    IsLinked G A' B' :=
  let ⟨a, ha, b, hb, hab⟩ := h
  ⟨a, hA ha, b, hB hb, hab⟩

/-- Left nonemptiness from `IsLinked`. -/
theorem IsLinked.nonempty_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsLinked G A B) : A.Nonempty :=
  let ⟨a, ha, _⟩ := h
  ⟨a, ha⟩

/-- Right nonemptiness from `IsLinked`. -/
theorem IsLinked.nonempty_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsLinked G A B) : B.Nonempty :=
  h.symm.nonempty_left

/-- No set is linked with the empty set on the left. -/
theorem not_isLinked_empty_left {V : Type*} (G : SimpleGraph V) (B : Set V) :
    ¬ IsLinked G ∅ B :=
  fun h ↦ Set.not_nonempty_empty h.nonempty_left

/-- No set is linked with the empty set on the right. -/
theorem not_isLinked_empty_right {V : Type*} (G : SimpleGraph V) (A : Set V) :
    ¬ IsLinked G A ∅ :=
  fun h ↦ Set.not_nonempty_empty h.nonempty_right

/-- Linkage is equivalent to non-disjointness of `G.setNeighborSet A` and `B`. -/
theorem isLinked_iff_not_disjoint_setNeighborSet {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    IsLinked G A B ↔ ¬ Disjoint (G.setNeighborSet A) B := by
  rw [Set.not_disjoint_iff, isLinked_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨b, (SimpleGraph.mem_setNeighborSet G A b).mpr ⟨a, ha, hab⟩, hb⟩
  · rintro ⟨b, hbN, hbB⟩
    obtain ⟨a, haA, hab⟩ := (SimpleGraph.mem_setNeighborSet G A b).mp hbN
    exact ⟨a, haA, b, hbB, hab⟩

/-- If `A` and `B` are disjoint and the closed neighborhood of `A` meets `B`, then `A` and `B` are
linked in `G`. -/
theorem IsLinked.of_not_disjoint_closedNeighbor {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) (hnd : ¬ Disjoint (G.setClosedNeighborSet A) B) :
    IsLinked G A B := by
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨b, hbN, hbB⟩ := hnd
  rw [SimpleGraph.mem_setClosedNeighborSet] at hbN
  rcases hbN with hbA | ⟨a, haA, hab⟩
  · exact (Set.disjoint_left.mp hdisj hbA hbB).elim
  · exact ⟨a, haA, b, hbB, hab⟩

/-- Consecutive vertices along any walk `p` witness linkage whenever `p.getVert i ∈ A` and
`p.getVert (i + 1) ∈ B` for `i < p.length`. -/
theorem isLinked_of_adj_walk {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : V}
    (p : G.Walk u v) {i : ℕ} (hi : i < p.length)
    (ha : p.getVert i ∈ A) (hb : p.getVert (i + 1) ∈ B) :
    IsLinked G A B :=
  ⟨p.getVert i, ha, p.getVert (i + 1), hb, p.adj_getVert_succ hi⟩

end Linkage

/-! ### 3. Shortest-Path Splitting and Linkage -/

section ShortestPathLinkage

/-- In a connected simple graph `G`, any two nonempty vertex subsets `A` and `B` contain vertices
`a ∈ A` and `b ∈ B` joined by a shortest walk `p : G.Walk a b` of length `G.dist a b`. -/
theorem exists_shortest_walk_between {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.length = G.dist a b := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  exact ⟨a, ha, b, hb, p, hp⟩

/-- Induced-path splitting across a monophonically convex set: if `p : G.Walk a b` is an induced
path with `a ∈ H` and `b ∈ Hᶜ` for a monophonically convex set `H`, then there exists `i < p.length`
such that `p.getVert r ∈ H` for all `r ≤ i` and `p.getVert r ∈ Hᶜ` for all `i < r ≤ p.length`. -/
theorem isInducedPath_split_of_isMonophonicConvex {V : Type*} {G : SimpleGraph V} {H : Set V}
    {a b : V} (p : G.Walk a b) (hp : p.IsInducedPath) (hH : G.IsMonophonicConvex H)
    (ha : a ∈ H) (hb : b ∈ Hᶜ) :
    ∃ i < p.length, (∀ r ≤ i, p.getVert r ∈ H) ∧
      (∀ r, i < r → r ≤ p.length → p.getVert r ∈ Hᶜ) := by
  classical
  let S : Finset (Fin (p.length + 1)) := Finset.univ.filter fun r ↦ p.getVert r.1 ∈ H
  have h0 : (0 : Fin (p.length + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩
  have hSne : S.Nonempty := ⟨0, h0⟩
  let i₀ := S.max' hSne
  have hi₀_mem : p.getVert i₀.1 ∈ H := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  have hi₀_lt : i₀.1 < p.length := by
    by_contra! hge
    have hl : i₀.1 = p.length := by have := i₀.isLt; omega
    rw [hl, SimpleGraph.Walk.getVert_length] at hi₀_mem
    exact hb hi₀_mem
  refine ⟨i₀.1, hi₀_lt, fun r hri ↦ ?_, fun r hri hrlen ↦ ?_⟩
  · have hp_take : (p.take i₀.1).IsInducedPath :=
      SimpleGraph.Walk.isInducedPath_of_isSubwalk (p.isSubwalk_take i₀.1) hp
    have hmem : p.getVert r ∈ (p.take i₀.1).support := by
      have hm := (p.take i₀.1).getVert_mem_support r
      rwa [p.take_getVert, Nat.min_eq_right hri] at hm
    exact hH ha hi₀_mem (SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p.take i₀.1, hp_take, hmem⟩)
  · intro hrH
    have hle := S.le_max' ⟨r, Nat.lt_succ_of_le hrlen⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrH⟩)
    change r ≤ i₀.1 at hle
    omega

/-- Splitting along a shortest `a`–`b` path: for any shortest walk `p : G.Walk a b` with
`a ∈ A`, `b ∈ B`, and any monophonic half-space `H` separating `A ⊆ H` from `B ⊆ Hᶜ`, there exists
`i < p.length` such that `p.getVert r ∈ H` for all `r ≤ i` and `p.getVert r ∈ Hᶜ` for all
`i < r ≤ p.length`. -/
theorem ab_shortestPath_split {V : Type*} {G : SimpleGraph V} {A B H : Set V} {a b : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b) (ha : a ∈ A) (hb : b ∈ B)
    (hH : G.IsMonophonicHalfSpace H) (hAH : A ⊆ H) (hBH : B ⊆ Hᶜ) :
    ∃ i < p.length, (∀ r ≤ i, p.getVert r ∈ H) ∧
      (∀ r, i < r → r ≤ p.length → p.getVert r ∈ Hᶜ) :=
  isInducedPath_split_of_isMonophonicConvex p
    (SimpleGraph.Walk.isInducedPath_of_length_eq_dist p hp) hH.1 (hAH ha) (hBH hb)

/-- Support-set form of shortest-path splitting: for any shortest walk `p : G.Walk a b` with
`a ∈ A`, `b ∈ B`, and any monophonic half-space `H` separating `A ⊆ H` from `B ⊆ Hᶜ`, there exists
`i < p.length` such that `(p.take i).support` lies in `H` and `(p.drop (i + 1)).support` lies in
`Hᶜ`. -/
theorem ab_shortestPath_split_support {V : Type*} {G : SimpleGraph V} {A B H : Set V} {a b : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b) (ha : a ∈ A) (hb : b ∈ B)
    (hH : G.IsMonophonicHalfSpace H) (hAH : A ⊆ H) (hBH : B ⊆ Hᶜ) :
    ∃ i < p.length,
      {x | x ∈ (p.take i).support} ⊆ H ∧ {x | x ∈ (p.drop (i + 1)).support} ⊆ Hᶜ := by
  obtain ⟨i, hi, hleft, hright⟩ := ab_shortestPath_split p hp ha hb hH hAH hBH
  refine ⟨i, hi, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (le_of_lt hi)] at hr
    rw [p.take_getVert, Nat.min_eq_right hr]
    exact hleft r hr
  · obtain ⟨t, rfl, ht⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    rw [SimpleGraph.Walk.drop_length] at ht
    rw [SimpleGraph.Walk.drop_getVert]
    exact hright (i + 1 + t) (by omega) (by omega)

/-- Linkage reduction along a shortest path: for any `a ∈ A`, `b ∈ B`, and shortest walk
`p : G.Walk a b`, `A` and `B` are monophonic half-space separable in `G` if and only if there
exists `i < p.length` such that `G.monophonicHull (A ∪ {x | x ∈ (p.take i).support})` and
`G.monophonicHull (B ∪ {x | x ∈ (p.drop (i + 1)).support})` are monophonic half-space
separable. -/
theorem areMonophonicHalfSpaceSeparable_iff_exists_split {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (p : G.Walk a b) (hp : p.length = G.dist a b) :
    G.AreMonophonicHalfSpaceSeparable A B ↔
      ∃ i < p.length,
        G.AreMonophonicHalfSpaceSeparable
          (G.monophonicHull (A ∪ {x | x ∈ (p.take i).support}))
          (G.monophonicHull (B ∪ {x | x ∈ (p.drop (i + 1)).support})) := by
  constructor
  · intro hsep
    rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff] at hsep
    obtain ⟨H, hH1, hH2, hAH, hBH⟩ := hsep
    have hH : G.IsMonophonicHalfSpace H := (SimpleGraph.isMonophonicHalfSpace_iff G).mpr ⟨hH1, hH2⟩
    obtain ⟨i, hi, htake, hdrop⟩ := ab_shortestPath_split_support p hp ha hb hH hAH hBH
    refine ⟨i, hi, (SimpleGraph.areMonophonicHalfSpaceSeparable_monophonicHull_iff G).mpr ?_⟩
    exact (SimpleGraph.areMonophonicHalfSpaceSeparable_iff G).mpr
      ⟨H, hH1, hH2, Set.union_subset hAH htake, Set.union_subset hBH hdrop⟩
  · rintro ⟨i, -, hsep⟩
    rw [SimpleGraph.areMonophonicHalfSpaceSeparable_monophonicHull_iff] at hsep
    exact hsep.mono Set.subset_union_left Set.subset_union_left

/-- For every split index `i < p.length` along a walk `p : G.Walk a b`, the resulting split hulls
`G.monophonicHull (A ∪ {x | x ∈ (p.take i).support})` and
`G.monophonicHull (B ∪ {x | x ∈ (p.drop (i + 1)).support})` are linked, nonempty, and
monophonically convex in `G`. -/
theorem isLinked_split_hull {V : Type*} (G : SimpleGraph V) (A B : Set V)
    {a b : V} (p : G.Walk a b) {i : ℕ} (hi : i < p.length) :
    IsLinked G (G.monophonicHull (A ∪ {x | x ∈ (p.take i).support}))
        (G.monophonicHull (B ∪ {x | x ∈ (p.drop (i + 1)).support})) ∧
      (G.monophonicHull (A ∪ {x | x ∈ (p.take i).support})).Nonempty ∧
      (G.monophonicHull (B ∪ {x | x ∈ (p.drop (i + 1)).support})).Nonempty ∧
      G.IsMonophonicConvex (G.monophonicHull (A ∪ {x | x ∈ (p.take i).support})) ∧
      G.IsMonophonicConvex (G.monophonicHull (B ∪ {x | x ∈ (p.drop (i + 1)).support})) := by
  have hi_mem : p.getVert i ∈ (p.take i).support := by
    have hm := (p.take i).getVert_mem_support i
    rwa [p.take_getVert, Nat.min_self] at hm
  have hi1_mem : p.getVert (i + 1) ∈ (p.drop (i + 1)).support := by
    have hm := (p.drop (i + 1)).getVert_mem_support 0
    rwa [SimpleGraph.Walk.drop_getVert, Nat.add_zero] at hm
  have hL : p.getVert i ∈ G.monophonicHull (A ∪ {x | x ∈ (p.take i).support}) :=
    G.subset_monophonicHull _ (Or.inr hi_mem)
  have hR : p.getVert (i + 1) ∈ G.monophonicHull (B ∪ {x | x ∈ (p.drop (i + 1)).support}) :=
    G.subset_monophonicHull _ (Or.inr hi1_mem)
  refine ⟨isLinked_of_adj_walk p hi hL hR, ⟨p.getVert i, hL⟩, ⟨p.getVert (i + 1), hR⟩,
    G.isMonophonicConvex_monophonicHull _, G.isMonophonicConvex_monophonicHull _⟩

end ShortestPathLinkage

/-! ### 4. Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Positive linkage witness: `{0}` and `{1}` are linked in `K₂` (`completeGraph (Fin 2)`). -/
theorem isLinked_completeGraph_finTwo :
    IsLinked (SimpleGraph.completeGraph (Fin 2)) ({0} : Set (Fin 2)) {1} :=
  ⟨0, rfl, 1, rfl, by decide⟩

/-- Negative linkage witness: the endpoints `{0}` and `{2}` of `P₃` (`pathGraph 3`) are disjoint
monophonically convex sets that are not linked. -/
theorem not_isLinked_pathGraph_three :
    ¬ IsLinked (SimpleGraph.pathGraph 3) ({0} : Set (Fin 3)) {2} := by
  rintro ⟨a, ha, b, hb, hab⟩
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  simp [SimpleGraph.pathGraph_adj] at hab

/-- Positive split-linkage witness: along `P₃` (`pathGraph 3`), `{0, 1}` and `{2}` are linked. -/
theorem isLinked_pathGraph_three_split :
    IsLinked (SimpleGraph.pathGraph 3) ({0, 1} : Set (Fin 3)) {2} :=
  ⟨1, Or.inr rfl, 2, rfl, SimpleGraph.pathGraph_adj.mpr (by decide)⟩

/-- Separability witness on `P₃`: `{0}` and `{2}` are monophonic half-space separable via `{0}`
(both `{0}` and `{1, 2}` are cliques, hence monophonically convex). -/
theorem areMonophonicHalfSpaceSeparable_pathGraph_three_endpoints :
    (SimpleGraph.pathGraph 3).AreMonophonicHalfSpaceSeparable ({0} : Set (Fin 3)) {2} := by
  refine (SimpleGraph.areMonophonicHalfSpaceSeparable_iff _).mpr
    ⟨{0}, SimpleGraph.isMonophonicConvex_singleton _ 0, ?_, Set.Subset.rfl, by simp⟩
  have hcli : (SimpleGraph.pathGraph 3).IsClique ({0}ᶜ : Set (Fin 3)) := by
    intro x hx y hy hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | exact False.elim (hx rfl)
      | exact False.elim (hy rfl)
      | exact False.elim (hxy rfl)
      | exact SimpleGraph.pathGraph_adj.mpr (by decide)
  exact hcli.isMonophonicConvex

/-- Non-separability witness on `P₃`: `{0, 2}` and `{1}` are disjoint and linked in `P₃`, yet not
monophonic half-space separable because `1` lies in the monophonic interval of `0` and `2`. -/
theorem not_areMonophonicHalfSpaceSeparable_pathGraph_three_mid :
    ¬ (SimpleGraph.pathGraph 3).AreMonophonicHalfSpaceSeparable ({0, 2} : Set (Fin 3)) {1} := by
  intro hsep
  rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff] at hsep
  obtain ⟨H, hH1, -, h02, h1⟩ := hsep
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (by decide)
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (by decide)
  let p : (SimpleGraph.pathGraph 3).Walk 0 2 :=
    SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil)
  have hp : p.IsInducedPath :=
    (SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff h01 h12).mpr
      ⟨by decide, by simp [SimpleGraph.pathGraph_adj]⟩
  have h1H : (1 : Fin 3) ∈ H := hH1 (h02 (Or.inl rfl)) (h02 (Or.inr rfl))
    (SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩)
  exact h1 rfl h1H

/-- Non-linked separable witness on `P₄` (`pathGraph 4`): `{0}` and `{3}` are not linked in `P₄`,
yet are monophonic half-space separable (witnessed by the half-space `{0, 1}`). -/
theorem pathGraph_four_split_witness :
    ¬ IsLinked (SimpleGraph.pathGraph 4) ({0} : Set (Fin 4)) {3} ∧
      (SimpleGraph.pathGraph 4).AreMonophonicHalfSpaceSeparable ({0} : Set (Fin 4)) {3} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    simp [SimpleGraph.pathGraph_adj] at hab
  · refine (SimpleGraph.areMonophonicHalfSpaceSeparable_iff _).mpr
      ⟨{0, 1}, ?_, ?_, by simp, by simp⟩
    · refine SimpleGraph.IsClique.isMonophonicConvex fun x hx y hy hxy ↦ ?_
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      all_goals first
        | exact False.elim (hxy rfl)
        | exact SimpleGraph.pathGraph_adj.mpr (by decide)
    · have hcompl : ({0, 1} : Set (Fin 4))ᶜ = {2, 3} := by
        ext x; fin_cases x <;> simp
      rw [hcompl]
      refine SimpleGraph.IsClique.isMonophonicConvex fun x hx y hy hxy ↦ ?_
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      all_goals first
        | exact False.elim (hxy rfl)
        | exact SimpleGraph.pathGraph_adj.mpr (by decide)

end BenchmarkWitnesses

end Papers.arxiv_2404_17564
