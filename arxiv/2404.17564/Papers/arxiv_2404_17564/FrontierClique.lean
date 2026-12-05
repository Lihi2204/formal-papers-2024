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

public import Papers.arxiv_2404_17564.Saturation
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure
import Mathlib.Tactic.FinCases

/-!
# Frontier Cliques, Minimal Forbidden Pairs, and Cobipartite Characterization

This module formalizes Section 3.3 (up to the cobipartite boundary case) of Mohammed Elaroussi,
Lhouari Nourine, and Simon Vilmin, *"Half-space separation in monophonic convexity"*
(`arXiv:2404.17564v1`), on canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Convex set and frontier properties (`content.tex` §3.3)**:
   - `prop_convex_hull_inter_nonempty_iff`: characterization of when the monophonic hull of two
     distinct non-adjacent vertices outside a monophonically convex set `C` meets `C`, in terms
     of distinct non-adjacent vertices in `G.externalNeighborSet C`.
   - `prop_convex_mem_hull_of_adj_frontier_sdiff`: if `u, v ∉ C` are adjacent and
     `G.innerFrontier C {u} \ G.innerFrontier C {v}` is nonempty, then
     `u ∈ G.monophonicHull (insert v C)`.
2. **Frontier completeness and equality (`content.tex` §3.3)**:
   - `lem_neighbors_equal_frontier`: for disjoint, linked, saturated `(A, B)` in a connected
     graph `G`, every `v ∈ G.externalNeighborSet (A ∪ B)` is adjacent to every vertex of
     `G.innerFrontier A B ∪ G.innerFrontier B A`.
   - `lem_neighbors_equal_externalNeighborSet` and `_right`:
     `G.externalNeighborSet A = G.innerFrontier B A ∪ G.externalNeighborSet (A ∪ B)`.
   - `isClique_innerFrontier_compl_of_saturated`: `G.IsClique (G.innerFrontier A Aᶜ)` holds
     unconditionally (even when `G.externalNeighborSet (A ∪ B) = ∅`).
   - `lem_neighbors_equal_compl_eq`: whenever `(G.externalNeighborSet (A ∪ B)).Nonempty`,
     `G.innerFrontier A Aᶜ = G.innerFrontier A (G.externalNeighborSet (A ∪ B))`.
   - `lem_neighbors_equal_erratum_counterexample`: explicit counterexample on `pathGraph 4`
     (`A = {0, 1}`, `B = {2, 3}`) satisfying all standing hypotheses of Lemma 5 where
     `G.innerFrontier A Aᶜ = {1} ≠ ∅ = G.innerFrontier A (G.externalNeighborSet (A ∪ B))`.
3. **Minimal forbidden pairs and clique-neighborhood separation (`content.tex` §3.3)**:
   - `lem_mfs_eq`, `pair_mem_mfs_iff`, and `mfs_eq_empty_of_isClique_externalNeighborSet`.
   - `isMonophonicHalfSpace_left_of_isClique_externalNeighborSet`,
     `isMonophonicHalfSpace_compl_right_of_isClique_externalNeighborSet`, and
     `areMonophonicHalfSpaceSeparable_of_isClique_externalNeighborSet`.
4. **Uniform frontier alternative and central cliques (`content.tex` §3.3)**:
   - `lem_alternative`: either `G.IsClique (G.externalNeighborSet (A ∪ B))` or all vertices in
     `G.externalNeighborSet (A ∪ B)` share the same inner frontier with `A` and with `B`.
   - `cor_central_clique`: when `¬ G.IsClique (G.externalNeighborSet (A ∪ B))`, every clique
     `K ⊆ G.externalNeighborSet (A ∪ B)` extends `G.innerFrontier A Aᶜ` and
     `G.innerFrontier B Bᶜ` to cliques.
5. **Clique-extension convexity and cobipartite characterization (`content.tex` §3.3)**:
   - `lem_convex_clique_one`: when `¬ G.IsClique (G.externalNeighborSet (A ∪ B))`, `A ∪ K` and
     `B ∪ K` are monophonically convex for every clique `K ⊆ G.externalNeighborSet (A ∪ B)`.
   - `IsCobipartite`, `isCobipartite_iff_compl_isBipartite`, and `lem_intermediate_cobip`: when
     `(A ∪ B)ᶜ = G.externalNeighborSet (A ∪ B)`, `A` and `B` are monophonic half-space
     separable iff `G.externalNeighborSet (A ∪ B)` is cobipartite.

## Main declarations

- `Papers.arxiv_2404_17564.prop_convex_hull_inter_nonempty_iff`
- `Papers.arxiv_2404_17564.prop_convex_mem_hull_of_adj_frontier_sdiff`
- `Papers.arxiv_2404_17564.lem_neighbors_equal_frontier`
- `Papers.arxiv_2404_17564.lem_neighbors_equal_externalNeighborSet`
- `Papers.arxiv_2404_17564.isClique_innerFrontier_compl_of_saturated`
- `Papers.arxiv_2404_17564.lem_neighbors_equal_compl_eq`
- `Papers.arxiv_2404_17564.lem_neighbors_equal_erratum_counterexample`
- `Papers.arxiv_2404_17564.lem_mfs_eq`
- `Papers.arxiv_2404_17564.pair_mem_mfs_iff`
- `Papers.arxiv_2404_17564.mfs_eq_empty_of_isClique_externalNeighborSet`
- `Papers.arxiv_2404_17564.isMonophonicHalfSpace_left_of_isClique_externalNeighborSet`
- `Papers.arxiv_2404_17564.lem_alternative`
- `Papers.arxiv_2404_17564.cor_central_clique`
- `Papers.arxiv_2404_17564.lem_convex_clique_one`
- `Papers.arxiv_2404_17564.IsCobipartite`
- `Papers.arxiv_2404_17564.isCobipartite_iff_compl_isBipartite`
- `Papers.arxiv_2404_17564.lem_intermediate_cobip`

## Source correspondence

Corresponds to `content.tex` (§3.3 lines 414–650):
- `\label{prop:convex}`: `prop_convex_hull_inter_nonempty_iff`,
  `prop_convex_mem_hull_of_adj_frontier_sdiff`.
- `\label{lem:neighbors-equal}`: `lem_neighbors_equal_frontier`,
  `lem_neighbors_equal_externalNeighborSet`, `lem_neighbors_equal_externalNeighborSet_right`,
  `isClique_innerFrontier_compl_of_saturated`, `lem_neighbors_equal_compl_eq`, and
  `lem_neighbors_equal_erratum_counterexample`.
- `\label{lem:MFS}`: `lem_mfs_eq`, `pair_mem_mfs_iff`,
  `mfs_eq_empty_of_isClique_externalNeighborSet`.
- Clique-neighborhood half-space separation (`content.tex` lines 644, 650, 852):
  `isMonophonicHalfSpace_left_of_isClique_externalNeighborSet`,
  `isMonophonicHalfSpace_compl_right_of_isClique_externalNeighborSet`,
  `areMonophonicHalfSpaceSeparable_of_isClique_externalNeighborSet`.
- `\label{lem:alternative}`: `lem_alternative` (in the non-adjacent case `u, v ∈ N(A ∪ B)`,
  deriving `u ∈ B / A` directly via `w - b - u` or `w - v - b - u` rather than applying
  Proposition 2(2) to non-adjacent vertices).
- `\label{cor:central-clique}`: `cor_central_clique`.
- `\label{lem:convex-clique-1}`: `lem_convex_clique_one` (explicitly ruling out `v_i ∈ B` along
  the path using Lemma 5).
- `\label{lem:intermediate-cobip}`: `IsCobipartite`, `isCobipartite_iff_compl_isBipartite`,
  `lem_intermediate_cobip`.

## Formalization Notes

- **Lemma 5(2) (`\label{lem:neighbors-equal}`, `content.tex` lines 453, 473)**: The equality
  `F(A, Aᶜ) = F(A, N(A ∪ B))` fails when `N(A ∪ B) = ∅`. Verified by
  `lem_neighbors_equal_erratum_counterexample` on `SimpleGraph.pathGraph 4` with `A = {0, 1}` and
  `B = {2, 3}`: all hypotheses hold, yet `F(A, Aᶜ) = {1} ≠ ∅ = F(A, N(A ∪ B))`. The equality
  holds under `(G.externalNeighborSet (A ∪ B)).Nonempty` (`lem_neighbors_equal_compl_eq`), while
  `G.IsClique (G.innerFrontier A Aᶜ)` holds unconditionally
  (`isClique_innerFrontier_compl_of_saturated`).
-/

public section

namespace Papers.arxiv_2404_17564

/-! ### 1. Convex Set and Frontier Properties (`prop:convex`) -/

section ConvexProperties

/-- Proposition 2(1): for a connected simple graph `G`, monophonically convex `C`, and distinct
non-adjacent vertices `u, v ∉ C`, `G.monophonicHull {u, v}` meets `C` if and only if it contains
two distinct non-adjacent vertices `u', v' ∈ G.externalNeighborSet C`. -/
theorem prop_convex_hull_inter_nonempty_iff {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {C : Set V} (hC : G.IsMonophonicConvex C)
    {u v : V} (hu : u ∉ C) (hv : v ∉ C) (_huv : u ≠ v) (_hnadj : ¬ G.Adj u v) :
    (G.monophonicHull {u, v} ∩ C).Nonempty ↔
      ∃ u' ∈ G.externalNeighborSet C, ∃ v' ∈ G.externalNeighborSet C,
        u' ≠ v' ∧ ¬ G.Adj u' v' ∧
        u' ∈ G.monophonicHull {u, v} ∧ v' ∈ G.monophonicHull {u, v} := by
  classical
  constructor
  · intro hne
    have hnotconv : ¬ G.IsMonophonicConvex (G.monophonicHull {u, v} \ C) := by
      intro hconv
      have hsub : ({u, v} : Set V) ⊆ G.monophonicHull {u, v} \ C := by
        intro w hw
        rcases hw with rfl | rfl
        · exact ⟨G.subset_monophonicHull _ (Set.mem_insert _ _), hu⟩
        · exact ⟨G.subset_monophonicHull _ (Set.mem_insert_of_mem _ rfl), hv⟩
      have hhull := G.monophonicHull_min hsub hconv
      obtain ⟨c, hcH, hcC⟩ := hne
      exact (hhull hcH).2 hcC
    simp only [SimpleGraph.isMonophonicConvex_iff, Set.subset_def] at hnotconv
    push Not at hnotconv
    obtain ⟨x, y, hx, hy, z, hzI, hznot⟩ := hnotconv
    have hzH : z ∈ G.monophonicHull {u, v} :=
      (G.isMonophonicConvex_monophonicHull {u, v}) hx.1 hy.1 hzI
    have hzC : z ∈ C := by
      by_contra hzc
      exact hznot ⟨hzH, hzc⟩
    obtain ⟨p, hp, hzp⟩ := (SimpleGraph.mem_monophonicInterval_iff).mp hzI
    obtain ⟨kz, hkz_eq, hkz_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hzp
    have hkz_pos : 0 < kz := by
      by_contra! hle
      have h0 : kz = 0 := by omega
      subst h0
      rw [SimpleGraph.Walk.getVert_zero] at hkz_eq
      exact hx.2 (hkz_eq ▸ hzC)
    have hkz_lt : kz < p.length := by
      by_contra! hge
      have hl : kz = p.length := by omega
      subst hl
      rw [SimpleGraph.Walk.getVert_length] at hkz_eq
      exact hy.2 (hkz_eq ▸ hzC)
    let S₁ : Finset (Fin (p.length + 1)) :=
      Finset.univ.filter fun i ↦ i.1 < kz ∧ p.getVert i.1 ∉ C
    have h0S₁ : (0 : Fin (p.length + 1)) ∈ S₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkz_pos, by simpa using hx.2⟩
    let i₀ := S₁.max' ⟨0, h0S₁⟩
    have hi₀_spec := (Finset.mem_filter.mp (S₁.max'_mem ⟨0, h0S₁⟩)).2
    have hi₀_lt : i₀.1 < kz := hi₀_spec.1
    have hi₀_notC : p.getVert i₀.1 ∉ C := hi₀_spec.2
    have hi₁_memC : p.getVert (i₀.1 + 1) ∈ C := by
      by_contra hi₁_notC
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi₀_lt) with heq | hlt
      · exact hi₁_notC (by rw [show i₀.1 + 1 = kz from heq, hkz_eq]; exact hzC)
      · have hle := S₁.le_max' ⟨i₀.1 + 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hi₁_notC⟩)
        change i₀.1 + 1 ≤ i₀.1 at hle
        omega
    let S₂ : Finset (Fin (p.length + 1)) :=
      Finset.univ.filter fun j ↦ kz < j.1 ∧ p.getVert j.1 ∉ C
    have hlS₂ : Fin.last p.length ∈ S₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hkz_lt], by simpa using hy.2⟩
    let j₀ := S₂.min' ⟨Fin.last p.length, hlS₂⟩
    have hj₀_spec := (Finset.mem_filter.mp (S₂.min'_mem ⟨Fin.last p.length, hlS₂⟩)).2
    have hj₀_gt : kz < j₀.1 := hj₀_spec.1
    have hj₀_notC : p.getVert j₀.1 ∉ C := hj₀_spec.2
    have hj₀_le : j₀.1 ≤ p.length := Nat.le_of_lt_succ j₀.isLt
    have hj₁_memC : p.getVert (j₀.1 - 1) ∈ C := by
      by_contra hj₁_notC
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj₀_gt) with heq | hlt
      · exact hj₁_notC (by rw [← heq, hkz_eq]; exact hzC)
      · have hle := S₂.min'_le ⟨j₀.1 - 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hj₁_notC⟩)
        change j₀.1 ≤ j₀.1 - 1 at hle
        omega
    have hu'N : p.getVert i₀.1 ∈ G.externalNeighborSet C :=
      (SimpleGraph.mem_externalNeighborSet_iff G).mpr
        ⟨hi₀_notC, p.getVert (i₀.1 + 1), hi₁_memC, (p.adj_getVert_succ (by omega)).symm⟩
    have hv'N : p.getVert j₀.1 ∈ G.externalNeighborSet C := by
      refine (SimpleGraph.mem_externalNeighborSet_iff G).mpr
        ⟨hj₀_notC, p.getVert (j₀.1 - 1), hj₁_memC, ?_⟩
      have hadj := p.adj_getVert_succ (i := j₀.1 - 1) (by omega)
      rwa [show j₀.1 - 1 + 1 = j₀.1 by omega] at hadj
    have hne' : p.getVert i₀.1 ≠ p.getVert j₀.1 := fun heq ↦ by
      have hinj := hp.isPath.getVert_injOn
        (by change i₀.1 ≤ p.length; omega) (by change j₀.1 ≤ p.length; omega) heq
      omega
    have hnadj' : ¬ G.Adj (p.getVert i₀.1) (p.getVert j₀.1) := fun hadj ↦ by
      have hcons := (hp.adj_getVert_iff (by omega) hj₀_le).mp hadj
      omega
    have hu'H : p.getVert i₀.1 ∈ G.monophonicHull {u, v} :=
      (G.isMonophonicConvex_monophonicHull {u, v}) hx.1 hy.1
        (SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p, hp, p.getVert_mem_support i₀.1⟩)
    have hv'H : p.getVert j₀.1 ∈ G.monophonicHull {u, v} :=
      (G.isMonophonicConvex_monophonicHull {u, v}) hx.1 hy.1
        (SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p, hp, p.getVert_mem_support j₀.1⟩)
    exact ⟨p.getVert i₀.1, hu'N, p.getVert j₀.1, hv'N, hne', hnadj', hu'H, hv'H⟩
  · rintro ⟨u', hu'N, v', hv'N, hne', hnadj', hu'H, hv'H⟩
    obtain ⟨hu'C, a, haC, hau'⟩ := (SimpleGraph.mem_externalNeighborSet_iff G).mp hu'N
    obtain ⟨hv'C, b, hbC, hbv'⟩ := (SimpleGraph.mem_externalNeighborSet_iff G).mp hv'N
    have hCconn : (G.induce C).Connected := hC.connected_induce hG ⟨a, haC⟩
    let S : Set V := insert u' (insert v' C)
    let fCS : G.induce C →g G.induce S :=
      ⟨fun w ↦ ⟨w.1, Or.inr (Or.inr w.2)⟩, fun h ↦ h⟩
    have hreach_ab :
        (G.induce S).Reachable ⟨a, Or.inr (Or.inr haC)⟩ ⟨b, Or.inr (Or.inr hbC)⟩ := by
      obtain ⟨q⟩ := hCconn.preconnected ⟨a, haC⟩ ⟨b, hbC⟩
      exact ⟨q.map fCS⟩
    have hadj_ua : (G.induce S).Adj ⟨u', Or.inl rfl⟩ ⟨a, Or.inr (Or.inr haC)⟩ := hau'.symm
    have hadj_bv :
        (G.induce S).Adj ⟨b, Or.inr (Or.inr hbC)⟩ ⟨v', Or.inr (Or.inl rfl)⟩ := hbv'
    have hreach : (G.induce S).Reachable ⟨u', Or.inl rfl⟩ ⟨v', Or.inr (Or.inl rfl)⟩ :=
      hadj_ua.reachable.trans (hreach_ab.trans hadj_bv.reachable)
    obtain ⟨pS, hpS, -⟩ := hreach.exists_isInducedPath_length_eq_dist
    let p : G.Walk u' v' := pS.map (SimpleGraph.Embedding.induce S).toHom
    have hp : p.IsInducedPath := hpS.map_embedding (SimpleGraph.Embedding.induce S)
    have hplen : 2 ≤ p.length := by
      by_contra! hlt
      have h01 : p.length = 0 ∨ p.length = 1 := by omega
      rcases h01 with h0 | h1
      · exact hne' (SimpleGraph.Walk.eq_of_length_eq_zero h0)
      · exact hnadj' (p.adj_of_length_eq_one h1)
    let z := p.getVert 1
    have hz_supp : z ∈ p.support := p.getVert_mem_support 1
    have hzS : z ∈ S := by
      have hm : z ∈ (pS.map (SimpleGraph.Embedding.induce S).toHom).support := hz_supp
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
      obtain ⟨w, -, hwz⟩ := hm
      exact hwz ▸ w.2
    have hzu' : z ≠ u' := fun h ↦ by
      have hz1 : p.getVert 1 = p.getVert 0 := h.trans p.getVert_zero.symm
      have hinj := hp.isPath.getVert_injOn
        (by change 1 ≤ p.length; omega) (by change 0 ≤ p.length; omega) hz1
      omega
    have hzv' : z ≠ v' := fun h ↦ by
      have hz1 : p.getVert 1 = p.getVert p.length := h.trans p.getVert_length.symm
      have hinj := hp.isPath.getVert_injOn
        (by change 1 ≤ p.length; omega) (by change p.length ≤ p.length; omega) hz1
      omega
    have hzC : z ∈ C := by
      rcases hzS with h | h | hzC
      · exact (hzu' h).elim
      · exact (hzv' h).elim
      · exact hzC
    have hz_hull : z ∈ G.monophonicHull {u, v} := by
      have hsub : ({u', v'} : Set V) ⊆ G.monophonicHull {u, v} := by
        intro w hw
        rcases hw with rfl | rfl <;> assumption
      have hz' : z ∈ G.monophonicHull {u', v'} :=
        G.monophonicStep_subset_monophonicHull _ (SimpleGraph.mem_monophonicStep_iff.mpr
          ⟨u', Set.mem_insert u' {v'}, v', Set.mem_insert_of_mem u' rfl,
            SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p, hp, hz_supp⟩⟩)
      exact G.monophonicHull_min hsub (G.isMonophonicConvex_monophonicHull {u, v}) hz'
    exact ⟨z, hz_hull, hzC⟩

/-- Proposition 2(2): if `u, v ∉ C` are adjacent and
`G.innerFrontier C {u} \ G.innerFrontier C {v}` is nonempty, then
`u ∈ G.monophonicHull (insert v C)`. -/
theorem prop_convex_mem_hull_of_adj_frontier_sdiff {V : Type*} {G : SimpleGraph V}
    {C : Set V} {u v : V} (hu : u ∉ C) (_hv : v ∉ C) (hadj : G.Adj u v)
    (hsdiff : (G.innerFrontier C {u} \ G.innerFrontier C {v}).Nonempty) :
    u ∈ G.monophonicHull (insert v C) := by
  obtain ⟨w, hwFu, hwFv⟩ := hsdiff
  rw [SimpleGraph.innerFrontier_singleton, Set.mem_inter_iff,
    SimpleGraph.mem_closedNeighborSet] at hwFu hwFv
  obtain ⟨hwC, hwu | huw⟩ := hwFu
  · exact (hu (hwu ▸ hwC)).elim
  · have hnwv : w ≠ v ∧ ¬ G.Adj w v := by
      refine ⟨fun h ↦ hwFv ⟨hwC, Or.inl h⟩, fun h ↦ hwFv ⟨hwC, Or.inr h.symm⟩⟩
    let p : G.Walk w v := SimpleGraph.Walk.cons huw.symm (SimpleGraph.Walk.cons hadj .nil)
    have hp : p.IsInducedPath :=
      (SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff huw.symm hadj).mpr hnwv
    exact G.monophonicStep_subset_monophonicHull _ (SimpleGraph.mem_monophonicStep_iff.mpr
      ⟨w, Set.mem_insert_of_mem v hwC, v, Set.mem_insert v C,
        SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩⟩)

end ConvexProperties

/-! ### 2. Frontier Completeness and Equality (`lem:neighbors-equal` and Erratum) -/

section NeighborsEqual

private lemma innerFrontier_symm_subset_neighborSet_of_mem_externalNeighborSet
    {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {A B : Set V}
    (hdisj : Disjoint A B) (hsat : IsSaturated G A B) {v : V}
    (hvA : v ∈ G.externalNeighborSet A) (hvB : v ∉ B) :
    G.innerFrontier B A ⊆ G.neighborSet v := by
  intro b hb
  by_contra hnbv
  have hbB : b ∈ B := G.innerFrontier_subset_left B A hb
  have hbA : b ∉ A := Set.disjoint_right.mp hdisj hbB
  have hbv : b ≠ v := fun h ↦ hvB (h ▸ hbB)
  have hbN : b ∈ G.externalNeighborSet A := by
    rw [SimpleGraph.innerFrontier_eq_inter_externalNeighborSet hdisj.symm] at hb
    exact hb.2
  have hvnotA : v ∉ A := ((SimpleGraph.mem_externalNeighborSet_iff G).mp hvA).1
  have hinter : (G.monophonicHull {b, v} ∩ A).Nonempty := by
    refine (prop_convex_hull_inter_nonempty_iff hG hsat.isMonophonicConvex_left hbA hvnotA hbv
      (fun h ↦ hnbv h.symm)).mpr ⟨b, hbN, v, hvA, hbv, (fun h ↦ hnbv h.symm), ?_, ?_⟩
    · exact G.subset_monophonicHull _ (Set.mem_insert b {v})
    · exact G.subset_monophonicHull _ (Set.mem_insert_of_mem b rfl)
  have hvshad : v ∈ G.monophonicShadow A B := by
    rw [SimpleGraph.mem_monophonicShadow_iff]
    refine hinter.mono (Set.inter_subset_inter_left A (G.monophonicHull_mono ?_))
    intro x hx
    rcases hx with rfl | rfl
    · exact Set.mem_insert_of_mem _ hbB
    · exact Set.mem_insert _ B
  exact hvnotA (hsat.monophonicShadow_subset_left hvshad)

/-- Lemma 5 (main part): for connected `G` and disjoint, linked, saturated `(A, B)`, every vertex
`v ∈ G.externalNeighborSet (A ∪ B)` is adjacent to every vertex of
`G.innerFrontier A B ∪ G.innerFrontier B A`. -/
theorem lem_neighbors_equal_frontier {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    {v : V} (hv : v ∈ G.externalNeighborSet (A ∪ B)) :
    G.innerFrontier A B ∪ G.innerFrontier B A ⊆ G.neighborSet v := by
  obtain ⟨hvAB, w, hwAB, hwv⟩ := (SimpleGraph.mem_externalNeighborSet_iff G).mp hv
  have hvA : v ∉ A := fun h ↦ hvAB (Or.inl h)
  have hvB : v ∉ B := fun h ↦ hvAB (Or.inr h)
  obtain ⟨a₀, ha₀A, b₀, hb₀B, ha₀b₀⟩ := (isLinked_iff).mp hlink
  have ha₀F : a₀ ∈ G.innerFrontier A B :=
    (SimpleGraph.mem_innerFrontier_iff).mpr ⟨ha₀A, Or.inr ⟨b₀, hb₀B, ha₀b₀.symm⟩⟩
  have hb₀F : b₀ ∈ G.innerFrontier B A :=
    (SimpleGraph.mem_innerFrontier_iff).mpr ⟨hb₀B, Or.inr ⟨a₀, ha₀A, ha₀b₀⟩⟩
  rcases hwAB with hwA | hwB
  · have hvNA : v ∈ G.externalNeighborSet A :=
      (SimpleGraph.mem_externalNeighborSet_iff G).mpr ⟨hvA, w, hwA, hwv⟩
    have hFB : G.innerFrontier B A ⊆ G.neighborSet v :=
      innerFrontier_symm_subset_neighborSet_of_mem_externalNeighborSet hG hdisj hsat hvNA hvB
    have hvb₀ : G.Adj v b₀ := hFB hb₀F
    have hvNB : v ∈ G.externalNeighborSet B :=
      (SimpleGraph.mem_externalNeighborSet_iff G).mpr ⟨hvB, b₀, hb₀B, hvb₀.symm⟩
    have hFA : G.innerFrontier A B ⊆ G.neighborSet v :=
      innerFrontier_symm_subset_neighborSet_of_mem_externalNeighborSet hG hdisj.symm hsat.symm
        hvNB hvA
    exact Set.union_subset hFA hFB
  · have hvNB : v ∈ G.externalNeighborSet B :=
      (SimpleGraph.mem_externalNeighborSet_iff G).mpr ⟨hvB, w, hwB, hwv⟩
    have hFA : G.innerFrontier A B ⊆ G.neighborSet v :=
      innerFrontier_symm_subset_neighborSet_of_mem_externalNeighborSet hG hdisj.symm hsat.symm
        hvNB hvA
    have hva₀ : G.Adj v a₀ := hFA ha₀F
    have hvNA : v ∈ G.externalNeighborSet A :=
      (SimpleGraph.mem_externalNeighborSet_iff G).mpr ⟨hvA, a₀, ha₀A, hva₀.symm⟩
    have hFB : G.innerFrontier B A ⊆ G.neighborSet v :=
      innerFrontier_symm_subset_neighborSet_of_mem_externalNeighborSet hG hdisj hsat hvNA hvB
    exact Set.union_subset hFA hFB

/-- Lemma 5(1) (left):
`G.externalNeighborSet A = G.innerFrontier B A ∪ G.externalNeighborSet (A ∪ B)`. -/
theorem lem_neighbors_equal_externalNeighborSet {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hdisj : Disjoint A B)
    (hlink : IsLinked G A B) (hsat : IsSaturated G A B) :
    G.externalNeighborSet A = G.innerFrontier B A ∪ G.externalNeighborSet (A ∪ B) := by
  ext v
  simp only [Set.mem_union, SimpleGraph.mem_externalNeighborSet_iff,
    SimpleGraph.mem_innerFrontier_iff, not_or]
  constructor
  · rintro ⟨hvA, a, haA, hav⟩
    by_cases hvB : v ∈ B
    · exact Or.inl ⟨hvB, Or.inr ⟨a, haA, hav⟩⟩
    · exact Or.inr ⟨⟨hvA, hvB⟩, a, Or.inl haA, hav⟩
  · rintro (⟨hvB, hvA | ⟨a, haA, hav⟩⟩ | ⟨⟨hvA, hvB⟩, w, hwAB, hwv⟩)
    · exact (Set.disjoint_left.mp hdisj hvA hvB).elim
    · exact ⟨Set.disjoint_right.mp hdisj hvB, a, haA, hav⟩
    · have hvN : v ∈ G.externalNeighborSet (A ∪ B) :=
        (SimpleGraph.mem_externalNeighborSet_iff G).mpr
          ⟨fun h ↦ h.elim hvA hvB, w, hwAB, hwv⟩
      obtain ⟨a₀, ha₀A, b₀, hb₀B, ha₀b₀⟩ := (isLinked_iff).mp hlink
      have ha₀F : a₀ ∈ G.innerFrontier A B :=
        (SimpleGraph.mem_innerFrontier_iff).mpr ⟨ha₀A, Or.inr ⟨b₀, hb₀B, ha₀b₀.symm⟩⟩
      have hva₀ : G.Adj v a₀ :=
        lem_neighbors_equal_frontier hG hdisj hlink hsat hvN (Or.inl ha₀F)
      exact ⟨hvA, a₀, ha₀A, hva₀.symm⟩

/-- Lemma 5(1) (right):
`G.externalNeighborSet B = G.innerFrontier A B ∪ G.externalNeighborSet (A ∪ B)`. -/
theorem lem_neighbors_equal_externalNeighborSet_right {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hdisj : Disjoint A B)
    (hlink : IsLinked G A B) (hsat : IsSaturated G A B) :
    G.externalNeighborSet B = G.innerFrontier A B ∪ G.externalNeighborSet (A ∪ B) := by
  rw [Set.union_comm A B]
  exact lem_neighbors_equal_externalNeighborSet hG hdisj.symm hlink.symm hsat.symm

/-- Lemma 5(2) (unconditional clique part): `G.IsClique (G.innerFrontier A Aᶜ)` holds even when
`G.externalNeighborSet (A ∪ B) = ∅`. -/
theorem isClique_innerFrontier_compl_of_saturated {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hdisj : Disjoint A B)
    (hlink : IsLinked G A B) (hsat : IsSaturated G A B) :
    G.IsClique (G.innerFrontier A Aᶜ) := by
  let S : Set V := B ∪ G.externalNeighborSet (A ∪ B)
  have hdisjAS : Disjoint A S := Set.disjoint_union_right.mpr
    ⟨hdisj, Set.disjoint_left.mpr fun a ha hvN ↦ hvN.1 (Or.inl ha)⟩
  have hFeq : G.innerFrontier A Aᶜ = G.innerFrontier A S := by
    apply Set.Subset.antisymm
    · intro a ha
      rw [SimpleGraph.innerFrontier_eq_inter_externalNeighborSet disjoint_compl_right] at ha
      obtain ⟨haA, -, x, hxAc, hxa⟩ := ha
      have hxNA : x ∈ G.externalNeighborSet A :=
        (SimpleGraph.mem_externalNeighborSet_iff G).mpr ⟨hxAc, a, haA, hxa.symm⟩
      rw [lem_neighbors_equal_externalNeighborSet hG hdisj hlink hsat] at hxNA
      have hxS : x ∈ S :=
        hxNA.elim (fun hxF ↦ Or.inl (G.innerFrontier_subset_left B A hxF)) Or.inr
      exact (SimpleGraph.mem_innerFrontier_iff).mpr ⟨haA, Or.inr ⟨x, hxS, hxa⟩⟩
    · exact G.innerFrontier_mono_right hdisjAS.subset_compl_left
  rw [hFeq]
  obtain ⟨a₀, ha₀A, b₀, hb₀B, ha₀b₀⟩ := (isLinked_iff).mp hlink
  have hBconn : (G.induce B).Connected :=
    hsat.isMonophonicConvex_right.connected_induce hG ⟨b₀, hb₀B⟩
  have hb₀F : b₀ ∈ G.innerFrontier B A :=
    (SimpleGraph.mem_innerFrontier_iff).mpr ⟨hb₀B, Or.inr ⟨a₀, ha₀A, ha₀b₀⟩⟩
  let fBS : G.induce B →g G.induce S :=
    ⟨fun w ↦ ⟨w.1, Or.inl w.2⟩, fun h ↦ h⟩
  have hSconn : (G.induce S).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨⟨b₀, Or.inl hb₀B⟩⟩⟩
    have hreachB : ∀ z : S, (G.induce S).Reachable z ⟨b₀, Or.inl hb₀B⟩ := by
      rintro ⟨z, hzB | hzN⟩
      · obtain ⟨q⟩ := hBconn.preconnected ⟨z, hzB⟩ ⟨b₀, hb₀B⟩
        exact ⟨q.map fBS⟩
      · have hzb₀ : G.Adj z b₀ :=
          lem_neighbors_equal_frontier hG hdisj hlink hsat hzN (Or.inr hb₀F)
        exact SimpleGraph.Adj.reachable (G := G.induce S) hzb₀
    exact (hreachB x).trans (hreachB y).symm
  exact hsat.isMonophonicConvex_left.isClique_innerFrontier_of_connected hdisjAS hSconn

/-- Lemma 5(2) (right unconditional clique part): `G.IsClique (G.innerFrontier B Bᶜ)`. -/
theorem isClique_innerFrontier_compl_right_of_saturated {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hdisj : Disjoint A B)
    (hlink : IsLinked G A B) (hsat : IsSaturated G A B) :
    G.IsClique (G.innerFrontier B Bᶜ) :=
  isClique_innerFrontier_compl_of_saturated hG hdisj.symm hlink.symm hsat.symm

/-- Lemma 5(2) (repaired equality): whenever `(G.externalNeighborSet (A ∪ B)).Nonempty`,
`G.innerFrontier A Aᶜ = G.innerFrontier A (G.externalNeighborSet (A ∪ B))`. -/
theorem lem_neighbors_equal_compl_eq {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hne : (G.externalNeighborSet (A ∪ B)).Nonempty) :
    G.innerFrontier A Aᶜ = G.innerFrontier A (G.externalNeighborSet (A ∪ B)) := by
  refine Set.Subset.antisymm ?_ (G.innerFrontier_mono_right fun x hx hA ↦ hx.1 (Or.inl hA))
  intro a ha
  rw [SimpleGraph.innerFrontier_eq_inter_externalNeighborSet disjoint_compl_right] at ha
  obtain ⟨haA, -, x, hxAc, hxa⟩ := ha
  have hxNA : x ∈ G.externalNeighborSet A :=
    (SimpleGraph.mem_externalNeighborSet_iff G).mpr ⟨hxAc, a, haA, hxa.symm⟩
  rw [lem_neighbors_equal_externalNeighborSet hG hdisj hlink hsat] at hxNA
  rcases hxNA with hxF | hxN
  · have haF : a ∈ G.innerFrontier A B :=
      (SimpleGraph.mem_innerFrontier_iff).mpr
        ⟨haA, Or.inr ⟨x, G.innerFrontier_subset_left B A hxF, hxa⟩⟩
    obtain ⟨v, hvN⟩ := hne
    have hva : G.Adj v a :=
      lem_neighbors_equal_frontier hG hdisj hlink hsat hvN (Or.inl haF)
    exact (SimpleGraph.mem_innerFrontier_iff).mpr ⟨haA, Or.inr ⟨v, hvN, hva⟩⟩
  · exact (SimpleGraph.mem_innerFrontier_iff).mpr ⟨haA, Or.inr ⟨x, hxN, hxa⟩⟩

/-- Lemma 5(2) (right repaired equality): whenever `(G.externalNeighborSet (A ∪ B)).Nonempty`,
`G.innerFrontier B Bᶜ = G.innerFrontier B (G.externalNeighborSet (A ∪ B))`. -/
theorem lem_neighbors_equal_compl_eq_right {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hne : (G.externalNeighborSet (A ∪ B)).Nonempty) :
    G.innerFrontier B Bᶜ = G.innerFrontier B (G.externalNeighborSet (A ∪ B)) := by
  rw [Set.union_comm A B] at hne ⊢
  exact lem_neighbors_equal_compl_eq hG hdisj.symm hlink.symm hsat.symm hne

/-- Source erratum witness for Lemma 5(2): on `SimpleGraph.pathGraph 4` with `A = {0, 1}` and
`B = {2, 3}`, all standing hypotheses (`Connected`, `Disjoint`, `IsLinked`, `IsSaturated`) hold,
yet `innerFrontier A Aᶜ ≠ innerFrontier A (externalNeighborSet (A ∪ B))` (`{1} ≠ ∅`). -/
theorem lem_neighbors_equal_erratum_counterexample :
    let G := SimpleGraph.pathGraph 4
    let A : Set (Fin 4) := {0, 1}
    let B : Set (Fin 4) := {2, 3}
    G.Connected ∧ Disjoint A B ∧ IsLinked G A B ∧ IsSaturated G A B ∧
      G.innerFrontier A Aᶜ ≠ G.innerFrontier A (G.externalNeighborSet (A ∪ B)) := by
  dsimp only
  let G := SimpleGraph.pathGraph 4
  let A : Set (Fin 4) := {0, 1}
  let B : Set (Fin 4) := {2, 3}
  have h01 : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (by decide)
  have h12 : G.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (by decide)
  have h23 : G.Adj 2 3 := SimpleGraph.pathGraph_adj.mpr (by decide)
  have hG : G.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨0⟩⟩
    have h0 : ∀ z : Fin 4, G.Reachable 0 z := fun z ↦ by
      fin_cases z
      · exact .refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    exact (h0 x).symm.trans (h0 y)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
    fin_cases x <;> simp [A, B] at hxA hxB
  have hlink : IsLinked G A B := isLinked_iff.mpr ⟨1, Or.inr rfl, 2, Or.inl rfl, h12⟩
  have hAcli : G.IsClique A := fun x hx y hy hxy ↦ by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact h01
    · exact h01.symm
    · exact (hxy rfl).elim
  have hBcli : G.IsClique B := fun x hx y hy hxy ↦ by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact h23
    · exact h23.symm
    · exact (hxy rfl).elim
  have hABuniv : A ∪ B = Set.univ := by
    ext x
    fin_cases x <;> simp [A, B]
  have hmfs_empty : ∀ X Y : Set (Fin 4), X ∪ Y = Set.univ → mfs G X Y = ∅ := by
    intro X Y hXY
    ext S
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hS
    have hSF : IsForbidden G X Y S := IsForbidden.of_mem_mfs hS
    obtain ⟨hSsub, -⟩ := (isForbidden_iff).mp hSF
    obtain ⟨w, hw⟩ := hSF.nonempty
    have hcompl : (X ∪ Y)ᶜ = ∅ := by rw [hXY, Set.compl_univ]
    rw [hcompl] at hSsub
    exact hSsub hw
  have hpreA : preSaturation G A B = A := by
    refine Set.Subset.antisymm ?_ (subset_preSaturation G A B)
    rw [preSaturation_def, hmfs_empty A B hABuniv]
    refine G.monophonicHull_min (Set.union_subset ?_ (by simp)) hAcli.isMonophonicConvex
    intro v hv
    rw [SimpleGraph.mem_monophonicShadow_iff] at hv
    by_contra hvA
    have hvB : v ∈ B := by
      have : v ∈ A ∪ B := hABuniv ▸ Set.mem_univ v
      exact this.elim (fun h ↦ (hvA h).elim) id
    have hins : insert v B = B := Set.insert_eq_of_mem hvB
    rw [hins, G.monophonicHull_eq_self hBcli.isMonophonicConvex] at hv
    obtain ⟨w, hwB, hwA⟩ := hv
    exact Set.disjoint_left.mp hdisj hwA hwB
  have hpreB : preSaturation G B A = B := by
    refine Set.Subset.antisymm ?_ (subset_preSaturation G B A)
    rw [preSaturation_def, hmfs_empty B A (Set.union_comm A B ▸ hABuniv)]
    refine G.monophonicHull_min (Set.union_subset ?_ (by simp)) hBcli.isMonophonicConvex
    intro v hv
    rw [SimpleGraph.mem_monophonicShadow_iff] at hv
    by_contra hvB
    have hvA : v ∈ A := by
      have : v ∈ A ∪ B := hABuniv ▸ Set.mem_univ v
      exact this.elim id (fun h ↦ (hvB h).elim)
    have hins : insert v A = A := Set.insert_eq_of_mem hvA
    rw [hins, G.monophonicHull_eq_self hAcli.isMonophonicConvex] at hv
    obtain ⟨w, hwA, hwB⟩ := hv
    exact Set.disjoint_left.mp hdisj hwA hwB
  have hsat : IsSaturated G A B := isSaturated_iff_preSaturation_eq.mpr ⟨hpreA, hpreB⟩
  refine ⟨hG, hdisj, hlink, hsat, fun heq ↦ ?_⟩
  have h1L : (1 : Fin 4) ∈ G.innerFrontier A Aᶜ :=
    (SimpleGraph.mem_innerFrontier_iff).mpr
      ⟨Or.inr rfl, Or.inr ⟨2, fun h ↦ by simp [A] at h, h12.symm⟩⟩
  rw [hABuniv, SimpleGraph.externalNeighborSet_univ] at heq
  have h1R : (1 : Fin 4) ∈ G.innerFrontier A ∅ := heq ▸ h1L
  rw [SimpleGraph.mem_innerFrontier_iff] at h1R
  rcases h1R.2 with h | ⟨b, hb, -⟩
  · exact h
  · exact hb

end NeighborsEqual

/-! ### 3. Minimal Forbidden Sets and Clique Neighborhoods (`lem:MFS`) -/

section MinimalForbiddenPairs

/-- Lemma 6: for connected `G` and disjoint, linked, saturated `(A, B)`, `X ∈ mfs G A B` iff `X`
is a pair `{u, v} ⊆ (A ∪ B)ᶜ` with `u ≠ v` whose monophonic hull intersects
`G.externalNeighborSet (A ∪ B)` in a non-clique. -/
theorem lem_mfs_eq {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    {X : Set V} :
    X ∈ mfs G A B ↔
      ∃ u v : V, u ≠ v ∧ X = {u, v} ∧ X ⊆ (A ∪ B)ᶜ ∧
        ¬ G.IsClique (G.monophonicHull X ∩ G.externalNeighborSet (A ∪ B)) := by
  classical
  have hforb : ∀ u v : V, ({u, v} : Set V) ⊆ (A ∪ B)ᶜ →
      ¬ G.IsClique (G.monophonicHull {u, v} ∩ G.externalNeighborSet (A ∪ B)) →
      IsForbidden G A B {u, v} := by
    intro u v huvSub hncli
    have hncli' :
        ¬ ∀ x ∈ G.monophonicHull {u, v} ∩ G.externalNeighborSet (A ∪ B),
          ∀ y ∈ G.monophonicHull {u, v} ∩ G.externalNeighborSet (A ∪ B),
            x ≠ y → G.Adj x y := fun h ↦ hncli h
    push Not at hncli'
    obtain ⟨u', ⟨hu'H, hu'N⟩, v', ⟨hv'H, hv'N⟩, huv', hnadj'⟩ := hncli'
    have hNA : G.externalNeighborSet (A ∪ B) ⊆ G.externalNeighborSet A := by
      rw [lem_neighbors_equal_externalNeighborSet hG hdisj hlink hsat]
      exact Set.subset_union_right
    have hNB : G.externalNeighborSet (A ∪ B) ⊆ G.externalNeighborSet B := by
      rw [lem_neighbors_equal_externalNeighborSet_right hG hdisj hlink hsat]
      exact Set.subset_union_right
    have hu'notA : u' ∉ A := fun h ↦ hu'N.1 (Or.inl h)
    have hv'notA : v' ∉ A := fun h ↦ hv'N.1 (Or.inl h)
    have hinterA' : (G.monophonicHull {u', v'} ∩ A).Nonempty :=
      (prop_convex_hull_inter_nonempty_iff hG hsat.isMonophonicConvex_left hu'notA hv'notA
        huv' hnadj').mpr ⟨u', hNA hu'N, v', hNA hv'N, huv', hnadj',
          G.subset_monophonicHull _ (Set.mem_insert u' {v'}),
          G.subset_monophonicHull _ (Set.mem_insert_of_mem u' rfl)⟩
    have hu'notB : u' ∉ B := fun h ↦ hu'N.1 (Or.inr h)
    have hv'notB : v' ∉ B := fun h ↦ hv'N.1 (Or.inr h)
    have hinterB' : (G.monophonicHull {u', v'} ∩ B).Nonempty :=
      (prop_convex_hull_inter_nonempty_iff hG hsat.isMonophonicConvex_right hu'notB hv'notB
        huv' hnadj').mpr ⟨u', hNB hu'N, v', hNB hv'N, huv', hnadj',
          G.subset_monophonicHull _ (Set.mem_insert u' {v'}),
          G.subset_monophonicHull _ (Set.mem_insert_of_mem u' rfl)⟩
    have hsubHull : G.monophonicHull {u', v'} ⊆ G.monophonicHull {u, v} :=
      G.monophonicHull_min (fun w hw ↦ by rcases hw with rfl | rfl <;> assumption)
        (G.isMonophonicConvex_monophonicHull _)
    exact (isForbidden_iff).mpr ⟨huvSub,
      hinterA'.mono (Set.inter_subset_inter_left A hsubHull),
      hinterB'.mono (Set.inter_subset_inter_left B hsubHull)⟩
  constructor
  · intro hX
    have hXF : IsForbidden G A B X := IsForbidden.of_mem_mfs hX
    obtain ⟨hXsub, ⟨a, haX, haA⟩, -⟩ := (isForbidden_iff).mp hXF
    have hcara := (Set.hasCaratheodoryBound_iff_finset (C := G.monophonicConvexity)).mp
      G.hasCaratheodoryBound_monophonicConvexity_two
    obtain ⟨s, hsX, hscard, has⟩ := hcara X a haX
    simp only [← G.monophonicHull_def] at has
    have hs_ge : 2 ≤ s.card := by
      by_contra! hlt
      have h01 : s.card = 0 ∨ s.card = 1 := by omega
      rcases h01 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, G.monophonicHull_empty] at has
        exact has
      · obtain ⟨w, hsw⟩ := Finset.card_eq_one.mp h1
        rw [hsw, Finset.coe_singleton,
          G.monophonicHull_eq_self (G.isMonophonicConvex_singleton w)] at has
        have hwA : w ∈ A := Set.mem_singleton_iff.mp has ▸ haA
        exact hXsub (hsX (hsw ▸ Finset.mem_singleton_self w)) (Or.inl hwA)
    have hsc2 : s.card = 2 := by omega
    obtain ⟨u, v, huv, hs_eq⟩ := Finset.card_eq_two.mp hsc2
    have huX : u ∈ X := hsX (hs_eq ▸ by simp)
    have hvX : v ∈ X := hsX (hs_eq ▸ by simp)
    have huA : u ∉ A := fun h ↦ hXsub huX (Or.inl h)
    have hvA : v ∉ A := fun h ↦ hXsub hvX (Or.inl h)
    have has' : a ∈ G.monophonicHull {u, v} := by
      simpa [hs_eq, Finset.coe_insert, Finset.coe_singleton] using has
    have hnadj : ¬ G.Adj u v := by
      intro hadj
      have hcli : G.IsClique ({u, v} : Set V) := fun x hx y hy hxy ↦ by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hxy rfl).elim
      have hsa : a ∈ ({u, v} : Set V) := by
        rwa [G.monophonicHull_eq_self hcli.isMonophonicConvex] at has'
      rcases hsa with rfl | rfl
      · exact huA haA
      · exact hvA haA
    obtain ⟨u', hu'NA, v', hv'NA, huv', hnadj', hu'H, hv'H⟩ :=
      (prop_convex_hull_inter_nonempty_iff hG hsat.isMonophonicConvex_left
        huA hvA huv hnadj).mp ⟨a, has', haA⟩
    rw [lem_neighbors_equal_externalNeighborSet hG hdisj hlink hsat] at hu'NA hv'NA
    have hcliFB : G.IsClique (G.innerFrontier B A) :=
      (isClique_innerFrontier_compl_right_of_saturated hG hdisj hlink hsat).subset
        (G.innerFrontier_mono_right hdisj.subset_compl_right)
    have not_mem_FB : ∀ z₁ z₂ : V, z₁ ∈ G.innerFrontier B A →
        z₂ ∈ G.innerFrontier B A ∪ G.externalNeighborSet (A ∪ B) → z₁ ≠ z₂ → ¬ G.Adj z₁ z₂ →
        False := by
      intro z₁ z₂ hz₁ hz₂ hne hn
      rcases hz₂ with hz₂F | hz₂N
      · exact hn (hcliFB hz₁ hz₂F hne)
      · exact hn (lem_neighbors_equal_frontier hG hdisj hlink hsat hz₂N (Or.inr hz₁)).symm
    have hu'N : u' ∈ G.externalNeighborSet (A ∪ B) := by
      rcases hu'NA with hu'F | hu'N
      · exact (not_mem_FB u' v' hu'F hv'NA huv' hnadj').elim
      · exact hu'N
    have hv'N : v' ∈ G.externalNeighborSet (A ∪ B) := by
      rcases hv'NA with hv'F | hv'N
      · exact (not_mem_FB v' u' hv'F (Or.inr hu'N) huv'.symm fun h ↦ hnadj' h.symm).elim
      · exact hv'N
    have hncli_uv : ¬ G.IsClique (G.monophonicHull {u, v} ∩ G.externalNeighborSet (A ∪ B)) := by
      intro hcli
      exact hnadj' (hcli ⟨hu'H, hu'N⟩ ⟨hv'H, hv'N⟩ huv')
    have huvSub : ({u, v} : Set V) ⊆ X := fun w hw ↦ by
      rcases hw with rfl | rfl <;> assumption
    have huvF : IsForbidden G A B {u, v} :=
      hforb u v (huvSub.trans hXsub) hncli_uv
    have hXsub' : X ⊆ {u, v} := (mem_mfs_iff.mp hX).2 {u, v} huvF huvSub
    have hXeq : X = {u, v} := Set.Subset.antisymm hXsub' huvSub
    refine ⟨u, v, huv, hXeq, hXsub, ?_⟩
    rwa [hXeq]
  · rintro ⟨u, v, huv, rfl, hsub, hncli⟩
    refine mem_mfs_iff.mpr ⟨hforb u v hsub hncli, fun Y hYF hYX ↦ ?_⟩
    obtain ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁₂⟩ := hYF.exists_pair_subset
    have hmem : ∀ w ∈ ({u, v} : Set V), w ∈ Y := by
      intro w hw
      by_contra hwY
      rcases hw with rfl | rfl
      · have hYv : Y ⊆ {v} := fun z hz ↦ by
          rcases hYX hz with rfl | rfl
          · exact (hwY hz).elim
          · rfl
        exact hy₁₂ ((Set.mem_singleton_iff.mp (hYv hy₁Y)).trans
          (Set.mem_singleton_iff.mp (hYv hy₂Y)).symm)
      · have hYu : Y ⊆ {u} := fun z hz ↦ by
          rcases hYX hz with rfl | rfl
          · rfl
          · exact (hwY hz).elim
        exact hy₁₂ ((Set.mem_singleton_iff.mp (hYu hy₁Y)).trans
          (Set.mem_singleton_iff.mp (hYu hy₂Y)).symm)
    exact fun w hw ↦ hmem w hw

/-- Pair membership form of Lemma 6 (`lem:MFS`): for `u, v ∈ (A ∪ B)ᶜ`,
`{u, v} ∈ mfs G A B ↔ u ≠ v ∧ ¬ G.IsClique (G.monophonicHull {u, v} ∩ N(A ∪ B))`. -/
theorem pair_mem_mfs_iff {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    {u v : V} (hu : u ∈ (A ∪ B)ᶜ) (hv : v ∈ (A ∪ B)ᶜ) :
    ({u, v} : Set V) ∈ mfs G A B ↔
      u ≠ v ∧ ¬ G.IsClique (G.monophonicHull {u, v} ∩ G.externalNeighborSet (A ∪ B)) := by
  rw [lem_mfs_eq hG hdisj hlink hsat]
  constructor
  · rintro ⟨u', v', huv', heq, -, hncli⟩
    refine ⟨fun huv ↦ ?_, hncli⟩
    subst huv
    have : ({u', v'} : Set V) ⊆ {u} := by rw [← heq]; simp
    exact huv' ((Set.mem_singleton_iff.mp (this (Set.mem_insert u' {v'}))).trans
      (Set.mem_singleton_iff.mp (this (Set.mem_insert_of_mem u' rfl))).symm)
  · rintro ⟨huv, hncli⟩
    have hsub : ({u, v} : Set V) ⊆ (A ∪ B)ᶜ := fun w hw ↦ by
      rcases hw with rfl | rfl <;> assumption
    exact ⟨u, v, huv, rfl, hsub, hncli⟩

/-- If `G.externalNeighborSet (A ∪ B)` is a clique, then `mfs G A B = ∅`. -/
theorem mfs_eq_empty_of_isClique_externalNeighborSet {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hdisj : Disjoint A B)
    (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hcli : G.IsClique (G.externalNeighborSet (A ∪ B))) :
    mfs G A B = ∅ := by
  ext X
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hX
  rw [lem_mfs_eq hG hdisj hlink hsat] at hX
  obtain ⟨_, _, _, _, _, hncli⟩ := hX
  exact hncli (hcli.subset Set.inter_subset_right)

/-- When `G.externalNeighborSet (A ∪ B)` is a clique, `A` is a monophonic half-space of `G`. -/
theorem isMonophonicHalfSpace_left_of_isClique_externalNeighborSet {V : Type*}
    {G : SimpleGraph V} (hG : G.Connected) {A B : Set V} (hdisj : Disjoint A B)
    (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hcli : G.IsClique (G.externalNeighborSet (A ∪ B))) :
    G.IsMonophonicHalfSpace A := by
  refine (SimpleGraph.isMonophonicHalfSpace_iff G).mpr ⟨hsat.isMonophonicConvex_left, ?_⟩
  intro u v hu hv z hz hzA
  have hzu : u ≠ v := by
    rintro rfl
    rw [SimpleGraph.monophonicInterval_self, Set.mem_singleton_iff] at hz
    exact hu (hz ▸ hzA)
  have hnadj : ¬ G.Adj u v := by
    intro hadj
    rw [hadj.monophonicInterval_eq] at hz
    rcases hz with rfl | rfl
    · exact hu hzA
    · exact hv hzA
  have hzHull : z ∈ G.monophonicHull {u, v} :=
    G.monophonicStep_subset_monophonicHull _ (SimpleGraph.mem_monophonicStep_iff.mpr
      ⟨u, Set.mem_insert u {v}, v, Set.mem_insert_of_mem u rfl, hz⟩)
  obtain ⟨u', hu'NA, v', hv'NA, huv', hnadj', -, -⟩ :=
    (prop_convex_hull_inter_nonempty_iff hG hsat.isMonophonicConvex_left
      hu hv hzu hnadj).mp ⟨z, hzHull, hzA⟩
  rw [lem_neighbors_equal_externalNeighborSet hG hdisj hlink hsat] at hu'NA hv'NA
  have hcliFB : G.IsClique (G.innerFrontier B A) :=
    (isClique_innerFrontier_compl_right_of_saturated hG hdisj hlink hsat).subset
      (G.innerFrontier_mono_right hdisj.subset_compl_right)
  rcases hu'NA with hu'F | hu'N <;> rcases hv'NA with hv'F | hv'N
  · exact hnadj' (hcliFB hu'F hv'F huv')
  · exact hnadj' (lem_neighbors_equal_frontier hG hdisj hlink hsat hv'N (Or.inr hu'F)).symm
  · exact hnadj' (lem_neighbors_equal_frontier hG hdisj hlink hsat hu'N (Or.inr hv'F))
  · exact hnadj' (hcli hu'N hv'N huv')

/-- When `G.externalNeighborSet (A ∪ B)` is a clique, `Bᶜ` is a monophonic half-space of `G`. -/
theorem isMonophonicHalfSpace_compl_right_of_isClique_externalNeighborSet {V : Type*}
    {G : SimpleGraph V} (hG : G.Connected) {A B : Set V} (hdisj : Disjoint A B)
    (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hcli : G.IsClique (G.externalNeighborSet (A ∪ B))) :
    G.IsMonophonicHalfSpace Bᶜ := by
  rw [Set.union_comm] at hcli
  exact (isMonophonicHalfSpace_left_of_isClique_externalNeighborSet
    hG hdisj.symm hlink.symm hsat.symm hcli).compl

/-- When `G.externalNeighborSet (A ∪ B)` is a clique, `A` and `B` are monophonic half-space
separable in `G`. -/
theorem areMonophonicHalfSpaceSeparable_of_isClique_externalNeighborSet {V : Type*}
    {G : SimpleGraph V} (hG : G.Connected) {A B : Set V} (hdisj : Disjoint A B)
    (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hcli : G.IsClique (G.externalNeighborSet (A ∪ B))) :
    G.AreMonophonicHalfSpaceSeparable A B :=
  have hH := isMonophonicHalfSpace_left_of_isClique_externalNeighborSet hG hdisj hlink hsat hcli
  (SimpleGraph.areMonophonicHalfSpaceSeparable_iff G).mpr
    ⟨A, hH.1, hH.2, Set.Subset.rfl, hdisj.subset_compl_left⟩

end MinimalForbiddenPairs

/-! ### 4. Uniform Frontier Alternative and Central Cliques
(`lem:alternative`, `cor:central-clique`) -/

section AlternativeAndCentralClique

private lemma innerFrontier_eq_of_not_adj {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hdisj : Disjoint A B)
    (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    {u v : V} (huN : u ∈ G.externalNeighborSet (A ∪ B))
    (hvN : v ∈ G.externalNeighborSet (A ∪ B)) (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.innerFrontier A {v} = G.innerFrontier A {u} := by
  have hsub : ∀ {x y : V}, x ∈ G.externalNeighborSet (A ∪ B) →
      y ∈ G.externalNeighborSet (A ∪ B) → x ≠ y → ¬ G.Adj x y →
      G.innerFrontier A {y} ⊆ G.innerFrontier A {x} := by
    intro x y hxN hyN hxy hnxy w hwFy
    by_contra hwFx
    rw [SimpleGraph.innerFrontier_singleton, Set.mem_inter_iff,
      SimpleGraph.mem_closedNeighborSet] at hwFy hwFx
    obtain ⟨hwA, hwy | hyw⟩ := hwFy
    · exact hyN.1 (Or.inl (hwy ▸ hwA))
    · have hnxw : w ≠ x ∧ ¬ G.Adj w x :=
        ⟨fun h ↦ hwFx ⟨hwA, Or.inl h⟩, fun h ↦ hwFx ⟨hwA, Or.inr h.symm⟩⟩
      obtain ⟨a₀, ha₀A, b₀, hb₀B, ha₀b₀⟩ := (isLinked_iff).mp hlink
      have hb₀F : b₀ ∈ G.innerFrontier B A :=
        (SimpleGraph.mem_innerFrontier_iff).mpr ⟨hb₀B, Or.inr ⟨a₀, ha₀A, ha₀b₀⟩⟩
      have hxb₀ : G.Adj x b₀ :=
        lem_neighbors_equal_frontier hG hdisj hlink hsat hxN (Or.inr hb₀F)
      have hyb₀ : G.Adj y b₀ :=
        lem_neighbors_equal_frontier hG hdisj hlink hsat hyN (Or.inr hb₀F)
      have hb₀_hull : b₀ ∈ G.monophonicHull (insert x A) := by
        by_cases hwb : G.Adj w b₀
        · let p : G.Walk w x := SimpleGraph.Walk.cons hwb (SimpleGraph.Walk.cons hxb₀.symm .nil)
          have hp : p.IsInducedPath :=
            (SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff hwb hxb₀.symm).mpr hnxw
          exact G.monophonicStep_subset_monophonicHull _ (SimpleGraph.mem_monophonicStep_iff.mpr
            ⟨w, Set.mem_insert_of_mem x hwA, x, Set.mem_insert x A,
              SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩⟩)
        · let p : G.Walk w x :=
            SimpleGraph.Walk.cons hyw.symm
              (SimpleGraph.Walk.cons hyb₀ (SimpleGraph.Walk.cons hxb₀.symm .nil))
          have hwy_ne : w ≠ y := fun h ↦ hyN.1 (Or.inl (h ▸ hwA))
          have hwb_ne : w ≠ b₀ := fun h ↦ Set.disjoint_left.mp hdisj hwA (h ▸ hb₀B)
          have hyx_ne : y ≠ x := hxy.symm
          have hpath : p.IsPath := by
            refine (SimpleGraph.Walk.cons_isPath_iff hyw.symm _).mpr ⟨?_, ?_⟩
            · refine (SimpleGraph.Walk.cons_isPath_iff hyb₀
                  (SimpleGraph.Walk.cons hxb₀.symm .nil)).mpr
                ⟨hxb₀.symm.isPath_toWalk, ?_⟩
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨hyb₀.ne, hyx_ne⟩
            · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨hwy_ne, hwb_ne, hnxw.1⟩
          have hp : p.IsInducedPath := by
            rw [SimpleGraph.Walk.isInducedPath_iff]
            refine ⟨hpath, fun a ha b hb hadj ↦ ?_⟩
            simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at ha hb
            simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
              List.mem_cons, List.not_mem_nil, or_false]
            rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
            · exact (hadj.ne rfl).elim
            · exact Or.inl rfl
            · exact (hwb hadj).elim
            · exact (hnxw.2 hadj).elim
            · exact Or.inl Sym2.eq_swap
            · exact (hadj.ne rfl).elim
            · exact Or.inr (Or.inl rfl)
            · exact (hnxy hadj.symm).elim
            · exact (hwb hadj.symm).elim
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact (hadj.ne rfl).elim
            · exact Or.inr (Or.inr rfl)
            · exact (hnxw.2 hadj.symm).elim
            · exact (hnxy hadj).elim
            · exact Or.inr (Or.inr Sym2.eq_swap)
            · exact (hadj.ne rfl).elim
          exact G.monophonicStep_subset_monophonicHull _ (SimpleGraph.mem_monophonicStep_iff.mpr
            ⟨w, Set.mem_insert_of_mem x hwA, x, Set.mem_insert x A,
              SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩⟩)
      have hx_shad : x ∈ G.monophonicShadow B A := by
        rw [SimpleGraph.mem_monophonicShadow_iff]
        exact ⟨b₀, hb₀_hull, hb₀B⟩
      exact hxN.1 (Or.inr (hsat.monophonicShadow_subset_right hx_shad))
  exact Set.Subset.antisymm (hsub huN hvN huv hnadj)
    (hsub hvN huN huv.symm fun h ↦ hnadj h.symm)

/-- Lemma 7: for connected `G` and disjoint, linked, saturated `(A, B)`, either
`G.externalNeighborSet (A ∪ B)` is a clique or every pair of vertices in
`G.externalNeighborSet (A ∪ B)` has the same inner frontier with `A` and the same inner frontier
with `B`. -/
theorem lem_alternative {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B) :
    G.IsClique (G.externalNeighborSet (A ∪ B)) ∨
      ∀ u ∈ G.externalNeighborSet (A ∪ B), ∀ v ∈ G.externalNeighborSet (A ∪ B),
        G.innerFrontier A {v} = G.innerFrontier A {u} ∧
          G.innerFrontier B {v} = G.innerFrontier B {u} := by
  by_cases hcli : G.IsClique (G.externalNeighborSet (A ∪ B))
  · exact Or.inl hcli
  · right
    have hconst : ∀ {C D : Set V}, Disjoint C D → IsLinked G C D → IsSaturated G C D →
        ¬ G.IsClique (G.externalNeighborSet (C ∪ D)) →
        ∀ u ∈ G.externalNeighborSet (C ∪ D), ∀ v ∈ G.externalNeighborSet (C ∪ D),
          G.innerFrontier C {v} = G.innerFrontier C {u} := by
      intro C D hCDdisj hCDlink hCDsat hCDncli
      have hCDncli' :
          ¬ ∀ x ∈ G.externalNeighborSet (C ∪ D), ∀ y ∈ G.externalNeighborSet (C ∪ D),
            x ≠ y → G.Adj x y := fun h ↦ hCDncli h
      push Not at hCDncli'
      obtain ⟨u₀, hu₀N, v₀, hv₀N, huv₀, hnadj₀⟩ := hCDncli'
      have huv₀_eq : G.innerFrontier C {v₀} = G.innerFrontier C {u₀} :=
        innerFrontier_eq_of_not_adj hG hCDdisj hCDlink hCDsat hu₀N hv₀N huv₀ hnadj₀
      have hmfs_uv : ({u₀, v₀} : Set V) ∈ mfs G C D :=
        (pair_mem_mfs_iff hG hCDdisj hCDlink hCDsat hu₀N.1 hv₀N.1).mpr
          ⟨huv₀, fun h ↦ hnadj₀ (h ⟨G.subset_monophonicHull _ (Set.mem_insert u₀ {v₀}), hu₀N⟩
            ⟨G.subset_monophonicHull _ (Set.mem_insert_of_mem u₀ rfl), hv₀N⟩ huv₀)⟩
      have hwu₀ : ∀ w ∈ G.externalNeighborSet (C ∪ D),
          G.innerFrontier C {w} = G.innerFrontier C {u₀} := by
        intro w hwN
        by_cases hwu : w = u₀
        · rw [hwu]
        · by_cases hnwu : ¬ G.Adj w u₀
          · exact innerFrontier_eq_of_not_adj hG hCDdisj hCDlink hCDsat hu₀N hwN
              (Ne.symm hwu) (fun h ↦ hnwu h.symm)
          · push Not at hnwu
            by_cases hwv : w = v₀
            · rw [hwv, huv₀_eq]
            · by_cases hnwv : ¬ G.Adj w v₀
              · exact (innerFrontier_eq_of_not_adj hG hCDdisj hCDlink hCDsat hv₀N hwN
                  (Ne.symm hwv) (fun h ↦ hnwv h.symm)).trans huv₀_eq
              · push Not at hnwv
                refine Set.Subset.antisymm ?_ ?_
                · intro z hz
                  by_contra hznot
                  have hwu_hull : w ∈ G.monophonicHull (insert u₀ C) :=
                    prop_convex_mem_hull_of_adj_frontier_sdiff
                      (fun h ↦ hwN.1 (Or.inl h)) (fun h ↦ hu₀N.1 (Or.inl h)) hnwu ⟨z, hz, hznot⟩
                  have hwv_hull : w ∈ G.monophonicHull (insert v₀ C) :=
                    prop_convex_mem_hull_of_adj_frontier_sdiff
                      (fun h ↦ hwN.1 (Or.inl h)) (fun h ↦ hv₀N.1 (Or.inl h)) hnwv
                      ⟨z, hz, huv₀_eq ▸ hznot⟩
                  have hw_inter :
                      w ∈ ⋂ x ∈ ({u₀, v₀} : Set V), G.monophonicHull (insert x C) := by
                    simp only [Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff]
                    rintro x (rfl | rfl)
                    · exact hwu_hull
                    · exact hwv_hull
                  exact hwN.1 (Or.inl (hCDsat.biInter_mfs_subset_left hmfs_uv hw_inter))
                · intro z hz
                  by_contra hznot
                  have hu_hull : u₀ ∈ G.monophonicHull (insert w C) :=
                    prop_convex_mem_hull_of_adj_frontier_sdiff
                      (fun h ↦ hu₀N.1 (Or.inl h)) (fun h ↦ hwN.1 (Or.inl h)) hnwu.symm
                      ⟨z, hz, hznot⟩
                  have hv_hull : v₀ ∈ G.monophonicHull (insert w C) :=
                    prop_convex_mem_hull_of_adj_frontier_sdiff
                      (fun h ↦ hv₀N.1 (Or.inl h)) (fun h ↦ hwN.1 (Or.inl h)) hnwv.symm
                      ⟨z, huv₀_eq.symm ▸ hz, hznot⟩
                  have hsub_hull : G.monophonicHull {u₀, v₀} ⊆ G.monophonicHull (insert w C) :=
                    G.monophonicHull_min
                      (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption)
                      (G.isMonophonicConvex_monophonicHull _)
                  obtain ⟨-, -, ⟨d, hdH, hdD⟩⟩ :=
                    (isForbidden_iff).mp (IsForbidden.of_mem_mfs hmfs_uv)
                  have hw_shad : w ∈ G.monophonicShadow D C := by
                    rw [SimpleGraph.mem_monophonicShadow_iff]
                    exact ⟨d, hsub_hull hdH, hdD⟩
                  exact hwN.1 (Or.inr (hCDsat.monophonicShadow_subset_right hw_shad))
      intro u hu v hv
      exact (hwu₀ v hv).trans (hwu₀ u hu).symm
    intro u hu v hv
    refine ⟨hconst hdisj hlink hsat hcli u hu v hv, ?_⟩
    have hcliBA : ¬ G.IsClique (G.externalNeighborSet (B ∪ A)) := by
      rwa [Set.union_comm]
    have hu' : u ∈ G.externalNeighborSet (B ∪ A) := by rwa [Set.union_comm]
    have hv' : v ∈ G.externalNeighborSet (B ∪ A) := by rwa [Set.union_comm]
    exact hconst hdisj.symm hlink.symm hsat.symm hcliBA u hu' v hv'

/-- Corollary 2: when `G.externalNeighborSet (A ∪ B)` is not a clique, for every clique
`K ⊆ G.externalNeighborSet (A ∪ B)`, both `G.innerFrontier A Aᶜ ∪ K` and
`G.innerFrontier B Bᶜ ∪ K` are cliques in `G`. -/
theorem cor_central_clique {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hncli : ¬ G.IsClique (G.externalNeighborSet (A ∪ B)))
    {K : Set V} (hKsub : K ⊆ G.externalNeighborSet (A ∪ B)) (hKcli : G.IsClique K) :
    G.IsClique (G.innerFrontier A Aᶜ ∪ K) ∧ G.IsClique (G.innerFrontier B Bᶜ ∪ K) := by
  have hne : (G.externalNeighborSet (A ∪ B)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hncli (hemp ▸ Set.pairwise_empty _)
  have halt : ∀ u ∈ G.externalNeighborSet (A ∪ B), ∀ v ∈ G.externalNeighborSet (A ∪ B),
      G.innerFrontier A {v} = G.innerFrontier A {u} ∧
        G.innerFrontier B {v} = G.innerFrontier B {u} :=
    (lem_alternative hG hdisj hlink hsat).resolve_left hncli
  have hhalf : ∀ {C D : Set V}, Disjoint C D → IsLinked G C D → IsSaturated G C D →
      K ⊆ G.externalNeighborSet (C ∪ D) →
      (∀ u ∈ G.externalNeighborSet (C ∪ D), ∀ v ∈ G.externalNeighborSet (C ∪ D),
        G.innerFrontier C {v} = G.innerFrontier C {u}) →
      (G.externalNeighborSet (C ∪ D)).Nonempty →
      G.IsClique (G.innerFrontier C Cᶜ ∪ K) := by
    intro C D hCDdisj hCDlink hCDsat hKC hCalt hCDne
    have hCcli := isClique_innerFrontier_compl_of_saturated hG hCDdisj hCDlink hCDsat
    have hCeq := lem_neighbors_equal_compl_eq hG hCDdisj hCDlink hCDsat hCDne
    have hcross : ∀ x ∈ G.innerFrontier C Cᶜ, ∀ y ∈ K, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      rw [hCeq, SimpleGraph.mem_innerFrontier_iff] at hx
      obtain ⟨hxC, hxN | ⟨w, hwN, hwx⟩⟩ := hx
      · exact (hxN.1 (Or.inl hxC)).elim
      · have hxFw : x ∈ G.innerFrontier C {w} :=
          (SimpleGraph.mem_innerFrontier_iff).mpr ⟨hxC, Or.inr ⟨w, rfl, hwx⟩⟩
        have hxFy : x ∈ G.innerFrontier C {y} := (hCalt w hwN y (hKC hy)) ▸ hxFw
        rw [SimpleGraph.innerFrontier_singleton, Set.mem_inter_iff,
          SimpleGraph.mem_closedNeighborSet] at hxFy
        rcases hxFy.2 with rfl | hyx
        · exact (hxy rfl).elim
        · exact hyx.symm
    intro x hx y hy hxy
    rcases hx with hxF | hxK <;> rcases hy with hyF | hyK
    · exact hCcli hxF hyF hxy
    · exact hcross x hxF y hyK hxy
    · exact (hcross y hyF x hxK hxy.symm).symm
    · exact hKcli hxK hyK hxy
  refine ⟨hhalf hdisj hlink hsat hKsub (fun u hu v hv ↦ (halt u hu v hv).1) hne, ?_⟩
  have hKBA : K ⊆ G.externalNeighborSet (B ∪ A) := by rwa [Set.union_comm]
  have hneBA : (G.externalNeighborSet (B ∪ A)).Nonempty := by rwa [Set.union_comm]
  refine hhalf hdisj.symm hlink.symm hsat.symm hKBA (fun u hu v hv ↦ ?_) hneBA
  rw [Set.union_comm] at hu hv
  exact (halt u hu v hv).2

end AlternativeAndCentralClique

/-! ### 5. Clique-Extension Convexity and Cobipartite Characterization
(`lem:convex-clique-1`, `lem:intermediate-cobip`) -/

section ConvexCliqueAndCobipartite

/-- Lemma 8: when `G.externalNeighborSet (A ∪ B)` is not a clique, for every clique
`K ⊆ G.externalNeighborSet (A ∪ B)`, both `A ∪ K` and `B ∪ K` are monophonically convex. -/
theorem lem_convex_clique_one {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hncli : ¬ G.IsClique (G.externalNeighborSet (A ∪ B)))
    {K : Set V} (hKsub : K ⊆ G.externalNeighborSet (A ∪ B)) (hKcli : G.IsClique K) :
    G.IsMonophonicConvex (A ∪ K) ∧ G.IsMonophonicConvex (B ∪ K) := by
  classical
  have halt : ∀ u ∈ G.externalNeighborSet (A ∪ B), ∀ v ∈ G.externalNeighborSet (A ∪ B),
      G.innerFrontier A {v} = G.innerFrontier A {u} ∧
        G.innerFrontier B {v} = G.innerFrontier B {u} :=
    (lem_alternative hG hdisj hlink hsat).resolve_left hncli
  have hhalf : ∀ {C D : Set V}, Disjoint C D → IsLinked G C D → IsSaturated G C D →
      K ⊆ G.externalNeighborSet (C ∪ D) →
      (∀ u ∈ G.externalNeighborSet (C ∪ D), ∀ v ∈ G.externalNeighborSet (C ∪ D),
        G.innerFrontier C {v} = G.innerFrontier C {u}) →
      G.IsMonophonicConvex (C ∪ K) := by
    intro C D hCDdisj hCDlink hCDsat hKC hCalt
    have hpart : ∀ {u v : V}, u ∈ C → v ∈ K → G.monophonicInterval u v ⊆ C ∪ K := by
      intro u v hu hv z hz
      by_contra hznot
      obtain ⟨p, hp, hzp⟩ := (SimpleGraph.mem_monophonicInterval_iff).mp hz
      let S : Finset (Fin (p.length + 1)) :=
        Finset.univ.filter fun i ↦ p.getVert i.1 ∉ C ∪ K
      obtain ⟨kz, hkz_eq, hkz_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hzp
      have hSne : S.Nonempty := ⟨⟨kz, Nat.lt_succ_of_le hkz_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hkz_eq, hznot]⟩⟩
      let i₀ := S.min' hSne
      have hi₀_not : p.getVert i₀.1 ∉ C ∪ K := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hi₀_pos : 0 < i₀.1 := by
        by_contra! hle
        have h0 : i₀.1 = 0 := by omega
        rw [h0, SimpleGraph.Walk.getVert_zero] at hi₀_not
        exact hi₀_not (Or.inl hu)
      have hi₀_lt : i₀.1 < p.length := by
        by_contra! hge
        have hl : i₀.1 = p.length := by have := i₀.isLt; omega
        rw [hl, SimpleGraph.Walk.getVert_length] at hi₀_not
        exact hi₀_not (Or.inr hv)
      have hprev_mem : p.getVert (i₀.1 - 1) ∈ C ∪ K := by
        by_contra hnot
        have hle := S.min'_le ⟨i₀.1 - 1, by have := i₀.isLt; omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        change i₀.1 ≤ i₀.1 - 1 at hle
        omega
      have hprev_notK : p.getVert (i₀.1 - 1) ∉ K := by
        intro hprevK
        have hne : p.getVert (i₀.1 - 1) ≠ p.getVert p.length := fun heq ↦ by
          have hinj := hp.isPath.getVert_injOn
            (by change i₀.1 - 1 ≤ p.length; omega)
            (by change p.length ≤ p.length; omega) heq
          omega
        have hadj_end : G.Adj (p.getVert (i₀.1 - 1)) (p.getVert p.length) := by
          rw [SimpleGraph.Walk.getVert_length]
          exact hKcli hprevK hv (by simpa [SimpleGraph.Walk.getVert_length] using hne)
        have hcons := (hp.adj_getVert_iff (by omega) le_rfl).mp hadj_end
        omega
      have hprev_C : p.getVert (i₀.1 - 1) ∈ C :=
        hprev_mem.elim id fun h ↦ (hprev_notK h).elim
      have hadj_step : G.Adj (p.getVert (i₀.1 - 1)) (p.getVert i₀.1) := by
        have h := p.adj_getVert_succ (i := i₀.1 - 1) (by omega)
        rwa [show i₀.1 - 1 + 1 = i₀.1 by omega] at h
      have hi₀_NC : p.getVert i₀.1 ∈ G.externalNeighborSet C :=
        (SimpleGraph.mem_externalNeighborSet_iff G).mpr
          ⟨fun h ↦ hi₀_not (Or.inl h), p.getVert (i₀.1 - 1), hprev_C, hadj_step⟩
      rw [lem_neighbors_equal_externalNeighborSet hG hCDdisj hCDlink hCDsat] at hi₀_NC
      rcases hi₀_NC with hi₀_FB | hi₀_N
      · have hi₀_D : p.getVert i₀.1 ∈ D := G.innerFrontier_subset_left D C hi₀_FB
        have hprev_FC : p.getVert (i₀.1 - 1) ∈ G.innerFrontier C D :=
          (SimpleGraph.mem_innerFrontier_iff).mpr
            ⟨hprev_C, Or.inr ⟨p.getVert i₀.1, hi₀_D, hadj_step.symm⟩⟩
        have hadj_v : G.Adj v (p.getVert (i₀.1 - 1)) :=
          lem_neighbors_equal_frontier hG hCDdisj hCDlink hCDsat (hKC hv) (Or.inl hprev_FC)
        have hadj_end : G.Adj (p.getVert (i₀.1 - 1)) (p.getVert p.length) := by
          rw [SimpleGraph.Walk.getVert_length]
          exact hadj_v.symm
        have hcons := (hp.adj_getVert_iff (by omega) le_rfl).mp hadj_end
        omega
      · have hprev_Fi : p.getVert (i₀.1 - 1) ∈ G.innerFrontier C {p.getVert i₀.1} :=
          (SimpleGraph.mem_innerFrontier_iff).mpr
            ⟨hprev_C, Or.inr ⟨p.getVert i₀.1, rfl, hadj_step.symm⟩⟩
        have hprev_Fv : p.getVert (i₀.1 - 1) ∈ G.innerFrontier C {v} :=
          (hCalt (p.getVert i₀.1) hi₀_N v (hKC hv)) ▸ hprev_Fi
        rw [SimpleGraph.innerFrontier_singleton, Set.mem_inter_iff,
          SimpleGraph.mem_closedNeighborSet] at hprev_Fv
        rcases hprev_Fv.2 with hveq | hvw
        · exact (hKC hv).1 (Or.inl (hveq ▸ hprev_C))
        · have hadj_end : G.Adj (p.getVert (i₀.1 - 1)) (p.getVert p.length) := by
            rw [SimpleGraph.Walk.getVert_length]
            exact hvw.symm
          have hcons := (hp.adj_getVert_iff (by omega) le_rfl).mp hadj_end
          omega
    intro u v hu hv z hz
    rcases hu with huC | huK <;> rcases hv with hvC | hvK
    · exact Or.inl (hCDsat.isMonophonicConvex_left huC hvC hz)
    · exact hpart huC hvK hz
    · rw [SimpleGraph.monophonicInterval_comm] at hz
      exact hpart hvC huK hz
    · exact Or.inr (hKcli.isMonophonicConvex huK hvK hz)
  refine ⟨hhalf hdisj hlink hsat hKsub (fun u hu v hv ↦ (halt u hu v hv).1), ?_⟩
  have hKBA : K ⊆ G.externalNeighborSet (B ∪ A) := by rwa [Set.union_comm]
  refine hhalf hdisj.symm hlink.symm hsat.symm hKBA fun u hu v hv ↦ ?_
  rw [Set.union_comm] at hu hv
  exact (halt u hu v hv).2

/-- A vertex subset `S : Set V` is *cobipartite* in `G` if it can be partitioned into two
disjoint cliques `X` and `Y` (`Disjoint X Y`, `X ∪ Y = S`, `G.IsClique X`, `G.IsClique Y`). -/
def IsCobipartite {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ X Y : Set V, Disjoint X Y ∧ X ∪ Y = S ∧ G.IsClique X ∧ G.IsClique Y

/-- Definitional equality for `IsCobipartite`. -/
lemma isCobipartite_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsCobipartite G S =
      (∃ X Y : Set V, Disjoint X Y ∧ X ∪ Y = S ∧ G.IsClique X ∧ G.IsClique Y) := by
  rfl

/-- Characterization of `IsCobipartite`. -/
@[simp]
theorem isCobipartite_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsCobipartite G S ↔
      ∃ X Y : Set V, Disjoint X Y ∧ X ∪ Y = S ∧ G.IsClique X ∧ G.IsClique Y := by
  rfl

/-- A vertex subset `S : Set V` is cobipartite in `G` if and only if the complement of the
induced subgraph `(G.induce S)ᶜ` is bipartite. -/
theorem isCobipartite_iff_compl_isBipartite {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsCobipartite G S ↔ (G.induce S)ᶜ.IsBipartite := by
  constructor
  · rintro ⟨X, Y, hdisj, hXY, hX, hY⟩
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := Subtype.val ⁻¹' X) (t := Subtype.val ⁻¹' Y) ⟨?_, fun u v hadj ↦ ?_⟩
    · exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp hdisj hx hy
    · rw [SimpleGraph.compl_adj] at hadj
      have hne : u.1 ≠ v.1 := fun h ↦ hadj.1 (Subtype.ext h)
      have hnadj : ¬ G.Adj u.1 v.1 := hadj.2
      have huS : u.1 ∈ X ∪ Y := hXY ▸ u.2
      have hvS : v.1 ∈ X ∪ Y := hXY ▸ v.2
      rcases huS with huX | huY <;> rcases hvS with hvX | hvY
      · exact (hnadj (hX huX hvX hne)).elim
      · exact Or.inl ⟨huX, hvY⟩
      · exact Or.inr ⟨huY, hvX⟩
      · exact (hnadj (hY huY hvY hne)).elim
  · intro hbip
    obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
    let X : Set V := {v : V | ∃ hv : v ∈ S, ⟨v, hv⟩ ∉ t}
    let Y : Set V := {v : V | ∃ hv : v ∈ S, ⟨v, hv⟩ ∈ t}
    refine ⟨X, Y, ?_, ?_, ?_, ?_⟩
    · exact Set.disjoint_left.mpr fun _ ⟨_, hx⟩ ⟨_, hy⟩ ↦ hx hy
    · ext v
      constructor
      · rintro (⟨hv, -⟩ | ⟨hv, -⟩) <;> exact hv
      · intro hv
        by_cases hvt : (⟨v, hv⟩ : S) ∈ t
        · exact Or.inr ⟨hv, hvt⟩
        · exact Or.inl ⟨hv, hvt⟩
    · rintro u ⟨huS, hut⟩ v ⟨hvS, hvt⟩ huv
      by_contra hnadj
      have hadj : (G.induce S)ᶜ.Adj ⟨u, huS⟩ ⟨v, hvS⟩ :=
        (SimpleGraph.compl_adj _ _ _).mpr ⟨fun h ↦ huv (congrArg Subtype.val h), hnadj⟩
      rcases hst.mem_of_adj hadj with ⟨-, h⟩ | ⟨h, -⟩
      · exact hvt h
      · exact hut h
    · rintro u ⟨huS, hut⟩ v ⟨hvS, hvt⟩ huv
      by_contra hnadj
      have hadj : (G.induce S)ᶜ.Adj ⟨u, huS⟩ ⟨v, hvS⟩ :=
        (SimpleGraph.compl_adj _ _ _).mpr ⟨fun h ↦ huv (congrArg Subtype.val h), hnadj⟩
      rcases hst.mem_of_adj hadj with ⟨hus, -⟩ | ⟨-, hvs⟩
      · exact Set.disjoint_left.mp hst.disjoint hus hut
      · exact Set.disjoint_left.mp hst.disjoint hvs hvt

/-- Lemma 9: for connected `G` and disjoint, linked, saturated `(A, B)`, if
`(A ∪ B)ᶜ = G.externalNeighborSet (A ∪ B)`, then `A` and `B` are monophonic half-space
separable in `G` if and only if `G.externalNeighborSet (A ∪ B)` is cobipartite in `G`. -/
theorem lem_intermediate_cobip {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hcov : (A ∪ B)ᶜ = G.externalNeighborSet (A ∪ B)) :
    G.AreMonophonicHalfSpaceSeparable A B ↔ IsCobipartite G (G.externalNeighborSet (A ∪ B)) := by
  constructor
  · intro hsep
    rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff] at hsep
    obtain ⟨H, hH1, hH2, hAH, hBH⟩ := hsep
    have hH : G.IsMonophonicHalfSpace H :=
      (SimpleGraph.isMonophonicHalfSpace_iff G).mpr ⟨hH1, hH2⟩
    let X : Set V := H ∩ G.externalNeighborSet (A ∪ B)
    let Y : Set V := Hᶜ ∩ G.externalNeighborSet (A ∪ B)
    refine ⟨X, Y,
      disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left, ?_, ?_, ?_⟩
    · ext v
      by_cases hv : v ∈ H <;> simp [X, Y, hv]
    · intro u hu v hv huv
      by_contra hnadj
      have hmfs : ({u, v} : Set V) ∈ mfs G A B :=
        (pair_mem_mfs_iff hG hdisj hlink hsat hu.2.1 hv.2.1).mpr
          ⟨huv, fun h ↦ hnadj (h ⟨G.subset_monophonicHull _ (Set.mem_insert u {v}), hu.2⟩
            ⟨G.subset_monophonicHull _ (Set.mem_insert_of_mem u rfl), hv.2⟩ huv)⟩
      obtain ⟨-, ⟨z, hzuv, hzHc⟩⟩ := mfs_disjoint_halfSpace hH hAH hBH hmfs
      rcases hzuv with rfl | rfl
      · exact hzHc hu.1
      · exact hzHc hv.1
    · intro u hu v hv huv
      by_contra hnadj
      have hmfs : ({u, v} : Set V) ∈ mfs G A B :=
        (pair_mem_mfs_iff hG hdisj hlink hsat hu.2.1 hv.2.1).mpr
          ⟨huv, fun h ↦ hnadj (h ⟨G.subset_monophonicHull _ (Set.mem_insert u {v}), hu.2⟩
            ⟨G.subset_monophonicHull _ (Set.mem_insert_of_mem u rfl), hv.2⟩ huv)⟩
      obtain ⟨⟨z, hzuv, hzH⟩, -⟩ := mfs_disjoint_halfSpace hH hAH hBH hmfs
      rcases hzuv with rfl | rfl
      · exact hu.1 hzH
      · exact hv.1 hzH
  · rintro ⟨X, Y, hXYdisj, hXY, hXcli, hYcli⟩
    by_cases hcli : G.IsClique (G.externalNeighborSet (A ∪ B))
    · exact areMonophonicHalfSpaceSeparable_of_isClique_externalNeighborSet
        hG hdisj hlink hsat hcli
    · have hXsub : X ⊆ G.externalNeighborSet (A ∪ B) := hXY ▸ Set.subset_union_left
      have hYsub : Y ⊆ G.externalNeighborSet (A ∪ B) := hXY ▸ Set.subset_union_right
      have hconvX := (lem_convex_clique_one hG hdisj hlink hsat hcli hXsub hXcli).1
      have hconvY := (lem_convex_clique_one hG hdisj hlink hsat hcli hYsub hYcli).2
      have hcompl : (A ∪ X)ᶜ = B ∪ Y := by
        ext v
        simp only [Set.mem_compl_iff, Set.mem_union]
        constructor
        · intro hvAX
          by_cases hvB : v ∈ B
          · exact Or.inl hvB
          · have hvN : v ∈ G.externalNeighborSet (A ∪ B) := by
              rw [← hcov]
              exact fun h ↦ h.elim (fun hA ↦ hvAX (Or.inl hA)) hvB
            rw [← hXY] at hvN
            exact Or.inr (hvN.elim (fun hX ↦ (hvAX (Or.inr hX)).elim) id)
        · rintro (hvB | hvY) (hvA | hvX)
          · exact Set.disjoint_left.mp hdisj hvA hvB
          · exact (hXsub hvX).1 (Or.inr hvB)
          · exact (hYsub hvY).1 (Or.inl hvA)
          · exact Set.disjoint_left.mp hXYdisj hvX hvY
      refine (SimpleGraph.areMonophonicHalfSpaceSeparable_iff G).mpr
        ⟨A ∪ X, hconvX, hcompl ▸ hconvY, Set.subset_union_left, ?_⟩
      rw [hcompl]
      exact Set.subset_union_left

end ConvexCliqueAndCobipartite

end Papers.arxiv_2404_17564
