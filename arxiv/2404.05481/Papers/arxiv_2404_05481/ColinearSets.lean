/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Tian, Sandi Klavžar, "General position
   sets, colinear sets, and Sierpiński product graphs", arXiv:2404.05481,
   https://arxiv.org/abs/2404.05481, DOI: https://doi.org/10.1007/s00026-024-00732-z. Original
   paper copyright (c) 2024 Jing Tian, Sandi Klavžar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GeneralPosition.ComponentPartition
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Vertex-Colinear Sets, Extremal Colinear Invariants, Trees, and Bridges

This module formalizes Section 3 of Jing Tian and Sandi Klavžar, *General position sets, colinear
sets, and Sierpiński product graphs* (`arXiv:2404.05481`; *Ann. Combin.* 29 (2025), 837–852),
introducing `u`-colinear sets and their extremal invariants in simple graphs and establishing exact
formulas on trees, sharp two-sided bounds against the general position number, and bridge
decomposition bounds and identities.

## Main declarations

All declarations live in `namespace Papers.arxiv_2404_05481`:

- **Vertex-colinear sets and extremal colinear numbers**:
  `IsColinearSet`, `isColinearSet_def`, `isColinearSet_iff`, `isColinearSet_empty`,
  `isColinearSet_singleton_iff`, `IsColinearSet.subset`, `IsColinearSet.isGeneralPositionSet`,
  `IsColinearSet.notMem`, `IsColinearSet.notMem_geodesicInterval`, `iso_isColinearSet_image_iff`,
  `connected_isColinearSet_iff_dist`, `colinearNum`, `colinearNum_def`,
  `exists_finset_isColinearSet_card_eq`, `IsColinearSet.card_le_colinearNum`,
  `IsColinearSet.ncard_le_colinearNum`, `colinearNum_le_generalPositionNumber`,
  `one_le_colinearNum`, `iso_colinearNum_eq`, `minColinearNum`, `minColinearNum_def`,
  `maxColinearNum`, `maxColinearNum_def`, `exists_minColinearNum`, `exists_maxColinearNum`,
  `minColinearNum_le_colinearNum`, `colinearNum_le_maxColinearNum`,
  `minColinearNum_le_maxColinearNum`, `maxColinearNum_le_generalPositionNumber`,
  `one_le_minColinearNum`, `iso_minColinearNum_eq`, `iso_maxColinearNum_eq`.
- **Colinear numbers of trees**:
  `isTree_colinearNum_eq_of_mem_leaves`, `isTree_colinearNum_eq_of_notMem_leaves`,
  `isTree_colinearNum_eq`, `isTree_minColinearNum_eq`, `isTree_maxColinearNum_eq`.
- **Inequality chain relating colinear numbers and the general position number**:
  `connected_generalPositionNumber_le_two_mul_minColinearNum`, `connected_colinearNum_ineq_chain`.
- **General position bounds and block-graph identities across bridges**:
  `connected_generalPositionNumber_ge_colinearNum_add_of_isBridge`,
  `isBlockGraph_generalPositionNumber_eq_colinearNum_add_of_isBridge`,
  `pathGraph_three_generalPositionNumber_ne_colinearNum_add_of_pendant_bridge`.

## Paper correspondence

This module formalizes Section 3 of Tian and Klavžar (2024):
- Section 3 (definitions): `IsColinearSet`, `colinearNum` ($\xi_G(u)$), `minColinearNum`
  ($\xi^-(G)$), `maxColinearNum` ($\xi(G)$), and basic structural properties.
- Proposition 3.1: `isTree_colinearNum_eq_of_mem_leaves`,
  `isTree_colinearNum_eq_of_notMem_leaves`, `isTree_colinearNum_eq`, `isTree_minColinearNum_eq`,
  `isTree_maxColinearNum_eq`.
- Theorem 3.2: `connected_generalPositionNumber_le_two_mul_minColinearNum`,
  `connected_colinearNum_ineq_chain`.
- Proposition 3.3: `connected_generalPositionNumber_ge_colinearNum_add_of_isBridge`,
  `isBlockGraph_generalPositionNumber_eq_colinearNum_add_of_isBridge`,
  `pathGraph_three_generalPositionNumber_ne_colinearNum_add_of_pendant_bridge`.

## Remarks on bridge decomposition

For every bridge `s(u₁, u₂)` of a connected finite graph `G`, the lower bound
`colinearNum G₁ u₁ + colinearNum G₂ u₂ ≤ G.generalPositionNumber` holds unconditionally without any
degree lower bound on the endpoints
(`connected_generalPositionNumber_ge_colinearNum_add_of_isBridge`).
In a connected finite block graph `G`, equality holds whenever both endpoints satisfy
`2 ≤ G.degree u₁` and `2 ≤ G.degree u₂`
(`isBlockGraph_generalPositionNumber_eq_colinearNum_add_of_isBridge`). At a pendant bridge
(`G.degree u₁ = 1`), the leaf `u₁` is simplicial in `G` and lies in `S ∩ V(G₁) = {u₁}`, so
`S ∩ V(G₁)` is not a `u₁`-colinear set of `G₁` and equality fails, as witnessed on `pathGraph 3`
(`pathGraph_three_generalPositionNumber_ne_colinearNum_add_of_pendant_bridge`).
-/

@[expose] public section

namespace Papers.arxiv_2404_05481

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Vertex-colinear sets and extremal colinear invariants -/

section ColinearSets

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex subset `S ⊆ V` is a *`u`-colinear set* of `G` if `S` is a general position set,
`u ∉ S`, and no vertex `y ∈ S` lies in the geodesic interval `geodesicInterval G x u` for any
distinct vertex `x ∈ S`. -/
def IsColinearSet (G : SimpleGraph V) (u : V) (S : Set V) : Prop :=
  G.IsGeneralPositionSet S ∧ u ∉ S ∧
    ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → x ≠ y → y ∉ geodesicInterval G x u

theorem isColinearSet_def (G : SimpleGraph V) (u : V) (S : Set V) :
    IsColinearSet G u S =
      (G.IsGeneralPositionSet S ∧ u ∉ S ∧
        ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → x ≠ y → y ∉ geodesicInterval G x u) := rfl

-- `@[simp]` omitted so `isColinearSet_empty` stays in `simpNF`.
@[grind =]
theorem isColinearSet_iff {u : V} {S : Set V} :
    IsColinearSet G u S ↔
      G.IsGeneralPositionSet S ∧ u ∉ S ∧
        ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → x ≠ y → y ∉ geodesicInterval G x u := Iff.rfl

@[simp]
theorem isColinearSet_empty (G : SimpleGraph V) (u : V) : IsColinearSet G u ∅ :=
  ⟨G.isGeneralPositionSet_empty, Set.notMem_empty u, fun _ _ hx ↦ hx.elim⟩

/-- A singleton `{v}` is a `u`-colinear set in `G` if and only if `v ≠ u`. -/
theorem isColinearSet_singleton_iff {u v : V} : IsColinearSet G u {v} ↔ v ≠ u := by
  rw [isColinearSet_iff]
  refine ⟨fun h hvu ↦ h.2.1 (Set.mem_singleton_iff.mpr hvu.symm), fun hvu ↦
    ⟨G.isGeneralPositionSet_singleton v, fun huv ↦ hvu (Set.mem_singleton_iff.mp huv).symm,
      fun x y hx hy hxy ↦ ?_⟩⟩
  exact (hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim

/-- Vertex-colinear sets are downward closed under subset inclusion. -/
theorem IsColinearSet.subset {u : V} {S S' : Set V} (hsub : S' ⊆ S)
    (hS : IsColinearSet G u S) : IsColinearSet G u S' :=
  ⟨hS.1.subset hsub, fun hu ↦ hS.2.1 (hsub hu),
    fun _ _ hx hy hxy ↦ hS.2.2 (hsub hx) (hsub hy) hxy⟩

/-- Every `u`-colinear set is a general position set. -/
theorem IsColinearSet.isGeneralPositionSet {u : V} {S : Set V}
    (hS : IsColinearSet G u S) : G.IsGeneralPositionSet S := hS.1

/-- The reference vertex `u` never belongs to a `u`-colinear set. -/
theorem IsColinearSet.notMem {u : V} {S : Set V}
    (hS : IsColinearSet G u S) : u ∉ S := hS.2.1

/-- For any two distinct vertices `x, y` in a `u`-colinear set, `y` does not belong to
`geodesicInterval G x u`. -/
theorem IsColinearSet.notMem_geodesicInterval {u : V} {S : Set V}
    (hS : IsColinearSet G u S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    y ∉ geodesicInterval G x u :=
  hS.2.2 hx hy hxy

/-- Graph isomorphisms preserve and reflect vertex-colinear sets under direct image. -/
theorem iso_isColinearSet_image_iff (e : G ≃g H) {u : V} {S : Set V} :
    IsColinearSet H (e u) (e '' S) ↔ IsColinearSet G u S := by
  rw [isColinearSet_iff, isColinearSet_iff, e.isGeneralPositionSet_image_iff,
    e.injective.mem_set_image]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y hx hy hxy hyI ↦ ?_, ?_⟩
  · refine h (Set.mem_image_of_mem e hx) (Set.mem_image_of_mem e hy) (e.injective.ne hxy) ?_
    rw [PaperLib.SimpleGraph.Iso.geodesicInterval e]
    exact Set.mem_image_of_mem e hyI
  · rintro h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxy hyI
    rw [PaperLib.SimpleGraph.Iso.geodesicInterval e, e.injective.mem_set_image] at hyI
    exact h hx hy (fun hEq ↦ hxy (congrArg e hEq)) hyI

/-- In a connected graph, `u`-colinearity is equivalently expressed via finite graph distances
`G.dist x y + G.dist y u ≠ G.dist x u` for distinct `x, y ∈ S`. -/
theorem connected_isColinearSet_iff_dist (hG : G.Connected) {u : V} {S : Set V} :
    IsColinearSet G u S ↔
      G.IsGeneralPositionSet S ∧ u ∉ S ∧
        ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → x ≠ y → G.dist x y + G.dist y u ≠ G.dist x u := by
  rw [isColinearSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x y ↦ forall₃_congr fun _ _ _ ↦ ?_
  rw [mem_geodesicInterval_iff_dist]
  simp [hG x y, hG y u]

private lemma isColinearSet_of_forall_isSimplicial {u : V} {S : Set V}
    (hu : u ∉ S) (hsimp : ∀ v ∈ S, G.IsSimplicial v) : IsColinearSet G u S := by
  refine ⟨(isGeneralPositionSet_isSimplicial G).subset (fun v hv ↦ hsimp v hv), hu,
    fun x y hx hy hxy hyI ↦ ?_⟩
  have hxu : x ≠ u := fun h ↦ hu (h ▸ hx)
  have hyu : y ≠ u := fun h ↦ hu (h ▸ hy)
  exact (hsimp y hy).not_isGeodesicBetween x u
    (isGeodesicBetween_iff_mem_geodesicInterval.mpr ⟨hxu, hyI, by simp [hxy.symm, hyu]⟩)

/-- The *`u`-colinear number* `colinearNum G u` is the maximum cardinality of a finite `u`-colinear
set in `G` (taking `0` if unbounded on an infinite vertex type). -/
noncomputable def colinearNum (G : SimpleGraph V) (u : V) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, IsColinearSet G u (S : Set V) ∧ S.card = k}

theorem colinearNum_def (G : SimpleGraph V) (u : V) :
    colinearNum G u =
      sSup {k : ℕ | ∃ S : Finset V, IsColinearSet G u (S : Set V) ∧ S.card = k} := rfl

private lemma colinearNum_set_bddAbove [Finite V] (G : SimpleGraph V) (u : V) :
    BddAbove {k : ℕ | ∃ S : Finset V, IsColinearSet G u (S : Set V) ∧ S.card = k} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨S, _, hc⟩ ↦ hc ▸ Finset.card_le_univ S⟩

/-- Every vertex `u` of a finite graph possesses a `u`-colinear finset achieving
`colinearNum G u`. -/
theorem exists_finset_isColinearSet_card_eq [Finite V] (G : SimpleGraph V) (u : V) :
    ∃ S : Finset V, IsColinearSet G u (S : Set V) ∧ S.card = colinearNum G u :=
  Nat.sSup_mem
    (s := {k : ℕ | ∃ S : Finset V, IsColinearSet G u (S : Set V) ∧ S.card = k})
    ⟨0, ∅, by simp, rfl⟩ (colinearNum_set_bddAbove G u)

/-- The cardinality of any `u`-colinear finset in a finite graph is at most `colinearNum G u`. -/
theorem IsColinearSet.card_le_colinearNum [Finite V] {u : V} {S : Finset V}
    (hS : IsColinearSet G u (S : Set V)) : S.card ≤ colinearNum G u :=
  le_csSup (colinearNum_set_bddAbove G u) ⟨S, hS, rfl⟩

/-- The cardinality of any `u`-colinear set in a finite graph is at most `colinearNum G u`. -/
theorem IsColinearSet.ncard_le_colinearNum [Finite V] {u : V} {S : Set V}
    (hS : IsColinearSet G u S) : S.ncard ≤ colinearNum G u := by
  obtain ⟨F, rfl⟩ := (Set.toFinite S).exists_finset_coe
  rw [Set.ncard_coe_finset]; exact hS.card_le_colinearNum

/-- At every vertex `u` of a finite graph `G`, the `u`-colinear number is at most
`G.generalPositionNumber`. -/
theorem colinearNum_le_generalPositionNumber [Finite V] (G : SimpleGraph V) (u : V) :
    colinearNum G u ≤ G.generalPositionNumber := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_isColinearSet_card_eq G u
  exact hcard ▸ hS.isGeneralPositionSet.card_le_generalPositionNumber

/-- Every vertex of a finite graph on at least two vertices has colinear number at least `1`. -/
theorem one_le_colinearNum [Finite V] [Nontrivial V] (G : SimpleGraph V) (u : V) :
    1 ≤ colinearNum G u := by
  obtain ⟨v, hvu⟩ := exists_ne u
  have hS : IsColinearSet G u (({v} : Finset V) : Set V) := by
    simpa using isColinearSet_singleton_iff.mpr hvu
  simpa using hS.card_le_colinearNum

/-- Graph isomorphisms preserve vertex colinear numbers. -/
theorem iso_colinearNum_eq (e : G ≃g H) (u : V) : colinearNum G u = colinearNum H (e u) := by
  classical
  have hset :
      {k : ℕ | ∃ S : Finset V, IsColinearSet G u (S : Set V) ∧ S.card = k} =
        {k : ℕ | ∃ T : Finset W, IsColinearSet H (e u) (T : Set W) ∧ T.card = k} := by
    ext k
    refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simp [hc]⟩,
      fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simp [hc]⟩⟩
    · have hcol : IsColinearSet H (e u) (e '' (S : Set V)) :=
        (iso_isColinearSet_image_iff e).mpr hS
      simpa [Finset.coe_map] using hcol
    · have hcol : IsColinearSet G (e.symm (e u)) (e.symm '' (T : Set W)) :=
        (iso_isColinearSet_image_iff e.symm).mpr hT
      simpa [Finset.coe_map] using hcol
  rw [colinearNum_def, colinearNum_def, hset]

/-- The *minimum colinear number* `minColinearNum G` ($\xi^-(G)$) is the minimum of
`colinearNum G u` over all vertices `u : V`. -/
noncomputable def minColinearNum (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (colinearNum G))

/-- The *maximum colinear number* `maxColinearNum G` ($\xi(G)$) is the supremum of
`colinearNum G u` over all vertices `u : V`. -/
noncomputable def maxColinearNum (G : SimpleGraph V) : ℕ :=
  sSup (Set.range (colinearNum G))

theorem minColinearNum_def (G : SimpleGraph V) :
    minColinearNum G = sInf (Set.range (colinearNum G)) := rfl

theorem maxColinearNum_def (G : SimpleGraph V) :
    maxColinearNum G = sSup (Set.range (colinearNum G)) := rfl

private lemma range_colinearNum_bddAbove [Finite V] (G : SimpleGraph V) :
    BddAbove (Set.range (colinearNum G)) :=
  ⟨G.generalPositionNumber, by
    rintro _ ⟨u, rfl⟩; exact colinearNum_le_generalPositionNumber G u⟩

/-- Every nonempty graph possesses a vertex achieving `minColinearNum G`. -/
theorem exists_minColinearNum [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V, colinearNum G u = minColinearNum G :=
  Nat.sInf_mem (Set.range_nonempty (colinearNum G))

/-- Every nonempty finite graph possesses a vertex achieving `maxColinearNum G`. -/
theorem exists_maxColinearNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V, colinearNum G u = maxColinearNum G :=
  Nat.sSup_mem (Set.range_nonempty (colinearNum G)) (range_colinearNum_bddAbove G)

/-- The minimum colinear number is a lower bound on `colinearNum G u` at every vertex `u`. -/
theorem minColinearNum_le_colinearNum (G : SimpleGraph V) (u : V) :
    minColinearNum G ≤ colinearNum G u :=
  csInf_le (OrderBot.bddBelow _) ⟨u, rfl⟩

/-- On a finite graph, `colinearNum G u` is bounded above by `maxColinearNum G` at every vertex
`u`. -/
theorem colinearNum_le_maxColinearNum [Finite V] (G : SimpleGraph V) (u : V) :
    colinearNum G u ≤ maxColinearNum G :=
  le_csSup (range_colinearNum_bddAbove G) ⟨u, rfl⟩

/-- On any nonempty finite graph, `minColinearNum G ≤ maxColinearNum G`. -/
theorem minColinearNum_le_maxColinearNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    minColinearNum G ≤ maxColinearNum G := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact (minColinearNum_le_colinearNum G u).trans (colinearNum_le_maxColinearNum G u)

/-- On any finite graph, the maximum colinear number is at most the general position number. -/
theorem maxColinearNum_le_generalPositionNumber [Finite V] (G : SimpleGraph V) :
    maxColinearNum G ≤ G.generalPositionNumber := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [maxColinearNum_def, Set.range_eq_empty, csSup_empty, bot_eq_zero]
    exact Nat.zero_le _
  · exact csSup_le (Set.range_nonempty (colinearNum G))
      (by rintro _ ⟨u, rfl⟩; exact colinearNum_le_generalPositionNumber G u)

/-- Every finite graph on at least two vertices has minimum colinear number at least `1`. -/
theorem one_le_minColinearNum [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ minColinearNum G :=
  le_csInf (Set.range_nonempty (colinearNum G))
    (by rintro _ ⟨u, rfl⟩; exact one_le_colinearNum G u)

/-- Graph isomorphisms preserve the minimum colinear number. -/
theorem iso_minColinearNum_eq (e : G ≃g H) : minColinearNum G = minColinearNum H := by
  have hrange : Set.range (colinearNum G) = Set.range (colinearNum H) := by
    ext k
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (iso_colinearNum_eq e u).symm.trans hu⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.symm w, (iso_colinearNum_eq e.symm w).symm.trans (by simpa using hw)⟩⟩
  rw [minColinearNum_def, minColinearNum_def, hrange]

/-- Graph isomorphisms preserve the maximum colinear number. -/
theorem iso_maxColinearNum_eq (e : G ≃g H) : maxColinearNum G = maxColinearNum H := by
  have hrange : Set.range (colinearNum G) = Set.range (colinearNum H) := by
    ext k
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (iso_colinearNum_eq e u).symm.trans hu⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.symm w, (iso_colinearNum_eq e.symm w).symm.trans (by simpa using hw)⟩⟩
  rw [maxColinearNum_def, maxColinearNum_def, hrange]

end ColinearSets

/-! ### 2. Colinear numbers of finite trees -/

section Trees

variable {V : Type*} {T : SimpleGraph V}

private lemma exists_mem_ne_of_one_lt_card {α : Type*} {s : Finset α} (hs : 1 < s.card) (z : α) :
    ∃ x ∈ s, x ≠ z := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hs
  by_cases haz : a = z
  · exact ⟨b, hb, haz ▸ hab.symm⟩
  · exact ⟨a, ha, haz⟩

private lemma isTree_isColinearSet_leaves_of_notMem [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {u : V} (hu : u ∉ T.leaves) :
    IsColinearSet T u (T.leaves : Set V) :=
  isColinearSet_of_forall_isSimplicial (by simpa using hu) fun _ hv ↦
    hT.isSimplicial_iff_degree_le_one.mpr ((mem_leaves_iff.mp hv).le)

private lemma isTree_notMem_support_neighbor_of_colinear
    (hT : T.IsTree) {u u' : V} (huniq : ∀ w : V, T.Adj u w → w = u')
    {S : Finset V} (hS : IsColinearSet T u (S : Set V)) (hcardS : 2 ≤ S.card) :
    u' ∉ S := by
  intro hu'S
  obtain ⟨x, hxS, hxu'⟩ := exists_mem_ne_of_one_lt_card hcardS u'
  have hxu : x ≠ u := fun h ↦ hS.notMem (h ▸ hxS)
  obtain ⟨p, hp_len⟩ := (hT.connected x u).exists_walk_length_eq_dist
  have hu'p : u' ∈ p.support := by
    have haux : ∀ (r : T.Walk u x), u ≠ x → u' ∈ r.support
      | .nil, hne => (hne rfl).elim
      | .cons hadj q, _ => by
        have hw : _ = u' := huniq _ hadj
        rw [← hw, Walk.support_cons]
        exact List.mem_cons_of_mem u (Walk.start_mem_support q)
    have hmem := haux p.reverse hxu.symm
    rwa [Walk.support_reverse, List.mem_reverse] at hmem
  exact hS.notMem_geodesicInterval hxS hu'S hxu'
    (mem_geodesicInterval_iff_exists_walk_length_eq_dist.mpr ⟨p, hp_len, hu'p⟩)

private lemma isTree_colinearNum_le_leaves_sub_one_aux.{v} :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ {V : Type v} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj],
        T.IsTree → Fintype.card V = n → ∀ {u : V}, u ∈ T.leaves →
          colinearNum T u ≤ T.leaves.card - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h3n V _ T _ hT hcard u hu
    classical
    obtain ⟨S, hS, hScard⟩ := exists_finset_isColinearSet_card_eq T u
    rw [← hScard]
    by_cases hS2 : S.card ≤ 1
    · have h2 : 2 ≤ T.leaves.card := hT.two_le_card_leaves (by omega)
      omega
    · rw [not_le] at hS2
      obtain ⟨u', hadj_uu', huniq_u⟩ :=
        degree_eq_one_iff_existsUnique_adj.mp (mem_leaves_iff.mp hu)
      dsimp only at hadj_uu' huniq_u
      have hu'u : u' ≠ u := hadj_uu'.ne.symm
      have hu'S : u' ∉ S := isTree_notMem_support_neighbor_of_colinear hT huniq_u hS hS2
      have hcut : T.IsBridgeCut ({u}ᶜ : Set V) u' u :=
        ⟨hadj_uu'.symm, hu'u, not_not.mpr rfl, fun a b hab _ hb ↦ by
          have hbu : b = u := not_not.mp hb
          exact ⟨huniq_u a (hbu ▸ hab.symm), hbu⟩⟩
      have hbr : T.IsBridge s(u', u) := hcut.isBridge
      have hreach : T.bridgeReachSet u' u = ({u}ᶜ : Set V) := hcut.bridgeReachSet_eq hT.connected
      let U : Set V := T.bridgeReachSet u' u
      have hmemU : ∀ x : V, x ∈ U ↔ x ≠ u := fun x ↦ by
        change x ∈ T.bridgeReachSet u' u ↔ x ≠ u
        rw [hreach]
        rfl
      let T' : SimpleGraph U := T.induce U
      have hconn' : T'.Connected := T.connected_induce_bridgeReachSet u' u
      have hT' : T'.IsTree := ⟨hconn', hT.isAcyclic.induce U⟩
      have hcardU : Fintype.card U = n - 1 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter (· ∈ U)) = Finset.univ.erase u := by
          ext x; simp [hmemU]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
      let S' : Finset U := S.subtype (· ∈ U)
      have hS'_card : S'.card = S.card := by
        rw [Finset.card_subtype]
        exact congrArg Finset.card (Finset.filter_true_of_mem fun x hx ↦
          (hmemU x).mpr (fun h ↦ hS.notMem (h ▸ hx)))
      have hS'_gp : T'.IsGeneralPositionSet (S' : Set U) := by
        rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
        intro a b c ha hb hc hbet
        have hbetT : IsGeodesicBetween T a.1 b.1 c.1 := by
          rw [isGeodesicBetween_def] at hbet ⊢
          refine ⟨Subtype.val_injective.ne hbet.1, Subtype.val_injective.ne hbet.2.1,
            Subtype.val_injective.ne hbet.2.2.1, hT.connected a.1 c.1, ?_⟩
          rw [← hbr.edist_induce_bridgeReachSet a b, ← hbr.edist_induce_bridgeReachSet b c,
            ← hbr.edist_induce_bridgeReachSet a c]
          exact hbet.2.2.2.2
        exact isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hS.isGeneralPositionSet
          (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb) (Finset.mem_subtype.mp hc) hbetT
      let u'₀ : U := ⟨u', T.self_mem_bridgeReachSet u' u⟩
      have hdeg_ne : ∀ x : U, x.1 ≠ u' → T'.degree x = T.degree x.1 := fun x hx ↦ by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_)
        · rw [mem_neighborFinset] at hy ⊢; exact induce_adj.mp hy
        · rw [mem_neighborFinset] at hz
          have hzu : z ≠ u := fun h ↦ hx (huniq_u x.1 (h ▸ hz).symm)
          exact ⟨⟨z, (hmemU z).mpr hzu⟩, (mem_neighborFinset T' x _).mpr hz, rfl⟩
      have hdeg_u' : T'.degree u'₀ + 1 = T.degree u' := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have hcard_eq : (T'.neighborFinset u'₀).card = ((T.neighborFinset u').erase u).card := by
          refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_)
          · rw [Finset.mem_erase, mem_neighborFinset]
            rw [mem_neighborFinset] at hy
            exact ⟨(hmemU y.1).mp y.2, induce_adj.mp hy⟩
          · rw [Finset.mem_erase, mem_neighborFinset] at hz
            exact ⟨⟨z, (hmemU z).mpr hz.1⟩, (mem_neighborFinset T' u'₀ _).mpr hz.2, rfl⟩
        rw [hcard_eq, Finset.card_erase_add_one ((mem_neighborFinset T u' u).mpr hadj_uu'.symm)]
      have hdeg_u'0_ge : 1 ≤ T'.degree u'₀ := hT'.one_le_degree (by omega) u'₀
      by_cases hdeg3 : 3 ≤ T.degree u'
      · have hu'₀_not_leaf : u'₀ ∉ T'.leaves := by
          rw [mem_leaves_iff]; omega
        have hmap_sub :
            T'.leaves.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ T.leaves.erase u := by
          intro x hx
          rw [Finset.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          have hy_ne : y ≠ u'₀ := fun h ↦ hu'₀_not_leaf (h ▸ hy)
          have hy_val_ne : y.1 ≠ u' := fun h ↦ hy_ne (Subtype.ext h)
          rw [Finset.mem_erase, mem_leaves_iff]
          refine ⟨(hmemU y.1).mp y.2, ?_⟩
          change T.degree y.1 = 1
          rw [← hdeg_ne y hy_val_ne]
          exact mem_leaves_iff.mp hy
        have hgp' := hS'_gp.card_le_generalPositionNumber
        rw [hT'.generalPositionNumber_eq_card_leaves (by omega)] at hgp'
        calc S.card = S'.card := hS'_card.symm
          _ ≤ T'.leaves.card := hgp'
          _ = (T'.leaves.map ⟨Subtype.val, Subtype.val_injective⟩).card :=
            (Finset.card_map _).symm
          _ ≤ (T.leaves.erase u).card := Finset.card_le_card hmap_sub
          _ = T.leaves.card - 1 := Finset.card_erase_of_mem hu
      · have hu'₀_leaf : u'₀ ∈ T'.leaves := by
          rw [mem_leaves_iff]; omega
        have hmap_sub :
            (T'.leaves.erase u'₀).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ T.leaves.erase u := by
          intro x hx
          rw [Finset.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          rw [Finset.mem_erase] at hy
          have hy_val_ne : y.1 ≠ u' := fun h ↦ hy.1 (Subtype.ext h)
          rw [Finset.mem_erase, mem_leaves_iff]
          refine ⟨(hmemU y.1).mp y.2, ?_⟩
          change T.degree y.1 = 1
          rw [← hdeg_ne y hy_val_ne]
          exact mem_leaves_iff.mp hy.2
        have hleaves_le : T'.leaves.card - 1 ≤ T.leaves.card - 1 := by
          calc T'.leaves.card - 1 = (T'.leaves.erase u'₀).card :=
                (Finset.card_erase_of_mem hu'₀_leaf).symm
            _ = ((T'.leaves.erase u'₀).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
                (Finset.card_map _).symm
            _ ≤ (T.leaves.erase u).card := Finset.card_le_card hmap_sub
            _ = T.leaves.card - 1 := Finset.card_erase_of_mem hu
        have hu'₀S' : u'₀ ∉ S' := fun h ↦ hu'S (Finset.mem_subtype.mp h)
        have hS'_col : IsColinearSet T' u'₀ (S' : Set U) := by
          refine ⟨hS'_gp, hu'₀S', fun x y hx hy hxy hyI ↦ ?_⟩
          have hd' : T'.dist x y + T'.dist y u'₀ = T'.dist x u'₀ :=
            (mem_geodesicInterval_iff_dist.mp hyI).2.2
          rw [hbr.dist_induce_bridgeReachSet x y, hbr.dist_induce_bridgeReachSet y u'₀,
            hbr.dist_induce_bridgeReachSet x u'₀] at hd'
          dsimp only [u'₀] at hd'
          have hd_yu := hT.connected.dist_eq_add_one_add_of_isBridge hbr
            y.2 (T.self_mem_bridgeReachSet u u')
          have hd_xu := hT.connected.dist_eq_add_one_add_of_isBridge hbr
            x.2 (T.self_mem_bridgeReachSet u u')
          rw [SimpleGraph.dist_self, add_zero] at hd_yu hd_xu
          exact hS.notMem_geodesicInterval (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
            (Subtype.val_injective.ne hxy)
            (mem_geodesicInterval_iff_dist.mpr
              ⟨hT.connected x.1 y.1, hT.connected y.1 u, by omega⟩)
        by_cases hn4 : 4 ≤ n
        · have hih := ih (n - 1) (by omega) (by omega) hT' hcardU hu'₀_leaf
          exact hS'_card.symm.trans_le (hS'_col.card_le_colinearNum.trans (hih.trans hleaves_le))
        · have hsub_erase : S' ⊆ Finset.univ.erase u'₀ := fun x hx ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hu'₀S' (h ▸ hx), Finset.mem_univ x⟩
          have hS'_le1 : S'.card ≤ 1 := by
            have hle := Finset.card_le_card hsub_erase
            rw [Finset.card_erase_of_mem (Finset.mem_univ u'₀), Finset.card_univ, hcardU] at hle
            omega
          have h2 : 2 ≤ T.leaves.card := hT.two_le_card_leaves (by omega)
          omega

/-- If `u` is a leaf of a finite tree `T` on at least `3` vertices, then
`colinearNum T u = T.leaves.card - 1`. -/
theorem isTree_colinearNum_eq_of_mem_leaves [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {u : V} (hu : u ∈ T.leaves) :
    colinearNum T u = T.leaves.card - 1 := by
  classical
  refine le_antisymm
    (isTree_colinearNum_le_leaves_sub_one_aux (Fintype.card V) hcard hT rfl hu) ?_
  have hcol : IsColinearSet T u ((T.leaves.erase u : Finset V) : Set V) :=
    isColinearSet_of_forall_isSimplicial (by simp) fun v hv ↦ by
      rw [Finset.mem_coe, Finset.mem_erase] at hv
      exact hT.isSimplicial_iff_degree_le_one.mpr ((mem_leaves_iff.mp hv.2).le)
  simpa [Finset.card_erase_of_mem hu] using hcol.card_le_colinearNum

/-- If `u` is not a leaf of a finite tree `T` on at least `3` vertices, then
`colinearNum T u = T.leaves.card`. -/
theorem isTree_colinearNum_eq_of_notMem_leaves [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {u : V} (hu : u ∉ T.leaves) :
    colinearNum T u = T.leaves.card :=
  le_antisymm
    ((colinearNum_le_generalPositionNumber T u).trans_eq
      (hT.generalPositionNumber_eq_card_leaves (by omega)))
    (isTree_isColinearSet_leaves_of_notMem hT hu).card_le_colinearNum

/-- Formula for the vertex colinear number on a finite tree of order at least `3`:
`T.leaves.card - 1` at leaves and `T.leaves.card` at internal vertices. -/
theorem isTree_colinearNum_eq [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) (u : V) [Decidable (u ∈ T.leaves)] :
    colinearNum T u = if u ∈ T.leaves then T.leaves.card - 1 else T.leaves.card := by
  split_ifs with hu
  · exact isTree_colinearNum_eq_of_mem_leaves hT hcard hu
  · exact isTree_colinearNum_eq_of_notMem_leaves hT hcard hu

/-- The minimum colinear number of a finite tree on at least `3` vertices equals
`T.leaves.card - 1`. -/
theorem isTree_minColinearNum_eq [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    minColinearNum T = T.leaves.card - 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hleaves_ne : T.leaves.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hT.two_le_card_leaves (by omega)))
  obtain ⟨u₀, hu₀⟩ := hleaves_ne
  refine le_antisymm ?_ ?_
  · exact (minColinearNum_le_colinearNum T u₀).trans_eq
      (isTree_colinearNum_eq_of_mem_leaves hT hcard hu₀)
  · refine le_csInf (Set.range_nonempty (colinearNum T)) ?_
    rintro _ ⟨u, rfl⟩
    by_cases hu : u ∈ T.leaves
    · exact (isTree_colinearNum_eq_of_mem_leaves hT hcard hu).symm.le
    · rw [isTree_colinearNum_eq_of_notMem_leaves hT hcard hu]
      exact Nat.sub_le _ _

/-- The maximum colinear number of a finite tree on at least `3` vertices equals `T.leaves.card`. -/
theorem isTree_maxColinearNum_eq [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    maxColinearNum T = T.leaves.card := by
  refine le_antisymm
    ((maxColinearNum_le_generalPositionNumber T).trans_eq
      (hT.generalPositionNumber_eq_card_leaves (by omega))) ?_
  have hex : ∃ w : V, w ∉ T.leaves := by
    by_contra! hall
    have hsum := T.sum_degrees_eq_twice_card_edges
    have hed := hT.card_edgeFinset
    have hdeg1 : ∀ v : V, T.degree v = 1 := fun v ↦ mem_leaves_iff.mp (hall v)
    simp only [hdeg1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨w, hw⟩ := hex
  exact (isTree_colinearNum_eq_of_notMem_leaves hT hcard hw) ▸ colinearNum_le_maxColinearNum T w

end Trees

/-! ### 3. Two-sided bounds between colinear numbers and the general position number -/

section Bounds

variable {V : Type*} {G : SimpleGraph V}

/-- In any connected finite graph on at least two vertices,
`G.generalPositionNumber ≤ 2 * minColinearNum G`. -/
theorem connected_generalPositionNumber_le_two_mul_minColinearNum [Finite V] [Nontrivial V]
    (hconn : G.Connected) : G.generalPositionNumber ≤ 2 * minColinearNum G := by
  classical
  obtain ⟨u, hu_min⟩ := exists_minColinearNum G
  obtain ⟨X, hX, hX_card⟩ := G.exists_finset_isGeneralPositionSet_card_eq
  by_cases huX : u ∈ X
  · have hcol : IsColinearSet G u ((X.erase u : Finset V) : Set V) := by
      refine ⟨hX.subset (by simp [Finset.coe_erase]), by simp, fun x y hx hy hxy hyI ↦ ?_⟩
      rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hx hy
      exact isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX hx.1 hy.1 huX
        (isGeodesicBetween_iff_mem_geodesicInterval.mpr ⟨hx.2, hyI, by simp [hxy.symm, hy.2]⟩)
    have hle := hcol.card_le_colinearNum
    have herase : (X.erase u).card + 1 = G.generalPositionNumber :=
      (Finset.card_erase_add_one huX).trans hX_card
    have h1 : 1 ≤ minColinearNum G := one_le_minColinearNum G
    omega
  · let X₂ : Finset V :=
      X.filter fun y ↦ ∃ x ∈ X, x ≠ y ∧ y ∈ geodesicInterval G x u
    let X₁ : Finset V := X \ X₂
    have hcard_part : X₁.card + X₂.card = G.generalPositionNumber :=
      (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ X)).trans hX_card
    have hcol₁ : IsColinearSet G u (X₁ : Set V) := by
      refine ⟨hX.subset (by intro z hz; exact (Finset.mem_sdiff.mp hz).1),
        fun hu₁ ↦ huX (Finset.mem_sdiff.mp hu₁).1, fun x y hx hy hxy hyI ↦ ?_⟩
      have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
      have hyX : y ∈ X := (Finset.mem_sdiff.mp hy).1
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyX, x, hxX, hxy, hyI⟩)
    have hcol₂ : IsColinearSet G u (X₂ : Set V) := by
      refine ⟨hX.subset (by intro z hz; exact (Finset.mem_filter.mp hz).1),
        fun hu₂ ↦ huX (Finset.mem_filter.mp hu₂).1, fun x x' hx hx' hxx' hx'I ↦ ?_⟩
      obtain ⟨hxX, x'', hx''X, hx''x, hxI⟩ := Finset.mem_filter.mp hx
      have hx'X : x' ∈ X := (Finset.mem_filter.mp hx').1
      have hd₁ : G.dist x x' + G.dist x' u = G.dist x u :=
        (mem_geodesicInterval_iff_dist.mp hx'I).2.2
      have hd₂ : G.dist x'' x + G.dist x u = G.dist x'' u :=
        (mem_geodesicInterval_iff_dist.mp hxI).2.2
      have htri₁ : G.dist x'' u ≤ G.dist x'' x' + G.dist x' u :=
        (hconn x'' x').dist_triangle_left u
      have htri₂ : G.dist x'' x' ≤ G.dist x'' x + G.dist x x' :=
        (hconn x'' x).dist_triangle_left x'
      have hd₃ : G.dist x'' x + G.dist x x' = G.dist x'' x' := by omega
      have hx''x' : x'' ≠ x' := fun hEq ↦ by
        subst hEq
        rw [dist_self, dist_comm (u := x) (v := x'')] at hd₃
        exact hx''x ((hconn x'' x).dist_eq_zero_iff.mp (by omega))
      exact isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX hx''X hxX hx'X
        (isGeodesicBetween_iff_dist.mpr ⟨hx''x, hxx', hx''x', hconn x'' x, hconn x x', hd₃⟩)
    have hle₁ : X₁.card ≤ colinearNum G u := hcol₁.card_le_colinearNum
    have hle₂ : X₂.card ≤ colinearNum G u := hcol₂.card_le_colinearNum
    omega

/-- Complete inequality chain `ξ⁻(G) ≤ ξ_G(u) ≤ ξ(G) ≤ gp(G) ≤ 2 ξ⁻(G)` for any connected finite
graph `G` of order at least `2` and vertex `u : V`. -/
theorem connected_colinearNum_ineq_chain [Finite V] (hconn : G.Connected)
    (hcard : 2 ≤ Nat.card V) (u : V) :
    minColinearNum G ≤ colinearNum G u ∧
      colinearNum G u ≤ maxColinearNum G ∧
      maxColinearNum G ≤ G.generalPositionNumber ∧
      G.generalPositionNumber ≤ 2 * minColinearNum G := by
  have : Fintype V := Fintype.ofFinite V
  have h1lt : 1 < Fintype.card V := by
    rw [Fintype.card_eq_nat_card]
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h1lt
  exact ⟨minColinearNum_le_colinearNum G u, colinearNum_le_maxColinearNum G u,
    maxColinearNum_le_generalPositionNumber G,
    connected_generalPositionNumber_le_two_mul_minColinearNum hconn⟩

end Bounds

/-! ### 4. General position bounds and block-graph identities across bridges -/

section Bridges

variable {V : Type*} {G : SimpleGraph V}

private lemma not_isGeodesicBetween_bridge_same_opp_same (hconn : G.Connected)
    {a b x y z : V} (hb : G.IsBridge s(a, b))
    (hx : x ∈ G.bridgeReachSet a b) (hy : y ∈ G.bridgeReachSet b a)
    (hz : z ∈ G.bridgeReachSet a b) :
    ¬ IsGeodesicBetween G x y z := by
  intro hbet
  have hd := (isGeodesicBetween_iff_dist.mp hbet).2.2.2.2.2
  have hd₁ := hconn.dist_eq_add_one_add_of_isBridge hb hx hy
  have hd₂ := hconn.dist_eq_add_one_add_of_isBridge hb hz hy
  rw [dist_comm (u := z) (v := y)] at hd₂
  have htri : G.dist x z ≤ G.dist x a + G.dist a z := (hconn x a).dist_triangle_left z
  rw [dist_comm (u := a) (v := z)] at htri
  omega

private lemma not_isGeodesicBetween_bridge_colinear_opp (hconn : G.Connected)
    {a b : V} (hb : G.IsBridge s(a, b))
    {X : Set (G.bridgeReachSet a b)}
    (hX : IsColinearSet (G.induce (G.bridgeReachSet a b)) ⟨a, G.self_mem_bridgeReachSet a b⟩ X)
    {x y : G.bridgeReachSet a b} (hx : x ∈ X) (hy : y ∈ X)
    {z : V} (hz : z ∈ G.bridgeReachSet b a) :
    ¬ IsGeodesicBetween G x.1 y.1 z := by
  intro hbet
  have hd := (isGeodesicBetween_iff_dist.mp hbet).2.2.2.2.2
  have hd₁ := hconn.dist_eq_add_one_add_of_isBridge hb x.2 hz
  have hd₂ := hconn.dist_eq_add_one_add_of_isBridge hb y.2 hz
  have hda : G.dist x.1 y.1 + G.dist y.1 a = G.dist x.1 a := by omega
  let a₀ : G.bridgeReachSet a b := ⟨a, G.self_mem_bridgeReachSet a b⟩
  have hda' : (G.induce (G.bridgeReachSet a b)).dist x y +
      (G.induce (G.bridgeReachSet a b)).dist y a₀ =
      (G.induce (G.bridgeReachSet a b)).dist x a₀ := by
    rw [hb.dist_induce_bridgeReachSet x y, hb.dist_induce_bridgeReachSet y a₀,
      hb.dist_induce_bridgeReachSet x a₀]
    exact hda
  have hconn_ind := G.connected_induce_bridgeReachSet a b
  exact hX.notMem_geodesicInterval hx hy (fun h ↦ hbet.1 (congrArg Subtype.val h))
    (mem_geodesicInterval_iff_dist.mpr ⟨hconn_ind x y, hconn_ind y a₀, hda'⟩)

private lemma not_isGeodesicBetween_bridge_same_side
    {a b : V} (hb : G.IsBridge s(a, b))
    {X : Set (G.bridgeReachSet a b)}
    (hX : (G.induce (G.bridgeReachSet a b)).IsGeneralPositionSet X)
    {x y z : G.bridgeReachSet a b} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    ¬ IsGeodesicBetween G x.1 y.1 z.1 := by
  intro hbet
  have hconn_ind := G.connected_induce_bridgeReachSet a b
  have hbet_ind : IsGeodesicBetween (G.induce (G.bridgeReachSet a b)) x y z := by
    rw [isGeodesicBetween_def] at hbet ⊢
    refine ⟨fun h ↦ hbet.1 (congrArg Subtype.val h), fun h ↦ hbet.2.1 (congrArg Subtype.val h),
      fun h ↦ hbet.2.2.1 (congrArg Subtype.val h), hconn_ind x z, ?_⟩
    rw [hb.edist_induce_bridgeReachSet x y, hb.edist_induce_bridgeReachSet y z,
      hb.edist_induce_bridgeReachSet x z]
    exact hbet.2.2.2.2
  exact isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX hx hy hz hbet_ind

/-- For any bridge `s(u₁, u₂)` of a connected finite graph `G`, the sum of the vertex colinear
numbers at `u₁` and `u₂` in their respective bridge components is a lower bound on
`G.generalPositionNumber`. -/
theorem connected_generalPositionNumber_ge_colinearNum_add_of_isBridge [Finite V]
    (hconn : G.Connected) {u₁ u₂ : V} (hb : G.IsBridge s(u₁, u₂)) :
    colinearNum (G.induce (G.bridgeReachSet u₁ u₂)) ⟨u₁, G.self_mem_bridgeReachSet u₁ u₂⟩ +
      colinearNum (G.induce (G.bridgeReachSet u₂ u₁)) ⟨u₂, G.self_mem_bridgeReachSet u₂ u₁⟩ ≤
      G.generalPositionNumber := by
  classical
  have hb' : G.IsBridge s(u₂, u₁) := Sym2.eq_swap ▸ hb
  obtain ⟨X₁, hX₁, hcard₁⟩ :=
    exists_finset_isColinearSet_card_eq (G.induce (G.bridgeReachSet u₁ u₂))
      ⟨u₁, G.self_mem_bridgeReachSet u₁ u₂⟩
  obtain ⟨X₂, hX₂, hcard₂⟩ :=
    exists_finset_isColinearSet_card_eq (G.induce (G.bridgeReachSet u₂ u₁))
      ⟨u₂, G.self_mem_bridgeReachSet u₂ u₁⟩
  let Y₁ : Finset V := X₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let Y₂ : Finset V := X₂.map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : Disjoint Y₁ Y₂ := by
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hv₁
    obtain ⟨b, -, hbEq⟩ := Finset.mem_map.mp hv₂
    have hba : b.1 = a.1 := hbEq
    exact Set.disjoint_left.mp hb.disjoint_bridgeReachSet a.2 (hba ▸ b.2)
  have hgp : G.IsGeneralPositionSet ((Y₁ ∪ Y₂ : Finset V) : Set V) := by
    rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
    intro x y z hx hy hz hbet
    rw [Finset.coe_union, Set.mem_union] at hx hy hz
    rcases hx with hx₁ | hx₂ <;> rcases hy with hy₁ | hy₂ <;> rcases hz with hz₁ | hz₂
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy₁
      obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz₁
      exact not_isGeodesicBetween_bridge_same_side hb hX₁.isGeneralPositionSet hx' hy' hz' hbet
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy₁
      obtain ⟨z', -, rfl⟩ := Finset.mem_map.mp hz₂
      exact not_isGeodesicBetween_bridge_colinear_opp hconn hb hX₁ hx' hy' z'.2 hbet
    · obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨y', -, rfl⟩ := Finset.mem_map.mp hy₂
      obtain ⟨z', -, rfl⟩ := Finset.mem_map.mp hz₁
      exact not_isGeodesicBetween_bridge_same_opp_same hconn hb x'.2 y'.2 z'.2 hbet
    · obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy₂
      obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz₂
      exact not_isGeodesicBetween_bridge_colinear_opp hconn hb' hX₂ hz' hy' x'.2 hbet.symm
    · obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hx₂
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy₁
      obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz₁
      exact not_isGeodesicBetween_bridge_colinear_opp hconn hb hX₁ hz' hy' x'.2 hbet.symm
    · obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hx₂
      obtain ⟨y', -, rfl⟩ := Finset.mem_map.mp hy₁
      obtain ⟨z', -, rfl⟩ := Finset.mem_map.mp hz₂
      exact not_isGeodesicBetween_bridge_same_opp_same hconn hb' x'.2 y'.2 z'.2 hbet
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx₂
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy₂
      obtain ⟨z', -, rfl⟩ := Finset.mem_map.mp hz₁
      exact not_isGeodesicBetween_bridge_colinear_opp hconn hb' hX₂ hx' hy' z'.2 hbet
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx₂
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy₂
      obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz₂
      exact not_isGeodesicBetween_bridge_same_side hb' hX₂.isGeneralPositionSet hx' hy' hz' hbet
  calc colinearNum (G.induce (G.bridgeReachSet u₁ u₂)) ⟨u₁, G.self_mem_bridgeReachSet u₁ u₂⟩ +
        colinearNum (G.induce (G.bridgeReachSet u₂ u₁)) ⟨u₂, G.self_mem_bridgeReachSet u₂ u₁⟩
      = X₁.card + X₂.card := by rw [hcard₁, hcard₂]
    _ = Y₁.card + Y₂.card := by simp [Y₁, Y₂]
    _ = (Y₁ ∪ Y₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ G.generalPositionNumber := hgp.card_le_generalPositionNumber

private lemma not_isSimplicial_of_isBridge_of_two_le_degree [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) {a b : V} (hb : G.IsBridge s(a, b)) (hdeg : 2 ≤ G.degree a) :
    ¬ G.IsSimplicial a := by
  intro hsimp
  have hadj_ab : G.Adj a b := hconn.preconnected.adj_of_isBridge hb
  have h1lt : 1 < (G.neighborFinset a).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨c, hc, hcb⟩ := exists_mem_ne_of_one_lt_card h1lt b
  have hadj_ac : G.Adj a c := (mem_neighborFinset G a c).mp hc
  have hadj_cb : G.Adj c b := (isSimplicial_iff.mp hsimp) hadj_ac hadj_ab hcb
  have hne₁ : s(a, c) ≠ s(a, b) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨-, rfl⟩ | ⟨hab, -⟩
    · exact hcb rfl
    · exact hadj_ab.ne hab
  have hne₂ : s(c, b) ≠ s(a, b) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨hca, -⟩ | ⟨hcb', -⟩
    · exact hadj_ac.ne hca.symm
    · exact hcb hcb'
  have hd₁ : (G.deleteEdges {s(a, b)}).Adj a c := deleteEdges_adj.mpr ⟨hadj_ac, hne₁⟩
  have hd₂ : (G.deleteEdges {s(a, b)}).Adj c b := deleteEdges_adj.mpr ⟨hadj_cb, hne₂⟩
  exact hb.notMem_bridgeReachSet (mem_bridgeReachSet.mpr (hd₁.reachable.trans hd₂.reachable))

private lemma ncard_isSimplicial_inter_bridgeReachSet_le_colinearNum [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) {a b : V} (hb : G.IsBridge s(a, b))
    (hdeg : 2 ≤ G.degree a) :
    ({v : V | G.IsSimplicial v} ∩ G.bridgeReachSet a b).ncard ≤
      colinearNum (G.induce (G.bridgeReachSet a b)) ⟨a, G.self_mem_bridgeReachSet a b⟩ := by
  let B := G.bridgeReachSet a b
  let T : Set B := {w : B | G.IsSimplicial w.1}
  have himg : (Subtype.val : B → V) '' T = {v : V | G.IsSimplicial v} ∩ B := by
    ext v; simp [T, and_comm]
  have hncard : ({v : V | G.IsSimplicial v} ∩ B).ncard = T.ncard := by
    rw [← himg, Set.ncard_image_of_injective T Subtype.val_injective]
  have ha_not : (⟨a, G.self_mem_bridgeReachSet a b⟩ : B) ∉ T :=
    not_isSimplicial_of_isBridge_of_two_le_degree hconn hb hdeg
  have hsimp_ind : ∀ w ∈ T, (G.induce B).IsSimplicial w := fun w hw ↦ by
    rw [isSimplicial_iff]
    intro x hx y hy hxy
    exact induce_adj.mpr ((isSimplicial_iff.mp hw) (induce_adj.mp hx) (induce_adj.mp hy)
      (fun h ↦ hxy (Subtype.ext h)))
  rw [hncard]
  exact (isColinearSet_of_forall_isSimplicial ha_not hsimp_ind).ncard_le_colinearNum

/-- In a finite connected block graph `G`, for every bridge `s(u₁, u₂)` whose endpoints both have
degree at least `2`, `G.generalPositionNumber` equals the sum of the vertex colinear numbers at
`u₁` and `u₂` in their respective bridge components. -/
theorem isBlockGraph_generalPositionNumber_eq_colinearNum_add_of_isBridge [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hblock : IsBlockGraph G)
    {u₁ u₂ : V} (hb : G.IsBridge s(u₁, u₂))
    (hdeg₁ : 2 ≤ G.degree u₁) (hdeg₂ : 2 ≤ G.degree u₂) :
    G.generalPositionNumber =
      colinearNum (G.induce (G.bridgeReachSet u₁ u₂)) ⟨u₁, G.self_mem_bridgeReachSet u₁ u₂⟩ +
        colinearNum (G.induce (G.bridgeReachSet u₂ u₁)) ⟨u₂, G.self_mem_bridgeReachSet u₂ u₁⟩ := by
  refine le_antisymm ?_ (connected_generalPositionNumber_ge_colinearNum_add_of_isBridge hconn hb)
  have hb' : G.IsBridge s(u₂, u₁) := Sym2.eq_swap ▸ hb
  let S : Set V := {v : V | G.IsSimplicial v}
  have hunion :
      (S ∩ G.bridgeReachSet u₁ u₂) ∪ (S ∩ G.bridgeReachSet u₂ u₁) = S := by
    rw [← Set.inter_union_distrib_left, hconn.preconnected.bridgeReachSet_union_swap u₁ u₂,
      Set.inter_univ]
  have hdisj : Disjoint (S ∩ G.bridgeReachSet u₁ u₂) (S ∩ G.bridgeReachSet u₂ u₁) :=
    hb.disjoint_bridgeReachSet.mono Set.inter_subset_right Set.inter_subset_right
  calc G.generalPositionNumber = S.ncard :=
        IsBlockGraph.generalPositionNumber_eq_ncard_isSimplicial hconn hblock
    _ = ((S ∩ G.bridgeReachSet u₁ u₂) ∪ (S ∩ G.bridgeReachSet u₂ u₁)).ncard := by rw [hunion]
    _ = (S ∩ G.bridgeReachSet u₁ u₂).ncard + (S ∩ G.bridgeReachSet u₂ u₁).ncard :=
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    _ ≤ colinearNum (G.induce (G.bridgeReachSet u₁ u₂)) ⟨u₁, G.self_mem_bridgeReachSet u₁ u₂⟩ +
          colinearNum (G.induce (G.bridgeReachSet u₂ u₁)) ⟨u₂, G.self_mem_bridgeReachSet u₂ u₁⟩ :=
      add_le_add
        (ncard_isSimplicial_inter_bridgeReachSet_le_colinearNum hconn hb hdeg₁)
        (ncard_isSimplicial_inter_bridgeReachSet_le_colinearNum hconn hb' hdeg₂)

/-- Counterexample showing that `2 ≤ G.degree u₁` and `2 ≤ G.degree u₂` cannot be omitted from the
block-graph bridge equality: `pathGraph 3` is a connected block graph with pendant bridge
`s(0, 1)`, yet `(pathGraph 3).generalPositionNumber = 2` while the sum of the two bridge-component
colinear numbers is at most `1`. -/
theorem pathGraph_three_generalPositionNumber_ne_colinearNum_add_of_pendant_bridge :
    (pathGraph 3).Connected ∧
      IsBlockGraph (pathGraph 3) ∧
      (pathGraph 3).IsBridge s((0 : Fin 3), 1) ∧
      (pathGraph 3).generalPositionNumber ≠
        colinearNum ((pathGraph 3).induce ((pathGraph 3).bridgeReachSet 0 1))
            ⟨0, (pathGraph 3).self_mem_bridgeReachSet 0 1⟩ +
          colinearNum ((pathGraph 3).induce ((pathGraph 3).bridgeReachSet 1 0))
            ⟨1, (pathGraph 3).self_mem_bridgeReachSet 1 0⟩ := by
  let G := pathGraph 3
  have hT : G.IsTree := isTree_pathGraph.mpr (by decide)
  refine ⟨hT.connected, IsTree.isBlockGraph hT, pathGraph_three_isBridge_zero_one, ?_⟩
  rw [generalPositionNumber_pathGraph_three]
  obtain ⟨S₁, hS₁, hcard₁⟩ :=
    exists_finset_isColinearSet_card_eq (G.induce (G.bridgeReachSet 0 1))
      ⟨0, G.self_mem_bridgeReachSet 0 1⟩
  obtain ⟨S₂, hS₂, hcard₂⟩ :=
    exists_finset_isColinearSet_card_eq (G.induce (G.bridgeReachSet 1 0))
      ⟨1, G.self_mem_bridgeReachSet 1 0⟩
  have hS₁_empty : S₁ = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hS₁.notMem ?_
    let v : Fin 3 := x.1
    have hmem : v ∈ G.bridgeReachSet 0 1 := x.2
    rw [pathGraph_three_bridgeReachSet_zero_one, Set.mem_singleton_iff] at hmem
    have hxEq : x = ⟨0, G.self_mem_bridgeReachSet 0 1⟩ := Subtype.ext hmem
    exact hxEq ▸ hx
  have hS₂_le : S₂.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ Subtype.ext ?_
    have hx2 : x.1 = 2 := by
      let v : Fin 3 := x.1
      have hmem : v ∈ G.bridgeReachSet 1 0 := x.2
      rw [pathGraph_three_bridgeReachSet_one_zero] at hmem
      rcases hmem with h1 | h2
      · have hxEq : x = ⟨1, G.self_mem_bridgeReachSet 1 0⟩ := Subtype.ext h1
        exact (hS₂.notMem (hxEq ▸ hx)).elim
      · exact h2
    have hy2 : y.1 = 2 := by
      let v : Fin 3 := y.1
      have hmem : v ∈ G.bridgeReachSet 1 0 := y.2
      rw [pathGraph_three_bridgeReachSet_one_zero] at hmem
      rcases hmem with h1 | h2
      · have hyEq : y = ⟨1, G.self_mem_bridgeReachSet 1 0⟩ := Subtype.ext h1
        exact (hS₂.notMem (hyEq ▸ hy)).elim
      · exact h2
    exact hx2.trans hy2.symm
  rw [← hcard₁, ← hcard₂, hS₁_empty, Finset.card_empty]
  omega

end Bridges

end Papers.arxiv_2404_05481
