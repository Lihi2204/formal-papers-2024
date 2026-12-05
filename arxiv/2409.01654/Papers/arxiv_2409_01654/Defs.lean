module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PartiteShadow
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Foundational Hypergraph Coloring and Threshold Definitions for `arXiv:2409.01654`

Foundational uniform-hypergraph invariants, homomorphism and coloring predicates, color-class size
classifications, and threshold constants studied in Xizhi Liu, Jie Ma, Tianhen Wang, and Tianming
Zhu, *Uniquely colorable hypergraphs* (`arXiv:2409.01654`), proved in Lean with standard Lean
axioms on top of `TauCeti.UniformHypergraph` and
`PaperLib.Combinatorics.Hypergraph.PartiteShadow`.

## Main declarations

- `HasNoIsolatedVertices`, `notMem_of_insert_mem_edges`, `mem_neighborhood_iff_insert_edges`,
  `mem_neighborhood_singleton_iff`, `edges_iterShadowHypergraph_nonempty`, `minPosDegree`,
  `minPosCodegree_eq_minPosDegree_sub_one`, `minPosCodegree_le_codegree_of_mem_shadow`,
  `minPosCodegree_le_card_neighborhood`, `le_minPosCodegree_iff_shadow`,
  `minPosDegree_one_eq_minDegree`, `minPosCodegree_toUniformHypergraph_eq_minDegree`,
  `vertexLinkGraph`, `vertexLinkGraph_hasNoIsolatedVertices`, `minPosCodegree_le_vertexLinkGraph`
- `IsAut`, `HomEquiv`, `IsGColorable`, `isGColorable_complete_iff_isKPartite`,
  `isKPartite_mapEquiv_iff`, `iso_isKPartite_iff`, `IsUniquelyKColorable`, `IsSurjHom`,
  `IsSurjColorable`, `IsUniquelySurjColorable`
- `IsGoodSet`, `IsLargeSet`, `fiberFinset`, `colorClass`, `goodColors`, `largeColors`, `IsSmallHom`
- `codegreeThresholdSet`, `phiCodegree`, `iDegreeThresholdSet`, `phiIDegree`,
  `tightCycleThresholdSet`, `psiTightCycle`, `isLeast_phiCodegree`, `isLeast_phiIDegree`,
  `isLeast_psiTightCycle`, `phiIDegree_succ_self`

## Source correspondence

- `main.tex` lines `138–198`, `343–358`, `404–459`, `698–706`,
  `3236–3260`.

## Formalization Notes

None in the definitions of this module.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Isolated-vertex-free predicate, neighborhood helpers, positive $i$-degrees, and links
-/

section DegreesAndLinks

variable {r : ℕ} {U V : Type*}

/-- An $r$-uniform hypergraph $H$ has **no isolated vertices** if every vertex has positive degree.
-/
def HasNoIsolatedVertices [DecidableEq V] (H : UniformHypergraph r V) : Prop :=
  ∀ v : V, 0 < H.degree v

/-- Definitional unfolding of `HasNoIsolatedVertices H`. -/
lemma hasNoIsolatedVertices_def [DecidableEq V] (H : UniformHypergraph r V) :
    HasNoIsolatedVertices H = ∀ v : V, 0 < H.degree v := by rfl

/-- Logical characterization of `HasNoIsolatedVertices H`. -/
@[simp, grind =] lemma hasNoIsolatedVertices_iff [DecidableEq V] {H : UniformHypergraph r V} :
    HasNoIsolatedVertices H ↔ ∀ v : V, 0 < H.degree v := by rfl

/-- `H` has no isolated vertices iff every vertex belongs to at least one hyperedge. -/
theorem hasNoIsolatedVertices_iff_exists_mem_edges [DecidableEq V] {H : UniformHypergraph r V} :
    HasNoIsolatedVertices H ↔ ∀ v : V, ∃ e ∈ H.edges, v ∈ e := by
  rw [hasNoIsolatedVertices_iff]; refine forall_congr' fun _ ↦ ?_
  rw [degree_def, card_pos, Finset.Nonempty]; simp only [mem_incEdges_iff]

/-- On a nonempty vertex type, an isolated-vertex-free hypergraph has at least one hyperedge. -/
theorem HasNoIsolatedVertices.edges_nonempty [DecidableEq V] [Nonempty V]
    {H : UniformHypergraph r V} (hH : HasNoIsolatedVertices H) : H.edges.Nonempty :=
  let ⟨v⟩ := ‹Nonempty V›
  let ⟨e, he, _⟩ := (hasNoIsolatedVertices_iff_exists_mem_edges.mp hH) v; ⟨e, he⟩

/-- Pushing forward along a bijection preserves `HasNoIsolatedVertices`. -/
theorem HasNoIsolatedVertices.mapEquiv [DecidableEq U] [DecidableEq V]
    {H : UniformHypergraph r U} (hH : HasNoIsolatedVertices H) (φ : U ≃ V) :
    HasNoIsolatedVertices (H.mapEquiv φ) := by
  rw [hasNoIsolatedVertices_iff]; intro v
  have hdeg := (H.isoMapEquiv φ).degree_eq (φ.symm v)
  simp only [isoMapEquiv_apply, φ.apply_symm_apply] at hdeg
  exact hdeg ▸ hasNoIsolatedVertices_iff.mp hH (φ.symm v)

/-- Isomorphic uniform hypergraphs agree on `HasNoIsolatedVertices`. -/
theorem Iso.hasNoIsolatedVertices_iff [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    HasNoIsolatedVertices F ↔ HasNoIsolatedVertices H :=
  ⟨fun hF ↦ φ.mapEquiv_eq ▸ hF.mapEquiv φ.toEquiv,
   fun hH ↦ φ.symm.mapEquiv_eq ▸ hH.mapEquiv φ.symm.toEquiv⟩

/-- When $1 \le r$ and $|S| = r - 1$, `insert v S ∈ H.edges` implies `v ∉ S`. -/
theorem notMem_of_insert_mem_edges [DecidableEq V] {H : UniformHypergraph r V} {S : Finset V}
    {v : V} (hr : 1 ≤ r) (hS : #S = r - 1) (hins : insert v S ∈ H.edges) : v ∉ S := fun hvS ↦ by
  rw [insert_eq_of_mem hvS] at hins; have := H.edge_card S hins; omega

/-- When $1 \le r$ and $|S| = r - 1$, `v ∈ H.neighborhood S` iff `insert v S ∈ H.edges`. -/
theorem mem_neighborhood_iff_insert_edges [DecidableEq V] {H : UniformHypergraph r V}
    {S : Finset V} {v : V} (hr : 1 ≤ r) (hS : #S = r - 1) :
    v ∈ H.neighborhood S ↔ insert v S ∈ H.edges :=
  ⟨fun hv ↦ (H.mem_neighborhood_iff_insert hr hS).mp hv |>.2, fun hins ↦
    (H.mem_neighborhood_iff_insert hr hS).mpr ⟨notMem_of_insert_mem_edges hr hS hins, hins⟩⟩

/-- Membership characterization of the singleton vertex neighborhood `H.neighborhood {v}`:
`u ∈ H.neighborhood {v} ↔ u ≠ v ∧ ∃ e ∈ H.edges, {u, v} ⊆ e`. -/
theorem mem_neighborhood_singleton_iff [DecidableEq V] {H : UniformHypergraph r V} {v u : V} :
    u ∈ H.neighborhood {v} ↔ u ≠ v ∧ ∃ e ∈ H.edges, {u, v} ⊆ e := by
  rw [mem_neighborhood_iff]
  simp only [mem_singleton, singleton_subset_iff, insert_subset_iff]
  exact ⟨fun ⟨e, he, hve, hue, huv⟩ ↦ ⟨huv, e, he, hue, hve⟩,
    fun ⟨huv, e, he, hue, hve⟩ ↦ ⟨e, he, hve, hue, huv⟩⟩

/-- Whenever $i \le r$ and $H$ has at least one edge, `(H.iterShadowHypergraph i).edges` is
nonempty. -/
theorem edges_iterShadowHypergraph_nonempty [DecidableEq V] {H : UniformHypergraph r V}
    {i : ℕ} (hir : i ≤ r) (hne : H.edges.Nonempty) :
    (H.iterShadowHypergraph i).edges.Nonempty :=
  let ⟨e, he⟩ := hne
  let ⟨A, hAe, hAcard⟩ := exists_subset_card_eq (s := e) (n := r - i)
    (by rw [H.edge_card e he]; omega)
  ⟨A, (mem_iterShadowHypergraph_edges_iff hir).mpr ⟨hAcard, e, he, hAe⟩⟩

private lemma edges_iterShadowHypergraph_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) (i : ℕ) :
    ((H.mapEquiv φ).iterShadowHypergraph i).edges =
      (H.iterShadowHypergraph i).edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding := by
  induction i with
  | zero => rw [iterShadowHypergraph_zero, iterShadowHypergraph_zero, edges_mapEquiv]
  | succ i ih =>
    rw [← edges_shadow_iterShadowHypergraph, ← edges_shadow_iterShadowHypergraph, shadow_def,
      shadow_def, ih]
    ext B; simp only [Finset.mem_shadow_iff, mem_map]; constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, _, hy, rfl⟩; rcases mem_map.mp hy with ⟨x, hx, rfl⟩
      refine ⟨A.erase x, ⟨A, hA, x, hx, rfl⟩, ?_⟩
      change (A.erase x).map φ.toEmbedding = (A.map φ.toEmbedding).erase (φ.toEmbedding x)
      rw [Finset.map_erase]
    · rintro ⟨_, ⟨A, hA, x, hx, rfl⟩, rfl⟩
      refine ⟨A.map φ.toEmbedding, ⟨A, hA, rfl⟩, φ x, mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
      change (A.map φ.toEmbedding).erase (φ x) = (A.erase x).map φ.toEmbedding
      rw [Finset.map_erase, Equiv.coe_toEmbedding]

private lemma edges_setLink_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) (S : Finset U) :
    ((H.mapEquiv φ).setLink (S.map φ.toEmbedding)).edges =
      (H.setLink S).edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding := by
  ext e'; simp only [mem_setLink_edges_iff_disjoint_union, mem_map]; constructor
  · rintro ⟨hdisj, hunion⟩
    let E := (S.map φ.toEmbedding ∪ e').map φ.symm.toEmbedding
    have hEH : E ∈ H.edges := mem_mapEquiv_edges_iff.mp hunion
    have hS_sub_E : S ⊆ E := fun u hu ↦ mem_map.mpr
      ⟨φ u, mem_union_left _ (mem_map.mpr ⟨u, hu, rfl⟩), φ.symm_apply_apply u⟩
    refine ⟨E \ S, ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset hS_sub_E]⟩, ?_⟩
    change (E \ S).map φ.toEmbedding = e'
    ext v; simp only [mem_sdiff, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨u, ⟨huE, huS⟩, rfl⟩
      rcases mem_map.mp huE with ⟨w, hw, hwu⟩
      have hwu' : w = φ u := (Equiv.symm_apply_eq φ).mp hwu
      subst hwu'
      exact (mem_union.mp hw).elim
        (fun hS ↦ let ⟨u', hu', hEq⟩ := mem_map.mp hS
          absurd ((φ.injective hEq) ▸ hu') huS)
        id
    · intro hv
      have hv_not : v ∉ S.map φ.toEmbedding := Finset.disjoint_right.mp hdisj hv
      refine ⟨φ.symm v, ⟨mem_map.mpr ⟨v, mem_union_right _ hv, rfl⟩,
        fun hS ↦ hv_not (mem_map.mpr ⟨φ.symm v, hS, φ.apply_symm_apply v⟩)⟩,
        φ.apply_symm_apply v⟩
  · rintro ⟨e, ⟨hdisj, hunion⟩, rfl⟩
    refine ⟨disjoint_left.mpr fun v hvS hve ↦ ?_, ?_⟩
    · rcases mem_map.mp hvS with ⟨u, hu, rfl⟩
      rcases mem_map.mp hve with ⟨w, hw, hwEq⟩
      have : w = u := φ.injective hwEq
      exact Finset.disjoint_left.mp hdisj hu (this ▸ hw)
    · change S.map φ.toEmbedding ∪ e.map φ.toEmbedding ∈ (H.mapEquiv φ).edges
      rwa [← Finset.map_union, map_mem_mapEquiv_edges_iff]

/-- The **positive minimum $i$-degree** $\delta_i^+(H) = \min \{|E(L_H(e))| :
e \in E(\partial^{(r-i)} H)\}$ (returning $0$ when $\partial^{(r-i)} H$ is empty). -/
def minPosDegree [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) : ℕ :=
  if h : (H.iterShadowHypergraph (r - i)).edges.Nonempty then
    ((H.iterShadowHypergraph (r - i)).edges.image (fun e ↦ #(H.setLink e).edges)).min'
      (h.image _) else 0

/-- Definitional unfolding of `minPosDegree H i`. -/
lemma minPosDegree_def [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) :
    minPosDegree H i = if h : (H.iterShadowHypergraph (r - i)).edges.Nonempty then
      ((H.iterShadowHypergraph (r - i)).edges.image (fun e ↦ #(H.setLink e).edges)).min'
        (h.image _) else 0 := by rfl

/-- When `(H.iterShadowHypergraph (r - i)).edges` is empty, `minPosDegree H i = 0`. -/
lemma minPosDegree_of_iterShadowHypergraph_eq_empty [DecidableEq V]
    {H : UniformHypergraph r V} {i : ℕ} (h : (H.iterShadowHypergraph (r - i)).edges = ∅) :
    minPosDegree H i = 0 := by
  rw [minPosDegree_def, h]; simp

/-- Every $e \in E(\partial^{(r-i)} H)$ satisfies `minPosDegree H i ≤ #(H.setLink e).edges`. -/
theorem minPosDegree_le_card_setLink [DecidableEq V] {H : UniformHypergraph r V} {i : ℕ}
    {e : Finset V} (he : e ∈ (H.iterShadowHypergraph (r - i)).edges) :
    minPosDegree H i ≤ #(H.setLink e).edges := by
  rw [minPosDegree_def]; split_ifs with h
  · exact min'_le _ _ (mem_image_of_mem _ he)
  · exact absurd ⟨e, he⟩ h

/-- Every $e \in E(\partial^{(r-i)} H)$ satisfies `minPosDegree H i ≤ H.codegree e`. -/
theorem minPosDegree_le_codegree [DecidableEq V] {H : UniformHypergraph r V} {i : ℕ}
    {e : Finset V} (he : e ∈ (H.iterShadowHypergraph (r - i)).edges) :
    minPosDegree H i ≤ H.codegree e := by
  rw [← H.card_edges_setLink_eq_codegree e]; exact minPosDegree_le_card_setLink he

/-- Lower-bound characterization of `minPosDegree H i` when
`(H.iterShadowHypergraph (r - i)).edges` is nonempty. -/
theorem le_minPosDegree_iff [DecidableEq V] {H : UniformHypergraph r V} {i d : ℕ}
    (hne : (H.iterShadowHypergraph (r - i)).edges.Nonempty) :
    d ≤ minPosDegree H i ↔
      ∀ e ∈ (H.iterShadowHypergraph (r - i)).edges, d ≤ #(H.setLink e).edges := by
  rw [minPosDegree_def]; split_ifs; rw [le_min'_iff]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- For $1 \le r$, `TauCeti.UniformHypergraph.minPosCodegree` equals `minPosDegree H (r - 1)`. -/
theorem minPosCodegree_eq_minPosDegree_sub_one [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) : H.minPosCodegree = minPosDegree H (r - 1) := by
  by_cases hne : H.edges.Nonempty
  · have hsh_ne : (H.iterShadowHypergraph (r - (r - 1))).edges.Nonempty :=
      edges_iterShadowHypergraph_nonempty (by omega) hne
    have hsub : r - (r - 1) = 1 := by omega
    refine le_antisymm ?_ ?_
    · rw [le_minPosDegree_iff hsh_ne]; intro e he
      rw [hsub, edges_iterShadowHypergraph_one] at he
      rcases (mem_shadow_iff hr).mp he with ⟨hec, E, hEH, heE⟩
      have hpos : 1 ≤ H.codegree e := by
        rw [codegree_def]
        exact Nat.succ_le_of_lt (card_pos.mpr ⟨E, mem_filter.mpr ⟨hEH, heE⟩⟩)
      rw [H.card_edges_setLink_eq_codegree e]
      exact H.minPosCodegree_le_codegree hec hpos
    · rw [le_minPosCodegree_iff_of_nonempty hne]; intro S hS hpos
      rw [codegree_def] at hpos
      rcases card_pos.mp hpos with ⟨E, hE⟩
      rcases mem_filter.mp hE with ⟨hEH, hSE⟩
      have hSsh : S ∈ (H.iterShadowHypergraph (r - (r - 1))).edges := by
        rw [hsub, edges_iterShadowHypergraph_one]
        exact (mem_shadow_iff hr).mpr ⟨hS, E, hEH, hSE⟩
      exact minPosDegree_le_codegree hSsh
  · have hemp : H.edges = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hsh_emp : (H.iterShadowHypergraph (r - (r - 1))).edges = ∅ := by
      rw [show r - (r - 1) = 1 by omega, edges_iterShadowHypergraph_one, shadow_def, hemp,
        Finset.shadow_empty]
    rw [minPosCodegree_eq_zero_iff.mpr hemp, minPosDegree_of_iterShadowHypergraph_eq_empty hsh_emp]

/-- For $1 \le r$ and $e \in \partial H$, `H.minPosCodegree ≤ H.codegree e`. -/
theorem minPosCodegree_le_codegree_of_mem_shadow [DecidableEq V] {H : UniformHypergraph r V}
    (hr : 1 ≤ r) {e : Finset V} (he : e ∈ H.shadow) : H.minPosCodegree ≤ H.codegree e := by
  rcases (mem_shadow_iff hr).mp he with ⟨hec, E, hEH, heE⟩
  exact H.minPosCodegree_le_codegree hec
    (by rw [codegree_def]; exact Nat.succ_le_of_lt (card_pos.mpr ⟨E, mem_filter.mpr ⟨hEH, heE⟩⟩))

/-- For $1 \le r$ and $e \in \partial H$, `H.minPosCodegree ≤ #(H.neighborhood e)`. -/
theorem minPosCodegree_le_card_neighborhood [DecidableEq V] {H : UniformHypergraph r V}
    (hr : 1 ≤ r) {e : Finset V} (he : e ∈ H.shadow) :
    H.minPosCodegree ≤ #(H.neighborhood e) := by
  rw [H.card_neighborhood_eq_codegree hr (card_eq_of_mem_shadow he)]
  exact minPosCodegree_le_codegree_of_mem_shadow hr he

/-- Lower-bound characterization of `H.minPosCodegree` in terms of `H.shadow` when $1 \le r$ and
$H$ is nonempty. -/
theorem le_minPosCodegree_iff_shadow [DecidableEq V] {H : UniformHypergraph r V} {d : ℕ}
    (hr : 1 ≤ r) (hne : H.edges.Nonempty) :
    d ≤ H.minPosCodegree ↔ ∀ e ∈ H.shadow, d ≤ H.codegree e := by
  rw [le_minPosCodegree_iff_of_nonempty hne]
  refine ⟨fun hd e he ↦ ?_, fun hd S hS hpos ↦ ?_⟩
  · rcases (mem_shadow_iff hr).mp he with ⟨hS, E, hEH, hSE⟩
    exact hd e hS
      (by rw [codegree_def]; exact Nat.succ_le_of_lt (card_pos.mpr ⟨E, mem_filter.mpr ⟨hEH, hSE⟩⟩))
  · rw [codegree_def] at hpos
    rcases card_pos.mp hpos with ⟨E, hE⟩; rcases mem_filter.mp hE with ⟨hEH, hSE⟩
    exact hd S ((mem_shadow_iff hr).mpr ⟨hS, E, hEH, hSE⟩)

/-- For $2 \le r$ and isolated-vertex-free $H$ on a nonempty finite vertex type,
$\delta_1^+(H) = \delta(H)$. -/
theorem minPosDegree_one_eq_minDegree [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hH : HasNoIsolatedVertices H) :
    minPosDegree H 1 = H.minDegree := by
  refine le_antisymm (le_minDegree_of_forall_le_degree fun v ↦ ?_)
    ((le_minPosDegree_iff (edges_iterShadowHypergraph_nonempty (by omega)
      hH.edges_nonempty)).mpr fun S hS ↦ ?_)
  · rcases (hasNoIsolatedVertices_iff_exists_mem_edges.mp hH) v with ⟨e, he, hve⟩
    refine (minPosDegree_le_card_setLink ((mem_iterShadowHypergraph_edges_iff (by omega)).mpr
      ⟨by rw [card_singleton]; omega, e, he, singleton_subset_iff.mpr hve⟩)).trans_eq ?_
    rw [H.card_edges_setLink_eq_codegree {v}, codegree_singleton]
  · have hSc : #S = 1 := by
      have := (H.iterShadowHypergraph (r - 1)).edge_card S hS; omega
    rcases card_eq_one.mp hSc with ⟨v, rfl⟩
    rw [H.card_edges_setLink_eq_codegree {v}, codegree_singleton]
    exact H.minDegree_le_degree v

private lemma degree_toUniformHypergraph_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.toUniformHypergraph.degree v = G.degree v := by
  rw [degree_def, ← G.card_neighborFinset_eq_degree]; symm
  refine card_bij (fun u _ ↦ ({v, u} : Finset V))
    (fun u hu ↦ mem_incEdges_iff.mpr ⟨SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr
      ((SimpleGraph.mem_neighborFinset G v u).mp hu), mem_insert_self v {u}⟩)
    (fun u₁ hu₁ _ _ hEq ↦ (mem_insert.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self u₁))).elim
      (fun hvu ↦ absurd hvu.symm ((SimpleGraph.mem_neighborFinset G v u₁).mp hu₁).ne)
      mem_singleton.mp) fun e he ↦ ?_
  rcases mem_incEdges_iff.mp he with ⟨heG, hv⟩
  rcases card_eq_two.mp (G.toUniformHypergraph.edge_card e heG) with ⟨a, b, _, rfl⟩
  rcases mem_insert.mp hv with rfl | hvb
  · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr
      (SimpleGraph.insert_mem_toUniformHypergraph_edges.mp heG), rfl⟩
  · have hvb' : v = b := mem_singleton.mp hvb; subst hvb'
    have hcomm : ({v, a} : Finset V) = {a, v} := pair_comm v a
    exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr
      (SimpleGraph.insert_mem_toUniformHypergraph_edges.mp (hcomm.symm ▸ heG)), hcomm⟩

/-- For every simple graph $G$ without isolated vertices on a nonempty finite vertex type,
$\delta_1^+(G) = \delta(G)$. -/
theorem minPosCodegree_toUniformHypergraph_eq_minDegree [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : HasNoIsolatedVertices G.toUniformHypergraph) :
    G.toUniformHypergraph.minPosCodegree = G.minDegree := by
  rw [minPosCodegree_eq_minPosDegree_sub_one _ (by omega), show 2 - 1 = 1 by rfl,
    minPosDegree_one_eq_minDegree le_rfl hG]
  exact le_antisymm
    (G.le_minDegree_of_forall_le_degree _ fun v ↦
      (G.toUniformHypergraph.minDegree_le_degree v).trans_eq (degree_toUniformHypergraph_eq G v))
    (le_minDegree_of_forall_le_degree fun v ↦
      (G.minDegree_le_degree v).trans_eq (degree_toUniformHypergraph_eq G v).symm)

/-- Pushing forward along a bijection preserves `minPosDegree`. -/
@[simp, grind =] theorem minPosDegree_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) (i : ℕ) : minPosDegree (H.mapEquiv φ) i = minPosDegree H i := by
  rw [minPosDegree_def, minPosDegree_def]; split_ifs with hne' hne hne
  · congr 1; ext d; simp only [mem_image, edges_iterShadowHypergraph_mapEquiv, mem_map]; constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; refine ⟨e, he, ?_⟩
      change #(H.setLink e).edges = #((H.mapEquiv φ).setLink (e.map φ.toEmbedding)).edges
      rw [edges_setLink_mapEquiv, card_map]
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.map φ.toEmbedding, ⟨e, he, rfl⟩, by rw [edges_setLink_mapEquiv, card_map]⟩
  · exfalso; rw [edges_iterShadowHypergraph_mapEquiv] at hne'
    rcases hne' with ⟨_, hm⟩; rcases mem_map.mp hm with ⟨e, he, _⟩; exact hne ⟨e, he⟩
  · exfalso; rw [edges_iterShadowHypergraph_mapEquiv] at hne'; rcases hne with ⟨e, he⟩
    exact hne' ⟨_, mem_map.mpr ⟨e, he, rfl⟩⟩
  · rfl

/-- Isomorphic uniform hypergraphs have equal positive minimum $i$-degree. -/
theorem Iso.minPosDegree_eq [DecidableEq U] [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) (i : ℕ) :
    minPosDegree F i = minPosDegree H i := by rw [← φ.mapEquiv_eq, minPosDegree_mapEquiv]

/-- On a finite vertex type $V$, `minPosDegree H i ≤ (Fintype.card V) ^ (r - i)`. -/
theorem minPosDegree_le_pow_card [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (i : ℕ) : minPosDegree H i ≤ (Fintype.card V) ^ (r - i) := by
  by_cases hne : (H.iterShadowHypergraph (r - i)).edges.Nonempty
  · rcases hne with ⟨S, hS⟩
    refine (minPosDegree_le_card_setLink hS).trans
      ((card_le_card (s := (H.setLink S).edges) (t := univ.powersetCard (r - i))
        fun e he ↦ ?_).trans ?_)
    · have hec : #e = r - i := by
        have hSc : #S = r - (r - i) := (H.iterShadowHypergraph (r - i)).edge_card S hS
        have hec' : #e = r - #S := (H.setLink S).edge_card e he
        omega
      exact mem_powersetCard.mpr ⟨subset_univ e, hec⟩
    · rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow (Fintype.card V) (r - i)
  · rw [minPosDegree_of_iterShadowHypergraph_eq_empty (not_nonempty_iff_eq_empty.mp hne)]
    exact Nat.zero_le _

/-- The **vertex link hypergraph** $L_H(v)$ of a vertex $v$, viewed as an $(r-1)$-uniform
hypergraph on the subtype `{u // u ∈ H.neighborhood {v}}`. -/
def vertexLinkGraph [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    UniformHypergraph (r - 1) (H.neighborhood {v}) where
  edges := (univ.powersetCard (r - 1)).filter
    (fun e ↦ insert v (e.map (Function.Embedding.subtype _)) ∈ H.edges)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `vertexLinkGraph H v`. -/
lemma vertexLinkGraph_def [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    vertexLinkGraph H v = ⟨(univ.powersetCard (r - 1)).filter
      (fun e ↦ insert v (e.map (Function.Embedding.subtype _)) ∈ H.edges),
      fun _e he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization of `(vertexLinkGraph H v).edges`. -/
@[simp, grind =] lemma mem_vertexLinkGraph_edges_iff [DecidableEq V]
    {H : UniformHypergraph r V} {v : V} {e : Finset (H.neighborhood {v})} :
    e ∈ (vertexLinkGraph H v).edges ↔
      #e = r - 1 ∧ insert v (e.map (Function.Embedding.subtype _)) ∈ H.edges := by
  rw [vertexLinkGraph_def, mem_filter, mem_powersetCard]; simp only [subset_univ, true_and]

private lemma attach_erase_mem_vertexLinkGraph [DecidableEq V]
    {H : UniformHypergraph r V} {v : V} {E : Finset V} (hEH : E ∈ H.edges) (hvE : v ∈ E) :
    (E.erase v).subtype (· ∈ H.neighborhood {v}) ∈ (vertexLinkGraph H v).edges := by
  have hsub : E.erase v ⊆ H.neighborhood {v} := fun w hw ↦
    let ⟨hwv, hwE⟩ := mem_erase.mp hw
    mem_neighborhood_singleton_iff.mpr ⟨hwv, E, hEH, fun _ hz ↦
      (mem_insert.mp hz).elim (· ▸ hwE) (fun hzv ↦ mem_singleton.mp hzv ▸ hvE)⟩
  have hmap : ((E.erase v).subtype (· ∈ H.neighborhood {v})).map
      (Function.Embedding.subtype _) = E.erase v := by
    rw [Finset.subtype_map, filter_true_of_mem fun w hw ↦ hsub hw]
  rw [mem_vertexLinkGraph_edges_iff, hmap]; refine ⟨?_, by rwa [insert_erase hvE]⟩
  have hc := congrArg Finset.card hmap
  rw [card_map, card_erase_of_mem hvE, H.edge_card E hEH] at hc; exact hc

/-- For every uniform hypergraph $H$ and vertex $v$, the vertex link $(r-1)$-graph $L_H(v)$ on
$N_H(v)$ has no isolated vertices. -/
theorem vertexLinkGraph_hasNoIsolatedVertices [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    HasNoIsolatedVertices (vertexLinkGraph H v) := by
  rw [hasNoIsolatedVertices_iff_exists_mem_edges]; rintro ⟨u, hu⟩
  rcases mem_neighborhood_singleton_iff.mp hu with ⟨huv, E, hEH, huvE⟩
  exact ⟨(E.erase v).subtype (· ∈ H.neighborhood {v}),
    attach_erase_mem_vertexLinkGraph hEH (huvE (mem_insert_of_mem (mem_singleton_self v))),
    mem_subtype.mpr (mem_erase.mpr ⟨huv, huvE (mem_insert_self u {v})⟩)⟩

/-- For $3 \le r$ and $d_H(v) > 0$, $\delta_{r-1}^+(H) \le \delta_{r-2}^+(L_H(v))$. -/
theorem minPosCodegree_le_vertexLinkGraph [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) (hr : 3 ≤ r) (hdeg : 0 < H.degree v) :
    H.minPosCodegree ≤ (vertexLinkGraph H v).minPosCodegree := by
  rw [degree_def, card_pos] at hdeg; rcases hdeg with ⟨E₀, hE₀⟩
  rcases mem_incEdges_iff.mp hE₀ with ⟨hE₀H, hvE₀⟩
  rw [le_minPosCodegree_iff_shadow (by omega) ⟨_, attach_erase_mem_vertexLinkGraph hE₀H hvE₀⟩]
  intro A hA; rcases (mem_shadow_iff (by omega)).mp hA with ⟨hAcard, f, hf, hAf⟩
  rcases mem_vertexLinkGraph_edges_iff.mp hf with ⟨_, hfH⟩
  let S : Finset V := insert v (A.map (Function.Embedding.subtype _))
  have hv_not_map : v ∉ A.map (Function.Embedding.subtype _) := fun hv_mem ↦ by
    rcases mem_map.mp hv_mem with ⟨⟨u, hu⟩, _, huv⟩
    change u = v at huv; exact H.notMem_neighborhood_self (mem_singleton_self v) (huv ▸ hu)
  have hS_card : #S = r - 1 := by rw [card_insert_of_notMem hv_not_map, card_map, hAcard]; omega
  have hS_sh : S ∈ H.shadow := (mem_shadow_iff (by omega)).mpr
    ⟨hS_card, _, hfH, insert_subset_insert v (map_subset_map.mpr hAf)⟩
  have hsub_nbhd : H.neighborhood S ⊆ H.neighborhood {v} := fun w hw ↦ by
    obtain ⟨hw_not_S, hw_edge⟩ := (H.mem_neighborhood_iff_insert (by omega) hS_card).mp hw
    exact mem_neighborhood_singleton_iff.mpr
      ⟨fun hEq ↦ hw_not_S (hEq ▸ mem_insert_self v _), insert w S, hw_edge,
       fun _ hz ↦ (mem_insert.mp hz).elim (· ▸ mem_insert_self w S)
         (fun hzv ↦ mem_insert_of_mem (mem_singleton.mp hzv ▸ mem_insert_self v _))⟩
  have hsub_L : (H.neighborhood S).subtype (· ∈ H.neighborhood {v}) ⊆
      (vertexLinkGraph H v).neighborhood A := by
    rintro ⟨w, hwN⟩ hw_sub; have hw : w ∈ H.neighborhood S := mem_subtype.mp hw_sub
    obtain ⟨hw_not_S, hw_edge⟩ := (H.mem_neighborhood_iff_insert (by omega) hS_card).mp hw
    have hw_not_A : (⟨w, hwN⟩ : H.neighborhood {v}) ∉ A := fun hwA ↦
      hw_not_S (mem_insert_of_mem (mem_map.mpr ⟨⟨w, hwN⟩, hwA, rfl⟩))
    rw [mem_neighborhood_iff_insert_edges (by omega) hAcard, mem_vertexLinkGraph_edges_iff]
    refine ⟨by rw [card_insert_of_notMem hw_not_A, hAcard]; omega, ?_⟩
    have hmap_ins : (insert (⟨w, hwN⟩ : H.neighborhood {v}) A).map
        (Function.Embedding.subtype _) = insert w (A.map (Function.Embedding.subtype _)) := by
      ext z; simp
    rwa [hmap_ins, insert_comm v w]
  calc H.minPosCodegree
      ≤ #(H.neighborhood S) := minPosCodegree_le_card_neighborhood (by omega) hS_sh
    _ = #((H.neighborhood S).subtype (· ∈ H.neighborhood {v})) := by
        rw [card_subtype, filter_true_of_mem fun z hz ↦ hsub_nbhd hz]
    _ ≤ #((vertexLinkGraph H v).neighborhood A) := card_le_card hsub_L
    _ = (vertexLinkGraph H v).codegree A :=
        (vertexLinkGraph H v).card_neighborhood_eq_codegree (by omega) hAcard

end DegreesAndLinks

/-! ### 2. Homomorphisms, automorphisms, equivalence, and unique colorability -/

section Colorability

variable {r : ℕ} {U V W : Type*}

/-- A map $\eta : W \to W$ is an **automorphism** of $G$ if it is a surjective homomorphism. -/
def IsAut [DecidableEq W] (G : UniformHypergraph r W) (η : W → W) : Prop :=
  Function.Surjective η ∧ G.IsHom G η

/-- Definitional unfolding of `IsAut G η`. -/
lemma isAut_def [DecidableEq W] (G : UniformHypergraph r W) (η : W → W) :
    IsAut G η = (Function.Surjective η ∧ G.IsHom G η) := by rfl

/-- Logical characterization of `IsAut G η`. -/
@[grind =] lemma isAut_iff [DecidableEq W] {G : UniformHypergraph r W} {η : W → W} :
    IsAut G η ↔ Function.Surjective η ∧ G.IsHom G η := by rfl

/-- The identity map is an automorphism of every uniform hypergraph. -/
@[simp] theorem isAut_id [DecidableEq W] (G : UniformHypergraph r W) : IsAut G id :=
  isAut_iff.mpr ⟨Function.surjective_id, G.isHom_id⟩

/-- Automorphisms compose under function composition. -/
theorem IsAut.comp [DecidableEq W] {G : UniformHypergraph r W} {η₁ η₂ : W → W}
    (h₂ : IsAut G η₂) (h₁ : IsAut G η₁) : IsAut G (η₂ ∘ η₁) :=
  isAut_iff.mpr ⟨(isAut_iff.mp h₂).1.comp (isAut_iff.mp h₁).1,
    (isAut_iff.mp h₂).2.comp (isAut_iff.mp h₁).2⟩

/-- On a finite vertex type, every hypergraph automorphism is bijective. -/
theorem IsAut.bijective [Finite W] [DecidableEq W] {G : UniformHypergraph r W} {η : W → W}
    (hη : IsAut G η) : Function.Bijective η :=
  ⟨Finite.injective_iff_surjective.mpr (isAut_iff.mp hη).1, (isAut_iff.mp hη).1⟩

/-- On a finite vertex type, the inverse equivalence of an automorphism $\eta$ is an automorphism.
-/
theorem IsAut.invFun [Finite W] [DecidableEq W] {G : UniformHypergraph r W} {η : W → W}
    (hη : IsAut G η) : IsAut G (Equiv.ofBijective η hη.bijective).symm := by
  let e : W ≃ W := Equiv.ofBijective η hη.bijective
  refine isAut_iff.mpr ⟨e.symm.surjective, isHom_iff.mpr fun f hf ↦ ?_⟩
  have himg_edges : G.edges.image (fun f ↦ f.image η) = G.edges := eq_of_subset_of_card_le
    (fun _ hf' ↦ let ⟨_, hf, heq⟩ := mem_image.mp hf'; heq ▸ (isAut_iff.mp hη).2.image_mem hf)
    (by rw [card_image_of_injective _ fun _ _ hEq ↦ Finset.image_injective hη.bijective.1 hEq])
  rcases mem_image.mp (himg_edges.symm ▸ hf) with ⟨f₀, hf₀, rfl⟩
  have hcancel : (f₀.image η).image e.symm = f₀ := by
    ext x; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ ((e.symm_apply_apply y).symm.trans hyx) ▸ hy,
      fun hx ↦ ⟨η x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  rwa [hcancel]

/-- Automorphisms of $K_W^r$ on a finite vertex type are precisely the bijections. -/
@[simp] theorem isAut_complete_iff_bijective [Fintype W] [DecidableEq W] {η : W → W} :
    IsAut (complete r W) η ↔ Function.Bijective η :=
  ⟨IsAut.bijective, fun hbij ↦ isAut_iff.mpr ⟨hbij.2, isHom_complete_right_of_injective hbij.1⟩⟩

/-- Two maps $\psi_1, \psi_2 : V \to W$ are **homomorphism-equivalent** ($\psi_1 \cong \psi_2$) if
$\eta \circ \psi_1 = \psi_2$ for some $\eta \in \mathrm{Aut}(G)$. -/
def HomEquiv [DecidableEq W] (_H : UniformHypergraph r V) (G : UniformHypergraph r W)
    (ψ₁ ψ₂ : V → W) : Prop := ∃ η : W → W, IsAut G η ∧ η ∘ ψ₁ = ψ₂

/-- Definitional unfolding of `HomEquiv H G ψ₁ ψ₂`. -/
lemma homEquiv_def [DecidableEq W] (H : UniformHypergraph r V) (G : UniformHypergraph r W)
    (ψ₁ ψ₂ : V → W) : HomEquiv H G ψ₁ ψ₂ = ∃ η : W → W, IsAut G η ∧ η ∘ ψ₁ = ψ₂ := by rfl

/-- Logical characterization of `HomEquiv H G ψ₁ ψ₂`. -/
@[grind =] lemma homEquiv_iff [DecidableEq W] {H : UniformHypergraph r V}
    {G : UniformHypergraph r W} {ψ₁ ψ₂ : V → W} :
    HomEquiv H G ψ₁ ψ₂ ↔ ∃ η : W → W, IsAut G η ∧ η ∘ ψ₁ = ψ₂ := by rfl

/-- Reflexivity of homomorphism equivalence. -/
theorem HomEquiv.refl [DecidableEq W] {H : UniformHypergraph r V} {G : UniformHypergraph r W}
    (ψ : V → W) : HomEquiv H G ψ ψ := homEquiv_iff.mpr ⟨id, isAut_id G, rfl⟩

/-- Symmetry of homomorphism equivalence when the target vertex type is finite. -/
theorem HomEquiv.symm [Finite W] [DecidableEq W] {H : UniformHypergraph r V}
    {G : UniformHypergraph r W} {ψ₁ ψ₂ : V → W} (h : HomEquiv H G ψ₁ ψ₂) :
    HomEquiv H G ψ₂ ψ₁ :=
  let ⟨η, hη, hEq⟩ := homEquiv_iff.mp h
  homEquiv_iff.mpr ⟨(Equiv.ofBijective η hη.bijective).symm, hη.invFun,
    hEq ▸ funext fun v ↦ (Equiv.ofBijective η hη.bijective).symm_apply_apply (ψ₁ v)⟩

/-- Transitivity of homomorphism equivalence. -/
theorem HomEquiv.trans [DecidableEq W] {H : UniformHypergraph r V} {G : UniformHypergraph r W}
    {ψ₁ ψ₂ ψ₃ : V → W} (h₁₂ : HomEquiv H G ψ₁ ψ₂) (h₂₃ : HomEquiv H G ψ₂ ψ₃) :
    HomEquiv H G ψ₁ ψ₃ := by
  rcases homEquiv_iff.mp h₁₂ with ⟨η₁, hη₁, rfl⟩; rcases homEquiv_iff.mp h₂₃ with ⟨η₂, hη₂, rfl⟩
  exact homEquiv_iff.mpr ⟨η₂ ∘ η₁, hη₂.comp hη₁, rfl⟩

/-- Equivalence into $K_k^r$ means $\psi_2 = \sigma \circ \psi_1$ for some $\sigma \in S_k$. -/
theorem homEquiv_complete_iff_exists_perm {k : ℕ} {H : UniformHypergraph r V}
    {ψ₁ ψ₂ : V → Fin k} :
    HomEquiv H (complete r (Fin k)) ψ₁ ψ₂ ↔ ∃ σ : Equiv.Perm (Fin k), ∀ v, ψ₂ v = σ (ψ₁ v) := by
  rw [homEquiv_iff]
  exact ⟨fun ⟨η, hη, hcomp⟩ ↦ ⟨Equiv.ofBijective η (isAut_complete_iff_bijective.mp hη),
      fun v ↦ (congrFun hcomp v).symm⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ, isAut_complete_iff_bijective.mpr σ.bijective, funext fun v ↦ (hσ v).symm⟩⟩

/-- Surjective maps $\psi_1, \psi_2 : V \to \mathrm{Fin}\,k$ are equivalent over $K_k^r$ iff they
have identical fibers ($\psi_1(u) = \psi_1(v) \iff \psi_2(u) = \psi_2(v)$). -/
theorem homEquiv_complete_iff_eq_iff {k : ℕ} {H : UniformHypergraph r V} {ψ₁ ψ₂ : V → Fin k}
    (hψ₁ : Function.Surjective ψ₁) (hψ₂ : Function.Surjective ψ₂) :
    HomEquiv H (complete r (Fin k)) ψ₁ ψ₂ ↔ ∀ u v : V, ψ₁ u = ψ₁ v ↔ ψ₂ u = ψ₂ v := by
  rw [homEquiv_complete_iff_exists_perm]
  refine ⟨fun ⟨σ, hσ⟩ u v ↦ by rw [hσ u, hσ v, σ.injective.eq_iff], fun hpart ↦ ?_⟩
  classical
  choose g hg using hψ₁
  let η : Fin k → Fin k := fun c ↦ ψ₂ (g c)
  have hη_comp : ∀ v : V, ψ₂ v = η (ψ₁ v) := fun v ↦ (hpart v (g (ψ₁ v))).mp (hg (ψ₁ v)).symm
  have hη_surj : Function.Surjective η := fun c ↦
    let ⟨v, hv⟩ := hψ₂ c; ⟨ψ₁ v, hv ▸ (hη_comp v).symm⟩
  exact ⟨Equiv.ofBijective η ⟨Finite.injective_iff_surjective.mpr hη_surj, hη_surj⟩, hη_comp⟩

/-- An $r$-uniform hypergraph $H$ is **$G$-colorable** if $\mathrm{Hom}(H, G) \ne \emptyset$. -/
def IsGColorable [DecidableEq W] (H : UniformHypergraph r V) (G : UniformHypergraph r W) : Prop :=
  ∃ ψ : V → W, H.IsHom G ψ

/-- Definitional unfolding of `IsGColorable H G`. -/
lemma isGColorable_def [DecidableEq W] (H : UniformHypergraph r V) (G : UniformHypergraph r W) :
    IsGColorable H G = ∃ ψ : V → W, H.IsHom G ψ := by rfl

/-- Logical characterization of `IsGColorable H G`. -/
@[grind =] lemma isGColorable_iff [DecidableEq W] {H : UniformHypergraph r V}
    {G : UniformHypergraph r W} : IsGColorable H G ↔ ∃ ψ : V → W, H.IsHom G ψ := by rfl

/-- Equivalence between `IsGColorable H (complete r (Fin k))` and canonical `H.IsKPartite k`. -/
theorem isGColorable_complete_iff_isKPartite {k : ℕ} {H : UniformHypergraph r V} :
    IsGColorable H (complete r (Fin k)) ↔ H.IsKPartite k := by
  rw [isGColorable_iff, isKPartite_iff]

/-- An $r$-uniform hypergraph $H$ is **uniquely $k$-colorable** if it is $k$-partite and any two
homomorphisms into $K_k^r$ are equivalent. -/
def IsUniquelyKColorable (k : ℕ) (H : UniformHypergraph r V) : Prop :=
  H.IsKPartite k ∧ ∀ ψ₁ ψ₂ : V → Fin k,
    H.IsHom (complete r (Fin k)) ψ₁ → H.IsHom (complete r (Fin k)) ψ₂ →
      HomEquiv H (complete r (Fin k)) ψ₁ ψ₂

/-- Definitional unfolding of `IsUniquelyKColorable k H`. -/
lemma isUniquelyKColorable_def (k : ℕ) (H : UniformHypergraph r V) :
    IsUniquelyKColorable k H = (H.IsKPartite k ∧ ∀ ψ₁ ψ₂ : V → Fin k,
      H.IsHom (complete r (Fin k)) ψ₁ → H.IsHom (complete r (Fin k)) ψ₂ →
        HomEquiv H (complete r (Fin k)) ψ₁ ψ₂) := by rfl

/-- Logical characterization of `IsUniquelyKColorable k H`. -/
@[grind =] lemma isUniquelyKColorable_iff {k : ℕ} {H : UniformHypergraph r V} :
    IsUniquelyKColorable k H ↔ H.IsKPartite k ∧ ∀ ψ₁ ψ₂ : V → Fin k,
      H.IsHom (complete r (Fin k)) ψ₁ → H.IsHom (complete r (Fin k)) ψ₂ →
        HomEquiv H (complete r (Fin k)) ψ₁ ψ₂ := by rfl

/-- A map $\psi : V \to W$ is a **surjective homomorphism** ($\psi \in \mathrm{SHom}(H, G)$). -/
def IsSurjHom [DecidableEq W] (H : UniformHypergraph r V) (G : UniformHypergraph r W)
    (ψ : V → W) : Prop := Function.Surjective ψ ∧ H.IsHom G ψ

/-- Definitional unfolding of `IsSurjHom H G ψ`. -/
lemma isSurjHom_def [DecidableEq W] (H : UniformHypergraph r V) (G : UniformHypergraph r W)
    (ψ : V → W) : IsSurjHom H G ψ = (Function.Surjective ψ ∧ H.IsHom G ψ) := by rfl

/-- Logical characterization of `IsSurjHom H G ψ`. -/
@[grind =] lemma isSurjHom_iff [DecidableEq W] {H : UniformHypergraph r V}
    {G : UniformHypergraph r W} {ψ : V → W} :
    IsSurjHom H G ψ ↔ Function.Surjective ψ ∧ H.IsHom G ψ := by rfl

/-- An $r$-uniform hypergraph $H$ is **surjectively $G$-colorable** if $\mathrm{SHom}(H, G) \ne
\emptyset$. -/
def IsSurjColorable [DecidableEq W] (H : UniformHypergraph r V) (G : UniformHypergraph r W) :
    Prop := ∃ ψ : V → W, IsSurjHom H G ψ

/-- Definitional unfolding of `IsSurjColorable H G`. -/
lemma isSurjColorable_def [DecidableEq W] (H : UniformHypergraph r V)
    (G : UniformHypergraph r W) : IsSurjColorable H G = ∃ ψ : V → W, IsSurjHom H G ψ := by rfl

/-- Logical characterization of `IsSurjColorable H G`. -/
@[grind =] lemma isSurjColorable_iff [DecidableEq W] {H : UniformHypergraph r V}
    {G : UniformHypergraph r W} : IsSurjColorable H G ↔ ∃ ψ : V → W, IsSurjHom H G ψ := by rfl

/-- An $r$-uniform hypergraph $H$ is **uniquely surjectively $G$-colorable** if it is surjectively
$G$-colorable and any two surjective homomorphisms into $G$ are equivalent. -/
def IsUniquelySurjColorable [DecidableEq W] (H : UniformHypergraph r V)
    (G : UniformHypergraph r W) : Prop :=
  IsSurjColorable H G ∧ ∀ ψ₁ ψ₂ : V → W,
    IsSurjHom H G ψ₁ → IsSurjHom H G ψ₂ → HomEquiv H G ψ₁ ψ₂

/-- Definitional unfolding of `IsUniquelySurjColorable H G`. -/
lemma isUniquelySurjColorable_def [DecidableEq W] (H : UniformHypergraph r V)
    (G : UniformHypergraph r W) :
    IsUniquelySurjColorable H G = (IsSurjColorable H G ∧ ∀ ψ₁ ψ₂ : V → W,
      IsSurjHom H G ψ₁ → IsSurjHom H G ψ₂ → HomEquiv H G ψ₁ ψ₂) := by rfl

/-- Logical characterization of `IsUniquelySurjColorable H G`. -/
@[grind =] lemma isUniquelySurjColorable_iff [DecidableEq W] {H : UniformHypergraph r V}
    {G : UniformHypergraph r W} :
    IsUniquelySurjColorable H G ↔ IsSurjColorable H G ∧ ∀ ψ₁ ψ₂ : V → W,
      IsSurjHom H G ψ₁ → IsSurjHom H G ψ₂ → HomEquiv H G ψ₁ ψ₂ := by rfl

private lemma isHom_mapEquiv_left_iff [DecidableEq W] (φ : U ≃ V) (H : UniformHypergraph r U)
    (G : UniformHypergraph r W) (ψ : V → W) :
    (H.mapEquiv φ).IsHom G ψ ↔ H.IsHom G (ψ ∘ φ) := by
  rw [isHom_iff, isHom_iff]; constructor
  · intro h e he
    have himg : (e.map φ.toEmbedding).image ψ = e.image (ψ ∘ φ) := by
      ext w; simp only [mem_image, mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hw⟩ ↦ ⟨u, hu, hw⟩,
        fun ⟨u, hu, hw⟩ ↦ ⟨φ u, ⟨u, hu, rfl⟩, hw⟩⟩
    simpa [himg] using h _ (map_mem_mapEquiv_edges_iff.mpr he)
  · intro h e' he'
    have himg : (e'.map φ.symm.toEmbedding).image (ψ ∘ φ) = e'.image ψ := by
      ext w; simp only [mem_image, mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
      exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hw⟩ ↦ ⟨v, hv, by rwa [φ.apply_symm_apply] at hw⟩,
        fun ⟨v, hv, hw⟩ ↦ ⟨φ.symm v, ⟨v, hv, rfl⟩, by rwa [φ.apply_symm_apply]⟩⟩
    simpa [himg] using h _ (mem_mapEquiv_edges_iff.mp he')

/-- Pushing forward along a bijection preserves $k$-partiteness (`IsKPartite`). -/
theorem isKPartite_mapEquiv_iff {k : ℕ} (φ : U ≃ V) (H : UniformHypergraph r U) :
    (H.mapEquiv φ).IsKPartite k ↔ H.IsKPartite k := by
  rw [isKPartite_iff, isKPartite_iff]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ ∘ φ, (isHom_mapEquiv_left_iff φ H _ ψ).mp hψ⟩, fun ⟨ψ, hψ⟩ ↦
    ⟨ψ ∘ φ.symm, (isHom_mapEquiv_left_iff φ H _ (ψ ∘ φ.symm)).mpr (by simpa [Function.comp_def])⟩⟩

/-- Isomorphic uniform hypergraphs agree on `IsKPartite`. -/
theorem iso_isKPartite_iff {k : ℕ} {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) : F.IsKPartite k ↔ H.IsKPartite k := by
  rw [← φ.mapEquiv_eq, isKPartite_mapEquiv_iff]

/-- Pushing forward along a bijection preserves unique $k$-colorability. -/
@[simp, grind =] theorem isUniquelyKColorable_mapEquiv_iff {k : ℕ} (φ : U ≃ V)
    (H : UniformHypergraph r U) :
    IsUniquelyKColorable k (H.mapEquiv φ) ↔ IsUniquelyKColorable k H := by
  rw [isUniquelyKColorable_iff, isUniquelyKColorable_iff, isKPartite_mapEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_, fun h ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
  · rcases homEquiv_iff.mp (h (ψ₁ ∘ φ.symm) (ψ₂ ∘ φ.symm)
        ((isHom_mapEquiv_left_iff φ H _ _).mpr (by simpa [Function.comp_def]))
        ((isHom_mapEquiv_left_iff φ H _ _).mpr (by simpa [Function.comp_def]))) with ⟨η, hη, hEq⟩
    exact homEquiv_iff.mpr ⟨η, hη, funext fun u ↦ by simpa [Function.comp] using congrFun hEq (φ u)⟩
  · rcases homEquiv_iff.mp (h _ _ ((isHom_mapEquiv_left_iff φ H _ ψ₁).mp hψ₁)
        ((isHom_mapEquiv_left_iff φ H _ ψ₂).mp hψ₂)) with ⟨η, hη, hEq⟩
    exact homEquiv_iff.mpr
      ⟨η, hη, funext fun v ↦ by simpa [Function.comp] using congrFun hEq (φ.symm v)⟩

/-- Isomorphic uniform hypergraphs agree on `IsUniquelyKColorable`. -/
theorem Iso.isUniquelyKColorable_iff {k : ℕ} {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) :
    IsUniquelyKColorable k F ↔ IsUniquelyKColorable k H := by
  rw [← φ.mapEquiv_eq, isUniquelyKColorable_mapEquiv_iff]

/-- Pushing forward along a bijection preserves surjective $G$-colorability. -/
@[simp, grind =] theorem isSurjColorable_mapEquiv_iff [DecidableEq W] (φ : U ≃ V)
    (H : UniformHypergraph r U) (G : UniformHypergraph r W) :
    IsSurjColorable (H.mapEquiv φ) G ↔ IsSurjColorable H G := by
  rw [isSurjColorable_iff, isSurjColorable_iff]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  · rcases isSurjHom_iff.mp hψ with ⟨hs, hh⟩
    exact ⟨ψ ∘ φ, isSurjHom_iff.mpr ⟨hs.comp φ.surjective, (isHom_mapEquiv_left_iff φ H G ψ).mp hh⟩⟩
  · rcases isSurjHom_iff.mp hψ with ⟨hs, hh⟩
    exact ⟨ψ ∘ φ.symm, isSurjHom_iff.mpr ⟨hs.comp φ.symm.surjective,
      (isHom_mapEquiv_left_iff φ H G _).mpr (by simpa [Function.comp_def] using hh)⟩⟩

/-- Isomorphic uniform hypergraphs agree on `IsSurjColorable`. -/
theorem Iso.isSurjColorable_iff [DecidableEq W] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) (G : UniformHypergraph r W) :
    IsSurjColorable F G ↔ IsSurjColorable H G := by
  rw [← φ.mapEquiv_eq, isSurjColorable_mapEquiv_iff]

/-- Pushing forward along a bijection preserves unique surjective $G$-colorability. -/
@[simp, grind =] theorem isUniquelySurjColorable_mapEquiv_iff [DecidableEq W] (φ : U ≃ V)
    (H : UniformHypergraph r U) (G : UniformHypergraph r W) :
    IsUniquelySurjColorable (H.mapEquiv φ) G ↔ IsUniquelySurjColorable H G := by
  rw [isUniquelySurjColorable_iff, isUniquelySurjColorable_iff, isSurjColorable_mapEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_, fun h ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
  · rcases isSurjHom_iff.mp hψ₁ with ⟨hs₁, hh₁⟩; rcases isSurjHom_iff.mp hψ₂ with ⟨hs₂, hh₂⟩
    rcases homEquiv_iff.mp (h (ψ₁ ∘ φ.symm) (ψ₂ ∘ φ.symm)
      (isSurjHom_iff.mpr ⟨hs₁.comp φ.symm.surjective,
        (isHom_mapEquiv_left_iff φ H G _).mpr (by simpa [Function.comp_def] using hh₁)⟩)
      (isSurjHom_iff.mpr ⟨hs₂.comp φ.symm.surjective,
        (isHom_mapEquiv_left_iff φ H G _).mpr (by simpa [Function.comp_def] using hh₂)⟩)) with
      ⟨η, hη, hEq⟩
    exact homEquiv_iff.mpr ⟨η, hη, funext fun u ↦ by simpa [Function.comp] using congrFun hEq (φ u)⟩
  · rcases isSurjHom_iff.mp hψ₁ with ⟨hs₁, hh₁⟩; rcases isSurjHom_iff.mp hψ₂ with ⟨hs₂, hh₂⟩
    rcases homEquiv_iff.mp (h _ _
      (isSurjHom_iff.mpr ⟨hs₁.comp φ.surjective, (isHom_mapEquiv_left_iff φ H G ψ₁).mp hh₁⟩)
      (isSurjHom_iff.mpr ⟨hs₂.comp φ.surjective, (isHom_mapEquiv_left_iff φ H G ψ₂).mp hh₂⟩)) with
      ⟨η, hη, hEq⟩
    exact homEquiv_iff.mpr
      ⟨η, hη, funext fun v ↦ by simpa [Function.comp] using congrFun hEq (φ.symm v)⟩

/-- Isomorphic uniform hypergraphs agree on `IsUniquelySurjColorable`. -/
theorem Iso.isUniquelySurjColorable_iff [DecidableEq W] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) (G : UniformHypergraph r W) :
    IsUniquelySurjColorable F G ↔ IsUniquelySurjColorable H G := by
  rw [← φ.mapEquiv_eq, isUniquelySurjColorable_mapEquiv_iff]

end Colorability

/-! ### 3. Color-class size predicates -/

section ColorClassPredicates

variable {V W : Type*}

/-- A vertex subset $S \subseteq V$ is **good** if $|S| \ge \frac{|V|}{k + 2}$. -/
def IsGoodSet [Fintype V] (k : ℕ) (S : Finset V) : Prop :=
  (Fintype.card V : ℝ) / ((k : ℝ) + 2) ≤ (#S : ℝ)

/-- Definitional unfolding of `IsGoodSet k S`. -/
lemma isGoodSet_def [Fintype V] (k : ℕ) (S : Finset V) :
    IsGoodSet k S = ((Fintype.card V : ℝ) / ((k : ℝ) + 2) ≤ (#S : ℝ)) := by rfl

/-- Real-inequality characterization of `IsGoodSet k S`. -/
@[simp, grind =] lemma isGoodSet_iff [Fintype V] {k : ℕ} {S : Finset V} :
    IsGoodSet k S ↔ (Fintype.card V : ℝ) / ((k : ℝ) + 2) ≤ (#S : ℝ) := by rfl

/-- Cleared-denominator `ℕ` characterization of `IsGoodSet k S`: $|V| \le (k + 2)|S|$. -/
theorem isGoodSet_iff_nat [Fintype V] {k : ℕ} {S : Finset V} :
    IsGoodSet k S ↔ Fintype.card V ≤ (k + 2) * #S := by
  rw [isGoodSet_iff, div_le_iff₀ (by positivity)]
  have hcast : (#S : ℝ) * ((k : ℝ) + 2) = (((k + 2) * #S : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]; exact_mod_cast Iff.rfl

/-- A vertex subset $S \subseteq V$ is **large** if $|S| \ge \frac{3|V|}{3k - 2}$. -/
def IsLargeSet [Fintype V] (k : ℕ) (S : Finset V) : Prop :=
  3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) ≤ (#S : ℝ)

/-- Definitional unfolding of `IsLargeSet k S`. -/
lemma isLargeSet_def [Fintype V] (k : ℕ) (S : Finset V) :
    IsLargeSet k S = (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) ≤ (#S : ℝ)) := by rfl

/-- Real-inequality characterization of `IsLargeSet k S`. -/
@[simp, grind =] lemma isLargeSet_iff [Fintype V] {k : ℕ} {S : Finset V} :
    IsLargeSet k S ↔ 3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) ≤ (#S : ℝ) := by rfl

/-- Cleared-denominator `ℕ` characterization of `IsLargeSet k S` for $1 \le k$. -/
theorem isLargeSet_iff_nat [Fintype V] {k : ℕ} (hk : 1 ≤ k) {S : Finset V} :
    IsLargeSet k S ↔ 3 * Fintype.card V ≤ (3 * k - 2) * #S := by
  have hpos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [isLargeSet_iff, div_le_iff₀ hpos]
  have hsub : ((3 * k - 2 : ℕ) : ℝ) = 3 * (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast : (#S : ℝ) * (3 * (k : ℝ) - 2) = (((3 * k - 2) * #S : ℕ) : ℝ) := by
    rw [← hsub, mul_comm, ← Nat.cast_mul]
  have hlhs : 3 * (Fintype.card V : ℝ) = ((3 * Fintype.card V : ℕ) : ℝ) := by push_cast; ring
  rw [hlhs, hcast]; exact_mod_cast Iff.rfl

/-- For $2 \le k$, every large vertex set is good. -/
theorem IsLargeSet.isGoodSet [Fintype V] {k : ℕ} (hk : 2 ≤ k) {S : Finset V}
    (hS : IsLargeSet k S) : IsGoodSet k S := by
  rw [isLargeSet_iff_nat (by omega)] at hS; rw [isGoodSet_iff_nat]
  have hmul : (3 * k - 2) * #S ≤ 3 * ((k + 2) * #S) :=
    (Nat.mul_le_mul_right #S (by omega)).trans_eq (Nat.mul_assoc 3 (k + 2) #S)
  omega

/-- The **color fiber** $\varphi^{-1}(c) = \{v \in V : \varphi(v) = c\}$. -/
def fiberFinset [Fintype V] [DecidableEq W] (φ : V → W) (c : W) : Finset V :=
  univ.filter (fun v ↦ φ v = c)

/-- Definitional unfolding of `fiberFinset φ c`. -/
lemma fiberFinset_def [Fintype V] [DecidableEq W] (φ : V → W) (c : W) :
    fiberFinset φ c = univ.filter (fun v ↦ φ v = c) := by rfl

/-- Membership characterization of `fiberFinset φ c`. -/
@[simp, grind =] lemma mem_fiberFinset_iff [Fintype V] [DecidableEq W] {φ : V → W} {c : W}
    {v : V} : v ∈ fiberFinset φ c ↔ φ v = c := by simp [fiberFinset_def]

/-- The **color class** $[v]_\varphi = \{u \in V : \varphi(u) = \varphi(v)\}$ of a vertex $v$. -/
def colorClass [Fintype V] [DecidableEq W] (φ : V → W) (v : V) : Finset V := fiberFinset φ (φ v)

/-- Definitional unfolding of `colorClass φ v`. -/
lemma colorClass_def [Fintype V] [DecidableEq W] (φ : V → W) (v : V) :
    colorClass φ v = fiberFinset φ (φ v) := by rfl

/-- Membership characterization of `colorClass φ v`. -/
@[simp, grind =] lemma mem_colorClass_iff [Fintype V] [DecidableEq W] {φ : V → W} {v u : V} :
    u ∈ colorClass φ v ↔ φ u = φ v := by simp [colorClass_def]

/-- Every vertex belongs to its own color class $[v]_\varphi$. -/
lemma self_mem_colorClass [Fintype V] [DecidableEq W] (φ : V → W) (v : V) :
    v ∈ colorClass φ v := by simp

/-- The finset $I_\varphi = \{j \in [k] : \varphi^{-1}(j) \text{ is good}\}$ of **good colors**. -/
def goodColors [Fintype V] (k : ℕ) (φ : V → Fin k) : Finset (Fin k) :=
  univ.filter (fun j ↦ Fintype.card V ≤ (k + 2) * #(fiberFinset φ j))

/-- Definitional unfolding of `goodColors k φ`. -/
lemma goodColors_def [Fintype V] (k : ℕ) (φ : V → Fin k) :
    goodColors k φ = univ.filter (fun j ↦ Fintype.card V ≤ (k + 2) * #(fiberFinset φ j)) := by rfl

/-- Membership in `goodColors k φ` in terms of `IsGoodSet`. -/
@[simp, grind =] theorem mem_goodColors_iff [Fintype V] {k : ℕ} {φ : V → Fin k} {j : Fin k} :
    j ∈ goodColors k φ ↔ IsGoodSet k (fiberFinset φ j) := by
  rw [goodColors_def, mem_filter, isGoodSet_iff_nat]; simp

/-- Cleared-denominator `ℕ` membership characterization of `goodColors k φ`. -/
theorem mem_goodColors_iff_nat [Fintype V] {k : ℕ} {φ : V → Fin k} {j : Fin k} :
    j ∈ goodColors k φ ↔ Fintype.card V ≤ (k + 2) * #(fiberFinset φ j) := by simp [goodColors_def]

/-- The finset $J_\varphi = \{j \in [k] : \varphi^{-1}(j) \text{ is large}\}$ of **large colors**.
-/
def largeColors [Fintype V] (k : ℕ) (φ : V → Fin k) : Finset (Fin k) :=
  univ.filter (fun j ↦ 3 * Fintype.card V ≤ (3 * k - 2) * #(fiberFinset φ j))

/-- Definitional unfolding of `largeColors k φ`. -/
lemma largeColors_def [Fintype V] (k : ℕ) (φ : V → Fin k) :
    largeColors k φ =
      univ.filter (fun j ↦ 3 * Fintype.card V ≤ (3 * k - 2) * #(fiberFinset φ j)) := by rfl

/-- Membership in `largeColors k φ` in terms of `IsLargeSet`. -/
@[simp, grind =] theorem mem_largeColors_iff [Fintype V] {k : ℕ} {φ : V → Fin k} {j : Fin k} :
    j ∈ largeColors k φ ↔ IsLargeSet k (fiberFinset φ j) := by
  rw [largeColors_def, mem_filter, isLargeSet_iff_nat (Nat.one_le_of_lt j.2)]; simp

/-- Cleared-denominator `ℕ` membership characterization of `largeColors k φ`. -/
theorem mem_largeColors_iff_nat [Fintype V] {k : ℕ} {φ : V → Fin k} {j : Fin k} :
    j ∈ largeColors k φ ↔ 3 * Fintype.card V ≤ (3 * k - 2) * #(fiberFinset φ j) := by
  simp [largeColors_def]

/-- A map $\varphi : V \to \mathrm{Fin}\,k$ is **small** if no color fiber is large. -/
def IsSmallHom [Fintype V] (k : ℕ) (φ : V → Fin k) : Prop :=
  ∀ i : Fin k, ¬ IsLargeSet k (fiberFinset φ i)

/-- Definitional unfolding of `IsSmallHom k φ`. -/
lemma isSmallHom_def [Fintype V] (k : ℕ) (φ : V → Fin k) :
    IsSmallHom k φ = ∀ i : Fin k, ¬ IsLargeSet k (fiberFinset φ i) := by rfl

/-- Logical characterization of `IsSmallHom k φ`. -/
@[simp, grind =] lemma isSmallHom_iff [Fintype V] {k : ℕ} {φ : V → Fin k} :
    IsSmallHom k φ ↔ ∀ i : Fin k, ¬ IsLargeSet k (fiberFinset φ i) := by rfl

/-- $\varphi$ has all small color classes iff $J_\varphi = \emptyset$. -/
theorem isSmallHom_iff_largeColors_eq_empty [Fintype V] {k : ℕ}
    {φ : V → Fin k} : IsSmallHom k φ ↔ largeColors k φ = ∅ := by
  rw [isSmallHom_iff, eq_empty_iff_forall_notMem]
  exact forall_congr' fun _ ↦ not_congr mem_largeColors_iff.symm

/-- For $2 \le k$, every large color is good: $J_\varphi \subseteq I_\varphi$. -/
theorem largeColors_subset_goodColors [Fintype V] {k : ℕ} (hk : 2 ≤ k) (φ : V → Fin k) :
    largeColors k φ ⊆ goodColors k φ := fun _ hj ↦
  mem_goodColors_iff.mpr ((mem_largeColors_iff.mp hj).isGoodSet hk)

end ColorClassPredicates

/-! ### 4. Threshold constants $\Phi_{k,r}$, $\Phi_{k,r,i}$, and $\Psi_{k,r,i}$ -/

section Thresholds

/-- Real constants $c$ forcing every isolated-vertex-free $k$-partite $r$-graph $H$ on $n \ge k$
vertices with $\delta_{r-1}^+(H) > c \cdot n$ to be uniquely $k$-colorable. -/
def codegreeThresholdSet (k r : ℕ) : Set ℝ :=
  {c : ℝ | ∀ ⦃n : ℕ⦄, k ≤ n → ∀ H : UniformHypergraph r (Fin n),
    H.IsKPartite k → HasNoIsolatedVertices H →
      c * (n : ℝ) < (H.minPosCodegree : ℝ) → IsUniquelyKColorable k H}

/-- Definitional unfolding of `codegreeThresholdSet k r`. -/
lemma codegreeThresholdSet_def (k r : ℕ) :
    codegreeThresholdSet k r = {c : ℝ | ∀ ⦃n : ℕ⦄, k ≤ n → ∀ H : UniformHypergraph r (Fin n),
      H.IsKPartite k → HasNoIsolatedVertices H →
        c * (n : ℝ) < (H.minPosCodegree : ℝ) → IsUniquelyKColorable k H} := by rfl

/-- Membership characterization of `codegreeThresholdSet k r`. -/
@[simp, grind =] lemma mem_codegreeThresholdSet_iff {k r : ℕ} {c : ℝ} :
    c ∈ codegreeThresholdSet k r ↔ ∀ ⦃n : ℕ⦄, k ≤ n → ∀ H : UniformHypergraph r (Fin n),
      H.IsKPartite k → HasNoIsolatedVertices H →
        c * (n : ℝ) < (H.minPosCodegree : ℝ) → IsUniquelyKColorable k H := by rfl

/-- The **minimum positive codegree threshold** $\Phi_{k,r}$. -/
noncomputable def phiCodegree (k r : ℕ) : ℝ := sInf (codegreeThresholdSet k r)

/-- Definitional unfolding of `phiCodegree k r`. -/
lemma phiCodegree_def (k r : ℕ) : phiCodegree k r = sInf (codegreeThresholdSet k r) := by rfl

/-- Real constants $c$ forcing every isolated-vertex-free $k$-partite $r$-graph $H$ on $n \ge k$
vertices with $\delta_i^+(H) > c \cdot n^{r-i}$ to be uniquely $k$-colorable. -/
def iDegreeThresholdSet (k r i : ℕ) : Set ℝ :=
  {c : ℝ | ∀ ⦃n : ℕ⦄, k ≤ n → ∀ H : UniformHypergraph r (Fin n),
    H.IsKPartite k → HasNoIsolatedVertices H →
      c * (n : ℝ) ^ (r - i) < (minPosDegree H i : ℝ) → IsUniquelyKColorable k H}

/-- Definitional unfolding of `iDegreeThresholdSet k r i`. -/
lemma iDegreeThresholdSet_def (k r i : ℕ) :
    iDegreeThresholdSet k r i = {c : ℝ | ∀ ⦃n : ℕ⦄, k ≤ n → ∀ H : UniformHypergraph r (Fin n),
      H.IsKPartite k → HasNoIsolatedVertices H →
        c * (n : ℝ) ^ (r - i) < (minPosDegree H i : ℝ) → IsUniquelyKColorable k H} := by rfl

/-- Membership characterization of `iDegreeThresholdSet k r i`. -/
@[simp, grind =] lemma mem_iDegreeThresholdSet_iff {k r i : ℕ} {c : ℝ} :
    c ∈ iDegreeThresholdSet k r i ↔ ∀ ⦃n : ℕ⦄, k ≤ n → ∀ H : UniformHypergraph r (Fin n),
      H.IsKPartite k → HasNoIsolatedVertices H →
        c * (n : ℝ) ^ (r - i) < (minPosDegree H i : ℝ) → IsUniquelyKColorable k H := by rfl

/-- The **positive $i$-degree threshold** $\Phi_{k,r,i}$. -/
noncomputable def phiIDegree (k r i : ℕ) : ℝ := sInf (iDegreeThresholdSet k r i)

/-- Definitional unfolding of `phiIDegree k r i`. -/
lemma phiIDegree_def (k r i : ℕ) : phiIDegree k r i = sInf (iDegreeThresholdSet k r i) := by rfl

/-- Real constants $c$ forcing every isolated-vertex-free surjectively $C_k^r$-colorable $r$-graph
$H$ on $n \ge k$ vertices with $\delta_i^+(H) > c \cdot n^{r-i}$ to be uniquely surjectively
$C_k^r$-colorable. -/
def tightCycleThresholdSet (k r i : ℕ) (hrk : r ≤ k) : Set ℝ :=
  {c : ℝ | ∀ ⦃n : ℕ⦄, k ≤ n → ∀ H : UniformHypergraph r (Fin n),
    IsSurjColorable H (tightCycle r k hrk) → HasNoIsolatedVertices H →
      c * (n : ℝ) ^ (r - i) < (minPosDegree H i : ℝ) →
        IsUniquelySurjColorable H (tightCycle r k hrk)}

/-- Definitional unfolding of `tightCycleThresholdSet k r i hrk`. -/
lemma tightCycleThresholdSet_def (k r i : ℕ) (hrk : r ≤ k) :
    tightCycleThresholdSet k r i hrk =
      {c : ℝ | ∀ ⦃n : ℕ⦄, k ≤ n → ∀ H : UniformHypergraph r (Fin n),
        IsSurjColorable H (tightCycle r k hrk) → HasNoIsolatedVertices H →
          c * (n : ℝ) ^ (r - i) < (minPosDegree H i : ℝ) →
            IsUniquelySurjColorable H (tightCycle r k hrk)} := by rfl

/-- Membership characterization of `tightCycleThresholdSet k r i hrk`. -/
@[simp, grind =] lemma mem_tightCycleThresholdSet_iff {k r i : ℕ} {hrk : r ≤ k} {c : ℝ} :
    c ∈ tightCycleThresholdSet k r i hrk ↔
      ∀ ⦃n : ℕ⦄, k ≤ n → ∀ H : UniformHypergraph r (Fin n),
        IsSurjColorable H (tightCycle r k hrk) → HasNoIsolatedVertices H →
          c * (n : ℝ) ^ (r - i) < (minPosDegree H i : ℝ) →
            IsUniquelySurjColorable H (tightCycle r k hrk) := by rfl

/-- The **tight-cycle positive $i$-degree threshold** $\Psi_{k,r,i}$. -/
noncomputable def psiTightCycle (k r i : ℕ) (hrk : r ≤ k) : ℝ :=
  sInf (tightCycleThresholdSet k r i hrk)

/-- Definitional unfolding of `psiTightCycle k r i hrk`. -/
lemma psiTightCycle_def (k r i : ℕ) (hrk : r ≤ k) :
    psiTightCycle k r i hrk = sInf (tightCycleThresholdSet k r i hrk) := by rfl

/-- `1` belongs to `codegreeThresholdSet k r` whenever $2 \le r$. -/
theorem one_mem_codegreeThresholdSet {k r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ∈ codegreeThresholdSet k r := by
  rw [mem_codegreeThresholdSet_iff]; intro n _ H _ _ hlt
  have hle : (H.minPosCodegree : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa using (H.minPosCodegree_le_card (by omega)).trans (Nat.sub_le _ _) :
      H.minPosCodegree ≤ n)
  linarith

/-- `codegreeThresholdSet k r` is nonempty whenever $2 \le r$. -/
theorem codegreeThresholdSet_nonempty {k r : ℕ} (hr : 2 ≤ r) :
    (codegreeThresholdSet k r).Nonempty := ⟨1, one_mem_codegreeThresholdSet hr⟩

/-- `1` belongs to `iDegreeThresholdSet k r i`. -/
theorem one_mem_iDegreeThresholdSet (k r i : ℕ) :
    (1 : ℝ) ∈ iDegreeThresholdSet k r i := by
  rw [mem_iDegreeThresholdSet_iff]; intro n _ H _ _ hlt
  have hle : (minPosDegree H i : ℝ) ≤ (n : ℝ) ^ (r - i) := by
    exact_mod_cast (by simpa using minPosDegree_le_pow_card H i : minPosDegree H i ≤ n ^ _)
  linarith

/-- `iDegreeThresholdSet k r i` is nonempty. -/
theorem iDegreeThresholdSet_nonempty (k r i : ℕ) :
    (iDegreeThresholdSet k r i).Nonempty := ⟨1, one_mem_iDegreeThresholdSet k r i⟩

/-- `1` belongs to `tightCycleThresholdSet k r i hrk`. -/
theorem one_mem_tightCycleThresholdSet {k r i : ℕ} (hrk : r ≤ k) :
    (1 : ℝ) ∈ tightCycleThresholdSet k r i hrk := by
  rw [mem_tightCycleThresholdSet_iff]; intro n _ H _ _ hlt
  have hle : (minPosDegree H i : ℝ) ≤ (n : ℝ) ^ (r - i) := by
    exact_mod_cast (by simpa using minPosDegree_le_pow_card H i : minPosDegree H i ≤ n ^ _)
  linarith

/-- `tightCycleThresholdSet k r i hrk` is nonempty. -/
theorem tightCycleThresholdSet_nonempty {k r i : ℕ} (hrk : r ≤ k) :
    (tightCycleThresholdSet k r i hrk).Nonempty := ⟨1, one_mem_tightCycleThresholdSet hrk⟩

private lemma disjSum_self_witness {r k i : ℕ} (hk : 2 ≤ k) (hir : i < r)
    {G : UniformHypergraph r (Fin k)} (hG : HasNoIsolatedVertices G) {τ : Fin k → Fin k}
    (hτ : IsAut G τ) (h0 : τ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩) :
    HasNoIsolatedVertices (G.disjSum G) ∧ 0 < minPosDegree (G.disjSum G) i ∧
      IsSurjColorable (G.disjSum G) G ∧ ¬ IsUniquelySurjColorable (G.disjSum G) G := by
  have hno : HasNoIsolatedVertices (G.disjSum G) := by
    rw [hasNoIsolatedVertices_iff_exists_mem_edges]; rintro (u | u) <;>
      rcases (hasNoIsolatedVertices_iff_exists_mem_edges.mp hG) u with ⟨e, he, hue⟩
    · exact ⟨e.map Function.Embedding.inl, mem_disjSum_edges_iff.mpr (Or.inl ⟨e, he, rfl⟩),
        mem_map.mpr ⟨u, hue, rfl⟩⟩
    · exact ⟨e.map Function.Embedding.inr, mem_disjSum_edges_iff.mpr (Or.inr ⟨e, he, rfl⟩),
        mem_map.mpr ⟨u, hue, rfl⟩⟩
  have hpos : 0 < minPosDegree (G.disjSum G) i := by
    have : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, by omega⟩⟩
    change 1 ≤ minPosDegree (G.disjSum G) i
    rw [le_minPosDegree_iff (edges_iterShadowHypergraph_nonempty (by omega) hno.edges_nonempty)]
    intro S hS
    rcases (mem_iterShadowHypergraph_edges_iff (by omega)).mp hS with ⟨_, E, hE, hSE⟩
    rw [(G.disjSum G).card_edges_setLink_eq_codegree S, codegree_def]
    exact Nat.succ_le_of_lt (card_pos.mpr ⟨E, mem_filter.mpr ⟨hE, hSE⟩⟩)
  let ψ₁ : Fin k ⊕ Fin k → Fin k := Sum.elim id id
  let ψ₂ : Fin k ⊕ Fin k → Fin k := Sum.elim id τ
  have hs₁ : IsSurjHom (G.disjSum G) G ψ₁ := isSurjHom_iff.mpr ⟨fun c ↦ ⟨Sum.inl c, rfl⟩,
    isHom_iff.mpr fun e he ↦ by
      rcases mem_disjSum_edges_iff.mp he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
      · rwa [show (e₀.map Function.Embedding.inl).image ψ₁ = e₀ by ext x; simp [ψ₁]]
      · rwa [show (e₀.map Function.Embedding.inr).image ψ₁ = e₀ by ext x; simp [ψ₁]]⟩
  have hs₂ : IsSurjHom (G.disjSum G) G ψ₂ := isSurjHom_iff.mpr ⟨fun c ↦ ⟨Sum.inl c, rfl⟩,
    isHom_iff.mpr fun e he ↦ by
      rcases mem_disjSum_edges_iff.mp he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
      · rwa [show (e₀.map Function.Embedding.inl).image ψ₂ = e₀ by ext x; simp [ψ₂]]
      · rw [show (e₀.map Function.Embedding.inr).image ψ₂ = e₀.image τ by ext x; simp [ψ₂]]
        exact (isAut_iff.mp hτ).2.image_mem he₀⟩
  refine ⟨hno, hpos, isSurjColorable_iff.mpr ⟨ψ₁, hs₁⟩, fun huniq ↦ ?_⟩
  rcases homEquiv_iff.mp ((isUniquelySurjColorable_iff.mp huniq).2 ψ₁ ψ₂ hs₁ hs₂) with ⟨η, _, hEq⟩
  have hl := congrFun hEq (Sum.inl ⟨0, by omega⟩)
  have hr := congrFun hEq (Sum.inr ⟨0, by omega⟩)
  simp only [Function.comp_apply, ψ₁, ψ₂, Sum.elim_inl, Sum.elim_inr, id_eq] at hl hr
  exact h0 (hl ▸ hr).symm

private lemma tightCycle_shift_isAut {r k : ℕ} (hk : 2 ≤ k) (hrk : r ≤ k) :
    IsAut (tightCycle r k hrk) (fun x : Fin k ↦ ⟨(x.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  let τ : Fin k → Fin k := fun x ↦ ⟨(x.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  refine isAut_iff.mpr ⟨fun y ↦ ⟨⟨(y.1 + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩, Fin.ext (by
      change ((y.1 + (k - 1)) % k + 1) % k = y.1
      rw [Nat.mod_add_mod, show y.1 + (k - 1) + 1 = y.1 + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt y.2])⟩, isHom_iff.mpr fun e he ↦ ?_⟩
  rcases (mem_tightCycle_edges_iff hrk).mp he with ⟨a, rfl⟩
  refine (mem_tightCycle_edges_iff hrk).mpr ⟨τ a, ?_⟩
  ext y; simp only [mem_image, mem_cyclicArcFinset_iff]; constructor
  · rintro ⟨x, ⟨j, hjr, hx⟩, hxy⟩; refine ⟨j, hjr, ?_⟩
    have hyval : (x.1 + 1) % k = y.1 := congrArg Fin.val hxy
    change ((a.1 + 1) % k + j) % k = y.1
    rw [Nat.mod_add_mod, show a.1 + 1 + j = a.1 + j + 1 by omega, ← Nat.mod_add_mod (a.1 + j) k 1,
      hx, hyval]
  · rintro ⟨j, hjr, hj⟩
    refine ⟨⟨(a.1 + j) % k, Nat.mod_lt _ (by omega)⟩, ⟨j, hjr, rfl⟩, Fin.ext ?_⟩
    change ((a.1 + j) % k + 1) % k = y.1
    rw [Nat.mod_add_mod, show a.1 + j + 1 = a.1 + 1 + j by omega, ← Nat.mod_add_mod (a.1 + 1) k j]
    exact hj

/-- `0` is a lower bound of `iDegreeThresholdSet k r i` when $1 \le i < r \le k$. -/
theorem zero_mem_lowerBounds_iDegreeThresholdSet {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r)
    (hrk : r ≤ k) : (0 : ℝ) ∈ lowerBounds (iDegreeThresholdSet k r i) := by
  intro c hc; by_contra hlt; push Not at hlt
  have hGno : HasNoIsolatedVertices (complete r (Fin k)) := by
    rw [hasNoIsolatedVertices_iff_exists_mem_edges]; intro v
    rcases exists_subset_card_eq (s := univ.erase v) (n := r - 1)
        (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega) with
      ⟨S, hSub, hC⟩
    have hvS : v ∉ S := fun hv ↦ notMem_erase v univ (hSub hv)
    exact ⟨insert v S, mem_edges_complete.mpr (by rw [card_insert_of_notMem hvS, hC]; omega),
      mem_insert_self v S⟩
  let τ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have h0 : τ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    rw [Equiv.swap_apply_left]; intro hEq; have hv := congrArg Fin.val hEq; dsimp at hv; omega
  rcases disjSum_self_witness (by omega) hir hGno (isAut_complete_iff_bijective.mpr τ.bijective)
      h0 with ⟨hno, hpos, hsurj, hnot_surj⟩
  let H := ((complete r (Fin k)).disjSum (complete r (Fin k))).mapEquiv finSumFinEquiv
  have hcol : H.IsKPartite k := by
    rw [isKPartite_mapEquiv_iff]; rcases isSurjColorable_iff.mp hsurj with ⟨ψ, hψ⟩
    exact isKPartite_iff.mpr ⟨ψ, (isSurjHom_iff.mp hψ).2⟩
  have hpos' : (0 : ℝ) < (minPosDegree H i : ℝ) := by
    rw [minPosDegree_mapEquiv]; exact_mod_cast hpos
  have hneg : c * ((k + k : ℕ) : ℝ) ^ (r - i) < 0 :=
    mul_neg_of_neg_of_pos hlt (pow_pos (Nat.cast_pos.mpr (by omega)) (r - i))
  have huniq := (isUniquelyKColorable_mapEquiv_iff _ _).mp
    ((mem_iDegreeThresholdSet_iff.mp hc) (by omega) H hcol (hno.mapEquiv _) (by linarith))
  exact hnot_surj (isUniquelySurjColorable_iff.mpr ⟨hsurj, fun ψ₁ ψ₂ hs₁ hs₂ ↦
    (isUniquelyKColorable_iff.mp huniq).2 ψ₁ ψ₂ (isSurjHom_iff.mp hs₁).2 (isSurjHom_iff.mp hs₂).2⟩)

/-- `iDegreeThresholdSet k r i` is bounded below when $1 \le i < r \le k$. -/
theorem bddBelow_iDegreeThresholdSet {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) :
    BddBelow (iDegreeThresholdSet k r i) :=
  ⟨0, zero_mem_lowerBounds_iDegreeThresholdSet hi hir hrk⟩

/-- For $2 \le r$, `codegreeThresholdSet k r` equals `iDegreeThresholdSet k r (r - 1)`. -/
theorem codegreeThresholdSet_eq_iDegreeThresholdSet {k r : ℕ} (hr : 2 ≤ r) :
    codegreeThresholdSet k r = iDegreeThresholdSet k r (r - 1) := by
  ext c; simp only [mem_codegreeThresholdSet_iff, mem_iDegreeThresholdSet_iff]
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun H ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [minPosCodegree_eq_minPosDegree_sub_one H (by omega), show r - (r - 1) = 1 by omega, pow_one]

/-- `0` is a lower bound of `codegreeThresholdSet k r` when $2 \le r \le k$. -/
theorem zero_mem_lowerBounds_codegreeThresholdSet {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    (0 : ℝ) ∈ lowerBounds (codegreeThresholdSet k r) := by
  rw [codegreeThresholdSet_eq_iDegreeThresholdSet hr]
  exact zero_mem_lowerBounds_iDegreeThresholdSet (by omega) (by omega) hrk

/-- `codegreeThresholdSet k r` is bounded below when $2 \le r \le k$. -/
theorem bddBelow_codegreeThresholdSet {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    BddBelow (codegreeThresholdSet k r) := ⟨0, zero_mem_lowerBounds_codegreeThresholdSet hr hrk⟩

/-- `0` is a lower bound of `tightCycleThresholdSet k r i hrk` when $3 \le r \le k$ and
$1 \le i < r$. -/
theorem zero_mem_lowerBounds_tightCycleThresholdSet {k r i : ℕ} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hi : 1 ≤ i) (hir : i < r) : (0 : ℝ) ∈ lowerBounds (tightCycleThresholdSet k r i hrk) := by
  intro c hc; by_contra hlt; push Not at hlt
  let G := tightCycle r k hrk
  have hGno : HasNoIsolatedVertices G := hasNoIsolatedVertices_iff_exists_mem_edges.mpr fun v ↦
    ⟨cyclicArcFinset k r v, (mem_tightCycle_edges_iff hrk).mpr ⟨v, rfl⟩,
      mem_cyclicArcFinset_self (by omega) v⟩
  let τ : Fin k → Fin k := fun x ↦ ⟨(x.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  have h0 : τ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := fun hEq ↦ by
    have hv := congrArg Fin.val hEq
    simp only [τ, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < k by omega)] at hv; omega
  rcases disjSum_self_witness (by omega) hir hGno (tightCycle_shift_isAut (by omega) hrk) h0 with
    ⟨hno, hpos, hsurj, hnot_surj⟩
  let H := (G.disjSum G).mapEquiv finSumFinEquiv
  have hpos' : (0 : ℝ) < (minPosDegree H i : ℝ) := by
    rw [minPosDegree_mapEquiv]; exact_mod_cast hpos
  have hneg : c * ((k + k : ℕ) : ℝ) ^ (r - i) < 0 :=
    mul_neg_of_neg_of_pos hlt (pow_pos (Nat.cast_pos.mpr (by omega)) (r - i))
  exact hnot_surj ((isUniquelySurjColorable_mapEquiv_iff _ _ _).mp
    ((mem_tightCycleThresholdSet_iff.mp hc) (by omega) H
      ((isSurjColorable_mapEquiv_iff _ _ _).mpr hsurj) (hno.mapEquiv _) (by linarith)))

/-- `tightCycleThresholdSet k r i hrk` is bounded below when $3 \le r \le k$ and $1 \le i < r$. -/
theorem bddBelow_tightCycleThresholdSet {k r i : ℕ} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hi : 1 ≤ i) (hir : i < r) : BddBelow (tightCycleThresholdSet k r i hrk) :=
  ⟨0, zero_mem_lowerBounds_tightCycleThresholdSet hr hrk hi hir⟩

/-- `phiIDegree k r i` is the least element of `iDegreeThresholdSet k r i` ($1 \le i < r \le k$). -/
theorem isLeast_phiIDegree {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) :
    IsLeast (iDegreeThresholdSet k r i) (phiIDegree k r i) := by
  refine ⟨?_, fun _ hc ↦ csInf_le (bddBelow_iDegreeThresholdSet hi hir hrk) hc⟩
  rw [mem_iDegreeThresholdSet_iff]; intro n hkn H hcol hno hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (r - i) := pow_pos (Nat.cast_pos.mpr (by omega)) (r - i)
  have hdiv_gt : phiIDegree k r i < (minPosDegree H i : ℝ) / (n : ℝ) ^ (r - i) :=
    (lt_div_iff₀ hn_pos).mpr hlt
  have hm_gt : phiIDegree k r i <
      (phiIDegree k r i + (minPosDegree H i : ℝ) / (n : ℝ) ^ (r - i)) / 2 := by linarith
  rcases exists_lt_of_csInf_lt (iDegreeThresholdSet_nonempty k r i) hm_gt with ⟨c, hc, hcm⟩
  exact (mem_iDegreeThresholdSet_iff.mp hc) hkn H hcol hno ((lt_div_iff₀ hn_pos).mp (by linarith))

/-- `phiCodegree k r` is the least element of `codegreeThresholdSet k r` ($2 \le r \le k$). -/
theorem isLeast_phiCodegree {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    IsLeast (codegreeThresholdSet k r) (phiCodegree k r) := by
  rw [phiCodegree_def, codegreeThresholdSet_eq_iDegreeThresholdSet hr, ← phiIDegree_def]
  exact isLeast_phiIDegree (by omega) (by omega) hrk

/-- `psiTightCycle k r i hrk` is the least element of `tightCycleThresholdSet k r i hrk`
($3 \le r \le k$, $1 \le i < r$). -/
theorem isLeast_psiTightCycle {k r i : ℕ} (hr : 3 ≤ r) (hrk : r ≤ k) (hi : 1 ≤ i) (hir : i < r) :
    IsLeast (tightCycleThresholdSet k r i hrk) (psiTightCycle k r i hrk) := by
  refine ⟨?_, fun _ hc ↦ csInf_le (bddBelow_tightCycleThresholdSet hr hrk hi hir) hc⟩
  rw [mem_tightCycleThresholdSet_iff]; intro n hkn H hcol hno hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (r - i) := pow_pos (Nat.cast_pos.mpr (by omega)) (r - i)
  have hdiv_gt : psiTightCycle k r i hrk < (minPosDegree H i : ℝ) / (n : ℝ) ^ (r - i) :=
    (lt_div_iff₀ hn_pos).mpr hlt
  have hm_gt : psiTightCycle k r i hrk <
      (psiTightCycle k r i hrk + (minPosDegree H i : ℝ) / (n : ℝ) ^ (r - i)) / 2 := by linarith
  rcases exists_lt_of_csInf_lt (tightCycleThresholdSet_nonempty hrk) hm_gt with ⟨c, hc, hcm⟩
  exact (mem_tightCycleThresholdSet_iff.mp hc) hkn H hcol hno
    ((lt_div_iff₀ hn_pos).mp (by linarith))

/-- Nonnegativity of $\Phi_{k,r,i}$ for $1 \le i < r \le k$. -/
theorem phiIDegree_nonneg {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) :
    0 ≤ phiIDegree k r i :=
  le_csInf (iDegreeThresholdSet_nonempty k r i)
    (zero_mem_lowerBounds_iDegreeThresholdSet hi hir hrk)

/-- Nonnegativity of $\Phi_{k,r}$ for $2 \le r \le k$. -/
theorem phiCodegree_nonneg {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) : 0 ≤ phiCodegree k r :=
  le_csInf (codegreeThresholdSet_nonempty hr) (zero_mem_lowerBounds_codegreeThresholdSet hr hrk)

/-- Nonnegativity of $\Psi_{k,r,i}$ for $3 \le r \le k$ and $1 \le i < r$. -/
theorem psiTightCycle_nonneg {k r i : ℕ} (hr : 3 ≤ r) (hrk : r ≤ k) (hi : 1 ≤ i) (hir : i < r) :
    0 ≤ psiTightCycle k r i hrk :=
  le_csInf (tightCycleThresholdSet_nonempty hrk)
    (zero_mem_lowerBounds_tightCycleThresholdSet hr hrk hi hir)

/-- Universe-polymorphic elimination of $\Phi_{k,r,i}$ on arbitrary finite vertex types. -/
theorem isUniquelyKColorable_of_phiIDegree_lt {V : Type*} [Fintype V] [DecidableEq V]
    {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) (hkV : k ≤ Fintype.card V)
    {H : UniformHypergraph r V} (hcol : H.IsKPartite k) (hno : HasNoIsolatedVertices H)
    (hlt : phiIDegree k r i * (Fintype.card V : ℝ) ^ (r - i) < (minPosDegree H i : ℝ)) :
    IsUniquelyKColorable k H := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← isUniquelyKColorable_mapEquiv_iff φ H]
  exact (mem_iDegreeThresholdSet_iff.mp (isLeast_phiIDegree hi hir hrk).1) hkV (H.mapEquiv φ)
    ((isKPartite_mapEquiv_iff φ H).mpr hcol) (hno.mapEquiv φ)
    (by rwa [minPosDegree_mapEquiv])

/-- Universe-polymorphic elimination of $\Phi_{k,r}$ on arbitrary finite vertex types. -/
theorem isUniquelyKColorable_of_phiCodegree_lt {V : Type*} [Fintype V] [DecidableEq V]
    {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (hkV : k ≤ Fintype.card V)
    {H : UniformHypergraph r V} (hcol : H.IsKPartite k) (hno : HasNoIsolatedVertices H)
    (hlt : phiCodegree k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ)) :
    IsUniquelyKColorable k H := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← isUniquelyKColorable_mapEquiv_iff φ H]
  exact (mem_codegreeThresholdSet_iff.mp (isLeast_phiCodegree hr hrk).1) hkV (H.mapEquiv φ)
    ((isKPartite_mapEquiv_iff φ H).mpr hcol) (hno.mapEquiv φ)
    (by rwa [minPosCodegree_mapEquiv])

/-- Universe-polymorphic lower-bound certificate for $\Phi_{k,r,i}$ from a counterexample $H$. -/
theorem le_phiIDegree_of_counterexample {V : Type*} [Fintype V] [DecidableEq V]
    {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) (hkV : k ≤ Fintype.card V)
    {H : UniformHypergraph r V} (hcol : H.IsKPartite k) (hno : HasNoIsolatedVertices H)
    (hnot : ¬ IsUniquelyKColorable k H) {c : ℝ}
    (hle : c * (Fintype.card V : ℝ) ^ (r - i) ≤ (minPosDegree H i : ℝ)) :
    c ≤ phiIDegree k r i := by
  by_contra hgt; push Not at hgt
  exact hnot (isUniquelyKColorable_of_phiIDegree_lt hi hir hrk hkV hcol hno
    ((mul_lt_mul_of_pos_right hgt (pow_pos (Nat.cast_pos.mpr (by omega)) (r - i))).trans_le hle))

/-- Universe-polymorphic lower-bound certificate for $\Phi_{k,r}$ from a counterexample $H$. -/
theorem le_phiCodegree_of_counterexample {V : Type*} [Fintype V] [DecidableEq V]
    {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (hkV : k ≤ Fintype.card V)
    {H : UniformHypergraph r V} (hcol : H.IsKPartite k) (hno : HasNoIsolatedVertices H)
    (hnot : ¬ IsUniquelyKColorable k H) {c : ℝ}
    (hle : c * (Fintype.card V : ℝ) ≤ (H.minPosCodegree : ℝ)) :
    c ≤ phiCodegree k r := by
  by_contra hgt; push Not at hgt
  exact hnot (isUniquelyKColorable_of_phiCodegree_lt hr hrk hkV hcol hno
    ((mul_lt_mul_of_pos_right hgt (Nat.cast_pos.mpr (by omega))).trans_le hle))

/-- Specializing $\Phi_{k,r,i}$ at $r = i + 1$ recovers the codegree threshold $\Phi_{k,i+1}$. -/
@[simp] theorem phiIDegree_succ_self {k i : ℕ} (hi : 1 ≤ i) :
    phiIDegree k (i + 1) i = phiCodegree k (i + 1) := by
  rw [phiIDegree_def, phiCodegree_def, codegreeThresholdSet_eq_iDegreeThresholdSet (by omega),
    Nat.add_sub_cancel]

end Thresholds

end Papers.arxiv_2409_01654
