module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17390.Defs

import Mathlib.Data.Fintype.BigOperators

/-!
# Structural Decomposition of $q$-Basic Graphs

Formalizes the structural decomposition of $q$-basic graphs and their $(\ell_1, \ell_2, \ell_{31},
\ell_{32})$ configurations:

## Main Results
- `triangleFamilyEdges`, `matchingCommonNeighborEdges`, `vertexEdgeStars`: structural edge sets
  used in the decomposition.
- `QBasicDecomp`: vertex partition $(V_1, V_2, V_{31}, V_{32})$ with a $K_3$-factor on $V_1$,
  a $K_2$-factor on $V_2$, common neighbors in $V_1$, extra edges $\mathcal{W}$, and a complete
  6-part edge partition.
- `exists_qBasicDecomp`: every $q$-basic graph admits a `QBasicDecomp`.
- `HasQBasicConfig` and basic parameter properties (`HasQBasicConfig.sum_eq`,
  `HasQBasicConfig.three_dvd`, `HasQBasicConfig.two_dvd`,
  `HasQBasicConfig.le_three_mul_disjointTriangleCount`).
-/

public section

namespace Papers.arxiv_2406_17390

open SimpleGraph
open scoped BigOperators

/-! ### 1. Edge-Set Helpers and the `QBasicDecomp` Structure -/

section DecompDefs

/-- The set of edges lying inside the triangles of a vertex-set family `T`. -/
def triangleFamilyEdges {V : Type*} [DecidableEq V] (T : Finset (Finset V)) : Finset (Sym2 V) :=
  T.biUnion fun t ↦ t.offDiag.image fun p ↦ s(p.1, p.2)

/-- Definitional expansion of `triangleFamilyEdges`. -/
theorem triangleFamilyEdges_def {V : Type*} [DecidableEq V] (T : Finset (Finset V)) :
    triangleFamilyEdges T = T.biUnion fun t ↦ t.offDiag.image fun p ↦ s(p.1, p.2) := by
  rw [triangleFamilyEdges]

/-- Membership characterization for `triangleFamilyEdges`. -/
@[simp]
theorem mem_triangleFamilyEdges_iff {V : Type*} [DecidableEq V] {T : Finset (Finset V)}
    {e : Sym2 V} :
    e ∈ triangleFamilyEdges T ↔ ∃ t ∈ T, ¬e.IsDiag ∧ ∀ x ∈ e, x ∈ t := by
  rw [triangleFamilyEdges_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, he⟩
    rw [Finset.mem_image] at he
    rcases he with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_offDiag] at hab
    refine ⟨t, ht, ?_, ?_⟩
    · simp [hab.2.2]
    · intro x hx
      simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hab.1
      · exact hab.2.1
  · rintro ⟨t, ht, hnd, hmem⟩
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨t, ht, Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩⟩
      rw [Finset.mem_offDiag]
      exact ⟨hmem a (by simp), hmem b (by simp), by simpa using hnd⟩

/-- Edges connecting each matching edge `e ∈ M` to its chosen common neighbor `cn e`. -/
def matchingCommonNeighborEdges {V : Type*} [DecidableEq V] (M : Finset (Sym2 V))
    (cn : Sym2 V → V) : Finset (Sym2 V) :=
  M.biUnion fun e ↦ e.toFinset.image fun x ↦ s(x, cn e)

/-- Definitional expansion of `matchingCommonNeighborEdges`. -/
theorem matchingCommonNeighborEdges_def {V : Type*} [DecidableEq V] (M : Finset (Sym2 V))
    (cn : Sym2 V → V) :
    matchingCommonNeighborEdges M cn = M.biUnion fun e ↦ e.toFinset.image fun x ↦ s(x, cn e) := by
  rw [matchingCommonNeighborEdges]

/-- Membership characterization for `matchingCommonNeighborEdges`. -/
@[simp]
theorem mem_matchingCommonNeighborEdges_iff {V : Type*} [DecidableEq V] {M : Finset (Sym2 V)}
    {cn : Sym2 V → V} {e : Sym2 V} :
    e ∈ matchingCommonNeighborEdges M cn ↔ ∃ m ∈ M, ∃ x ∈ m, s(x, cn m) = e := by
  rw [matchingCommonNeighborEdges_def, Finset.mem_biUnion]
  simp only [Finset.mem_image, Sym2.mem_toFinset]

/-- Edges connecting each vertex `v ∈ S` to the endpoints of its assigned base edge `f v`. -/
def vertexEdgeStars {V : Type*} [DecidableEq V] (S : Finset V) (f : V → Sym2 V) :
    Finset (Sym2 V) :=
  S.biUnion fun v ↦ (f v).toFinset.image fun x ↦ s(v, x)

/-- Definitional expansion of `vertexEdgeStars`. -/
theorem vertexEdgeStars_def {V : Type*} [DecidableEq V] (S : Finset V) (f : V → Sym2 V) :
    vertexEdgeStars S f = S.biUnion fun v ↦ (f v).toFinset.image fun x ↦ s(v, x) := by
  rw [vertexEdgeStars]

/-- Membership characterization for `vertexEdgeStars`. -/
@[simp]
theorem mem_vertexEdgeStars_iff {V : Type*} [DecidableEq V] {S : Finset V} {f : V → Sym2 V}
    {e : Sym2 V} :
    e ∈ vertexEdgeStars S f ↔ ∃ v ∈ S, ∃ x ∈ f v, s(v, x) = e := by
  rw [vertexEdgeStars_def, Finset.mem_biUnion]
  simp only [Finset.mem_image, Sym2.mem_toFinset]

/-- Structural decomposition of a $q$-basic graph into four pairwise disjoint vertex sets
$(V_1, V_2, V_{31}, V_{32})$ together with its $K_3$-factor, $K_2$-factor, common-neighbor map,
extra edge set, and base-edge assignments partitioning all edges of `G`. -/
structure QBasicDecomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  /-- Vertices covered by the maximal vertex-disjoint triangle family `T₁`. -/
  V₁ : Finset V
  /-- Vertices outside `V₁` covered by the maximal matching `M₂`. -/
  V₂ : Finset V
  /-- Vertices outside `V₁ ∪ V₂` paired bijectively with the extra edges `W`. -/
  V₃₁ : Finset V
  /-- Remaining triangle vertices outside `V₁ ∪ V₂ ∪ V₃₁`. -/
  V₃₂ : Finset V
  /-- `V₁` and `V₂` are disjoint. -/
  disj₁₂ : Disjoint V₁ V₂
  /-- `V₁` and `V₃₁` are disjoint. -/
  disj₁₃₁ : Disjoint V₁ V₃₁
  /-- `V₁` and `V₃₂` are disjoint. -/
  disj₁₃₂ : Disjoint V₁ V₃₂
  /-- `V₂` and `V₃₁` are disjoint. -/
  disj₂₃₁ : Disjoint V₂ V₃₁
  /-- `V₂` and `V₃₂` are disjoint. -/
  disj₂₃₂ : Disjoint V₂ V₃₂
  /-- `V₃₁` and `V₃₂` are disjoint. -/
  disj₃₁₃₂ : Disjoint V₃₁ V₃₂
  /-- The four parts partition `triangleVertices G`. -/
  union_eq : V₁ ∪ V₂ ∪ V₃₁ ∪ V₃₂ = triangleVertices G
  /-- A $K_3$-factor on `V₁`. -/
  T₁ : Finset (Finset V)
  /-- `T₁` is a vertex-disjoint family of triangles in `G`. -/
  hT₁_fam : IsVertexDisjointTriangleFamily G T₁
  /-- `T₁` covers `V₁`. -/
  hT₁_cover : T₁.biUnion id = V₁
  /-- The complement of `V₁` is triangle-free in `G`. -/
  hV₁_compl_tf : ∀ a b c : V, a ∉ V₁ → b ∉ V₁ → c ∉ V₁ →
    ¬(G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
  /-- A $K_2$-factor (matching) on `V₂`. -/
  M₂ : Finset (Sym2 V)
  /-- Every edge in `M₂` belongs to `G`. -/
  hM₂_edges : ∀ e ∈ M₂, e ∈ G.edgeSet
  /-- Edges in `M₂` are pairwise vertex-disjoint. -/
  hM₂_disj : (M₂ : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset
  /-- `M₂` covers `V₂`. -/
  hM₂_cover : M₂.biUnion Sym2.toFinset = V₂
  /-- The induced subgraph on `V₂` has no edges outside `M₂`. -/
  hV₂_no_extra : ∀ u ∈ V₂, ∀ v ∈ V₂, G.Adj u v → s(u, v) ∈ M₂
  /-- `V₃₁ ∪ V₃₂` is an independent set in `G`. -/
  hV₃_indep : ∀ u ∈ V₃₁ ∪ V₃₂, ∀ v ∈ V₃₁ ∪ V₃₂, ¬G.Adj u v
  /-- Common neighbor in `V₁` for the endpoints of each matching edge in `M₂`. -/
  cn₂ : Sym2 V → V
  /-- `cn₂ e` lies in `V₁` for each `e ∈ M₂`. -/
  hcn₂_mem : ∀ e ∈ M₂, cn₂ e ∈ V₁
  /-- `cn₂ e` is adjacent to both endpoints of `e ∈ M₂`. -/
  hcn₂_adj : ∀ e ∈ M₂, ∀ x ∈ e, G.Adj x (cn₂ e)
  /-- Remaining edges inside `V₁` or between `V₁` and `V₂`. -/
  W : Finset (Sym2 V)
  /-- Every edge in `W` belongs to `G`. -/
  hW_edges : ∀ e ∈ W, e ∈ G.edgeSet
  /-- Every edge in `W` has both endpoints in `V₁ ∪ V₂`. -/
  hW_verts : ∀ e ∈ W, ∀ x ∈ e, x ∈ V₁ ∨ x ∈ V₂
  /-- `W` is disjoint from the triangle edges of `T₁`. -/
  hW_disj_T₁ : Disjoint W (triangleFamilyEdges T₁)
  /-- `W` is disjoint from `M₂`. -/
  hW_disj_M₂ : Disjoint W M₂
  /-- `W` is disjoint from the `M₂`-to-`cn₂` edges. -/
  hW_disj_cn₂ : Disjoint W (matchingCommonNeighborEdges M₂ cn₂)
  /-- Bijection pairing each vertex of `V₃₁` with an extra edge in `W`. -/
  wOf : V → Sym2 V
  /-- `wOf` maps `V₃₁` bijectively onto `W`. -/
  hwOf_bij : Set.BijOn wOf (V₃₁ : Set V) (W : Set (Sym2 V))
  /-- Each `v ∈ V₃₁` is adjacent to both endpoints of `wOf v`. -/
  hwOf_adj : ∀ v ∈ V₃₁, ∀ x ∈ wOf v, G.Adj v x
  /-- The only neighbors of `v ∈ V₃₁` in `G` are the endpoints of `wOf v`. -/
  hwOf_only : ∀ v ∈ V₃₁, ∀ x : V, G.Adj v x → x ∈ wOf v
  /-- Base edge assigned to each vertex of `V₃₂`. -/
  base₃₂ : V → Sym2 V
  /-- Each `base₃₂ v` belongs to the `T₁`, `(M₂, cn₂)`, or `W` edges. -/
  hbase₃₂_mem : ∀ v ∈ V₃₂,
    base₃₂ v ∈ triangleFamilyEdges T₁ ∪ matchingCommonNeighborEdges M₂ cn₂ ∪ W
  /-- Each `v ∈ V₃₂` is adjacent to both endpoints of `base₃₂ v`. -/
  hbase₃₂_adj : ∀ v ∈ V₃₂, ∀ x ∈ base₃₂ v, G.Adj v x
  /-- The only neighbors of `v ∈ V₃₂` in `G` are the endpoints of `base₃₂ v`. -/
  hbase₃₂_only : ∀ v ∈ V₃₂, ∀ x : V, G.Adj v x → x ∈ base₃₂ v
  /-- Every edge of `G` belongs to the union of the six structural edge sets. -/
  hedge_cover : ∀ e ∈ G.edgeSet,
    e ∈ triangleFamilyEdges T₁ ∪ M₂ ∪ matchingCommonNeighborEdges M₂ cn₂ ∪
      W ∪ vertexEdgeStars V₃₁ wOf ∪ vertexEdgeStars V₃₂ base₃₂

end DecompDefs

/-! ### 2. Existence of the $q$-Basic Graph Decomposition -/

section ExistenceProof

private lemma exists_common_neighbor_of_isQBasic {V : Type*} [Fintype V] {G : SimpleGraph V}
    {q : ℕ} (hG : IsQBasic G q) {u v : V} (huv : G.Adj u v) :
    ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  have hlt : triangleVertexCount (G.deleteEdges {s(u, v)}) < triangleVertexCount G := by
    rw [hG.1]
    exact hG.2 s(u, v) ((SimpleGraph.mem_edgeSet G).mpr huv)
  have hnot_sub : ¬(triangleVertices G ⊆ triangleVertices (G.deleteEdges {s(u, v)})) := by
    intro hsub
    exact (Finset.card_le_card hsub).not_gt hlt
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨x, hxG, hxDel⟩
  rw [mem_triangleVertices_iff] at hxG hxDel
  rcases hxG with ⟨a, b, hxa, hxb, hab⟩
  have hmem : s(u, v) = s(x, a) ∨ s(u, v) = s(x, b) ∨ s(u, v) = s(a, b) := by
    by_contra hnone
    push Not at hnone
    apply hxDel
    exact ⟨a, b,
      SimpleGraph.deleteEdges_adj.mpr ⟨hxa, by simp [Ne.symm hnone.1]⟩,
      SimpleGraph.deleteEdges_adj.mpr ⟨hxb, by simp [Ne.symm hnone.2.1]⟩,
      SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simp [Ne.symm hnone.2.2]⟩⟩
  rcases hmem with h | h | h
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨b, hxb, hab⟩
    · exact ⟨b, hab, hxb⟩
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, hxa, hab.symm⟩
    · exact ⟨a, hab.symm, hxa⟩
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x, hxa.symm, hxb.symm⟩
    · exact ⟨x, hxb.symm, hxa.symm⟩

private lemma adj_mem_triangleVertices_of_isQBasic {V : Type*} [Fintype V] {G : SimpleGraph V}
    {q : ℕ} (hG : IsQBasic G q) {u v : V} (huv : G.Adj u v) :
    u ∈ triangleVertices G ∧ v ∈ triangleVertices G := by
  obtain ⟨w, huw, hvw⟩ := exists_common_neighbor_of_isQBasic hG huv
  exact ⟨(mem_triangleVertices_iff G u).mpr ⟨v, w, huv, huw, hvw⟩,
    (mem_triangleVertices_iff G v).mpr ⟨u, w, huv.symm, hvw, huw⟩⟩

private lemma sym2_eq_of_mem_of_mem {V : Type*} {e : Sym2 V} {a b : V}
    (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

private lemma exists_other_endpoint {V : Type*} {e : Sym2 V} (hnd : ¬e.IsDiag) {u : V}
    (hu : u ∈ e) : ∃ v : V, v ≠ u ∧ e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mk_isDiag_iff] at hnd
    simp only [Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨b, Ne.symm hnd, rfl⟩
    · exact ⟨a, hnd, Sym2.eq_swap⟩

private lemma inTriangle_deleteEdges_of_not_mem {V : Type*} {G : SimpleGraph V} {f : Sym2 V}
    {x a b : V} (hxa : G.Adj x a) (hxb : G.Adj x b) (hab : G.Adj a b)
    (h1 : s(x, a) ≠ f) (h2 : s(x, b) ≠ f) (h3 : s(a, b) ≠ f) :
    inTriangle (G.deleteEdges {f}) x :=
  ⟨a, b, SimpleGraph.deleteEdges_adj.mpr ⟨hxa, by simp [h1]⟩,
    SimpleGraph.deleteEdges_adj.mpr ⟨hxb, by simp [h2]⟩,
    SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simp [h3]⟩⟩

private lemma inTriangle_deleteEdges_of_triangle_in_T₁ {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {T₁ : Finset (Finset V)} (hT₁ : IsVertexDisjointTriangleFamily G T₁)
    {f : Sym2 V} (hf : f ∉ triangleFamilyEdges T₁) {x : V} (hx : x ∈ T₁.biUnion id) :
    inTriangle (G.deleteEdges {f}) x := by
  rw [Finset.mem_biUnion] at hx
  rcases hx with ⟨t, ht, hxt⟩
  have hcliq := hT₁.1 t ht
  rw [SimpleGraph.is3Clique_iff] at hcliq
  rcases hcliq with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hne_edge : ∀ u v : V, u ∈ ({a, b, c} : Finset V) → v ∈ ({a, b, c} : Finset V) →
      G.Adj u v → s(u, v) ≠ f := by
    intro u v hu hv huv heq
    apply hf
    rw [← heq, mem_triangleFamilyEdges_iff]
    refine ⟨{a, b, c}, ht, by simp [huv.ne], ?_⟩
    intro z hz
    simp only [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hxt
  rcases hxt with rfl | rfl | rfl
  · exact inTriangle_deleteEdges_of_not_mem hab hac hbc
      (hne_edge _ _ (by simp) (by simp) hab)
      (hne_edge _ _ (by simp) (by simp) hac)
      (hne_edge _ _ (by simp) (by simp) hbc)
  · exact inTriangle_deleteEdges_of_not_mem hab.symm hbc hac
      (hne_edge _ _ (by simp) (by simp) hab.symm)
      (hne_edge _ _ (by simp) (by simp) hbc)
      (hne_edge _ _ (by simp) (by simp) hac)
  · exact inTriangle_deleteEdges_of_not_mem hac.symm hbc.symm hab
      (hne_edge _ _ (by simp) (by simp) hac.symm)
      (hne_edge _ _ (by simp) (by simp) hbc.symm)
      (hne_edge _ _ (by simp) (by simp) hab)

/-- Lemma (structural decomposition of a $q$-basic graph): every $q$-basic graph admits a
`QBasicDecomp`. -/
theorem exists_qBasicDecomp {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    (hG : IsQBasic G q) : Nonempty (QBasicDecomp G) := by
  classical
  -- Step 1: Take a maximum-cardinality vertex-disjoint triangle family T₁ covering V₁.
  obtain ⟨T₁, hT₁_fam, hT₁_max⟩ := exists_isVertexDisjointTriangleFamily_card_eq G
  let V₁ : Finset V := T₁.biUnion id
  have hV₁_sub : V₁ ⊆ triangleVertices G := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    rcases hv with ⟨t, ht, hvt⟩
    rw [mem_triangleVertices_iff, inTriangle_iff_exists_isNClique]
    exact ⟨t, hT₁_fam.1 t ht, hvt⟩
  have hV₁_compl_tf : ∀ a b c : V, a ∉ V₁ → b ∉ V₁ → c ∉ V₁ →
      ¬(G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
    intro a b c ha hb hc ⟨hab, hac, hbc⟩
    let s : Finset V := {a, b, c}
    have hs_cliq : G.IsNClique 3 s := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
    have hs_disj : ∀ t ∈ T₁, Disjoint s t := by
      intro t ht
      rw [Finset.disjoint_left]
      intro x hxs hxt
      have hxV₁ : x ∈ V₁ := Finset.mem_biUnion.mpr ⟨t, ht, hxt⟩
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hxs
      rcases hxs with rfl | rfl | rfl
      · exact ha hxV₁
      · exact hb hxV₁
      · exact hc hxV₁
    have hs_not_mem : s ∉ T₁ := by
      intro hmem
      exact ha (Finset.mem_biUnion.mpr ⟨s, hmem, by simp [s]⟩)
    have hfam' : IsVertexDisjointTriangleFamily G (insert s T₁) := by
      rw [isVertexDisjointTriangleFamily_iff]
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hs_cliq
        · exact hT₁_fam.1 t ht'
      · intro t₁ ht₁ t₂ ht₂ hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ht₁ ht₂
        rcases ht₁ with rfl | ht₁' <;> rcases ht₂ with rfl | ht₂'
        · exact absurd rfl hne
        · exact hs_disj t₂ ht₂'
        · exact (hs_disj t₁ ht₁').symm
        · exact hT₁_fam.2 ht₁' ht₂' hne
    have hle := hfam'.card_le_disjointTriangleCount
    rw [Finset.card_insert_of_notMem hs_not_mem, hT₁_max] at hle
    omega
  -- Step 2: G[V \ V₁] contains no path of length 3.
  have hno_p4 : ∀ u₁ u₂ u₃ u₄ : V, u₁ ∉ V₁ → u₂ ∉ V₁ → u₃ ∉ V₁ → u₄ ∉ V₁ →
      u₁ ≠ u₃ → u₂ ≠ u₄ → ¬(G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧ G.Adj u₃ u₄) := by
    intro u₁ u₂ u₃ u₄ hu₁ hu₂ hu₃ hu₄ h13 h24 ⟨h12, h23, h34⟩
    have hlt : triangleVertexCount (G.deleteEdges {s(u₂, u₃)}) < triangleVertexCount G := by
      rw [hG.1]
      exact hG.2 s(u₂, u₃) ((SimpleGraph.mem_edgeSet G).mpr h23)
    have hsub : triangleVertices G ⊆ triangleVertices (G.deleteEdges {s(u₂, u₃)}) := by
      intro w hw
      rw [mem_triangleVertices_iff] at hw ⊢
      by_cases hw1 : w ∈ V₁
      · refine inTriangle_deleteEdges_of_triangle_in_T₁ hT₁_fam ?_ hw1
        intro hmem
        rw [mem_triangleFamilyEdges_iff] at hmem
        rcases hmem with ⟨t, ht, _, hmem⟩
        exact hu₂ (Finset.mem_biUnion.mpr ⟨t, ht, hmem u₂ (by simp)⟩)
      · by_cases hw2 : w = u₂
        · subst w
          obtain ⟨o₁, ho1, ho2⟩ := exists_common_neighbor_of_isQBasic hG h12
          have ho1V₁ : o₁ ∈ V₁ := by
            by_contra ho1'
            exact hV₁_compl_tf u₁ u₂ o₁ hu₁ hu₂ ho1' ⟨h12, ho1, ho2⟩
          refine inTriangle_deleteEdges_of_not_mem h12.symm ho2 ho1 ?_ ?_ ?_
          · intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨_, h⟩
            · exact h13 h
            · exact h12.ne h
          · intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨_, h⟩
            · exact hu₃ (h ▸ ho1V₁)
            · exact hu₂ (h ▸ ho1V₁)
          · intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact h12.ne h
            · exact h13 h
        · by_cases hw3 : w = u₃
          · subst w
            obtain ⟨o₂, ho1, ho2⟩ := exists_common_neighbor_of_isQBasic hG h34
            have ho2V₁ : o₂ ∈ V₁ := by
              by_contra ho2'
              exact hV₁_compl_tf u₃ u₄ o₂ hu₃ hu₄ ho2' ⟨h34, ho1, ho2⟩
            refine inTriangle_deleteEdges_of_not_mem h34 ho1 ho2 ?_ ?_ ?_
            · intro heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨_, h⟩
              · exact h23.ne h.symm
              · exact h24 h.symm
            · intro heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨_, h⟩
              · exact h23.ne h.symm
              · exact hu₂ (h ▸ ho2V₁)
            · intro heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨h, _⟩
              · exact h24 h.symm
              · exact h34.ne h.symm
          · rcases hw with ⟨a, b, hwa, hwb, hab⟩
            refine inTriangle_deleteEdges_of_not_mem hwa hwb hab ?_ ?_ ?_
            · intro heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨h, _⟩
              · exact hw2 h
              · exact hw3 h
            · intro heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨h, _⟩
              · exact hw2 h
              · exact hw3 h
            · intro heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨ha2, hb3⟩ | ⟨ha3, hb2⟩
              · exact hV₁_compl_tf w a b hw1 (ha2 ▸ hu₂) (hb3 ▸ hu₃) ⟨hwa, hwb, hab⟩
              · exact hV₁_compl_tf w a b hw1 (ha3 ▸ hu₃) (hb2 ▸ hu₂) ⟨hwa, hwb, hab⟩
    exact (Finset.card_le_card hsub).not_gt hlt
  -- Step 3: Take a maximum-cardinality matching M₂ in G[V \ V₁] covering V₂.
  let IsMatchOut (M : Finset (Sym2 V)) : Prop :=
    (∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∉ V₁) ∧
    (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset
  let ℳ : Finset (Finset (Sym2 V)) := Finset.univ.filter IsMatchOut
  have hℳ_ne : ℳ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsMatchOut]⟩⟩
  obtain ⟨M₂, hM₂_mem, hM₂_max⟩ := Finset.exists_mem_eq_sup ℳ hℳ_ne Finset.card
  have hM₂_prop : IsMatchOut M₂ := (Finset.mem_filter.mp hM₂_mem).2
  have hM₂_edges : ∀ e ∈ M₂, e ∈ G.edgeSet := fun e he ↦ (hM₂_prop.1 e he).1
  have hM₂_out : ∀ e ∈ M₂, ∀ x ∈ e, x ∉ V₁ := fun e he ↦ (hM₂_prop.1 e he).2
  have hM₂_disj : (M₂ : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := hM₂_prop.2
  let V₂ : Finset V := M₂.biUnion Sym2.toFinset
  have disj₁₂ : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_right]
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨e, he, hxe⟩
    exact hM₂_out e he x (Sym2.mem_toFinset.mp hxe)
  have hV₂_sub : V₂ ⊆ triangleVertices G := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    rcases hv with ⟨e, he, hve⟩
    have hnd : ¬e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet G (hM₂_edges e he)
    obtain ⟨u, _, rfl⟩ := exists_other_endpoint hnd (Sym2.mem_toFinset.mp hve)
    exact (adj_mem_triangleVertices_of_isQBasic hG
      ((SimpleGraph.mem_edgeSet G).mp (hM₂_edges _ he))).1
  have hV₂_no_extra : ∀ u ∈ V₂, ∀ v ∈ V₂, G.Adj u v → s(u, v) ∈ M₂ := by
    intro u hu v hv huv
    by_contra hnot
    rw [Finset.mem_biUnion] at hu hv
    rcases hu with ⟨e₁, he₁, hu₁⟩
    rcases hv with ⟨e₂, he₂, hv₂⟩
    have hu₁' : u ∈ e₁ := Sym2.mem_toFinset.mp hu₁
    have hv₂' : v ∈ e₂ := Sym2.mem_toFinset.mp hv₂
    have hne_e : e₁ ≠ e₂ := by
      rintro rfl
      exact hnot (sym2_eq_of_mem_of_mem hu₁' hv₂' huv.ne ▸ he₁)
    obtain ⟨u', _, he₁_eq⟩ :=
      exists_other_endpoint (SimpleGraph.not_isDiag_of_mem_edgeSet G (hM₂_edges e₁ he₁)) hu₁'
    obtain ⟨v', _, he₂_eq⟩ :=
      exists_other_endpoint (SimpleGraph.not_isDiag_of_mem_edgeSet G (hM₂_edges e₂ he₂)) hv₂'
    have hdisj_e : Disjoint e₁.toFinset e₂.toFinset := hM₂_disj he₁ he₂ hne_e
    have hu'_not_e₂ : u' ∉ e₂.toFinset :=
      Finset.disjoint_left.mp hdisj_e (Sym2.mem_toFinset.mpr (by rw [he₁_eq]; simp))
    have hu_not_e₂ : u ∉ e₂.toFinset := Finset.disjoint_left.mp hdisj_e hu₁
    have hv_mem_e₂ : v ∈ e₂.toFinset := hv₂
    have hv'_mem_e₂ : v' ∈ e₂.toFinset := Sym2.mem_toFinset.mpr (by rw [he₂_eq]; simp)
    have h13 : u' ≠ v := fun h ↦ hu'_not_e₂ (h ▸ hv_mem_e₂)
    have h24 : u ≠ v' := fun h ↦ hu_not_e₂ (h ▸ hv'_mem_e₂)
    have hadj₁ : G.Adj u' u := by
      have := (SimpleGraph.mem_edgeSet G).mp (he₁_eq ▸ hM₂_edges e₁ he₁)
      exact this.symm
    have hadj₂ : G.Adj v v' := (SimpleGraph.mem_edgeSet G).mp (he₂_eq ▸ hM₂_edges e₂ he₂)
    exact hno_p4 u' u v v'
      (hM₂_out e₁ he₁ u' (by rw [he₁_eq]; simp))
      (hM₂_out e₁ he₁ u hu₁')
      (hM₂_out e₂ he₂ v hv₂')
      (hM₂_out e₂ he₂ v' (by rw [he₂_eq]; simp))
      h13 h24 ⟨hadj₁, huv, hadj₂⟩
  have hCompl_indep : ∀ u v : V, u ∉ V₁ ∪ V₂ → v ∉ V₁ ∪ V₂ → ¬G.Adj u v := by
    intro u v hu hv huv
    simp only [Finset.mem_union, not_or] at hu hv
    have hs_not_mem : s(u, v) ∉ M₂ := by
      intro hmem
      exact hu.2 (Finset.mem_biUnion.mpr ⟨s(u, v), hmem, by simp⟩)
    have hdisj : ∀ e ∈ M₂, Disjoint (s(u, v)).toFinset e.toFinset := by
      intro e he
      rw [Finset.disjoint_left]
      intro x hxs hxe
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hxs
      have hxV₂ : x ∈ V₂ := Finset.mem_biUnion.mpr ⟨e, he, hxe⟩
      rcases hxs with rfl | rfl
      · exact hu.2 hxV₂
      · exact hv.2 hxV₂
    have hprop' : IsMatchOut (insert s(u, v) M₂) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · refine ⟨(SimpleGraph.mem_edgeSet G).mpr huv, ?_⟩
          intro x hx
          simp only [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact hu.1
          · exact hv.1
        · exact hM₂_prop.1 e he'
      · intro e₁ he₁ e₂ he₂ hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at he₁ he₂
        rcases he₁ with rfl | he₁' <;> rcases he₂ with rfl | he₂'
        · exact absurd rfl hne
        · exact hdisj e₂ he₂'
        · exact (hdisj e₁ he₁').symm
        · exact hM₂_disj he₁' he₂' hne
    have hle : (insert s(u, v) M₂).card ≤ ℳ.sup Finset.card :=
      Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprop'⟩)
    rw [Finset.card_insert_of_notMem hs_not_mem, ← hM₂_max] at hle
    omega
  -- Step 4: Choose a common neighbor cn₂ e ∈ V₁ for each e ∈ M₂.
  have hcn₂_ex : ∀ e ∈ M₂, ∃ w ∈ V₁, ∀ x ∈ e, G.Adj x w := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp (hM₂_edges _ he)
      obtain ⟨w, haw, hbw⟩ := exists_common_neighbor_of_isQBasic hG hab
      have hwV₁ : w ∈ V₁ := by
        by_contra hw'
        exact hV₁_compl_tf a b w (hM₂_out _ he a (by simp)) (hM₂_out _ he b (by simp)) hw'
          ⟨hab, haw, hbw⟩
      refine ⟨w, hwV₁, ?_⟩
      intro x hx
      simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
  let cn₂ : Sym2 V → V := fun e ↦
    if he : e ∈ M₂ then (hcn₂_ex e he).choose else e.out.1
  have hcn₂_mem : ∀ e ∈ M₂, cn₂ e ∈ V₁ := by
    intro e he
    simp only [cn₂, dite_eq_left he]
    exact (hcn₂_ex e he).choose_spec.1
  have hcn₂_adj : ∀ e ∈ M₂, ∀ x ∈ e, G.Adj x (cn₂ e) := by
    intro e he
    simp only [cn₂, dite_eq_left he]
    exact (hcn₂_ex e he).choose_spec.2
  -- Step 5: Define W as the remaining edges inside V₁ or between V₁ and V₂.
  let W : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦
      (∀ x ∈ e, x ∈ V₁ ∨ x ∈ V₂) ∧
      e ∉ triangleFamilyEdges T₁ ∧
      e ∉ M₂ ∧
      e ∉ matchingCommonNeighborEdges M₂ cn₂
  have hW_edges : ∀ e ∈ W, e ∈ G.edgeSet := fun e he ↦
    SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  have hW_verts : ∀ e ∈ W, ∀ x ∈ e, x ∈ V₁ ∨ x ∈ V₂ := fun e he ↦
    (Finset.mem_filter.mp he).2.1
  have hW_disj_T₁ : Disjoint W (triangleFamilyEdges T₁) := by
    rw [Finset.disjoint_left]
    intro e he; exact (Finset.mem_filter.mp he).2.2.1
  have hW_disj_M₂ : Disjoint W M₂ := by
    rw [Finset.disjoint_left]
    intro e he; exact (Finset.mem_filter.mp he).2.2.2.1
  have hW_disj_cn₂ : Disjoint W (matchingCommonNeighborEdges M₂ cn₂) := by
    rw [Finset.disjoint_left]
    intro e he; exact (Finset.mem_filter.mp he).2.2.2.2
  -- Helper: any vertex in V₂ keeps its M₂-cn₂ triangle when deleting f ∉ M₂ ∪ cn₂Edges.
  have hV₂_survives : ∀ f : Sym2 V, f ∉ M₂ → f ∉ matchingCommonNeighborEdges M₂ cn₂ →
      ∀ x ∈ V₂, inTriangle (G.deleteEdges {f}) x := by
    intro f hfM hfcn x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨m, hm, hxm⟩
    have hnd : ¬m.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet G (hM₂_edges m hm)
    obtain ⟨y, _, hm_eq⟩ := exists_other_endpoint hnd (Sym2.mem_toFinset.mp hxm)
    have hxy : G.Adj x y := (SimpleGraph.mem_edgeSet G).mp (hm_eq ▸ hM₂_edges m hm)
    have hx_cn : G.Adj x (cn₂ m) := hcn₂_adj m hm x (by rw [hm_eq]; simp)
    have hy_cn : G.Adj y (cn₂ m) := hcn₂_adj m hm y (by rw [hm_eq]; simp)
    refine inTriangle_deleteEdges_of_not_mem hxy hx_cn hy_cn ?_ ?_ ?_
    · exact fun heq ↦ hfM (heq ▸ hm_eq ▸ hm)
    · exact fun heq ↦ hfcn (mem_matchingCommonNeighborEdges_iff.mpr
        ⟨m, hm, x, by rw [hm_eq]; simp, heq⟩)
    · exact fun heq ↦ hfcn (mem_matchingCommonNeighborEdges_iff.mpr
        ⟨m, hm, y, by rw [hm_eq]; simp, heq⟩)
  -- Step 6: For each e ∈ W, pick a witness v_e ∈ triangleVertices G \ (V₁ ∪ V₂).
  have hvOfW_ex : ∀ e ∈ W, ∃ v ∈ triangleVertices G,
      v ∉ V₁ ∧ v ∉ V₂ ∧ (∀ x ∈ e, G.Adj v x) ∧ (∀ x : V, G.Adj v x → x ∈ e) := by
    intro e he
    have heG : e ∈ G.edgeSet := hW_edges e he
    have hlt : triangleVertexCount (G.deleteEdges {e}) < triangleVertexCount G := by
      rw [hG.1]
      exact hG.2 e heG
    have hnot_sub : ¬(triangleVertices G ⊆ triangleVertices (G.deleteEdges {e})) := by
      intro hsub
      exact (Finset.card_le_card hsub).not_gt hlt
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨v, hvG, hvDel⟩
    rw [mem_triangleVertices_iff] at hvDel
    have hv1 : v ∉ V₁ := fun h ↦
      hvDel (inTriangle_deleteEdges_of_triangle_in_T₁ hT₁_fam
        (Finset.disjoint_left.mp hW_disj_T₁ he) h)
    have hv2 : v ∉ V₂ := fun h ↦
      hvDel (hV₂_survives e (Finset.disjoint_left.mp hW_disj_M₂ he)
        (Finset.disjoint_left.mp hW_disj_cn₂ he) v h)
    have hv_not_e : v ∉ e := by
      intro hve
      rcases hW_verts e he v hve with h | h
      · exact hv1 h
      · exact hv2 h
    have htri_forces : ∀ a b : V, G.Adj v a → G.Adj v b → G.Adj a b → s(a, b) = e := by
      intro a b hva hvb hab
      by_contra hne
      apply hvDel
      refine inTriangle_deleteEdges_of_not_mem hva hvb hab ?_ ?_ hne
      · intro h; exact hv_not_e (h ▸ by simp)
      · intro h; exact hv_not_e (h ▸ by simp)
    have hadj_all : ∀ x ∈ e, G.Adj v x := by
      rcases (mem_triangleVertices_iff G v).mp hvG with ⟨a, b, hva, hvb, hab⟩
      have heq := htri_forces a b hva hvb hab
      intro x hx
      rw [← heq, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have honly : ∀ x : V, G.Adj v x → x ∈ e := by
      intro x hvx
      obtain ⟨y, hvy, hxy⟩ := exists_common_neighbor_of_isQBasic hG hvx
      rw [← htri_forces x y hvx hvy hxy]
      simp
    exact ⟨v, hvG, hv1, hv2, hadj_all, honly⟩
  let vOfW : Sym2 V → V := fun e ↦
    if he : e ∈ W then (hvOfW_ex e he).choose else e.out.1
  have hvOfW_spec : ∀ e ∈ W, vOfW e ∈ triangleVertices G ∧ vOfW e ∉ V₁ ∧ vOfW e ∉ V₂ ∧
      (∀ x ∈ e, G.Adj (vOfW e) x) ∧ (∀ x : V, G.Adj (vOfW e) x → x ∈ e) := by
    intro e he
    simp only [vOfW, dite_eq_left he]
    exact (hvOfW_ex e he).choose_spec
  have hvOfW_inj : Set.InjOn vOfW (W : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ heq
    have hs₁ := hvOfW_spec e₁ he₁
    have hs₂ := hvOfW_spec e₂ he₂
    exact Sym2.ext_iff.mpr fun x ↦
      ⟨fun h ↦ hs₂.2.2.2.2 x (heq ▸ hs₁.2.2.2.1 x h),
       fun h ↦ hs₁.2.2.2.2 x (heq.symm ▸ hs₂.2.2.2.1 x h)⟩
  let V₃₁ : Finset V := W.image vOfW
  let V₃₂ : Finset V := triangleVertices G \ (V₁ ∪ V₂ ∪ V₃₁)
  have hV₃₁_sub : V₃₁ ⊆ triangleVertices G := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    exact (hvOfW_spec e he).1
  have disj₁₃₁ : Disjoint V₁ V₃₁ := by
    rw [Finset.disjoint_right]
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    exact (hvOfW_spec e he).2.1
  have disj₂₃₁ : Disjoint V₂ V₃₁ := by
    rw [Finset.disjoint_right]
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    exact (hvOfW_spec e he).2.2.1
  have disj₁₃₂ : Disjoint V₁ V₃₂ := by
    rw [Finset.disjoint_right]
    intro v hv h1
    exact (Finset.mem_sdiff.mp hv).2 (by simp [h1])
  have disj₂₃₂ : Disjoint V₂ V₃₂ := by
    rw [Finset.disjoint_right]
    intro v hv h2
    exact (Finset.mem_sdiff.mp hv).2 (by simp [h2])
  have disj₃₁₃₂ : Disjoint V₃₁ V₃₂ := by
    rw [Finset.disjoint_right]
    intro v hv h31
    exact (Finset.mem_sdiff.mp hv).2 (by simp [h31])
  have union_eq : V₁ ∪ V₂ ∪ V₃₁ ∪ V₃₂ = triangleVertices G := by
    have hsub1231 : V₁ ∪ V₂ ∪ V₃₁ ⊆ triangleVertices G :=
      Finset.union_subset (Finset.union_subset hV₁_sub hV₂_sub) hV₃₁_sub
    exact Finset.union_sdiff_of_subset hsub1231
  have hV₃_indep : ∀ u ∈ V₃₁ ∪ V₃₂, ∀ v ∈ V₃₁ ∪ V₃₂, ¬G.Adj u v := by
    intro u hu v hv
    have hu' : u ∉ V₁ ∪ V₂ := by
      simp only [Finset.mem_union] at hu ⊢
      rintro (h1 | h2)
      · rcases hu with h31 | h32
        · exact Finset.disjoint_left.mp disj₁₃₁ h1 h31
        · exact Finset.disjoint_left.mp disj₁₃₂ h1 h32
      · rcases hu with h31 | h32
        · exact Finset.disjoint_left.mp disj₂₃₁ h2 h31
        · exact Finset.disjoint_left.mp disj₂₃₂ h2 h32
    have hv' : v ∉ V₁ ∪ V₂ := by
      simp only [Finset.mem_union] at hv ⊢
      rintro (h1 | h2)
      · rcases hv with h31 | h32
        · exact Finset.disjoint_left.mp disj₁₃₁ h1 h31
        · exact Finset.disjoint_left.mp disj₁₃₂ h1 h32
      · rcases hv with h31 | h32
        · exact Finset.disjoint_left.mp disj₂₃₁ h2 h31
        · exact Finset.disjoint_left.mp disj₂₃₂ h2 h32
    exact hCompl_indep u v hu' hv'
  -- Invert vOfW on V₃₁ to define wOf.
  let wOf : V → Sym2 V := fun v ↦
    if hv : v ∈ V₃₁ then (Finset.mem_image.mp hv).choose else s(v, v)
  have hwOf_mem : ∀ v ∈ V₃₁, wOf v ∈ W := by
    intro v hv
    simp only [wOf, dite_eq_left hv]
    exact (Finset.mem_image.mp hv).choose_spec.1
  have hwOf_vOfW : ∀ v ∈ V₃₁, vOfW (wOf v) = v := by
    intro v hv
    simp only [wOf, dite_eq_left hv]
    exact (Finset.mem_image.mp hv).choose_spec.2
  have hwOf_bij : Set.BijOn wOf (V₃₁ : Set V) (W : Set (Sym2 V)) := by
    refine ⟨fun v hv ↦ hwOf_mem v hv, ?_, ?_⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      rw [← hwOf_vOfW v₁ hv₁, ← hwOf_vOfW v₂ hv₂, heq]
    · intro e he
      have hv : vOfW e ∈ V₃₁ := Finset.mem_image_of_mem vOfW he
      refine ⟨vOfW e, hv, ?_⟩
      exact hvOfW_inj (hwOf_mem _ hv) he (hwOf_vOfW _ hv)
  have hwOf_adj : ∀ v ∈ V₃₁, ∀ x ∈ wOf v, G.Adj v x := by
    intro v hv x hx
    have hs := hvOfW_spec (wOf v) (hwOf_mem v hv)
    rw [hwOf_vOfW v hv] at hs
    exact hs.2.2.2.1 x hx
  have hwOf_only : ∀ v ∈ V₃₁, ∀ x : V, G.Adj v x → x ∈ wOf v := by
    intro v hv x hx
    have hs := hvOfW_spec (wOf v) (hwOf_mem v hv)
    rw [hwOf_vOfW v hv] at hs
    exact hs.2.2.2.2 x hx
  -- Step 7: For each v ∈ V₃₂, choose base₃₂ v and prove deg(v) = 2.
  have hbase₃₂_ex : ∀ v ∈ V₃₂, ∃ e ∈
      triangleFamilyEdges T₁ ∪ matchingCommonNeighborEdges M₂ cn₂ ∪ W,
      (∀ x ∈ e, G.Adj v x) ∧ (∀ x : V, G.Adj v x → x ∈ e) := by
    intro v hv
    have hvG : v ∈ triangleVertices G := (Finset.mem_sdiff.mp hv).1
    have hv_not1231 : v ∉ V₁ ∪ V₂ ∪ V₃₁ := (Finset.mem_sdiff.mp hv).2
    have hv_not12 : v ∉ V₁ ∪ V₂ := fun h ↦ hv_not1231 (Finset.mem_union_left _ h)
    have hv_not1 : v ∉ V₁ := fun h ↦ hv_not12 (Finset.mem_union_left _ h)
    rcases (mem_triangleVertices_iff G v).mp hvG with ⟨a, b, hva, hvb, hab⟩
    have ha12 : a ∈ V₁ ∪ V₂ := by
      by_contra ha'
      exact hCompl_indep v a hv_not12 ha' hva
    have hb12 : b ∈ V₁ ∪ V₂ := by
      by_contra hb'
      exact hCompl_indep v b hv_not12 hb' hvb
    have hsab_not_M₂ : s(a, b) ∉ M₂ := by
      intro hm
      exact hV₁_compl_tf v a b hv_not1 (hM₂_out _ hm a (by simp)) (hM₂_out _ hm b (by simp))
        ⟨hva, hvb, hab⟩
    have hsab_mem : s(a, b) ∈
        triangleFamilyEdges T₁ ∪ matchingCommonNeighborEdges M₂ cn₂ ∪ W := by
      by_cases h1 : s(a, b) ∈ triangleFamilyEdges T₁
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : s(a, b) ∈ matchingCommonNeighborEdges M₂ cn₂
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · refine Finset.mem_union_right _ ?_
          rw [Finset.mem_filter]
          refine ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr hab), ?_,
            h1, hsab_not_M₂, h2⟩
          intro x hx
          simp only [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_union.mp ha12
          · exact Finset.mem_union.mp hb12
    refine ⟨s(a, b), hsab_mem, ?_, ?_⟩
    · intro x hx
      simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro c hvc
      by_contra hc_not
      have hlt : triangleVertexCount (G.deleteEdges {s(v, c)}) < triangleVertexCount G := by
        rw [hG.1]
        exact hG.2 s(v, c) ((SimpleGraph.mem_edgeSet G).mpr hvc)
      have hsub : triangleVertices G ⊆ triangleVertices (G.deleteEdges {s(v, c)}) := by
        intro w hw
        rw [mem_triangleVertices_iff]
        rw [← union_eq] at hw
        simp only [Finset.mem_union] at hw
        rcases hw with ((hw1 | hw2) | hw31) | hw32
        · refine inTriangle_deleteEdges_of_triangle_in_T₁ hT₁_fam ?_ hw1
          intro hm
          rw [mem_triangleFamilyEdges_iff] at hm
          rcases hm with ⟨t, ht, _, hmem⟩
          exact hv_not1 (Finset.mem_biUnion.mpr ⟨t, ht, hmem v (by simp)⟩)
        · refine hV₂_survives s(v, c) ?_ ?_ w hw2
          · intro hm
            exact hv_not12 (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨s(v, c), hm, by simp⟩))
          · intro hm
            rw [mem_matchingCommonNeighborEdges_iff] at hm
            rcases hm with ⟨m, hm, x, hxm, heq⟩
            have hv_in : v ∈ s(x, cn₂ m) := heq ▸ (by simp)
            simp only [Sym2.mem_iff] at hv_in
            rcases hv_in with rfl | rfl
            · exact hv_not12 (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨m, hm, Sym2.mem_toFinset.mpr hxm⟩))
            · exact hv_not1 (hcn₂_mem m hm)
        · have heW := hwOf_mem w hw31
          have heG := hW_edges _ heW
          induction hwe : wOf w using Sym2.ind with
          | _ p q =>
            have hpq : G.Adj p q := (SimpleGraph.mem_edgeSet G).mp (hwe ▸ heG)
            have hwp : G.Adj w p := hwOf_adj w hw31 p (by rw [hwe]; simp)
            have hwq : G.Adj w q := hwOf_adj w hw31 q (by rw [hwe]; simp)
            have hv_ne_w : v ≠ w := fun h ↦ Finset.disjoint_right.mp disj₃₁₃₂ hv (h ▸ hw31)
            have hv_ne_p : v ≠ p := by
              intro h; subst h
              exact hv_not12 (Finset.mem_union.mpr (hW_verts _ heW v (by rw [hwe]; simp)))
            have hv_ne_q : v ≠ q := by
              intro h; subst h
              exact hv_not12 (Finset.mem_union.mpr (hW_verts _ heW v (by rw [hwe]; simp)))
            refine inTriangle_deleteEdges_of_not_mem hwp hwq hpq ?_ ?_ ?_
            · intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hv_ne_w h1.symm
              · exact hv_ne_p h2.symm
            · intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hv_ne_w h1.symm
              · exact hv_ne_q h2.symm
            · intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hv_ne_p h1.symm
              · exact hv_ne_q h2.symm
        · by_cases hwv : w = v
          · subst w
            refine inTriangle_deleteEdges_of_not_mem hva hvb hab ?_ ?_ ?_
            · intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, hac⟩ | ⟨_, hav⟩
              · exact hc_not (hac ▸ by simp)
              · exact hva.ne hav.symm
            · intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, hbc⟩ | ⟨_, hbv⟩
              · exact hc_not (hbc ▸ by simp)
              · exact hvb.ne hbv.symm
            · intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨hav, _⟩ | ⟨_, hbv⟩
              · exact hva.ne hav.symm
              · exact hvb.ne hbv.symm
          · rcases (mem_triangleVertices_iff G w).mp (Finset.mem_sdiff.mp hw32).1 with
              ⟨p, r, hwp, hwr, hpr⟩
            have hw_not12 : w ∉ V₁ ∪ V₂ := fun h ↦
              (Finset.mem_sdiff.mp hw32).2 (Finset.mem_union_left _ h)
            have hp12 : p ∈ V₁ ∪ V₂ := by
              by_contra hp'; exact hCompl_indep w p hw_not12 hp' hwp
            have hr12 : r ∈ V₁ ∪ V₂ := by
              by_contra hr'; exact hCompl_indep w r hw_not12 hr' hwr
            have hv_ne_p : v ≠ p := fun h ↦ hv_not12 (h ▸ hp12)
            have hv_ne_r : v ≠ r := fun h ↦ hv_not12 (h ▸ hr12)
            refine inTriangle_deleteEdges_of_not_mem hwp hwr hpr ?_ ?_ ?_
            · intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hwv h1
              · exact hv_ne_p h2.symm
            · intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hwv h1
              · exact hv_ne_r h2.symm
            · intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hv_ne_p h1.symm
              · exact hv_ne_r h2.symm
      exact (Finset.card_le_card hsub).not_gt hlt
  let base₃₂ : V → Sym2 V := fun v ↦
    if hv : v ∈ V₃₂ then (hbase₃₂_ex v hv).choose else s(v, v)
  have hbase₃₂_mem : ∀ v ∈ V₃₂,
      base₃₂ v ∈ triangleFamilyEdges T₁ ∪ matchingCommonNeighborEdges M₂ cn₂ ∪ W := by
    intro v hv
    simp only [base₃₂, dite_eq_left hv]
    exact (hbase₃₂_ex v hv).choose_spec.1
  have hbase₃₂_adj : ∀ v ∈ V₃₂, ∀ x ∈ base₃₂ v, G.Adj v x := by
    intro v hv
    simp only [base₃₂, dite_eq_left hv]
    exact (hbase₃₂_ex v hv).choose_spec.2.1
  have hbase₃₂_only : ∀ v ∈ V₃₂, ∀ x : V, G.Adj v x → x ∈ base₃₂ v := by
    intro v hv
    simp only [base₃₂, dite_eq_left hv]
    exact (hbase₃₂_ex v hv).choose_spec.2.2
  -- Step 8: Edge partition completeness.
  have hedge_cover : ∀ e ∈ G.edgeSet,
      e ∈ triangleFamilyEdges T₁ ∪ M₂ ∪ matchingCommonNeighborEdges M₂ cn₂ ∪
        W ∪ vertexEdgeStars V₃₁ wOf ∪ vertexEdgeStars V₃₂ base₃₂ := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp he
      obtain ⟨huG, hvG⟩ := adj_mem_triangleVertices_of_isQBasic hG huv
      rw [← union_eq] at huG hvG
      by_cases hu31 : u ∈ V₃₁
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact mem_vertexEdgeStars_iff.mpr ⟨u, hu31, v, hwOf_only u hu31 v huv, rfl⟩
      · by_cases hv31 : v ∈ V₃₁
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact mem_vertexEdgeStars_iff.mpr
            ⟨v, hv31, u, hwOf_only v hv31 u huv.symm, Sym2.eq_swap⟩
        · by_cases hu32 : u ∈ V₃₂
          · refine Finset.mem_union_right _ ?_
            exact mem_vertexEdgeStars_iff.mpr ⟨u, hu32, v, hbase₃₂_only u hu32 v huv, rfl⟩
          · by_cases hv32 : v ∈ V₃₂
            · refine Finset.mem_union_right _ ?_
              exact mem_vertexEdgeStars_iff.mpr
                ⟨v, hv32, u, hbase₃₂_only v hv32 u huv.symm, Sym2.eq_swap⟩
            · have hu12 : u ∈ V₁ ∨ u ∈ V₂ := by
                simp only [Finset.mem_union, hu31, hu32, or_false] at huG
                exact huG
              have hv12 : v ∈ V₁ ∨ v ∈ V₂ := by
                simp only [Finset.mem_union, hv31, hv32, or_false] at hvG
                exact hvG
              by_cases h1 : s(u, v) ∈ triangleFamilyEdges T₁
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _ h1))))
              · by_cases h2 : s(u, v) ∈ M₂
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_left _ (Finset.mem_union_right _ h2))))
                · by_cases h3 : s(u, v) ∈ matchingCommonNeighborEdges M₂ cn₂
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_right _ h3)))
                  · refine Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_right _ ?_))
                    rw [Finset.mem_filter]
                    refine ⟨SimpleGraph.mem_edgeFinset.mpr he, ?_, h1, h2, h3⟩
                    intro x hx
                    simp only [Sym2.mem_iff] at hx
                    rcases hx with rfl | rfl <;> assumption
  exact ⟨{
    V₁ := V₁
    V₂ := V₂
    V₃₁ := V₃₁
    V₃₂ := V₃₂
    disj₁₂ := disj₁₂
    disj₁₃₁ := disj₁₃₁
    disj₁₃₂ := disj₁₃₂
    disj₂₃₁ := disj₂₃₁
    disj₂₃₂ := disj₂₃₂
    disj₃₁₃₂ := disj₃₁₃₂
    union_eq := union_eq
    T₁ := T₁
    hT₁_fam := hT₁_fam
    hT₁_cover := rfl
    hV₁_compl_tf := hV₁_compl_tf
    M₂ := M₂
    hM₂_edges := hM₂_edges
    hM₂_disj := hM₂_disj
    hM₂_cover := rfl
    hV₂_no_extra := hV₂_no_extra
    hV₃_indep := hV₃_indep
    cn₂ := cn₂
    hcn₂_mem := hcn₂_mem
    hcn₂_adj := hcn₂_adj
    W := W
    hW_edges := hW_edges
    hW_verts := hW_verts
    hW_disj_T₁ := hW_disj_T₁
    hW_disj_M₂ := hW_disj_M₂
    hW_disj_cn₂ := hW_disj_cn₂
    wOf := wOf
    hwOf_bij := hwOf_bij
    hwOf_adj := hwOf_adj
    hwOf_only := hwOf_only
    base₃₂ := base₃₂
    hbase₃₂_mem := hbase₃₂_mem
    hbase₃₂_adj := hbase₃₂_adj
    hbase₃₂_only := hbase₃₂_only
    hedge_cover := hedge_cover
  }⟩

end ExistenceProof

/-! ### 3. `HasQBasicConfig` and Basic Configuration Properties -/

section ConfigProperties

/-- A $q$-basic graph `G` has configuration `(ℓ₁, ℓ₂, ℓ₃₁, ℓ₃₂)` if it admits a
`QBasicDecomp G` whose four vertex parts have cardinalities `ℓ₁`, `ℓ₂`, `ℓ₃₁`, `ℓ₃₂`. -/
def HasQBasicConfig {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) : Prop :=
  IsQBasic G q ∧ ∃ d : QBasicDecomp G,
    d.V₁.card = ℓ₁ ∧ d.V₂.card = ℓ₂ ∧ d.V₃₁.card = ℓ₃₁ ∧ d.V₃₂.card = ℓ₃₂

/-- Definitional expansion of `HasQBasicConfig`. -/
theorem hasQBasicConfig_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) :
    HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ =
      (IsQBasic G q ∧ ∃ d : QBasicDecomp G,
        d.V₁.card = ℓ₁ ∧ d.V₂.card = ℓ₂ ∧ d.V₃₁.card = ℓ₃₁ ∧ d.V₃₂.card = ℓ₃₂) := by
  rw [HasQBasicConfig]

/-- Characterization of `HasQBasicConfig`. -/
@[simp]
theorem hasQBasicConfig_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) :
    HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ ↔
      IsQBasic G q ∧ ∃ d : QBasicDecomp G,
        d.V₁.card = ℓ₁ ∧ d.V₂.card = ℓ₂ ∧ d.V₃₁.card = ℓ₃₁ ∧ d.V₃₂.card = ℓ₃₂ := by
  rw [hasQBasicConfig_def]

/-- Every $q$-basic graph admits some `(ℓ₁, ℓ₂, ℓ₃₁, ℓ₃₂)` configuration. -/
theorem exists_hasQBasicConfig_of_isQBasic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {q : ℕ} (hG : IsQBasic G q) :
    ∃ ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ, HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ := by
  obtain ⟨d⟩ := exists_qBasicDecomp hG
  exact ⟨d.V₁.card, d.V₂.card, d.V₃₁.card, d.V₃₂.card,
    (hasQBasicConfig_iff G q _ _ _ _).mpr ⟨hG, d, rfl, rfl, rfl, rfl⟩⟩

/-- In any `QBasicDecomp G`, `V₁.card = 3 * T₁.card`. -/
theorem QBasicDecomp.card_V₁_eq_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : QBasicDecomp G) : d.V₁.card = 3 * d.T₁.card := by
  rw [← d.hT₁_cover, Finset.card_biUnion d.hT₁_fam.2]
  have h3 : ∀ t ∈ d.T₁, (id t).card = 3 := fun t ht ↦ (d.hT₁_fam.1 t ht).card_eq
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]

/-- In any `QBasicDecomp G`, `V₂.card = 2 * M₂.card`. -/
theorem QBasicDecomp.card_V₂_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : QBasicDecomp G) : d.V₂.card = 2 * d.M₂.card := by
  rw [← d.hM₂_cover, Finset.card_biUnion d.hM₂_disj]
  have h2 : ∀ e ∈ d.M₂, e.toFinset.card = 2 := fun e he ↦
    Sym2.card_toFinset_of_not_isDiag e
      (SimpleGraph.not_isDiag_of_mem_edgeSet G (d.hM₂_edges e he))
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- In any `QBasicDecomp G`, the four part cardinalities sum to `triangleVertexCount G`. -/
theorem QBasicDecomp.card_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : QBasicDecomp G) :
    d.V₁.card + d.V₂.card + d.V₃₁.card + d.V₃₂.card = triangleVertexCount G := by
  rw [triangleVertexCount_def, ← d.union_eq]
  have hd₁₂₃₁ : Disjoint (d.V₁ ∪ d.V₂) d.V₃₁ :=
    Finset.disjoint_union_left.mpr ⟨d.disj₁₃₁, d.disj₂₃₁⟩
  have hd₁₂₃₁₃₂ : Disjoint (d.V₁ ∪ d.V₂ ∪ d.V₃₁) d.V₃₂ :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨d.disj₁₃₂, d.disj₂₃₂⟩, d.disj₃₁₃₂⟩
  rw [Finset.card_union_of_disjoint hd₁₂₃₁₃₂, Finset.card_union_of_disjoint hd₁₂₃₁,
    Finset.card_union_of_disjoint d.disj₁₂]

/-- The configuration parameters sum to `q`. -/
theorem HasQBasicConfig.sum_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (h : HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q := by
  rcases (hasQBasicConfig_iff G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).mp h with ⟨hG, d, rfl, rfl, rfl, rfl⟩
  rw [d.card_sum_eq, hG.1]

/-- `3` divides `ℓ₁`. -/
theorem HasQBasicConfig.three_dvd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (h : HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    3 ∣ ℓ₁ := by
  rcases (hasQBasicConfig_iff G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).mp h with ⟨_, d, rfl, _, _, _⟩
  exact ⟨d.T₁.card, d.card_V₁_eq_three_mul⟩

/-- `2` divides `ℓ₂`. -/
theorem HasQBasicConfig.two_dvd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (h : HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    2 ∣ ℓ₂ := by
  rcases (hasQBasicConfig_iff G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).mp h with ⟨_, d, _, rfl, _, _⟩
  exact ⟨d.M₂.card, d.card_V₂_eq_two_mul⟩

/-- `ℓ₁` is bounded by `3 * disjointTriangleCount G`. -/
theorem HasQBasicConfig.le_three_mul_disjointTriangleCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (h : HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    ℓ₁ ≤ 3 * disjointTriangleCount G := by
  rcases (hasQBasicConfig_iff G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).mp h with ⟨_, d, rfl, _, _, _⟩
  rw [d.card_V₁_eq_three_mul]
  exact Nat.mul_le_mul_left 3 d.hT₁_fam.card_le_disjointTriangleCount

end ConfigProperties

end Papers.arxiv_2406_17390
