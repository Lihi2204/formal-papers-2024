module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagdeep Singh, Vaidy Sivaraman,
   "Edge-apexing in hereditary classes of graphs", arXiv:2403.09456,
   https://arxiv.org/abs/2403.09456, DOI: https://doi.org/10.1016/j.disc.2024.114234. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.EdgeApex

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Edge-Apex Cographs: Recursive Generation, Forbidden Subgraph Bounds, and Bridge Deletion

Formalization of Sections 1–2 and Lemmas 3.2 and 3.4 of Jagdeep Singh and Vaidy Sivaraman,
*Edge-apexing in hereditary classes of graphs* (`arXiv:2403.09456`).

## Main declarations

- **`P₄` helpers**: `isoInduceRange_apply`, `isoInduceRange_symm_apply`,
  `edgeSet_pathGraph_four`, `ncard_edgeSet_pathGraph_four`, `inducedEdges_range_embedding`,
  `inducedEdges_range_pathGraph_four`, `pathGraphFourEmbedding`,
  `pathGraphFourEmbedding_zero`, `pathGraphFourEmbedding_one`,
  `pathGraphFourEmbedding_two`, `pathGraphFourEmbedding_three`,
  `range_pathGraphFourEmbedding`, `inducedEdges_range_pathGraphFourEmbedding`,
  `complPathGraphFourEmbedding`, `exists_p4_compl_iff`.
- **Recursive $K_1$ generation**: `IsKOneComplSumGenerated`,
  `isKOneComplSumGenerated_iso_iff`, `isKOneComplSumGenerated_compl`,
  `IsKOneComplSumGenerated.join`, `IsKOneComplSumGenerated.nonempty`,
  `IsKOneComplSumGenerated.finite`, `IsKOneComplSumGenerated.isCotree`,
  `isEmpty_or_isKOneComplSumGenerated_of_isCotree`, `isKOneComplSumGenerated_of_isCotree`,
  `isKOneComplSumGenerated_iff_isCograph`,
  `isKOneComplSumGenerated_iff_isInducedSubgraphFree_pathGraph_four`,
  `isCotree_iff_isInducedSubgraphFree_pathGraph_four`.
- **`CographClass` & `IsEdgeApexCograph`**: `CographClass`,
  `isHereditaryGraphClass_cographClass`, `isForbiddenInducedSubgraph_pathGraph_four`,
  `isForbiddenInducedSubgraph_cographClass_iff`, `hasFiniteForbiddenInducedSubgraphs_cographClass`,
  `isGreatest_forbiddenInducedVertexCounts_cographClass`,
  `isGreatest_forbiddenInducedEdgeCounts_cographClass`, `IsEdgeApexCograph`,
  `edgeApexClass_cographClass_iff`, `EdgeApexAdjRel`,
  `isEdgeApexCograph_iff_or_exists_adj_of_nhd_rel`, `instDecidableIsEdgeApexCograph`,
  `isHereditaryGraphClass_edgeApexClass_cographClass`,
  `hasFiniteForbiddenInducedSubgraphs_edgeApexClass_cographClass`,
  `natCard_le_ten_of_isForbiddenInducedSubgraph_edgeApexClass_cographClass`,
  `natCard_le_eight_sub_add_two_mul_of_distinct_p4`.
- **Bridge deletion & edge-disjoint `P₄` exclusion**:
  `isCograph_deleteEdges_singleton_of_forall_p4_of_not_mem_cycle`,
  `isCograph_deleteEdges_singleton_of_forall_induce_p4_of_not_mem_cycle`,
  `eq_univ_of_edgeDisjoint_p4`, `range_union_range_eq_univ_of_disjoint_inducedEdges`,
  `not_disjoint_inducedEdges_range_of_ne_univ`, `not_exists_edgeDisjoint_p4_of_ne_univ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09456`):
- `\label{cographs_characterisation}` (Section 1, lines 113–120):
  `IsKOneComplSumGenerated`, `isKOneComplSumGenerated_iff_isCograph`,
  `isKOneComplSumGenerated_iff_isInducedSubgraphFree_pathGraph_four`,
  `isCotree_iff_isInducedSubgraphFree_pathGraph_four`.
- `\label{hereditary_apex}`, `\label{new1}`
  (Sections 1–2, lines 107–195): formalized at general hereditary-class level in
  `PaperLib.Combinatorics.HereditaryGraph.EdgeApex` and instantiated on `CographClass` as
  `isHereditaryGraphClass_edgeApexClass_cographClass`,
  `hasFiniteForbiddenInducedSubgraphs_edgeApexClass_cographClass`,
  `natCard_le_ten_of_isForbiddenInducedSubgraph_edgeApexClass_cographClass`, and
  `natCard_le_eight_sub_add_two_mul_of_distinct_p4`.
- `\label{help}` (Section 3, lines 217–220):
  `isCograph_deleteEdges_singleton_of_forall_p4_of_not_mem_cycle`,
  `isCograph_deleteEdges_singleton_of_forall_induce_p4_of_not_mem_cycle`.
- `\label{lemmaA}` (Section 3, lines 253–256): `eq_univ_of_edgeDisjoint_p4`,
  `not_exists_edgeDisjoint_p4_of_ne_univ`,
  `range_union_range_eq_univ_of_disjoint_inducedEdges`,
  `not_disjoint_inducedEdges_range_of_ne_univ`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2403_09456

open SimpleGraph

/-! ### 1. `P₄` Embeddings and Induced-Subgraph Helpers -/

section PathGraphFourHelpers

/-- Evaluation of `Embedding.isoInduceRange` on a vertex `x`. -/
theorem isoInduceRange_apply {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) (x : W) : f.isoInduceRange x = ⟨f x, ⟨x, rfl⟩⟩ :=
  Equiv.ofInjective_apply f f.injective x

/-- Evaluation of `(Embedding.isoInduceRange f).symm` on `⟨f x, hx⟩`. -/
theorem isoInduceRange_symm_apply {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) (x : W) (hx : f x ∈ Set.range f) :
    f.isoInduceRange.symm ⟨f x, hx⟩ = x := by
  apply f.isoInduceRange.injective; ext; simp [isoInduceRange_apply]

/-- The edge set of `pathGraph 4` consists of `{s(0, 1), s(1, 2), s(2, 3)}`. -/
theorem edgeSet_pathGraph_four : (pathGraph 4).edgeSet = {s(0, 1), s(1, 2), s(2, 3)} := by
  ext e; induction e using Sym2.ind with | _ i j => fin_cases i <;> fin_cases j <;> decide

/-- The number of edges of `pathGraph 4` is `3`. -/
theorem ncard_edgeSet_pathGraph_four : (pathGraph 4).edgeSet.ncard = 3 := by
  rw [edgeSet_pathGraph_four, Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]

/-- For an induced embedding `f : H ↪g G`, the induced edges of `G` on `Set.range f` are the images
of `H.edgeSet` under `Sym2.map f`. -/
theorem inducedEdges_range_embedding {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) : G.inducedEdges (Set.range f) = Sym2.map f '' H.edgeSet := by
  ext e; induction e using Sym2.ind with | _ u v =>
    rw [G.mk_mem_inducedEdges_iff]
    refine ⟨fun ⟨hadj, ⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ?_, fun ⟨e', he', heq⟩ ↦ ?_⟩
    · subst hi hj; exact ⟨s(i, j), f.map_adj_iff.mp hadj, rfl⟩
    · induction e' using Sym2.ind with | _ i j =>
        change s(f i, f j) = s(u, v) at heq
        rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> subst hu hv
        · exact ⟨f.map_adj_iff.mpr he', ⟨i, rfl⟩, ⟨j, rfl⟩⟩
        · exact ⟨(f.map_adj_iff.mpr he').symm, ⟨j, rfl⟩, ⟨i, rfl⟩⟩

/-- The induced edges on the range of any embedding `f : pathGraph 4 ↪g G` are the three path edges
`s(f 0, f 1)`, `s(f 1, f 2)`, and `s(f 2, f 3)`. -/
theorem inducedEdges_range_pathGraph_four {V : Type*} {G : SimpleGraph V} (f : pathGraph 4 ↪g G) :
    G.inducedEdges (Set.range f) = {s(f 0, f 1), s(f 1, f 2), s(f 2, f 3)} := by
  rw [inducedEdges_range_embedding, edgeSet_pathGraph_four, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton]; rfl

section Vertices
variable {V : Type*} {G : SimpleGraph V} {a b c d : V}

/-- Four vertices `a, b, c, d` with path edges `ab, bc, cd` and non-edges `ac, ad, bd` determine an
induced embedding `pathGraph 4 ↪g G` sending `0, 1, 2, 3` to `a, b, c, d`. -/
@[expose] def pathGraphFourEmbedding (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : pathGraph 4 ↪g G :=
  let f : Fin 4 → V := fun | 0 => a | 1 => b | 2 => c | 3 => d
  have hne_ab : a ≠ b := hab.ne; have hne_bc : b ≠ c := hbc.ne; have hne_cd : c ≠ d := hcd.ne
  have hne_ac : a ≠ c := fun h ↦ hnad (h ▸ hcd)
  have hne_ad : a ≠ d := fun h ↦ hnac (h ▸ hcd.symm)
  have hne_bd : b ≠ d := fun h ↦ hnad (h ▸ hab)
  { toFun := f
    inj' := fun i j hij ↦ by
      by_contra hne; fin_cases i <;> fin_cases j <;> dsimp [f] at hij
      all_goals first
        | exact hne rfl | exact hne_ab hij | exact hne_ab hij.symm
        | exact hne_bc hij | exact hne_bc hij.symm | exact hne_cd hij | exact hne_cd hij.symm
        | exact hne_ac hij | exact hne_ac hij.symm | exact hne_ad hij | exact hne_ad hij.symm
        | exact hne_bd hij | exact hne_bd hij.symm
    map_rel_iff' := fun {i j} ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [f] <;> first
        | exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
        | exact iff_of_true hab (by decide) | exact iff_of_true hab.symm (by decide)
        | exact iff_of_true hbc (by decide) | exact iff_of_true hbc.symm (by decide)
        | exact iff_of_true hcd (by decide) | exact iff_of_true hcd.symm (by decide)
        | exact iff_of_false hnac (by decide) | exact iff_of_false (mt Adj.symm hnac) (by decide)
        | exact iff_of_false hnad (by decide) | exact iff_of_false (mt Adj.symm hnad) (by decide)
        | exact iff_of_false hnbd (by decide) | exact iff_of_false (mt Adj.symm hnbd) (by decide) }

@[simp] theorem pathGraphFourEmbedding_zero (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    pathGraphFourEmbedding hab hbc hcd hnac hnad hnbd 0 = a := rfl
@[simp] theorem pathGraphFourEmbedding_one (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    pathGraphFourEmbedding hab hbc hcd hnac hnad hnbd 1 = b := rfl
@[simp] theorem pathGraphFourEmbedding_two (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    pathGraphFourEmbedding hab hbc hcd hnac hnad hnbd 2 = c := rfl
@[simp] theorem pathGraphFourEmbedding_three (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    pathGraphFourEmbedding hab hbc hcd hnac hnad hnbd 3 = d := rfl

/-- The vertex range of `pathGraphFourEmbedding` is `{a, b, c, d}`. -/
@[simp] theorem range_pathGraphFourEmbedding (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    Set.range (pathGraphFourEmbedding hab hbc hcd hnac hnad hnbd) = {a, b, c, d} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
    fun h ↦ by rcases h with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩

/-- Induced edges on the range of `pathGraphFourEmbedding` equal `{s(a, b), s(b, c), s(c, d)}`. -/
theorem inducedEdges_range_pathGraphFourEmbedding (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    G.inducedEdges (Set.range (pathGraphFourEmbedding hab hbc hcd hnac hnad hnbd)) =
      {s(a, b), s(b, c), s(c, d)} := by rw [inducedEdges_range_pathGraph_four]; simp

end Vertices

/-- Self-complementarity of `pathGraph 4`: an induced `P₄` `f` in `G` yields an induced `P₄`
`(f 1, f 3, f 0, f 2)` in `Gᶜ` with the same vertex range. -/
def complPathGraphFourEmbedding {V : Type*} {G : SimpleGraph V} (f : pathGraph 4 ↪g G) :
    pathGraph 4 ↪g Gᶜ :=
  pathGraphFourEmbedding
    ((G.compl_adj _ _).mpr ⟨f.injective.ne (by decide),
      mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 1 3)⟩)
    ((G.compl_adj _ _).mpr ⟨f.injective.ne (by decide),
      mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 3 0)⟩)
    ((G.compl_adj _ _).mpr ⟨f.injective.ne (by decide),
      mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 0 2)⟩)
    (fun h ↦ ((G.compl_adj _ _).mp h).2 (f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 0)))
    (fun h ↦ ((G.compl_adj _ _).mp h).2 (f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 2)))
    (fun h ↦ ((G.compl_adj _ _).mp h).2 (f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 3 2)))

@[simp] theorem range_complPathGraphFourEmbedding {V : Type*} {G : SimpleGraph V}
    (f : pathGraph 4 ↪g G) :
    Set.range (complPathGraphFourEmbedding f) = Set.range f := by
  ext x; simp only [Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩; fin_cases i
    exacts [⟨1, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨i, rfl⟩; fin_cases i
    exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩]

end PathGraphFourHelpers

/-! ### 2. Recursive Generation from $K_1$ and $P_4$-Free Characterization -/

section KOneComplSumGeneration

/-- Universe-polymorphic inductive predicate generating simple graphs in `Type u` from
single-vertex graphs (`[Unique V]`) using graph complementation `Gᶜ`, disjoint union `G ⊕g H`, and
graph isomorphism `G ≃g H`. -/
inductive IsKOneComplSumGenerated : ∀ {V : Type u}, SimpleGraph V → Prop
  /-- Every simple graph on a single-vertex type (`[Unique V]`) is generated from $K_1$. -/
  | single {V : Type u} [Unique V] (G : SimpleGraph V) : IsKOneComplSumGenerated G
  /-- Closure under graph complementation `Gᶜ`. -/
  | compl {V : Type u} {G : SimpleGraph V} :
      IsKOneComplSumGenerated G → IsKOneComplSumGenerated Gᶜ
  /-- Closure under disjoint union `G ⊕g H`. -/
  | sum {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsKOneComplSumGenerated G → IsKOneComplSumGenerated H → IsKOneComplSumGenerated (G ⊕g H)
  /-- Closure under graph isomorphism `G ≃g H`. -/
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsKOneComplSumGenerated G → IsKOneComplSumGenerated H

/-- Graph isomorphisms preserve and reflect `IsKOneComplSumGenerated`. -/
theorem isKOneComplSumGenerated_iso_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsKOneComplSumGenerated G ↔ IsKOneComplSumGenerated H :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- Complementation preserves and reflects `IsKOneComplSumGenerated`. -/
@[simp] theorem isKOneComplSumGenerated_compl {V : Type u} {G : SimpleGraph V} :
    IsKOneComplSumGenerated Gᶜ ↔ IsKOneComplSumGenerated G :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, .compl⟩

/-- `IsKOneComplSumGenerated` is closed under complete joins `G.join H`. -/
theorem IsKOneComplSumGenerated.join {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsKOneComplSumGenerated G) (hH : IsKOneComplSumGenerated H) :
    IsKOneComplSumGenerated (G.join H) := by
  rw [← isKOneComplSumGenerated_compl, compl_join_eq_sum_compl]; exact hG.compl.sum hH.compl

/-- Every graph generated from $K_1$ by complementation and disjoint union has a nonempty vertex
type. -/
theorem IsKOneComplSumGenerated.nonempty {V : Type u} {G : SimpleGraph V}
    (hG : IsKOneComplSumGenerated G) : Nonempty V := by
  induction hG with
  | single _ => exact inferInstance | compl _ ih => exact ih
  | sum _ _ ihG _ => exact ihG.map Sum.inl | of_iso e _ ih => exact ih.map e

/-- Every graph generated from $K_1$ by complementation and disjoint union has a finite vertex
type. -/
theorem IsKOneComplSumGenerated.finite {V : Type u} {G : SimpleGraph V}
    (hG : IsKOneComplSumGenerated G) : Finite V := by
  induction hG with
  | single _ => exact inferInstance | compl _ ih => exact ih
  | sum _ _ ihG ihH => exact @Finite.instSum _ _ ihG ihH
  | of_iso e _ ih => exact @Finite.of_equiv _ _ ih e.toEquiv

/-- Every graph generated from $K_1$ by complementation and disjoint union is cotree-generated. -/
theorem IsKOneComplSumGenerated.isCotree {V : Type u} {G : SimpleGraph V}
    (hG : IsKOneComplSumGenerated G) : G.IsCotree := by
  induction hG with
  | single G => exact .of_subsingleton G | compl _ ih => exact ih.compl
  | sum _ _ ihG ihH => exact .sum ihG ihH | of_iso e _ ih => exact .of_iso e ih

private def isoSumRightOfIsEmpty {V W : Type u} [IsEmpty V] (G : SimpleGraph V)
    (H : SimpleGraph W) : H ≃g G ⊕g H :=
  ⟨⟨.inr, fun | .inl v => isEmptyElim v | .inr w => w, fun _ ↦ rfl,
    fun | .inl v => isEmptyElim v | .inr _ => rfl⟩, by simp⟩
private def isoJoinRightOfIsEmpty {V W : Type u} [IsEmpty V] (G : SimpleGraph V)
    (H : SimpleGraph W) : H ≃g G.join H :=
  ⟨⟨.inr, fun | .inl v => isEmptyElim v | .inr w => w, fun _ ↦ rfl,
    fun | .inl v => isEmptyElim v | .inr _ => rfl⟩, by simp⟩
private def isoJoinLeftOfIsEmpty {V W : Type u} [IsEmpty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : G ≃g G.join H :=
  ⟨⟨.inl, fun | .inl v => v | .inr w => isEmptyElim w, fun _ ↦ rfl,
    fun | .inl _ => rfl | .inr w => isEmptyElim w⟩, by simp⟩

/-- Every cotree-generated graph either has an empty vertex type or is generated from $K_1$ by
complementation and disjoint union. -/
theorem isEmpty_or_isKOneComplSumGenerated_of_isCotree {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCotree) : IsEmpty V ∨ IsKOneComplSumGenerated G := by
  induction hG with
  | @of_subsingleton U _ K =>
    by_cases hE : IsEmpty U
    · exact Or.inl hE
    · obtain ⟨u₀⟩ := not_isEmpty_iff.mp hE
      exact Or.inr (@IsKOneComplSumGenerated.single U ⟨⟨u₀⟩, fun x ↦ Subsingleton.elim x u₀⟩ K)
  | @sum U₁ U₂ K₁ K₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with hE₁ | hK₁ <;> rcases ih₂ with hE₂ | hK₂
    · exact Or.inl (@instIsEmptySum _ _ hE₁ hE₂)
    · exact Or.inr (.of_iso (@isoSumRightOfIsEmpty U₁ U₂ hE₁ K₁ K₂) hK₂)
    · exact Or.inr (.of_iso ((@isoSumRightOfIsEmpty U₂ U₁ hE₂ K₂ K₁).trans Iso.sumComm) hK₁)
    · exact Or.inr (hK₁.sum hK₂)
  | @join U₁ U₂ K₁ K₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with hE₁ | hK₁ <;> rcases ih₂ with hE₂ | hK₂
    · exact Or.inl (@instIsEmptySum _ _ hE₁ hE₂)
    · exact Or.inr (.of_iso (@isoJoinRightOfIsEmpty U₁ U₂ hE₁ K₁ K₂) hK₂)
    · exact Or.inr (.of_iso (@isoJoinLeftOfIsEmpty U₁ U₂ hE₂ K₁ K₂) hK₁)
    · exact Or.inr (hK₁.join hK₂)
  | of_iso e _ ih => exact ih.imp (fun hE ↦ ⟨fun w ↦ hE.false (e.symm w)⟩) (.of_iso e)

/-- On any nonempty vertex type, every cotree-generated graph is generated from $K_1$ by
complementation and disjoint union. -/
theorem isKOneComplSumGenerated_of_isCotree {V : Type u} [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsCotree) : IsKOneComplSumGenerated G :=
  (isEmpty_or_isKOneComplSumGenerated_of_isCotree hG).resolve_left (not_isEmpty_of_nonempty V)

/-- On a nonempty finite vertex type, a simple graph is generated from $K_1$ by complementation and
disjoint union if and only if it is a cograph. -/
theorem isKOneComplSumGenerated_iff_isCograph {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : IsKOneComplSumGenerated G ↔ G.IsCograph :=
  ⟨fun h ↦ h.isCotree.isCograph, fun h ↦ isKOneComplSumGenerated_of_isCotree h.isCotree⟩

/-- On a nonempty finite vertex type, a simple graph is generated from $K_1$ by complementation and
disjoint union if and only if it contains no induced `pathGraph 4`. -/
theorem isKOneComplSumGenerated_iff_isInducedSubgraphFree_pathGraph_four {V : Type*} [Finite V]
    [Nonempty V] (G : SimpleGraph V) :
    IsKOneComplSumGenerated G ↔ G.IsInducedSubgraphFree (pathGraph 4) :=
  (isKOneComplSumGenerated_iff_isCograph G).trans (isCograph_iff_isInducedSubgraphFree G)

/-- On a finite vertex type, a simple graph is cotree-generated if and only if it contains no
induced `pathGraph 4`. -/
theorem isCotree_iff_isInducedSubgraphFree_pathGraph_four {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.IsCotree ↔ G.IsInducedSubgraphFree (pathGraph 4) :=
  isCograph_iff_isCotree.symm.trans (isCograph_iff_isInducedSubgraphFree G)

end KOneComplSumGeneration

/-! ### 3. `CographClass`, Forbidden Induced Subgraph `P₄`, and `IsEdgeApexCograph` -/

section CographClassAndEdgeApex

/-- The hereditary `GraphClass` of cographs (`P₄`-free simple graphs). -/
@[expose] def CographClass : GraphClass := fun ⦃_⦄ G ↦ G.IsCograph
lemma cographClass_def : CographClass = fun ⦃_⦄ G ↦ G.IsCograph := rfl
@[simp, grind =] theorem cographClass_apply {V : Type} (G : SimpleGraph V) :
    CographClass G ↔ G.IsCograph := Iff.rfl

/-- The class of cographs is hereditary (closed under isomorphism and induced subgraphs). -/
theorem isHereditaryGraphClass_cographClass : IsHereditaryGraphClass CographClass := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e hG ↦ e.isCograph_iff.mp hG, fun _ _ s hG ↦ hG.induce s⟩

/-- The `4`-vertex path `pathGraph 4` is a minimal forbidden induced subgraph for `CographClass`. -/
theorem isForbiddenInducedSubgraph_pathGraph_four :
    IsForbiddenInducedSubgraph CographClass (pathGraph 4) := by
  rw [isForbiddenInducedSubgraph_iff_induce_compl_singleton isHereditaryGraphClass_cographClass]
  refine ⟨not_isCograph_pathGraph_four, fun v ↦ isCograph_of_ncard_le_three ?_⟩
  classical
  have hlt : Fintype.card ↥({v}ᶜ : Set (Fin 4)) < Fintype.card (Fin 4) :=
    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := v) (by simp)
  rw [Nat.card_eq_fintype_card]; simpa using Nat.le_of_lt_succ hlt

/-- A simple graph `H` is a minimal forbidden induced subgraph for `CographClass` if and only if
`H` is isomorphic to `pathGraph 4`. -/
theorem isForbiddenInducedSubgraph_cographClass_iff {W : Type} (H : SimpleGraph W) :
    IsForbiddenInducedSubgraph CographClass H ↔ Nonempty (H ≃g pathGraph 4) := by
  refine ⟨fun hH ↦ ?_, fun ⟨e⟩ ↦
    (isHereditaryGraphClass_cographClass.isGraphClass.isForbiddenInducedSubgraph_iff e).mpr
      isForbiddenInducedSubgraph_pathGraph_four⟩
  obtain ⟨e⟩ := hH.nonempty_iso_of_isIndContained isHereditaryGraphClass_cographClass.isGraphClass
    isForbiddenInducedSubgraph_pathGraph_four.not_mem
    (not_isCograph_iff.mp fun h ↦ hH.not_mem h)
  exact ⟨e.symm⟩

/-- `CographClass` has finitely many minimal forbidden induced subgraphs up to isomorphism. -/
theorem hasFiniteForbiddenInducedSubgraphs_cographClass :
    HasFiniteForbiddenInducedSubgraphs CographClass := by
  rw [hasFiniteForbiddenInducedSubgraphs_iff_exists_natCard_bound
    isHereditaryGraphClass_cographClass]
  refine ⟨4, fun W _ H hH ↦ ?_⟩
  obtain ⟨e⟩ := (isForbiddenInducedSubgraph_cographClass_iff H).mp hH
  simpa using (Nat.card_congr e.toEquiv).le

/-- Maximum vertex count among minimal forbidden induced subgraphs for `CographClass` is `4`. -/
theorem isGreatest_forbiddenInducedVertexCounts_cographClass :
    IsGreatest (forbiddenInducedVertexCounts CographClass) 4 := by
  refine ⟨(mem_forbiddenInducedVertexCounts_iff CographClass 4).mpr
    ⟨Fin 4, inferInstance, pathGraph 4, isForbiddenInducedSubgraph_pathGraph_four, by simp⟩,
    fun n hn ↦ ?_⟩
  obtain ⟨W, _, H, hH, rfl⟩ := (mem_forbiddenInducedVertexCounts_iff CographClass n).mp hn
  obtain ⟨e⟩ := (isForbiddenInducedSubgraph_cographClass_iff H).mp hH
  simpa using (Nat.card_congr e.toEquiv).le

private lemma iso_ncard_edgeSet_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map e '' G.edgeSet = H.edgeSet := by
    ext z; induction z using Sym2.ind with | _ a b =>
      refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦
        ⟨s(e.symm a, e.symm b), e.symm.map_rel_iff.mpr hz, by simp⟩⟩
      induction w using Sym2.ind with | _ u v =>
        simpa [← hwz] using (e.map_rel_iff.mpr hw : H.Adj (e u) (e v))
  rw [← himg, Set.ncard_image_of_injective G.edgeSet (Sym2.map.injective e.injective)]

/-- Maximum edge count among minimal forbidden induced subgraphs for `CographClass` is `3`. -/
theorem isGreatest_forbiddenInducedEdgeCounts_cographClass :
    IsGreatest (forbiddenInducedEdgeCounts CographClass) 3 := by
  refine ⟨(mem_forbiddenInducedEdgeCounts_iff CographClass 3).mpr
    ⟨Fin 4, inferInstance, pathGraph 4, isForbiddenInducedSubgraph_pathGraph_four,
      ncard_edgeSet_pathGraph_four⟩, fun m hm ↦ ?_⟩
  obtain ⟨W, _, H, hH, rfl⟩ := (mem_forbiddenInducedEdgeCounts_iff CographClass m).mp hm
  obtain ⟨e⟩ := (isForbiddenInducedSubgraph_cographClass_iff H).mp hH
  rw [iso_ncard_edgeSet_eq e, ncard_edgeSet_pathGraph_four]

/-- A simple graph `G` is an **edge-apex cograph** if `G` is a cograph or `G` has an edge `e` whose
deletion `G.deleteEdges {e}` is a cograph. -/
@[expose] def IsEdgeApexCograph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsCograph ∨ ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsCograph

lemma isEdgeApexCograph_def {V : Type*} (G : SimpleGraph V) :
    IsEdgeApexCograph G = (G.IsCograph ∨ ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsCograph) := rfl
@[grind =] theorem isEdgeApexCograph_iff {V : Type*} (G : SimpleGraph V) :
    IsEdgeApexCograph G ↔ G.IsCograph ∨ ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsCograph := Iff.rfl

/-- Vertex-pair characterization of `IsEdgeApexCograph`. -/
theorem isEdgeApexCograph_iff_or_exists_adj {V : Type*} (G : SimpleGraph V) :
    IsEdgeApexCograph G ↔
      G.IsCograph ∨ ∃ u v : V, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).IsCograph := by
  rw [isEdgeApexCograph_iff]
  refine or_congr_right ⟨fun ⟨e, he, hdel⟩ ↦ ?_, fun ⟨u, v, hadj, hdel⟩ ↦ ⟨s(u, v), hadj, hdel⟩⟩
  induction e using Sym2.ind with | _ u v => exact ⟨u, v, he, hdel⟩

/-- Membership in `EdgeApexClass CographClass` coincides with `IsEdgeApexCograph`. -/
@[grind =] theorem edgeApexClass_cographClass_iff {V : Type} (G : SimpleGraph V) :
    EdgeApexClass CographClass G ↔ IsEdgeApexCograph G := by
  rw [edgeApexClass_apply, isEdgeApexCograph_iff]; simp only [cographClass_apply]

/-- Every cograph is an edge-apex cograph. -/
theorem isEdgeApexCograph_of_isCograph {V : Type*} {G : SimpleGraph V} (hG : G.IsCograph) :
    IsEdgeApexCograph G := Or.inl hG

private def deleteEdgesSingletonIso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a : Sym2 V) : G.deleteEdges {a} ≃g H.deleteEdges {Sym2.map e a} :=
  ⟨e.toEquiv, fun {u v} ↦ by
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, e.map_rel_iff, Set.mem_singleton_iff]
    exact and_congr_right' (not_congr ((Sym2.map.injective e.injective).eq_iff (a := s(u, v))))⟩

private lemma isEdgeApexCograph_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsEdgeApexCograph G) : IsEdgeApexCograph H := by
  rcases hG with hG | ⟨a, ha, hdel⟩
  · exact Or.inl (e.isCograph_iff.mp hG)
  · refine Or.inr ⟨Sym2.map e a, ?_, (deleteEdgesSingletonIso' e a).isCograph_iff.mp hdel⟩
    induction a using Sym2.ind with | _ u v => exact e.map_rel_iff.mpr ha

/-- Graph isomorphisms preserve and reflect `IsEdgeApexCograph`. -/
theorem isEdgeApexCograph_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsEdgeApexCograph G ↔ IsEdgeApexCograph H :=
  ⟨isEdgeApexCograph_of_iso e, isEdgeApexCograph_of_iso e.symm⟩

/-- Induced subgraphs of edge-apex cographs are edge-apex cographs. -/
theorem IsEdgeApexCograph.induce {V : Type*} {G : SimpleGraph V} (hG : IsEdgeApexCograph G)
    (S : Set V) : IsEdgeApexCograph (G.induce S) := by
  rcases hG with hG | ⟨e, _, hdel⟩
  · exact Or.inl (hG.induce S)
  · have hind : ((G.deleteEdges {e}).induce S).IsCograph := hdel.induce S
    by_cases heS : e ∈ G.inducedEdges S
    · induction e using Sym2.ind with | _ u v =>
        obtain ⟨hadj, hu, hv⟩ := (G.mk_mem_inducedEdges_iff S u v).mp heS
        rw [G.induce_deleteEdges_singleton_of_mem hu hv] at hind
        exact Or.inr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, hind⟩
    · exact Or.inl (G.induce_deleteEdges_singleton_of_notMem heS ▸ hind)

private lemma no_distinct_sameNhd_in_pathGraph_four {i j : Fin 4} (hne : i ≠ j) :
    ¬ ∀ k : Fin 4, (pathGraph 4).Adj i k ↔ (pathGraph 4).Adj j k := by
  revert hne; fin_cases i <;> fin_cases j <;> decide

private lemma eq_of_sameNhd_of_not_isCograph_of_deleteEdges_isCograph {V : Type*}
    {G : SimpleGraph V} {u v x : V} (hnG : ¬ G.IsCograph)
    (hdel : (G.deleteEdges {s(u, v)}).IsCograph) (hsame : ∀ z : V, G.Adj x z ↔ G.Adj u z) :
    x = u := by
  by_contra hxu; obtain ⟨f⟩ := not_isCograph_iff.mp hnG
  have hu_mem : u ∈ Set.range f := by
    by_contra hu_not; refine (isCograph_iff.mp hdel).false ⟨f.toEmbedding, fun {a b} ↦ ?_⟩
    change (G.deleteEdges {s(u, v)}).Adj (f a) (f b) ↔ (pathGraph 4).Adj a b
    rw [deleteEdges_adj, Set.mem_singleton_iff, f.map_adj_iff, and_iff_left_iff_imp]
    intro _ heq; exact (Sym2.eq_iff.mp heq).elim (fun ⟨h, _⟩ ↦ hu_not ⟨a, h⟩)
      (fun ⟨_, h⟩ ↦ hu_not ⟨b, h⟩)
  obtain ⟨i₀, hi₀⟩ := hu_mem
  have hx_not : x ∉ Set.range f := fun ⟨j₀, hj₀⟩ ↦ by
    subst hj₀; refine no_distinct_sameNhd_in_pathGraph_four
      (fun h ↦ hxu ((congrArg f h).trans hi₀)) fun k ↦ ?_
    rw [← f.map_adj_iff, ← f.map_adj_iff, hi₀]; exact hsame (f k)
  let gFun : Fin 4 → V := fun k ↦ if k = i₀ then x else f k
  have hg_inj : Function.Injective gFun := fun a b hab ↦ by
    dsimp only [gFun] at hab; split_ifs at hab with ha hb
    · exact ha.trans hb.symm
    · exact (hx_not ⟨b, hab.symm⟩).elim
    · exact (hx_not ⟨a, hab⟩).elim
    · exact f.injective hab
  have hg_not_u (k : Fin 4) : gFun k ≠ u := fun hk ↦ by
    dsimp only [gFun] at hk; split_ifs at hk with hki
    · exact hxu hk
    · exact hki (f.injective (hk.trans hi₀.symm))
  have hg_adj (a b : Fin 4) : (G.deleteEdges {s(u, v)}).Adj (gFun a) (gFun b) ↔
      (pathGraph 4).Adj a b := by
    have hne_uv : s(gFun a, gFun b) ≠ s(u, v) := fun heq ↦
      (Sym2.eq_iff.mp heq).elim (fun ⟨h, _⟩ ↦ hg_not_u a h) (fun ⟨_, h⟩ ↦ hg_not_u b h)
    simp only [deleteEdges_adj, Set.mem_singleton_iff, hne_uv, not_false_eq_true, and_true, gFun]
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · subst ha hb; simp
    · subst ha; simp only [↓reduceIte, hb, hsame, ← hi₀, f.map_adj_iff]
    · subst hb; simp only [ha, ↓reduceIte]; rw [adj_comm, hsame, adj_comm, ← hi₀, f.map_adj_iff]
    · simp only [ha, hb, ↓reduceIte, f.map_adj_iff]
  exact (isCograph_iff.mp hdel).false ⟨⟨gFun, hg_inj⟩, fun {a b} ↦ hg_adj a b⟩

/-- Auxiliary adjacency relation for computable `IsEdgeApexCograph` decidability without
`DecidableEq V`, identifying `s(u, v)` via neighborhood equivalence. -/
@[expose] def EdgeApexAdjRel {V : Type*} (G : SimpleGraph V) (u v x y : V) : Prop :=
  G.Adj x y ∧ ¬ (((∀ z, G.Adj x z ↔ G.Adj u z) ∧ (∀ z, G.Adj y z ↔ G.Adj v z)) ∨
    ((∀ z, G.Adj x z ↔ G.Adj v z) ∧ (∀ z, G.Adj y z ↔ G.Adj u z)))
lemma edgeApexAdjRel_def {V : Type*} (G : SimpleGraph V) (u v x y : V) : EdgeApexAdjRel G u v x y =
    (G.Adj x y ∧ ¬ (((∀ z, G.Adj x z ↔ G.Adj u z) ∧ (∀ z, G.Adj y z ↔ G.Adj v z)) ∨
      ((∀ z, G.Adj x z ↔ G.Adj v z) ∧ (∀ z, G.Adj y z ↔ G.Adj u z)))) := rfl
@[grind =] theorem edgeApexAdjRel_iff {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    EdgeApexAdjRel G u v x y ↔ G.Adj x y ∧
      ¬ (((∀ z, G.Adj x z ↔ G.Adj u z) ∧ (∀ z, G.Adj y z ↔ G.Adj v z)) ∨
         ((∀ z, G.Adj x z ↔ G.Adj v z) ∧ (∀ z, G.Adj y z ↔ G.Adj u z))) := Iff.rfl

/-- Computable decidability of `EdgeApexAdjRel` on finite vertex types. -/
instance instDecidableEdgeApexAdjRel {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v x y : V) : Decidable (EdgeApexAdjRel G u v x y) := by
  unfold EdgeApexAdjRel; infer_instance

/-- Finite-type characterization of `IsEdgeApexCograph` via neighborhood-twin counts and `4`-tuple
exclusion on `EdgeApexAdjRel`, avoiding any `DecidableEq V` assumption. -/
theorem isEdgeApexCograph_iff_or_exists_adj_of_nhd_rel {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEdgeApexCograph G ↔
      G.IsCograph ∨ ∃ u v : V, G.Adj u v ∧
        Fintype.card {x : V // ∀ z : V, G.Adj x z ↔ G.Adj u z} ≤ 1 ∧
        Fintype.card {y : V // ∀ z : V, G.Adj y z ↔ G.Adj v z} ≤ 1 ∧
        ∀ a b c d : V, ¬ (EdgeApexAdjRel G u v a b ∧ EdgeApexAdjRel G u v b c ∧
          EdgeApexAdjRel G u v c d ∧ ¬ EdgeApexAdjRel G u v a c ∧
          ¬ EdgeApexAdjRel G u v a d ∧ ¬ EdgeApexAdjRel G u v b d) := by
  have hcard_iff (w : V) : Fintype.card {x : V // ∀ z : V, G.Adj x z ↔ G.Adj w z} ≤ 1 ↔
      ∀ x : V, (∀ z : V, G.Adj x z ↔ G.Adj w z) → x = w := by
    rw [Fintype.card_le_one_iff]
    exact ⟨fun h x hx ↦ congrArg Subtype.val (h ⟨x, hx⟩ ⟨w, fun _ ↦ .rfl⟩),
      fun h a b ↦ Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩
  have hadj_eq {u v x y : V} (hu : ∀ q, (∀ z, G.Adj q z ↔ G.Adj u z) → q = u)
      (hv : ∀ q, (∀ z, G.Adj q z ↔ G.Adj v z) → q = v) :
      EdgeApexAdjRel G u v x y ↔ (G.deleteEdges {s(u, v)}).Adj x y := by
    simp only [EdgeApexAdjRel, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine and_congr_right' (not_congr (or_congr ?_ ?_))
    · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hu x h1, hv y h2⟩, fun ⟨rfl, rfl⟩ ↦ ⟨fun _ ↦ .rfl, fun _ ↦ .rfl⟩⟩
    · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hv x h1, hu y h2⟩, fun ⟨rfl, rfl⟩ ↦ ⟨fun _ ↦ .rfl, fun _ ↦ .rfl⟩⟩
  rw [isEdgeApexCograph_iff_or_exists_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ h.imp id fun ⟨u, v, hadj, hcu, hcv, h4⟩ ↦ ?_⟩
  · by_cases hG : G.IsCograph
    · exact Or.inl hG
    · rcases h with hG' | ⟨u, v, hadj, hdel⟩
      · exact (hG hG').elim
      · have hu : ∀ x : V, (∀ z : V, G.Adj x z ↔ G.Adj u z) → x = u := fun x hx ↦
          eq_of_sameNhd_of_not_isCograph_of_deleteEdges_isCograph hG hdel hx
        have hdel' : (G.deleteEdges {s(v, u)}).IsCograph := by rwa [Sym2.eq_swap]
        have hv : ∀ y : V, (∀ z : V, G.Adj y z ↔ G.Adj v z) → y = v := fun y hy ↦
          eq_of_sameNhd_of_not_isCograph_of_deleteEdges_isCograph hG hdel' hy
        refine Or.inr ⟨u, v, hadj, (hcard_iff u).mpr hu, (hcard_iff v).mpr hv, fun a b c d ↦ ?_⟩
        simpa only [hadj_eq hu hv] using isCograph_iff_forall_four.mp hdel a b c d
  · have hu := (hcard_iff u).mp hcu; have hv := (hcard_iff v).mp hcv
    refine ⟨u, v, hadj, isCograph_iff_forall_four.mpr fun a b c d ↦ ?_⟩
    simpa only [← hadj_eq hu hv] using h4 a b c d

/-- Computable decidability of `IsEdgeApexCograph` on finite vertex types with decidable adjacency,
requiring no `DecidableEq V` assumption. -/
instance instDecidableIsEdgeApexCograph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Decidable (IsEdgeApexCograph G) :=
  decidable_of_iff' _ (isEdgeApexCograph_iff_or_exists_adj_of_nhd_rel G)

/-- The class `EdgeApexClass CographClass` of edge-apex cographs is hereditary. -/
theorem isHereditaryGraphClass_edgeApexClass_cographClass :
    IsHereditaryGraphClass (EdgeApexClass CographClass) :=
  isHereditaryGraphClass_cographClass.edgeApexClass

/-- `EdgeApexClass CographClass` is hereditary and has finitely many minimal obstructions. -/
theorem hasFiniteForbiddenInducedSubgraphs_edgeApexClass_cographClass :
    IsHereditaryGraphClass (EdgeApexClass CographClass) ∧
      HasFiniteForbiddenInducedSubgraphs (EdgeApexClass CographClass) :=
  hasFiniteForbiddenInducedSubgraphs_edgeApexClass
    isHereditaryGraphClass_cographClass hasFiniteForbiddenInducedSubgraphs_cographClass

/-- Every finite minimal forbidden induced subgraph for `EdgeApexClass CographClass` has at most
`10 = max (2 * 4) (4 + 3 * (4 - 2))` vertices. -/
theorem natCard_le_ten_of_isForbiddenInducedSubgraph_edgeApexClass_cographClass {V : Type}
    [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) : Nat.card V ≤ 10 := by
  simpa using natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass
    isHereditaryGraphClass_cographClass isGreatest_forbiddenInducedVertexCounts_cographClass
    isGreatest_forbiddenInducedEdgeCounts_cographClass hG

/-- Distinct `P₄` pair-intersection order bound for finite minimal obstructions of
`EdgeApexClass CographClass`. -/
theorem natCard_le_eight_sub_add_two_mul_of_distinct_p4 {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) {S T : Set V} (hST : S ≠ T)
    (hS : Nonempty (G.induce S ≃g pathGraph 4)) (hT : Nonempty (G.induce T ≃g pathGraph 4)) :
    Nat.card V ≤ 4 + (4 - (S ∩ T).ncard) + (G.inducedEdges S ∩ G.inducedEdges T).ncard * 2 := by
  simpa using natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_distinct_pair
    isHereditaryGraphClass_cographClass isGreatest_forbiddenInducedVertexCounts_cographClass hG hST
    ((isForbiddenInducedSubgraph_cographClass_iff _).mpr hS)
    ((isForbiddenInducedSubgraph_cographClass_iff _).mpr hT)

end CographClassAndEdgeApex

/-! ### 4. Bridge-Edge Deletion Criterion for `G - ab` -/

section BridgeDeletionCograph

/-- If `ab` is an edge of `G` contained in every induced `P₄` of `G` and belonging to no simple
cycle of `G`, then deleting `ab` yields a cograph `(G.deleteEdges {s(a, b)}).IsCograph`. -/
theorem isCograph_deleteEdges_singleton_of_forall_p4_of_not_mem_cycle {V : Type*}
    {G : SimpleGraph V} {a b : V} (hadj : G.Adj a b)
    (hp4 : ∀ f : pathGraph 4 ↪g G, s(a, b) ∈ G.inducedEdges (Set.range f))
    (hcyc : ∀ (u : V) (p : G.Walk u u), p.IsCycle → s(a, b) ∉ p.edges) :
    (G.deleteEdges {s(a, b)}).IsCograph := by
  rw [isCograph_iff]; refine ⟨fun g ↦ ?_⟩
  have hbr : G.IsBridge s(a, b) :=
    (isBridge_iff_forall_cycle_notMem hadj).mpr fun u p hp ↦ hcyc u p hp
  have hnot_both : ¬ (a ∈ Set.range g ∧ b ∈ Set.range g) := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ by
    have hr : (G.deleteEdges {s(a, b)}).Reachable (g i) (g j) :=
      (preconnected_pathGraph 4 i j).map g.toHom
    rw [hi, hj] at hr; exact isBridge_iff.mp hbr hr
  let f : pathGraph 4 ↪g G := ⟨g.toEmbedding, fun {x y} ↦ by
    change G.Adj (g x) (g y) ↔ (pathGraph 4).Adj x y
    rw [← g.map_adj_iff, deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨h, fun heq ↦ (Sym2.eq_iff.mp heq).elim
      (fun ⟨h1, h2⟩ ↦ hnot_both ⟨⟨x, h1⟩, ⟨y, h2⟩⟩)
      (fun ⟨h1, h2⟩ ↦ hnot_both ⟨⟨y, h2⟩, ⟨x, h1⟩⟩)⟩, And.left⟩⟩
  obtain ⟨_, ha, hb⟩ := (G.mk_mem_inducedEdges_iff (Set.range f) a b).mp (hp4 f)
  exact hnot_both ⟨ha, hb⟩

/-- Induced-subset variant of `isCograph_deleteEdges_singleton_of_forall_p4_of_not_mem_cycle`. -/
theorem isCograph_deleteEdges_singleton_of_forall_induce_p4_of_not_mem_cycle {V : Type*}
    {G : SimpleGraph V} {a b : V} (hadj : G.Adj a b)
    (hp4 : ∀ S : Set V, Nonempty (G.induce S ≃g pathGraph 4) → s(a, b) ∈ G.inducedEdges S)
    (hcyc : ∀ (u : V) (p : G.Walk u u), p.IsCycle → s(a, b) ∉ p.edges) :
    (G.deleteEdges {s(a, b)}).IsCograph :=
  isCograph_deleteEdges_singleton_of_forall_p4_of_not_mem_cycle hadj
    (fun f ↦ hp4 (Set.range f) ⟨f.isoInduceRange.symm⟩) hcyc

end BridgeDeletionCograph

/-! ### 5. Edge-Disjoint `P₄` Exclusion in Minimal Edge-Apex Cograph Obstructions -/

section EdgeDisjointExclusion

/-- In a minimal forbidden induced subgraph `G` for `EdgeApexClass CographClass`, any two subsets
`S, T` inducing non-cographs with disjoint induced edge sets cover `Set.univ`. -/
theorem eq_univ_of_edgeDisjoint_p4 {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) {S T : Set V}
    (hS : ¬ (G.induce S).IsCograph) (hT : ¬ (G.induce T).IsCograph)
    (hdisj : Disjoint (G.inducedEdges S) (G.inducedEdges T)) : S ∪ T = Set.univ :=
  eq_univ_of_edgeDisjoint_not_mem isHereditaryGraphClass_cographClass hG
    (fun h ↦ hS ((cographClass_apply _).mp h)) (fun h ↦ hT ((cographClass_apply _).mp h)) hdisj

/-- Edge-disjoint induced `P₄` embeddings in a minimal obstruction cover `Set.univ`. -/
theorem range_union_range_eq_univ_of_disjoint_inducedEdges {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) {p q : pathGraph 4 ↪g G}
    (hdisj : Disjoint (G.inducedEdges (Set.range p)) (G.inducedEdges (Set.range q))) :
    Set.range p ∪ Set.range q = Set.univ :=
  eq_univ_of_edgeDisjoint_p4 hG
    (fun h ↦ not_isCograph_pathGraph_four (p.isoInduceRange.isCograph_iff.mpr h))
    (fun h ↦ not_isCograph_pathGraph_four (q.isoInduceRange.isCograph_iff.mpr h)) hdisj

/-- Two `P₄` embeddings into a proper subset `U ≠ Set.univ` of a minimal obstruction share an
induced edge. -/
theorem not_disjoint_inducedEdges_range_of_ne_univ {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) {U : Set V}
    {p q : pathGraph 4 ↪g G} (hp : Set.range p ⊆ U) (hq : Set.range q ⊆ U) (hU : U ≠ Set.univ) :
    ¬ Disjoint (G.inducedEdges (Set.range p)) (G.inducedEdges (Set.range q)) := fun hdisj ↦
  hU (Set.univ_subset_iff.mp
    (range_union_range_eq_univ_of_disjoint_inducedEdges hG hdisj ▸ Set.union_subset hp hq))

private lemma inducedEdges_range_comp_induce_subset {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {U : Set V} {A : Set U} (φ : H ↪g (G.induce U).induce A) :
    G.inducedEdges (Set.range (((Embedding.induce U).comp (Embedding.induce A)).comp φ)) ⊆
      Sym2.map (Subtype.val : U → V) '' ((G.induce U).inducedEdges A) := by
  intro e he; induction e using Sym2.ind with | _ u v =>
    obtain ⟨hadj, ⟨i, hi⟩, ⟨j, hj⟩⟩ := (G.mk_mem_inducedEdges_iff _ u v).mp he; subst hi hj
    exact ⟨s((φ i).1, (φ j).1),
      ((G.induce U).mk_mem_inducedEdges_iff A (φ i).1 (φ j).1).mpr ⟨hadj, (φ i).2, (φ j).2⟩, rfl⟩

/-- No proper induced subgraph `G.induce U` (`U ≠ Set.univ`) of a minimal forbidden induced
subgraph `G` for `EdgeApexClass CographClass` contains two edge-disjoint induced `P₄`s. -/
theorem not_exists_edgeDisjoint_p4_of_ne_univ {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) {U : Set V}
    (hU : U ≠ Set.univ) : ¬ ∃ S T : Set U, Nonempty ((G.induce U).induce S ≃g pathGraph 4) ∧
      Nonempty ((G.induce U).induce T ≃g pathGraph 4) ∧
      Disjoint ((G.induce U).inducedEdges S) ((G.induce U).inducedEdges T) := by
  rintro ⟨S, T, ⟨eS⟩, ⟨eT⟩, hdisj⟩
  let p := ((Embedding.induce U).comp (Embedding.induce S)).comp eS.symm.toEmbedding
  let q := ((Embedding.induce U).comp (Embedding.induce T)).comp eT.symm.toEmbedding
  have hp : Set.range p ⊆ U := by rintro _ ⟨i, rfl⟩; exact (eS.symm i).1.2
  have hq : Set.range q ⊆ U := by rintro _ ⟨i, rfl⟩; exact (eT.symm i).1.2
  exact not_disjoint_inducedEdges_range_of_ne_univ hG hp hq hU
    ((Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hdisj).mono
      (inducedEdges_range_comp_induce_subset eS.symm.toEmbedding)
      (inducedEdges_range_comp_induce_subset eT.symm.toEmbedding))

end EdgeDisjointExclusion

private lemma isEdgeApexCograph_pathGraph_four_witness : IsEdgeApexCograph (pathGraph 4) := by
  decide
private lemma not_isEdgeApexCograph_cycleGraph_five_witness :
    ¬ IsEdgeApexCograph (cycleGraph 5) := by decide

end Papers.arxiv_2403_09456
