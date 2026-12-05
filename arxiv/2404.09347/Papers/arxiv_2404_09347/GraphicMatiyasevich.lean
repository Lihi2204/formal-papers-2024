module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "Matroid variant of
   Matiyasevich formula and its application", arXiv:2404.09347,
   https://arxiv.org/abs/2404.09347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09347.GraphicFoundations
public import Papers.arxiv_2404_09347.MatroidMain

/-!
# Graphic Matiyasevich Formula and Factor-Graph Flow Expansion

This module formalizes Section 2.1 of E. Yu. Lerner, *Matroid variant of Matiyasevich formula and
its application* (`arXiv:2404.09347`), up through Theorem 2, in Lean with standard Lean axioms:

1. **Matiyasevich's Formula and Repaired Inverse Formula**:
   Specializes Theorem 1 of `MatroidMain` to the cycle matroid $M_G$ and bond matroid $M_G^*$ of a
   finite multigraph $G$, expressing $P_G(q)$ through edge-induced subgraph flow polynomials
   $F_{H(A)}(q)$ and $F_G(q)$ through edge-induced subgraph chromatic polynomials $P_{H(A)}(q)$.
2. **Connected Vertex Partitions and Factor-Graph Flow Expansion**:
   Defines `IsConnectedVertexPartition` and `internalEdges`, constructs a bijection between
   connected vertex partitions of $G$ and flats of `G.cycleMatroid`, proves loop vanishing of
   `(G.cycleMatroid ／ A).charPoly` for non-flats, identifies `G.contractEdges A` chromatic
   polynomials, and proves Theorem 2 expanding $F_G(x)$ over connected vertex partitions.

## Main declarations

- `Papers.arxiv_2404_09347.matiyasevich_chromatic_eq_finsum_flow`,
  `Papers.arxiv_2404_09347.inverse_matiyasevich_flow_eq_finsum_chromatic`: Matiyasevich's
  identity expressing the normalized chromatic polynomial through edge-induced subgraph flow
  polynomials and its repaired Möbius inverse.
- `Papers.arxiv_2404_09347.IsConnectedVertexPartition`,
  `Papers.arxiv_2404_09347.isConnectedVertexPartition_def`,
  `Papers.arxiv_2404_09347.internalEdges`,
  `Papers.arxiv_2404_09347.internalEdges_def`,
  `Papers.arxiv_2404_09347.internalEdges_bijOn_isFlat`,
  `Papers.arxiv_2404_09347.cycleMatroid_contract_charPoly_of_not_isFlat`,
  `Papers.arxiv_2404_09347.componentCount_contractEdges`,
  `Papers.arxiv_2404_09347.graphChromaticPoly_contractEdges`,
  `Papers.arxiv_2404_09347.graphFlowPoly_mul_X_pow_eq_finsum_connectedPartition`,
  `Papers.arxiv_2404_09347.graphFlowPoly_eval_eq_finsum_connectedPartition`: bijection between
  connected vertex partitions of $G$ and flats of its cycle matroid, loop vanishing for non-flat
  contractions, and the factor-graph expansion of $F_G$.

## Source correspondence

In `main.tex`:

- Section 2.1, lines 188–203: `matiyasevich_chromatic_eq_finsum_flow`,
  `inverse_matiyasevich_flow_eq_finsum_chromatic`.
- Section 2.1, Theorem 2 (`\label{eq:th2}`, lines 204–215): `IsConnectedVertexPartition`,
  `isConnectedVertexPartition_def`, `internalEdges`, `internalEdges_def`,
  `internalEdges_bijOn_isFlat`, `cycleMatroid_contract_charPoly_of_not_isFlat`,
  `componentCount_contractEdges`, `graphChromaticPoly_contractEdges`,
  `graphFlowPoly_mul_X_pow_eq_finsum_connectedPartition`,
  `graphFlowPoly_eval_eq_finsum_connectedPartition`.

## Formalization Notes

- Section 2.1, line 199 (`arXiv:2404.09347`): the inverse Matiyasevich formula writes
  $(q - 1)^{|E| - |A|}$ in place of $(-1)^{|E| - |A|}$ when specializing formula `\label{one}` to
  $M = M_G$; repaired in `inverse_matiyasevich_flow_eq_finsum_chromatic` (and refuted on $G = K_3$
  at $q = 3$ in `CompleteGraphFlows.completeGraph_three_inverse_matiyasevich_ne_printed`).
-/

@[expose] public section

open Finset Function Polynomial Set
open scoped Graph Matroid Set.Notation

namespace Papers.arxiv_2404_09347

/-! ### 1. Matiyasevich's Formula and Repaired Inverse Formula -/

section MatiyasevichFormula

variable {α β : Type*}

/-- **Matiyasevich's Formula**: for any finite multigraph `G` and any field element `q ∉ {0, 1}`,
$$\frac{P_G(q)}{q^{|V(G)|}} \zeta_q(1)^{|E(G)|}
  = \sum_{A \subseteq E(G)} \zeta_q(-1)^{|A|} F_{H(A)}(q),$$
where $H(A)$ is the edge-induced subgraph `edgeInducedSubgraph G A`. -/
theorem matiyasevich_chromatic_eq_finsum_flow (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (graphChromaticPoly G).eval₂ (algebraMap ℤ K) q / q ^ V(G).ncard *
        zetaZ q 1 ^ E(G).ncard =
      ∑ᶠ A ∈ 𝒫 E(G), zetaZ q (-1) ^ A.ncard *
        (graphFlowPoly (edgeInducedSubgraph G A)).eval₂ (algebraMap ℤ K) q := by
  have hmat := charPoly_div_pow_mul_zetaZ_one (M := G.cycleMatroid) hq0 hq1
  rw [G.cycleMatroid_ground] at hmat
  have hrc := G.cycleMatroid_rank_add_componentCount
  have hlhs : (graphChromaticPoly G).eval₂ (algebraMap ℤ K) q / q ^ V(G).ncard =
      G.cycleMatroid.charPoly.eval₂ (algebraMap ℤ K) q / q ^ G.cycleMatroid.rank := by
    rw [graphChromaticPoly_def, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, ← hrc,
      add_comm, pow_add, mul_div_mul_left _ _ (pow_ne_zero _ hq0)]
  rw [hlhs, hmat]
  refine finsum_mem_congr rfl fun A hAE ↦ ?_
  have hAE' : A ⊆ G.cycleMatroid.E := G.cycleMatroid_ground.symm ▸ hAE
  rw [← Matroid.dual_restrict_eq_contractTo_dual hAE', ← graphFlowPoly_edgeInducedSubgraph hAE]

/-- **Inverse Matiyasevich Formula**: for any finite multigraph `G` and any field element
`q ∉ {0, 1}`,
$$F_G(q)\,\zeta_q(-1)^{|E(G)|}
  = \sum_{A \subseteq E(G)} (-1)^{|E(G)| - |A|}
      \frac{P_{H(A)}(q)}{q^{|V(A)|}} \zeta_q(1)^{|A|},$$
where $H(A)$ is the edge-induced subgraph `edgeInducedSubgraph G A`. -/
theorem inverse_matiyasevich_flow_eq_finsum_chromatic (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (graphFlowPoly G).eval₂ (algebraMap ℤ K) q * zetaZ q (-1) ^ E(G).ncard =
      ∑ᶠ A ∈ 𝒫 E(G), (-1 : K) ^ (E(G).ncard - A.ncard) *
        ((graphChromaticPoly (edgeInducedSubgraph G A)).eval₂ (algebraMap ℤ K) q /
          q ^ V(edgeInducedSubgraph G A).ncard) *
        zetaZ q 1 ^ A.ncard := by
  have hmat := charPoly_dual_mul_zetaZ_neg_one (M := G.cycleMatroid) hq0 hq1
  rw [G.cycleMatroid_ground, ← Graph.bondMatroid_def, ← graphFlowPoly_def] at hmat
  rw [hmat]
  refine finsum_mem_congr rfl fun A hAE ↦ ?_
  have hrk := cycleMatroid_rk_add_componentCount_edgeInducedSubgraph hAE
  have hdiv : (graphChromaticPoly (edgeInducedSubgraph G A)).eval₂ (algebraMap ℤ K) q /
      q ^ V(edgeInducedSubgraph G A).ncard =
      (G.cycleMatroid ↾ A).charPoly.eval₂ (algebraMap ℤ K) q / q ^ G.cycleMatroid.rk A := by
    rw [graphChromaticPoly_edgeInducedSubgraph hAE, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      ← hrk, add_comm, pow_add, mul_div_mul_left _ _ (pow_ne_zero _ hq0)]
  rw [hdiv]

end MatiyasevichFormula

/-! ### 2. Connected Vertex Partitions and Factor-Graph Flow Expansion -/

section FactorGraphExpansion

variable {α β : Type*}

/-- A set `P` of subsets of `α` is a connected vertex partition of `G` if `P` contains no empty
block, covers `V(G)`, consists of pairwise disjoint blocks, and each block `B ∈ P` induces a
connected subgraph `G.induce B`. -/
def IsConnectedVertexPartition (G : Graph α β) (P : Set (Set α)) : Prop :=
  ∅ ∉ P ∧ ⋃₀ P = V(G) ∧ P.PairwiseDisjoint id ∧ ∀ B ∈ P, (G.induce B).Connected

/-- Unfolding characterization of `IsConnectedVertexPartition`. -/
theorem isConnectedVertexPartition_def (G : Graph α β) (P : Set (Set α)) :
    IsConnectedVertexPartition G P ↔
      ∅ ∉ P ∧ ⋃₀ P = V(G) ∧ P.PairwiseDisjoint id ∧ ∀ B ∈ P, (G.induce B).Connected :=
  Iff.rfl

/-- The set of edges of `G` whose incident vertices all lie inside a single block of `P`. -/
def internalEdges (G : Graph α β) (P : Set (Set α)) : Set β :=
  {e ∈ E(G) | ∃ B ∈ P, ∀ u, G.Inc e u → u ∈ B}

/-- Unfolding characterization of `internalEdges`. -/
theorem internalEdges_def (G : Graph α β) (P : Set (Set α)) :
    internalEdges G P = {e ∈ E(G) | ∃ B ∈ P, ∀ u, G.Inc e u → u ∈ B} :=
  rfl

private theorem mem_internalEdges_of_isLink {G : Graph α β} {P : Set (Set α)} {e : β} {x y : α}
    (hxy : G.IsLink e x y) :
    e ∈ internalEdges G P ↔ ∃ B ∈ P, x ∈ B ∧ y ∈ B := by
  rw [internalEdges_def, Set.mem_sep_iff, and_iff_right hxy.edge_mem]
  refine ⟨fun ⟨B, hB, hinc⟩ ↦ ⟨B, hB, hinc x hxy.inc_left, hinc y hxy.inc_right⟩,
    fun ⟨B, hB, hxB, hyB⟩ ↦ ⟨B, hB, fun u hu ↦ ?_⟩⟩
  rcases hu.eq_or_eq_of_isLink hxy with rfl | rfl <;> assumption

private theorem mem_cycleMatroid_closure_iff (G : Graph α β) (A : Set β) (e : β) :
    e ∈ G.cycleMatroid.closure A ↔ ∃ x y, G.IsLink e x y ∧ (G.restrict A).Reachable x y := by
  by_cases heA : e ∈ A
  · refine ⟨fun hecl ↦ ?_, fun ⟨x, y, hxy, _⟩ ↦
      G.cycleMatroid.mem_closure_of_mem' heA (G.cycleMatroid_ground.symm ▸ hxy.edge_mem)⟩
    have heE : e ∈ E(G) := G.cycleMatroid_ground ▸ G.cycleMatroid.mem_ground_of_mem_closure hecl
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heE
    exact ⟨x, y, hxy, Graph.IsLink.reachable (e := e) (by simp [heA, hxy])⟩
  · have hloop : e ∈ G.cycleMatroid.closure A ↔ (G.cycleMatroid ／ A).IsLoop e := by
      rw [Matroid.contract_isLoop_iff_mem_closure, and_iff_left heA]
    rw [hloop, ← G.cycleMatroid_contractEdges A,
      (G.contractEdges A).cycleMatroid_isLoop_iff_exists_isLoopAt]
    simp_rw [← Graph.isLink_self_iff, G.contractEdges_isLink A e]
    refine ⟨fun ⟨_, x, y, hxy, _, hxu, hyu⟩ ↦ ⟨x, y, hxy,
      (G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mp (hxu.trans hyu.symm)⟩,
      fun ⟨x, y, hxy, hr⟩ ↦ ⟨G.contractProj A x, x, y, hxy, heA, rfl,
        ((G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mpr hr).symm⟩⟩

private theorem cycleMatroid_isFlat_iff (G : Graph α β) (A : Set β) :
    G.cycleMatroid.IsFlat A ↔
      A ⊆ E(G) ∧ ∀ ⦃e x y⦄, G.IsLink e x y → (G.restrict A).Reachable x y → e ∈ A := by
  rw [Matroid.isFlat_iff_closure_eq]
  refine ⟨fun hEq ↦ ?_, fun ⟨hAE, hcl⟩ ↦ ?_⟩
  · have hAE : A ⊆ E(G) := by
      rw [← hEq, ← G.cycleMatroid_ground]
      exact G.cycleMatroid.closure_subset_ground A
    refine ⟨hAE, fun e x y hxy hr ↦ ?_⟩
    rw [← hEq, mem_cycleMatroid_closure_iff]
    exact ⟨x, y, hxy, hr⟩
  · refine Subset.antisymm (fun e he ↦ ?_)
      (G.cycleMatroid.subset_closure A (G.cycleMatroid_ground.symm ▸ hAE))
    obtain ⟨x, y, hxy, hr⟩ := (mem_cycleMatroid_closure_iff G A e).mp he
    exact hcl hxy hr

private def flatVertexPartition (G : Graph α β) (A : Set β) : Set (Set α) :=
  Set.range (G.restrict A).connectedComponentVertexSet

private theorem mem_block_of_reachable_restrict_internalEdges {G : Graph α β} {P : Set (Set α)}
    (hdisj : P.PairwiseDisjoint id) {B : Set α} (hBP : B ∈ P) {x y : α}
    (hr : (G.restrict (internalEdges G P)).Reachable x y) (hxB : x ∈ B) : y ∈ B := by
  obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr
  clear hr
  induction w with
  | nil => exact hxB
  | @cons a b _ f hf _ ih =>
    rw [Graph.restrict_isLink] at hf
    obtain ⟨hf_int, hfab⟩ := hf
    obtain ⟨B', hB'P, haB', hbB'⟩ := (mem_internalEdges_of_isLink hfab).mp hf_int
    have hEq : B = B' := hdisj.eq hBP hB'P (Set.not_disjoint_iff.mpr ⟨a, hxB, haB'⟩)
    have hbB : b ∈ B := hEq ▸ hbB'
    exact ih hbB

/-- Sending a connected vertex partition `P` of `G` to `internalEdges G P` establishes a bijection
between `{P | IsConnectedVertexPartition G P}` and `{A | G.cycleMatroid.IsFlat A}`. -/
theorem internalEdges_bijOn_isFlat (G : Graph α β) :
    Set.BijOn (internalEdges G)
      {P : Set (Set α) | IsConnectedVertexPartition G P}
      {A : Set β | G.cycleMatroid.IsFlat A} := by
  have hmaps : Set.MapsTo (internalEdges G)
      {P : Set (Set α) | IsConnectedVertexPartition G P}
      {A : Set β | G.cycleMatroid.IsFlat A} := by
    intro P hP
    obtain ⟨_, hP_union, hP_disj, _⟩ := (isConnectedVertexPartition_def G P).mp hP
    refine (cycleMatroid_isFlat_iff G (internalEdges G P)).mpr
      ⟨fun _ he ↦ he.1, fun e x y hxy hr ↦ ?_⟩
    have hxV : x ∈ ⋃₀ P := hP_union.symm ▸ hxy.left_mem
    obtain ⟨B, hBP, hxB⟩ := Set.mem_sUnion.mp hxV
    have hyB : y ∈ B := mem_block_of_reachable_restrict_internalEdges hP_disj hBP hr hxB
    exact (mem_internalEdges_of_isLink hxy).mpr ⟨B, hBP, hxB, hyB⟩
  have hinv_maps : Set.MapsTo (flatVertexPartition G)
      {A : Set β | G.cycleMatroid.IsFlat A}
      {P : Set (Set α) | IsConnectedVertexPartition G P} := by
    intro A hA
    obtain ⟨_, hA_flat⟩ := (cycleMatroid_isFlat_iff G A).mp hA
    let H := G.restrict A
    refine (isConnectedVertexPartition_def G (flatVertexPartition G A)).mpr ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨C, hC⟩
      exact (H.connectedComponentVertexSet_nonempty C).ne_empty hC
    · ext x
      simp only [flatVertexPartition, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and]
      refine ⟨fun ⟨C, hxC⟩ ↦ ?_, fun hxG ↦ ?_⟩
      · have hxH : x ∈ V(H) := (H.mem_connectedComponentVertexSet_iff.mp hxC).1
        simpa [H] using hxH
      · have hxH : x ∈ V(H) := by simpa [H] using hxG
        exact ⟨H.toSimpleGraph.connectedComponentMk ⟨x, hxH⟩,
          H.mem_connectedComponentVertexSet_iff.mpr ⟨hxH,
            SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩⟩
    · rintro _ ⟨C₁, rfl⟩ _ ⟨C₂, rfl⟩ hne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      obtain ⟨_, hxC₁⟩ := H.mem_connectedComponentVertexSet_iff.mp hx₁
      obtain ⟨_, hxC₂⟩ := H.mem_connectedComponentVertexSet_iff.mp hx₂
      exact congrArg H.connectedComponentVertexSet
        (SimpleGraph.ConnectedComponent.eq_of_common_vertex hxC₁ hxC₂)
    · rintro _ ⟨C, rfl⟩
      have hind_eq : G.induce (H.connectedComponentVertexSet C) =
          H.connectedComponentSubgraph C := by
        refine Graph.ext (by simp) fun e x y ↦ ?_
        simp only [Graph.induce_isLink, Graph.connectedComponentSubgraph_isLink, H,
          Graph.restrict_isLink]
        refine ⟨fun ⟨hxy, hxC, hyC⟩ ↦ ?_, fun ⟨⟨_, hxy⟩, hxC, hyC⟩ ↦ ⟨hxy, hxC, hyC⟩⟩
        obtain ⟨_, hxS⟩ := H.mem_connectedComponentVertexSet_iff.mp hxC
        obtain ⟨_, hyS⟩ := H.mem_connectedComponentVertexSet_iff.mp hyC
        have hr : (G.restrict A).Reachable x y :=
          Graph.toSimpleGraph_reachable_iff.mp (C.reachable_of_mem_supp hxS hyS)
        exact ⟨⟨hA_flat hxy hr, hxy⟩, hxC, hyC⟩
      rw [hind_eq]
      exact (H.connectedComponentSubgraph_isConnectedComponentOf C).connected
  have hleft : Set.LeftInvOn (flatVertexPartition G) (internalEdges G)
      {P : Set (Set α) | IsConnectedVertexPartition G P} := by
    intro P hP
    obtain ⟨hP_empty, hP_union, hP_disj, hP_conn⟩ := (isConnectedVertexPartition_def G P).mp hP
    let A := internalEdges G P
    let H := G.restrict A
    have hle_ind : ∀ B ∈ P, G.induce B ≤ H := fun B hBP ↦ by
      have hBV : B ⊆ V(G) := fun z hz ↦ hP_union ▸ Set.mem_sUnion_of_mem hz hBP
      refine ⟨by simpa [H] using hBV, fun e x y hlink ↦ ?_⟩
      rw [Graph.induce_isLink] at hlink
      rw [Graph.restrict_isLink]
      exact ⟨(mem_internalEdges_of_isLink hlink.1).mpr ⟨B, hBP, hlink.2.1, hlink.2.2⟩, hlink.1⟩
    have hblock_eq : ∀ B ∈ P, ∀ x ∈ B, ∀ hxH : x ∈ V(H),
        H.connectedComponentVertexSet (H.toSimpleGraph.connectedComponentMk ⟨x, hxH⟩) = B := by
      intro B hBP x hxB hxH
      ext y
      rw [H.mem_connectedComponentVertexSet_iff]
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, Graph.toSimpleGraph_reachable_iff]
      refine ⟨fun ⟨_, hr⟩ ↦ mem_block_of_reachable_restrict_internalEdges hP_disj hBP hr.symm hxB,
        fun hyB ↦ ?_⟩
      have hyG : y ∈ V(G) := hP_union ▸ Set.mem_sUnion_of_mem hyB hBP
      have hyH : y ∈ V(H) := by simpa [H] using hyG
      have hr_ind : (G.induce B).Reachable y x :=
        (hP_conn B hBP).reachable (by simpa using hyB) (by simpa using hxB)
      exact ⟨hyH, hr_ind.mono (hle_ind B hBP)⟩
    ext S
    simp only [flatVertexPartition, Set.mem_range]
    refine ⟨fun ⟨C, hCS⟩ ↦ ?_, fun hSP ↦ ?_⟩
    · obtain ⟨v, hvC⟩ := C.nonempty_supp
      have hvG : v.1 ∈ V(G) := by simpa [H] using v.2
      have hvU : v.1 ∈ ⋃₀ P := hP_union.symm ▸ hvG
      obtain ⟨B, hBP, hvB⟩ := Set.mem_sUnion.mp hvU
      have hC_eq : H.toSimpleGraph.connectedComponentMk v = C := hvC
      rw [← hCS, ← hC_eq, hblock_eq B hBP v.1 hvB v.2]
      exact hBP
    · have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hP_empty (h0 ▸ hSP)
      obtain ⟨x, hxS⟩ := hSne
      have hxG : x ∈ V(G) := hP_union ▸ Set.mem_sUnion_of_mem hxS hSP
      have hxH : x ∈ V(H) := by simpa [H] using hxG
      exact ⟨H.toSimpleGraph.connectedComponentMk ⟨x, hxH⟩, hblock_eq S hSP x hxS hxH⟩
  have hright : Set.RightInvOn (flatVertexPartition G) (internalEdges G)
      {A : Set β | G.cycleMatroid.IsFlat A} := by
    intro A hA
    obtain ⟨hAE, hA_flat⟩ := (cycleMatroid_isFlat_iff G A).mp hA
    let H := G.restrict A
    ext e
    refine ⟨fun he ↦ ?_, fun heA ↦ ?_⟩
    · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he.1
      obtain ⟨_, ⟨C, rfl⟩, hxC, hyC⟩ := (mem_internalEdges_of_isLink hxy).mp he
      obtain ⟨_, hxS⟩ := H.mem_connectedComponentVertexSet_iff.mp hxC
      obtain ⟨_, hyS⟩ := H.mem_connectedComponentVertexSet_iff.mp hyC
      exact hA_flat hxy (Graph.toSimpleGraph_reachable_iff.mp (C.reachable_of_mem_supp hxS hyS))
    · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hAE heA)
      have hxH : x ∈ V(H) := by simpa [H] using hxy.left_mem
      have hyH : y ∈ V(H) := by simpa [H] using hxy.right_mem
      let C := H.toSimpleGraph.connectedComponentMk ⟨x, hxH⟩
      have hlinkH : H.IsLink e x y := by rw [Graph.restrict_isLink]; exact ⟨heA, hxy⟩
      have hyC : ⟨y, hyH⟩ ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C ⟨y, hyH⟩).mpr
        ((Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr hlinkH.reachable).symm)
      refine (mem_internalEdges_of_isLink hxy).mpr ⟨H.connectedComponentVertexSet C, ⟨C, rfl⟩,
        H.mem_connectedComponentVertexSet_iff.mpr
          ⟨hxH, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,
        H.mem_connectedComponentVertexSet_iff.mpr ⟨hyH, hyC⟩⟩
  refine ⟨hmaps, hleft.injOn, fun A hA ↦ ⟨flatVertexPartition G A, hinv_maps hA, hright hA⟩⟩

/-- Contracting a subset `A ⊆ E(G)` that is not a flat of `G.cycleMatroid` produces at least one
loop, so `(G.cycleMatroid ／ A).charPoly = 0`. -/
theorem cycleMatroid_contract_charPoly_of_not_isFlat {G : Graph α β} [Finite E(G)] {A : Set β}
    (hAE : A ⊆ E(G)) (hA : ¬ G.cycleMatroid.IsFlat A) :
    (G.cycleMatroid ／ A).charPoly = 0 := by
  have hsub : A ⊆ G.cycleMatroid.closure A :=
    G.cycleMatroid.subset_closure A (G.cycleMatroid_ground.symm ▸ hAE)
  have hne : G.cycleMatroid.closure A ≠ A := mt G.cycleMatroid.isFlat_iff_closure_eq.mpr hA
  obtain ⟨e, hecl, heA⟩ := Set.exists_of_ssubset (hsub.ssubset_of_ne hne.symm)
  exact charPoly_eq_zero_of_exists_isLoop
    ⟨e, Matroid.contract_isLoop_iff_mem_closure.mpr ⟨hecl, heA⟩⟩

private theorem contractEdges_reachable_iff (G : Graph α β) (A : Set β) {x y : α}
    (hx : x ∈ V(G)) :
    (G.contractEdges A).Reachable (G.contractProj A x) (G.contractProj A y) ↔
      G.Reachable x y := by
  constructor
  · intro hr
    obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    have hlift : ∀ {u v} (q : (G.contractEdges A).Walk u v) {a b : α},
        a ∈ V(G) → G.contractProj A a = u → G.contractProj A b = v → G.Reachable a b := by
      intro u v q
      induction q with
      | nil =>
        intro a b ha hau hbv
        exact ((G.contractProj_eq_iff_reachable_restrict ha).mp
          (hau.trans hbv.symm)).mono Graph.restrict_le
      | @cons u m v e he _ ih =>
        intro a b ha hau hbv
        obtain ⟨x₁, y₁, hx₁y₁, _, hx₁u, hy₁m⟩ := (G.contractEdges_isLink A e u m).mp he
        have hax₁ : G.Reachable a x₁ :=
          ((G.contractProj_eq_iff_reachable_restrict ha).mp
            (hau.trans hx₁u.symm)).mono Graph.restrict_le
        exact hax₁.trans (hx₁y₁.reachable.trans (ih hx₁y₁.right_mem hy₁m hbv))
    exact hlift w hx rfl rfl
  · intro hr
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    clear hr
    induction p with
    | nil =>
      exact Graph.Reachable.refl
        (by rw [G.vertexSet_contractEdges]; exact Set.mem_image_of_mem _ hx)
    | @cons a b _ e he _ ih =>
      by_cases heA : e ∈ A
      · have heq : G.contractProj A a = G.contractProj A b :=
          (G.contractProj_eq_iff_reachable_restrict he.left_mem).mpr
            (Graph.IsLink.reachable (e := e) (by rw [Graph.restrict_isLink]; exact ⟨heA, he⟩))
        rw [heq]
        exact ih he.right_mem
      · have hstep : (G.contractEdges A).Reachable (G.contractProj A a) (G.contractProj A b) :=
          Graph.IsLink.reachable (e := e)
            ((G.contractEdges_isLink A e _ _).mpr ⟨a, b, he, heA, rfl, rfl⟩)
        exact hstep.trans (ih he.right_mem)

/-- Contracting any set of edges `A` in `G` preserves the number of connected components. -/
theorem componentCount_contractEdges (G : Graph α β) (A : Set β) :
    (G.contractEdges A).componentCount = G.componentCount := by
  rw [Graph.componentCount_eq_natCard_toSimpleGraph, Graph.componentCount_eq_natCard_toSimpleGraph]
  let f : V(G) → V(G.contractEdges A) := fun x ↦
    ⟨G.contractProj A x.1, by rw [G.vertexSet_contractEdges]; exact Set.mem_image_of_mem _ x.2⟩
  let φ : G.toSimpleGraph.ConnectedComponent →
      (G.contractEdges A).toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun x ↦ (G.contractEdges A).toSimpleGraph.connectedComponentMk (f x))
      (fun x y p _ ↦ Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
        ((contractEdges_reachable_iff G A x.2).mpr
          (Graph.toSimpleGraph_reachable_iff.mp p.reachable)))
  refine (Nat.card_congr (Equiv.ofBijective φ ⟨fun C₁ C₂ hEq ↦ ?_, fun D ↦ ?_⟩)).symm
  · induction C₁ using SimpleGraph.ConnectedComponent.ind with | h x => ?_
    induction C₂ using SimpleGraph.ConnectedComponent.ind with | h y => ?_
    exact Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
      ((contractEdges_reachable_iff G A x.2).mp
        (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp hEq))
  · induction D using SimpleGraph.ConnectedComponent.ind with | h u => ?_
    have hu_mem : u.1 ∈ G.contractProj A '' V(G) := by
      simpa only [G.vertexSet_contractEdges] using u.2
    obtain ⟨x, hxG, hxu⟩ := hu_mem
    refine ⟨G.toSimpleGraph.connectedComponentMk ⟨x, hxG⟩, ?_⟩
    exact congrArg (G.contractEdges A).toSimpleGraph.connectedComponentMk (Subtype.ext hxu)

/-- For any multigraph `G` and edge set `A`, the chromatic polynomial of `G.contractEdges A` equals
`X ^ G.componentCount * (G.cycleMatroid ／ A).charPoly`. -/
theorem graphChromaticPoly_contractEdges (G : Graph α β) (A : Set β) :
    graphChromaticPoly (G.contractEdges A) =
      Polynomial.X ^ G.componentCount * (G.cycleMatroid ／ A).charPoly := by
  rw [graphChromaticPoly_def, componentCount_contractEdges G A, G.cycleMatroid_contractEdges A]

/-- **Factor-Graph Expansion of the Flow Polynomial** (polynomial form in $\mathbb{Z}[X]$):
$$X^{|V(G)|} F_G(X) = (-1)^{|E(G)|} \sum_{P} (1 - X)^{|A(P)|} P_{G / A(P)}(X),$$
summed over all connected vertex partitions `P` of `G` with internal edge set
`A(P) = internalEdges G P`. -/
theorem graphFlowPoly_mul_X_pow_eq_finsum_connectedPartition (G : Graph α β)
    [Finite V(G)] [Finite E(G)] :
    Polynomial.X ^ V(G).ncard * graphFlowPoly G =
      (-1 : Polynomial ℤ) ^ E(G).ncard *
        ∑ᶠ P ∈ {P : Set (Set α) | IsConnectedVertexPartition G P},
          (1 - Polynomial.X) ^ (internalEdges G P).ncard *
            graphChromaticPoly (G.contractEdges (internalEdges G P)) := by
  have hrc := G.cycleMatroid_rank_add_componentCount
  have hdual := charPoly_dual_mul_X_pow (M := G.cycleMatroid)
  rw [G.cycleMatroid_ground, ← Graph.bondMatroid_def, ← graphFlowPoly_def] at hdual
  calc Polynomial.X ^ V(G).ncard * graphFlowPoly G
      = Polynomial.X ^ G.componentCount * (Polynomial.X ^ G.cycleMatroid.rank * graphFlowPoly G) :=
        by rw [← hrc, add_comm, pow_add, mul_assoc]
    _ = (-1 : Polynomial ℤ) ^ E(G).ncard *
          ∑ᶠ A ∈ 𝒫 E(G), (1 - Polynomial.X) ^ A.ncard *
            (Polynomial.X ^ G.componentCount * (G.cycleMatroid ／ A).charPoly) := by
        rw [hdual, ← mul_assoc, mul_comm (Polynomial.X ^ G.componentCount), mul_assoc,
          mul_finsum_mem]
        congr 1
        refine finsum_mem_congr rfl fun A _ ↦ by ring
    _ = (-1 : Polynomial ℤ) ^ E(G).ncard *
          ∑ᶠ A ∈ {A : Set β | G.cycleMatroid.IsFlat A},
            (1 - Polynomial.X) ^ A.ncard * graphChromaticPoly (G.contractEdges A) := by
        congr 1
        have hsub : {A : Set β | G.cycleMatroid.IsFlat A} ⊆ 𝒫 E(G) :=
          fun _ hA ↦ G.cycleMatroid_ground ▸ hA.subset_ground
        rw [← finsum_mem_add_sdiff hsub (Set.toFinite E(G)).powerset]
        have hzero : (∑ᶠ A ∈ 𝒫 E(G) \ {A : Set β | G.cycleMatroid.IsFlat A},
            (1 - Polynomial.X) ^ A.ncard *
              (Polynomial.X ^ G.componentCount * (G.cycleMatroid ／ A).charPoly)) = 0 :=
          finsum_mem_eq_zero_of_forall_eq_zero fun A hA ↦ by
            rw [cycleMatroid_contract_charPoly_of_not_isFlat hA.1 hA.2, mul_zero, mul_zero]
        rw [hzero, add_zero]
        exact finsum_mem_congr rfl fun A _ ↦ by rw [graphChromaticPoly_contractEdges G A]
    _ = (-1 : Polynomial ℤ) ^ E(G).ncard *
          ∑ᶠ P ∈ {P : Set (Set α) | IsConnectedVertexPartition G P},
            (1 - Polynomial.X) ^ (internalEdges G P).ncard *
              graphChromaticPoly (G.contractEdges (internalEdges G P)) := by
        congr 1
        exact (finsum_mem_eq_of_bijOn (internalEdges G) (internalEdges_bijOn_isFlat G)
          fun _ _ ↦ rfl).symm

/-- **Factor-Graph Expansion of the Flow Polynomial** (field-evaluation division form): for any
finite multigraph `G`, field `K`, and `x ≠ 0`,
$$F_G(x) = \frac{(-1)^{|E(G)|}}{x^{|V(G)|}} \sum_{P} (1 - x)^{|A(P)|} P_{G / A(P)}(x).$$ -/
theorem graphFlowPoly_eval_eq_finsum_connectedPartition (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    (graphFlowPoly G).eval₂ (algebraMap ℤ K) x =
      (-1 : K) ^ E(G).ncard / x ^ V(G).ncard *
        ∑ᶠ P ∈ {P : Set (Set α) | IsConnectedVertexPartition G P},
          (1 - x) ^ (internalEdges G P).ncard *
            (graphChromaticPoly (G.contractEdges (internalEdges G P))).eval₂
              (algebraMap ℤ K) x := by
  have hfinP : {P : Set (Set α) | IsConnectedVertexPartition G P}.Finite :=
    (Set.toFinite V(G)).powerset.powerset.subset fun P hP B hBP ↦
      hP.2.1 ▸ Set.subset_sUnion_of_mem hBP
  let ev := Polynomial.eval₂RingHom (algebraMap ℤ K) x
  have hpoly := congrArg ev (graphFlowPoly_mul_X_pow_eq_finsum_connectedPartition G)
  rw [map_mul, map_mul, finsum_mem_eq_finite_toFinset_sum _ hfinP, map_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ hfinP] at hpoly
  simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow, Polynomial.eval₂_neg,
    Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X] at hpoly
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero V(G).ncard hx), mul_comm]
  exact hpoly

end FactorGraphExpansion

end Papers.arxiv_2404_09347
