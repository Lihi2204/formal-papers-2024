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

public import Papers.arxiv_2412_18595.CycleBasis
public import Papers.arxiv_2412_18595.OptimalFullCrossing

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2412_18595.BlockDecomposition
import Papers.arxiv_2412_18595.Operations

/-!
# Crossing-Poppy Cycle Bases and Skeleton-Poppy Merging

This module formalizes subgraph cycle-space pushforwards, merging a skeleton generating set with
per-crossing poppy cycle bases, and weight-bounded cycle bases for $K_4$ and general crossing
poppies for `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*, Section 4.2) under
standard Lean axioms:

* **Simple-graph subgraph cycle-space pushforward & surrounding cycle element**:
  `cycleSpaceMapLe`, `cycleSpaceMapLe_apply_of_mem`, `cycleSpaceMapLe_apply_of_notMem`,
  `cycleSpaceMapLe_injective`, `edgeCharge_image_cycleSpaceMapLe_eq_of_mem`,
  `edgeCharge_image_cycleSpaceMapLe_le_of_mem`,
  `edgeCharge_image_cycleSpaceMapLe_eq_zero_of_notMem`, and
  `CrossingPoppy.surroundingCycleElement`.
* **Merging skeleton and poppy bases (Lemmas 4.8 & 4.13)**:
  `mergedCrossingBases`, `mem_mergedCrossingBases_iff`, `span_mergedCrossingBases_of_poppies`,
  `span_mergedCrossingBases_fullCrossing`, and `span_mergedCrossingBases_poppy`.
* **Weight-bounded bases for $K_4$ and crossing poppies (Lemmas 4.9 & 4.14)**:
  `IsOneOneTwoTwoAssignment`, `isOneOneTwoTwoAssignment_iff_exists_pair`,
  `isOneOneTwoTwoAssignment_of_card_filter_eq_two`, `mem_k4_perimeter`,
  `exists_k4_cycleBasis_of_perimeter_weights`, and
  `CrossingPoppy.exists_cycleBasis_of_skirt_weights`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.2):

* `\label{lem:addCrossingBases}` (Lemma 4.8, L1002–1026):
  `span_mergedCrossingBases_fullCrossing`.
* `\label{genK4}` / `\label{lem:goodBase}` / `\label{clm:K4}` (Lemma 4.9, L1028–1044):
  `IsOneOneTwoTwoAssignment`, `exists_k4_cycleBasis_of_perimeter_weights`.
* `\label{lem:addCrossingBasesPoppy}` (Lemma 4.13, L1177–1181):
  `span_mergedCrossingBases_of_poppies`, `span_mergedCrossingBases_poppy`.
* `\label{lem:goodBasePoppy}` (Lemma 4.14, L1185–1193):
  `CrossingPoppy.exists_cycleBasis_of_skirt_weights`.

-/

public section

namespace Papers.arxiv_2412_18595

open Complex Function Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Simple-Graph Subgraph Cycle-Space Pushforward and Surrounding Cycle Element -/

section SubgraphPushforward

variable {V : Type*}

/-- Canonical $\mathbb{F}_2$-linear zero-extension map `H.cycleSpace →ₗ[ZMod 2] G.cycleSpace`
induced by a spanning subgraph inclusion `hle : H ≤ G`. -/
noncomputable def cycleSpaceMapLe [DecidableEq V] {H G : SimpleGraph V}
    [Fintype H.edgeSet] [Fintype G.edgeSet] (hle : H ≤ G) :
    H.cycleSpace →ₗ[ZMod 2] G.cycleSpace := by
  have hle' : Graph.ofSimpleGraph H ≤ Graph.ofSimpleGraph G :=
    ⟨subset_rfl, fun _ _ _ h ↦ ⟨h.1, SimpleGraph.edgeSet_mono hle h.2⟩⟩
  exact ((cycleSpaceOfSimpleGraphEquiv G).symm.toLinearMap.comp
    (multigraphCycleSpaceMapLe hle')).comp (cycleSpaceOfSimpleGraphEquiv H).toLinearMap

/-- On edges of `H`, `cycleSpaceMapLe hle c` agrees with `c`. -/
@[simp]
theorem cycleSpaceMapLe_apply_of_mem [DecidableEq V] {H G : SimpleGraph V}
    [Fintype H.edgeSet] [Fintype G.edgeSet] (hle : H ≤ G) (c : H.cycleSpace)
    (e : G.edgeFinset) (he : e.1 ∈ H.edgeFinset) :
    (cycleSpaceMapLe hle c).1 e = c.1 ⟨e.1, he⟩ := by
  have hle' : Graph.ofSimpleGraph H ≤ Graph.ofSimpleGraph G :=
    ⟨subset_rfl, fun _ _ _ h ↦ ⟨h.1, SimpleGraph.edgeSet_mono hle h.2⟩⟩
  have he' : e.1 ∈ E(Graph.ofSimpleGraph H) := H.mem_edgeFinset.mp he
  change ((cycleSpaceOfSimpleGraphEquiv G).symm
    (multigraphCycleSpaceMapLe hle' (cycleSpaceOfSimpleGraphEquiv H c))).1 e = c.1 ⟨e.1, he⟩
  rw [cycleSpaceOfSimpleGraphEquiv_symm_apply,
    multigraphCycleSpaceMapLe_apply_of_mem hle' _ _ he', cycleSpaceOfSimpleGraphEquiv_apply]

/-- Outside `H.edgeFinset`, `cycleSpaceMapLe hle c` vanishes. -/
@[simp]
theorem cycleSpaceMapLe_apply_of_notMem [DecidableEq V] {H G : SimpleGraph V}
    [Fintype H.edgeSet] [Fintype G.edgeSet] (hle : H ≤ G) (c : H.cycleSpace)
    (e : G.edgeFinset) (he : e.1 ∉ H.edgeFinset) :
    (cycleSpaceMapLe hle c).1 e = 0 := by
  have hle' : Graph.ofSimpleGraph H ≤ Graph.ofSimpleGraph G :=
    ⟨subset_rfl, fun _ _ _ h ↦ ⟨h.1, SimpleGraph.edgeSet_mono hle h.2⟩⟩
  have he' : e.1 ∉ E(Graph.ofSimpleGraph H) := fun h ↦ he (H.mem_edgeFinset.mpr h)
  change ((cycleSpaceOfSimpleGraphEquiv G).symm
    (multigraphCycleSpaceMapLe hle' (cycleSpaceOfSimpleGraphEquiv H c))).1 e = 0
  rw [cycleSpaceOfSimpleGraphEquiv_symm_apply,
    multigraphCycleSpaceMapLe_apply_of_notMem hle' _ _ he']

/-- `cycleSpaceMapLe hle` is injective. -/
theorem cycleSpaceMapLe_injective [DecidableEq V] {H G : SimpleGraph V}
    [Fintype H.edgeSet] [Fintype G.edgeSet] (hle : H ≤ G) :
    Injective (cycleSpaceMapLe hle) := by
  intro c₁ c₂ hEq
  ext e
  have heG : e.1 ∈ G.edgeFinset :=
    G.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (H.mem_edgeFinset.mp e.2))
  have h := congrFun (congrArg Subtype.val hEq) ⟨e.1, heG⟩
  rwa [cycleSpaceMapLe_apply_of_mem hle c₁ ⟨e.1, heG⟩ e.2,
    cycleSpaceMapLe_apply_of_mem hle c₂ ⟨e.1, heG⟩ e.2] at h

/-- Pushing a finite set of cycles forward along `cycleSpaceMapLe hle` preserves edge charge on
edges of `H`. -/
theorem edgeCharge_image_cycleSpaceMapLe_eq_of_mem [DecidableEq V] {H G : SimpleGraph V}
    [Fintype H.edgeSet] [Fintype G.edgeSet] (hle : H ≤ G)
    (B : Finset H.cycleSpace) (e : G.edgeFinset) (he : e.1 ∈ H.edgeFinset) :
    edgeCharge (B.image (cycleSpaceMapLe hle)) e = edgeCharge B ⟨e.1, he⟩ := by
  classical
  rw [edgeCharge_def, edgeCharge_def]
  have hEq : (B.image (cycleSpaceMapLe hle)).filter (fun d ↦ d.1 e ≠ 0) =
      (B.filter (fun c ↦ c.1 ⟨e.1, he⟩ ≠ 0)).image (cycleSpaceMapLe hle) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hcB, rfl⟩, hne⟩
      exact ⟨c, ⟨hcB, by rwa [cycleSpaceMapLe_apply_of_mem hle c e he] at hne⟩, rfl⟩
    · rintro ⟨c, ⟨hcB, hne⟩, rfl⟩
      exact ⟨⟨c, hcB, rfl⟩, by rwa [cycleSpaceMapLe_apply_of_mem hle c e he]⟩
  rw [hEq, Finset.card_image_of_injective _ (cycleSpaceMapLe_injective hle)]

/-- Pushing a finite set of cycles forward along `cycleSpaceMapLe hle` gives charge `≤` on edges of
`H`. -/
theorem edgeCharge_image_cycleSpaceMapLe_le_of_mem [DecidableEq V] {H G : SimpleGraph V}
    [Fintype H.edgeSet] [Fintype G.edgeSet] (hle : H ≤ G)
    (B : Finset H.cycleSpace) (e : G.edgeFinset) (he : e.1 ∈ H.edgeFinset) :
    edgeCharge (B.image (cycleSpaceMapLe hle)) e ≤ edgeCharge B ⟨e.1, he⟩ :=
  (edgeCharge_image_cycleSpaceMapLe_eq_of_mem hle B e he).le

/-- Pushing a finite set of cycles forward along `cycleSpaceMapLe hle` gives charge `0` on edges
outside `H`. -/
theorem edgeCharge_image_cycleSpaceMapLe_eq_zero_of_notMem [DecidableEq V] {H G : SimpleGraph V}
    [Fintype H.edgeSet] [Fintype G.edgeSet] (hle : H ≤ G)
    (B : Finset H.cycleSpace) (e : G.edgeFinset) (he : e.1 ∉ H.edgeFinset) :
    edgeCharge (B.image (cycleSpaceMapLe hle)) e = 0 := by
  classical
  rw [edgeCharge_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
  simp [cycleSpaceMapLe_apply_of_notMem hle c e he]

/-- Helper turning any `Walk.IsCycle` in `G` into a `G.cycleSpace` indicator vector. -/
private noncomputable def isCycleToCycleSpace [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {u : V} (w : G.Walk u u) (hw : w.IsCycle) : G.cycleSpace :=
  SimpleGraph.SimpleCycle.toCycleSpace (SimpleGraph.SimpleCycle.ofWalk w hw)

private lemma isCycleToCycleSpace_apply [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {u : V} (w : G.Walk u u) (hw : w.IsCycle) (e : G.edgeFinset) :
    (isCycleToCycleSpace w hw).1 e = if e.1 ∈ w.edges then (1 : ZMod 2) else 0 := by
  classical
  dsimp only [isCycleToCycleSpace]
  rw [SimpleGraph.SimpleCycle.toCycleSpace_apply]
  exact if_congr (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w hw e.1) rfl rfl

private lemma closedWalk_eq {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    P.closedWalk = ((P.skirt 0).append (P.skirt 1)).append ((P.skirt 2).append (P.skirt 3)) := rfl

private lemma poppySubgraph_adj_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x) (a b : V) :
    P.poppySubgraph.Adj a b ↔
      (s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle ∨ s(a, b) ∈ x.1) ∧ a ≠ b :=
  SimpleGraph.fromEdgeSet_adj _

/-- The cycle-space element in `(skeleton G ν γ).cycleSpace` corresponding to the surrounding simple
cycle `P.surroundingCycle` of a crossing poppy `P`. -/
noncomputable def CrossingPoppy.surroundingCycleElement [DecidableEq V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype (skeleton G ν γ).edgeSet] : (skeleton G ν γ).cycleSpace :=
  isCycleToCycleSpace P.closedWalk P.isCycle_closedWalk

/-- Evaluation of `P.surroundingCycleElement` on an edge of `skeleton G ν γ`. -/
@[simp]
theorem CrossingPoppy.surroundingCycleElement_apply [DecidableEq V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype (skeleton G ν γ).edgeSet] (e : (skeleton G ν γ).edgeFinset)
    [Decidable (e.1 ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle)] :
    P.surroundingCycleElement.1 e =
      if e.1 ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle then 1 else 0 := by
  classical
  dsimp only [CrossingPoppy.surroundingCycleElement]
  rw [isCycleToCycleSpace_apply]
  have hiff : e.1 ∈ P.closedWalk.edges ↔ e.1 ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle := by
    rw [P.mem_cycleEdgeSet_surroundingCycle_iff, closedWalk_eq P]
    simp only [Walk.edges_append, List.mem_append]
    refine ⟨fun h ↦ by rcases h with ((h | h) | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩],
      fun ⟨i, hi⟩ ↦ ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> simp [hi]
  exact if_congr hiff rfl rfl

/-- The pushforward of `P.surroundingCycleElement` from `(skeleton G ν γ).cycleSpace` into
`G.cycleSpace` lies in the pushforward of `P.poppySubgraph.cycleSpace`. -/
theorem CrossingPoppy.exists_poppyCycle_mapLe_eq_surroundingCycleElement [DecidableEq V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype G.edgeSet] [Fintype (skeleton G ν γ).edgeSet] [Fintype P.poppySubgraph.edgeSet] :
    ∃ d : P.poppySubgraph.cycleSpace,
      cycleSpaceMapLe P.poppySubgraph_le d =
        cycleSpaceMapLe (skeleton_le (G := G) (ν := ν) (γ := γ)) P.surroundingCycleElement := by
  classical
  have hle_sub : ∀ ⦃a b : V⦄, s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle →
      P.poppySubgraph.Adj a b := fun a b hab ↦
    (poppySubgraph_adj_iff P a b).mpr
      ⟨Or.inl hab, (P.isSimpleCycle_surroundingCycle.adj_of_mem_cycleEdgeSet hab).ne⟩
  let W_pop : P.poppySubgraph.Walk (P.u 0) (P.u 0) :=
    P.closedWalk.transfer P.poppySubgraph fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      have heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle := by
        rw [P.mem_cycleEdgeSet_surroundingCycle_iff]; rw [closedWalk_eq P] at he
        simp only [Walk.edges_append, List.mem_append] at he
        rcases he with ((h | h) | h | h)
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
      exact hle_sub heC
  have hW_pop_cyc : W_pop.IsCycle := by
    have hW_edges : W_pop.edges = P.closedWalk.edges := by simp [W_pop]
    have hW_supp : W_pop.support = P.closedWalk.support := by simp [W_pop]
    refine Walk.IsCycle.mk (.mk (.mk (hW_edges ▸ P.isCycle_closedWalk.edges_nodup)) fun hnil ↦ ?_)
      (hW_supp ▸ P.isCycle_closedWalk.support_nodup)
    have h0 : W_pop.length = 0 := by rw [hnil]; rfl
    have hlen : W_pop.length = P.closedWalk.length := by simp [W_pop]
    have h4 := P.isCycle_closedWalk.three_le_length
    omega
  refine ⟨isCycleToCycleSpace W_pop hW_pop_cyc, ?_⟩
  ext e
  rcases e with ⟨e_val, he_mem⟩
  have hW_edges : e_val ∈ W_pop.edges ↔ e_val ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle := by
    rw [show W_pop.edges = P.closedWalk.edges by simp [W_pop],
      P.mem_cycleEdgeSet_surroundingCycle_iff, closedWalk_eq P]
    simp only [Walk.edges_append, List.mem_append]
    refine ⟨fun h ↦ by rcases h with ((h | h) | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩],
      fun ⟨i, hi⟩ ↦ ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> simp [hi]
  by_cases heC : e_val ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle
  · have he_pop : e_val ∈ P.poppySubgraph.edgeFinset := by
      rw [P.poppySubgraph.mem_edgeFinset]
      induction e_val using Sym2.ind with | _ a b => exact hle_sub heC
    have he_sk : e_val ∈ (skeleton G ν γ).edgeFinset := by
      rw [(skeleton G ν γ).mem_edgeFinset]
      induction e_val using Sym2.ind with | _ a b =>
      exact P.isSimpleCycle_surroundingCycle.adj_of_mem_cycleEdgeSet heC
    rw [cycleSpaceMapLe_apply_of_mem P.poppySubgraph_le _ ⟨e_val, he_mem⟩ he_pop,
      cycleSpaceMapLe_apply_of_mem skeleton_le _ ⟨e_val, he_mem⟩ he_sk,
      isCycleToCycleSpace_apply, P.surroundingCycleElement_apply]
    simp [hW_edges, heC]
  · by_cases he_pop : e_val ∈ P.poppySubgraph.edgeFinset
    · rw [cycleSpaceMapLe_apply_of_mem P.poppySubgraph_le _ ⟨e_val, he_mem⟩ he_pop,
        isCycleToCycleSpace_apply]
      simp only [hW_edges, heC, ↓reduceIte]
      by_cases he_sk : e_val ∈ (skeleton G ν γ).edgeFinset
      · rw [cycleSpaceMapLe_apply_of_mem skeleton_le _ ⟨e_val, he_mem⟩ he_sk,
          P.surroundingCycleElement_apply]
        simp [heC]
      · rw [cycleSpaceMapLe_apply_of_notMem skeleton_le _ ⟨e_val, he_mem⟩ he_sk]
    · rw [cycleSpaceMapLe_apply_of_notMem P.poppySubgraph_le _ ⟨e_val, he_mem⟩ he_pop]
      by_cases he_sk : e_val ∈ (skeleton G ν γ).edgeFinset
      · rw [cycleSpaceMapLe_apply_of_mem skeleton_le _ ⟨e_val, he_mem⟩ he_sk,
          P.surroundingCycleElement_apply]
        simp [heC]
      · rw [cycleSpaceMapLe_apply_of_notMem skeleton_le _ ⟨e_val, he_mem⟩ he_sk]

end SubgraphPushforward

/-! ### 2. Merging Skeleton and Poppy Cycle Bases (Lemmas 4.8 and 4.13) -/

section MergingBases

variable {V : Type*}

/-- The merged collection of cycles in `G.cycleSpace` obtained from a skeleton generating set `B_sk`
by deleting every surrounding cycle `(P x).surroundingCycleElement`, pushing the remaining skeleton
cycles into `G.cycleSpace`, and adjoining the pushed-forward poppy bases `B_x` for all crossings
`x`. -/
noncomputable def mergedCrossingBases [Finite V] [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    [Fintype G.edgeSet] [Fintype (skeleton G ν γ).edgeSet]
    [∀ x : Crossing G ν γ, Fintype (P x).poppySubgraph.edgeSet]
    (B_sk : Finset (skeleton G ν γ).cycleSpace)
    (B_pop : ∀ x : Crossing G ν γ, Finset (P x).poppySubgraph.cycleSpace) :
    Finset G.cycleSpace := by
  classical
  let _ : Fintype (Crossing G ν γ) := Fintype.ofFinite _
  let surr : Finset (skeleton G ν γ).cycleSpace :=
    Finset.univ.image fun x : Crossing G ν γ ↦ (P x).surroundingCycleElement
  exact ((B_sk \ surr).image (cycleSpaceMapLe (skeleton_le (G := G) (ν := ν) (γ := γ)))) ∪
    Finset.univ.biUnion fun x : Crossing G ν γ ↦
      (B_pop x).image (cycleSpaceMapLe (P x).poppySubgraph_le)

/-- Membership characterization for `mergedCrossingBases`. -/
theorem mem_mergedCrossingBases_iff [Finite V] [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    [Fintype G.edgeSet] [Fintype (skeleton G ν γ).edgeSet]
    [∀ x : Crossing G ν γ, Fintype (P x).poppySubgraph.edgeSet]
    (B_sk : Finset (skeleton G ν γ).cycleSpace)
    (B_pop : ∀ x : Crossing G ν γ, Finset (P x).poppySubgraph.cycleSpace) (c : G.cycleSpace) :
    c ∈ mergedCrossingBases P B_sk B_pop ↔
      (∃ c_sk ∈ B_sk,
        (∀ x : Crossing G ν γ, c_sk ≠ (P x).surroundingCycleElement) ∧
        cycleSpaceMapLe (skeleton_le (G := G) (ν := ν) (γ := γ)) c_sk = c) ∨
      (∃ (x : Crossing G ν γ) (d : (P x).poppySubgraph.cycleSpace), d ∈ B_pop x ∧
        cycleSpaceMapLe (P x).poppySubgraph_le d = c) := by
  classical
  dsimp only [mergedCrossingBases]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
    not_exists, Finset.mem_biUnion]
  constructor
  · rintro (⟨c_sk, ⟨hcB, hnot⟩, rfl⟩ | ⟨x, d, hdB, rfl⟩)
    · exact Or.inl ⟨c_sk, hcB, fun x hEq ↦ hnot x hEq.symm, rfl⟩
    · exact Or.inr ⟨x, d, hdB, rfl⟩
  · rintro (⟨c_sk, hcB, hnot, rfl⟩ | ⟨x, d, hdB, rfl⟩)
    · exact Or.inl ⟨c_sk, ⟨hcB, fun x hEq ↦ hnot x hEq.symm⟩, rfl⟩
    · exact Or.inr ⟨x, d, hdB, rfl⟩

/-- For any crossing edge `e ∈ x.1` of a poppy `P : CrossingPoppy hD x`, there exists a cycle
`d ∈ P.poppySubgraph.cycleSpace` whose support consists of `e` together with a simple path in
`skeleton G ν γ` along `P.surroundingCycle` (so `e` is the ONLY crossed edge in `d`). -/
private lemma exists_poppy_replacement_cycle [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype G.edgeSet] [Fintype P.poppySubgraph.edgeSet]
    {e : G.edgeFinset} (he_x : e.1 ∈ x.1) :
    ∃ d : P.poppySubgraph.cycleSpace,
      (cycleSpaceMapLe P.poppySubgraph_le d).1 e = 1 ∧
      ∀ e' : G.edgeFinset, e' ≠ e → IsCrossedEdge G ν γ e'.1 →
        (cycleSpaceMapLe P.poppySubgraph_le d).1 e' = 0 := by
  classical
  rcases e with ⟨e_val, he_mem⟩
  have heG : e_val ∈ G.edgeSet := G.mem_edgeFinset.mp he_mem
  induction e_val using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := heG
  have hmem_x' : s(a, b) ∈ s(s(P.u 0, P.u 2), s(P.u 1, P.u 3)) := P.crossing_eq ▸ he_x
  have hab_C : a ∈ P.surroundingCycle ∧ b ∈ P.surroundingCycle := by
    rcases Sym2.mem_iff.mp hmem_x' with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ P.u_mem_surroundingCycle 0, h2 ▸ P.u_mem_surroundingCycle 2⟩
    · exact ⟨h1 ▸ P.u_mem_surroundingCycle 2, h2 ▸ P.u_mem_surroundingCycle 0⟩
    · exact ⟨h1 ▸ P.u_mem_surroundingCycle 1, h2 ▸ P.u_mem_surroundingCycle 3⟩
    · exact ⟨h1 ▸ P.u_mem_surroundingCycle 3, h2 ▸ P.u_mem_surroundingCycle 1⟩
  obtain ⟨p₁, _, hp₁_path, _, _, _, hp₁_cov, _⟩ :=
    P.isSimpleCycle_surroundingCycle.split_at hab_C.1 hab_C.2 hab.ne
  have hp₁_edges_sk : ∀ f ∈ p₁.edges, f ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle :=
    fun f hf ↦ (hp₁_cov f).mpr (Or.inl hf)
  have hnot_p₁ : s(a, b) ∉ p₁.edges := fun hmem ↦ by
    have hadj_sk : (skeleton G ν γ).Adj a b :=
      P.isSimpleCycle_surroundingCycle.adj_of_mem_cycleEdgeSet (hp₁_edges_sk s(a, b) hmem)
    obtain ⟨e', hx_eq⟩ := Sym2.mem_iff_exists.mp he_x
    exact hadj_sk.2 ⟨e', hx_eq ▸ x.2⟩
  have hab_pop : P.poppySubgraph.Adj a b := (poppySubgraph_adj_iff P a b).mpr ⟨Or.inr he_x, hab.ne⟩
  let q₁ : P.poppySubgraph.Walk b a :=
    p₁.reverse.transfer P.poppySubgraph fun f hf ↦ by
      induction f using Sym2.ind with | _ u v =>
      rw [Walk.edges_reverse, List.mem_reverse] at hf
      have hfC := hp₁_edges_sk s(u, v) hf
      exact (poppySubgraph_adj_iff P u v).mpr
        ⟨Or.inl hfC, (P.isSimpleCycle_surroundingCycle.adj_of_mem_cycleEdgeSet hfC).ne⟩
  have hq₁_path : q₁.IsPath := by
    rw [Walk.isPath_def]
    have hsupp : q₁.support = p₁.reverse.support := by simp [q₁]
    rw [hsupp]
    exact hp₁_path.reverse.support_nodup
  have hq₁_not_ab : s(a, b) ∉ q₁.edges := by
    have hedges : q₁.edges = p₁.reverse.edges := by simp [q₁]
    rw [hedges, Walk.edges_reverse, List.mem_reverse]
    exact hnot_p₁
  let cyc : P.poppySubgraph.Walk a a := Walk.cons hab_pop q₁
  have hcyc : cyc.IsCycle := by
    refine Walk.IsCycle.mk (.mk (.mk ?_) (by simp [cyc])) ?_
    · rw [Walk.edges_cons, List.nodup_cons]
      exact ⟨hq₁_not_ab, hq₁_path.edges_nodup⟩
    · simpa [cyc] using hq₁_path.support_nodup
  let d : P.poppySubgraph.cycleSpace := isCycleToCycleSpace cyc hcyc
  refine ⟨d, ?_, ?_⟩
  · have he_pop : s(a, b) ∈ P.poppySubgraph.edgeFinset := P.poppySubgraph.mem_edgeFinset.mpr hab_pop
    rw [cycleSpaceMapLe_apply_of_mem P.poppySubgraph_le d ⟨s(a, b), he_mem⟩ he_pop,
      isCycleToCycleSpace_apply]
    simp [cyc]
  · intro e' hne hcr'
    by_cases he'_pop : e'.1 ∈ P.poppySubgraph.edgeFinset
    · rw [cycleSpaceMapLe_apply_of_mem P.poppySubgraph_le d e' he'_pop, isCycleToCycleSpace_apply]
      have hnot_cyc : e'.1 ∉ cyc.edges := by
        intro hmem
        simp only [cyc, Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with hEq | hq
        · exact hne (Subtype.ext hEq)
        · have hedges : q₁.edges = p₁.reverse.edges := by simp [q₁]
          rw [hedges, Walk.edges_reverse, List.mem_reverse] at hq
          have hfC := hp₁_edges_sk e'.1 hq
          rcases e' with ⟨e'v, _⟩
          induction e'v using Sym2.ind with | _ u v =>
          exact (P.isSimpleCycle_surroundingCycle.adj_of_mem_cycleEdgeSet hfC).2 hcr'
      simp [hnot_cyc]
    · exact cycleSpaceMapLe_apply_of_notMem P.poppySubgraph_le d e' he'_pop

/-- General skeleton-poppy merging lemma: given a poppy $1$-plane drawing with poppy witnesses `P`,
any generating set `B_sk` of `(skeleton G ν γ).cycleSpace`, and for each crossing `x` any
generating set (in particular cycle basis) `B_pop x` of `(P x).poppySubgraph.cycleSpace`, the
merged set `mergedCrossingBases P B_sk B_pop` generates `G.cycleSpace`. -/
theorem span_mergedCrossingBases_of_poppies [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    [Fintype G.edgeSet] [Fintype (skeleton G ν γ).edgeSet]
    [∀ x : Crossing G ν γ, Fintype (P x).poppySubgraph.edgeSet]
    {B_sk : Finset (skeleton G ν γ).cycleSpace}
    (hB_sk : Submodule.span (ZMod 2) (B_sk : Set (skeleton G ν γ).cycleSpace) = ⊤)
    {B_pop : ∀ x : Crossing G ν γ, Finset (P x).poppySubgraph.cycleSpace}
    (hB_pop : ∀ x : Crossing G ν γ,
      Submodule.span (ZMod 2) (B_pop x : Set (P x).poppySubgraph.cycleSpace) = ⊤) :
    Submodule.span (ZMod 2) (mergedCrossingBases P B_sk B_pop : Set G.cycleSpace) = ⊤ := by
  classical
  let M : Submodule (ZMod 2) G.cycleSpace :=
    Submodule.span (ZMod 2) (mergedCrossingBases P B_sk B_pop : Set G.cycleSpace)
  have hpop_mem : ∀ (x : Crossing G ν γ) (d : (P x).poppySubgraph.cycleSpace),
      cycleSpaceMapLe (P x).poppySubgraph_le d ∈ M := by
    intro x d
    have hd_span : d ∈ Submodule.span (ZMod 2) (B_pop x : Set (P x).poppySubgraph.cycleSpace) := by
      rw [hB_pop x]; trivial
    have hmap : cycleSpaceMapLe (P x).poppySubgraph_le d ∈
        (Submodule.span (ZMod 2) (B_pop x : Set (P x).poppySubgraph.cycleSpace)).map
          (cycleSpaceMapLe (P x).poppySubgraph_le) := Submodule.mem_map_of_mem hd_span
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono (fun c hc ↦ ?_) hmap
    obtain ⟨d', hd'B, rfl⟩ := hc
    exact Finset.mem_coe.mpr ((mem_mergedCrossingBases_iff P B_sk B_pop _).mpr
      (Or.inr ⟨x, d', Finset.mem_coe.mp hd'B, rfl⟩))
  have hsk_mem : ∀ c_sk : (skeleton G ν γ).cycleSpace,
      cycleSpaceMapLe (skeleton_le (G := G) (ν := ν) (γ := γ)) c_sk ∈ M := by
    intro c_sk
    have hc_span : c_sk ∈ Submodule.span (ZMod 2) (B_sk : Set (skeleton G ν γ).cycleSpace) := by
      rw [hB_sk]; trivial
    have hmap : cycleSpaceMapLe (skeleton_le (G := G) (ν := ν) (γ := γ)) c_sk ∈
        (Submodule.span (ZMod 2) (B_sk : Set (skeleton G ν γ).cycleSpace)).map
          (cycleSpaceMapLe (skeleton_le (G := G) (ν := ν) (γ := γ))) :=
      Submodule.mem_map_of_mem hc_span
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr (fun c hc ↦ ?_) hmap
    obtain ⟨b, hbB, rfl⟩ := hc
    by_cases hsurr : ∃ x : Crossing G ν γ, b = (P x).surroundingCycleElement
    · obtain ⟨x, rfl⟩ := hsurr
      obtain ⟨d, hd⟩ := (P x).exists_poppyCycle_mapLe_eq_surroundingCycleElement
      rw [← hd]
      exact hpop_mem x d
    · push Not at hsurr
      exact Submodule.subset_span (Finset.mem_coe.mpr
        ((mem_mergedCrossingBases_iff P B_sk B_pop _).mpr
          (Or.inl ⟨b, Finset.mem_coe.mp hbB, hsurr, rfl⟩)))
  rw [eq_top_iff]
  intro c _
  let crossedSupport : Finset G.edgeFinset :=
    Finset.univ.filter fun e : G.edgeFinset ↦ IsCrossedEdge G ν γ e.1 ∧ c.1 e ≠ 0
  have hrep : ∀ e : G.edgeFinset, IsCrossedEdge G ν γ e.1 →
      ∃ r : G.cycleSpace, r ∈ M ∧ r.1 e = 1 ∧
        ∀ e' : G.edgeFinset, e' ≠ e → IsCrossedEdge G ν γ e'.1 → r.1 e' = 0 := by
    intro e hcr
    obtain ⟨e', hpair⟩ := hcr
    let x : Crossing G ν γ := ⟨s(e.1, e'), hpair⟩
    obtain ⟨d, hd1, hd0⟩ := exists_poppy_replacement_cycle (P x) (Sym2.mem_mk_left e.1 e')
    exact ⟨cycleSpaceMapLe (P x).poppySubgraph_le d, hpop_mem x d, hd1, hd0⟩
  let rFun : G.edgeFinset → G.cycleSpace := fun e ↦
    if hcr : IsCrossedEdge G ν γ e.1 then (hrep e hcr).choose else 0
  have hr_mem : ∀ e ∈ crossedSupport, rFun e ∈ M := fun e he ↦ by
    have hcr : IsCrossedEdge G ν γ e.1 := (Finset.mem_filter.mp he).2.1
    dsimp only [rFun]; rw [dite_eq_left hcr]; exact (hrep e hcr).choose_spec.1
  let R : G.cycleSpace := ∑ e ∈ crossedSupport, rFun e
  have hR_mem : R ∈ M := Submodule.sum_mem M hr_mem
  let c' : G.cycleSpace := c + R
  have hc'_zero_crossed : ∀ e : G.edgeFinset, IsCrossedEdge G ν γ e.1 → c'.1 e = 0 := by
    intro e hcr
    have hval : c'.1 e = c.1 e + ∑ f ∈ crossedSupport, (rFun f).1 e := by
      change c.1 e + (∑ f ∈ crossedSupport, rFun f).1 e = _
      congr 1
      have hsum_val : ∀ (S : Finset G.edgeFinset),
          (∑ f ∈ S, rFun f).1 e = ∑ f ∈ S, (rFun f).1 e := fun S ↦ by
        induction S using Finset.induction with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg ((rFun a).1 e + ·) ih
      exact hsum_val crossedSupport
    rw [hval]
    have hterm : ∀ f ∈ crossedSupport, f ≠ e → (rFun f).1 e = 0 := by
      intro f hf hne
      have hcrf : IsCrossedEdge G ν γ f.1 := (Finset.mem_filter.mp hf).2.1
      dsimp only [rFun]; rw [dite_eq_left hcrf]
      exact (hrep f hcrf).choose_spec.2.2 e hne.symm hcr
    by_cases hce : c.1 e = 0
    · have he_not : e ∉ crossedSupport := fun hm ↦ (Finset.mem_filter.mp hm).2.2 hce
      rw [hce, zero_add]
      exact Finset.sum_eq_zero fun f hf ↦ hterm f hf (fun hEq ↦ he_not (hEq ▸ hf))
    · have he_in : e ∈ crossedSupport :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr, hce⟩
      rw [Finset.sum_eq_single e (fun f hf hne ↦ hterm f hf hne) (fun h ↦ (h he_in).elim)]
      have hre1 : (rFun e).1 e = 1 := by
        dsimp only [rFun]; rw [dite_eq_left hcr]; exact (hrep e hcr).choose_spec.2.1
      have hce1 : c.1 e = 1 := by
        generalize c.1 e = z at hce ⊢
        fin_cases z
        · exact (hce rfl).elim
        · rfl
      rw [hce1, hre1]; decide
  have hc'_sk : ∃ c_sk : (skeleton G ν γ).cycleSpace,
      cycleSpaceMapLe (skeleton_le (G := G) (ν := ν) (γ := γ)) c_sk = c' := by
    let f_sk : (skeleton G ν γ).edgeFinset → ZMod 2 := fun e ↦
      c'.1 ⟨e.1, G.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono skeleton_le ((skeleton G ν γ).mem_edgeFinset.mp e.2))⟩
    have hf_sk_mem : f_sk ∈ (skeleton G ν γ).cycleSpace := by
      rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
      ext v
      rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply]
      have hG0 : G.modTwoBoundary c'.1 v = 0 :=
        congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary c'.1).mp c'.2) v
      rw [SimpleGraph.modTwoBoundary_apply] at hG0
      let emb : (skeleton G ν γ).edgeFinset → G.edgeFinset := fun e ↦
        ⟨e.1, G.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono skeleton_le ((skeleton G ν γ).mem_edgeFinset.mp e.2))⟩
      have hemb_inj : Injective emb := by
        rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
        exact Subtype.ext (show e₁ = e₂ from congrArg Subtype.val h)
      have hzero : ∀ e ∈ (Finset.univ : Finset G.edgeFinset),
          e ∉ Finset.univ.image emb → (if v ∈ e.1 then c'.1 e else 0) = 0 := by
        intro e _ hnot
        by_cases hcr : IsCrossedEdge G ν γ e.1
        · rw [hc'_zero_crossed e hcr, ite_self]
        · exfalso
          have he_sk : e.1 ∈ (skeleton G ν γ).edgeFinset := by
            rw [(skeleton G ν γ).mem_edgeFinset]
            have heG : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
            rcases e with ⟨e_val, _⟩
            induction e_val using Sym2.ind with | _ a b => exact ⟨heG, hcr⟩
          exact hnot (Finset.mem_image.mpr ⟨⟨e.1, he_sk⟩, Finset.mem_univ _, rfl⟩)
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
        Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)] at hG0
      exact hG0
    refine ⟨⟨f_sk, hf_sk_mem⟩, ?_⟩
    ext e
    by_cases he_sk : e.1 ∈ (skeleton G ν γ).edgeFinset
    · rw [cycleSpaceMapLe_apply_of_mem skeleton_le _ e he_sk]
    · rw [cycleSpaceMapLe_apply_of_notMem skeleton_le _ e he_sk]
      have hcr : IsCrossedEdge G ν γ e.1 := by
        by_contra hnot
        have heG : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
        have hmem_sk : e.1 ∈ (skeleton G ν γ).edgeSet := by
          rcases e with ⟨e_val, _⟩
          induction e_val using Sym2.ind with | _ a b => exact ⟨heG, hnot⟩
        exact he_sk ((skeleton G ν γ).mem_edgeFinset.mpr hmem_sk)
      exact (hc'_zero_crossed e hcr).symm
  obtain ⟨c_sk, hc_sk⟩ := hc'_sk
  have hc'_mem : c' ∈ M := hc_sk ▸ hsk_mem c_sk
  have hc_eq : c = c' + R := by
    ext e
    change c.1 e = (c.1 e + R.1 e) + R.1 e
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hc_eq]
  exact M.add_mem hc'_mem hR_mem

/-- On a full-crossing `1`-plane drawing, removing every crossing's surrounding `4`-cycle from a
skeleton generating set `B_sk` and adding a cycle basis `B_pop x` of each `K_4`-poppy produces a
generating set of `G.cycleSpace`. -/
theorem span_mergedCrossingBases_fullCrossing [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    (hfull : ∀ (x : Crossing G ν γ) (i : Fin 4), ((P x).skirt i).length = 1)
    [Fintype G.edgeSet] [Fintype (skeleton G ν γ).edgeSet]
    [∀ x : Crossing G ν γ, Fintype (P x).poppySubgraph.edgeSet]
    {B_sk : Finset (skeleton G ν γ).cycleSpace}
    (hB_sk : Submodule.span (ZMod 2) (B_sk : Set (skeleton G ν γ).cycleSpace) = ⊤)
    {B_pop : ∀ x : Crossing G ν γ, Finset (P x).poppySubgraph.cycleSpace}
    (hB_pop : ∀ x : Crossing G ν γ, IsCycleBasis (P x).poppySubgraph (B_pop x)) :
    Submodule.span (ZMod 2) (mergedCrossingBases P B_sk B_pop : Set G.cycleSpace) = ⊤ := by
  have _ : ∀ x, (P x).surroundingCycle.length = 4 := fun x ↦ by
    rw [← (P x).support_dropLast_closedWalk, List.length_dropLast, Walk.length_support,
      closedWalk_eq (P x)]
    simp only [Walk.length_append, hfull]
  exact span_mergedCrossingBases_of_poppies P hB_sk fun x ↦ (hB_pop x).2

/-- On a poppy `1`-plane drawing, removing every crossing's surrounding cycle from a skeleton
generating set `B_sk` and adding a cycle basis `B_pop x` of each poppy produces a generating set of
`G.cycleSpace`. -/
theorem span_mergedCrossingBases_poppy [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    [Fintype G.edgeSet] [Fintype (skeleton G ν γ).edgeSet]
    [∀ x : Crossing G ν γ, Fintype (P x).poppySubgraph.edgeSet]
    {B_sk : Finset (skeleton G ν γ).cycleSpace}
    (hB_sk : Submodule.span (ZMod 2) (B_sk : Set (skeleton G ν γ).cycleSpace) = ⊤)
    {B_pop : ∀ x : Crossing G ν γ, Finset (P x).poppySubgraph.cycleSpace}
    (hB_pop : ∀ x : Crossing G ν γ, IsCycleBasis (P x).poppySubgraph (B_pop x)) :
    Submodule.span (ZMod 2) (mergedCrossingBases P B_sk B_pop : Set G.cycleSpace) = ⊤ :=
  span_mergedCrossingBases_of_poppies P hB_sk fun x ↦ (hB_pop x).2

end MergingBases

/-! ### 3. Weight-Bounded Cycle Bases for $K_4$ and Poppies (Lemmas 4.9 and 4.14) -/

section WeightBoundedPoppyBases

variable {V : Type*}

/-- A weight assignment `w : Fin 4 → ℕ` to the four sides of a $4$-cycle or four skirt walks of a
poppy is a **$\{1, 1, 2, 2\}$-assignment** when its multiset of values equals `{1, 1, 2, 2}`. -/
def IsOneOneTwoTwoAssignment (w : Fin 4 → ℕ) : Prop :=
  Finset.univ.val.map w = ({1, 1, 2, 2} : Multiset ℕ)

/-- Definitional unfolding of `IsOneOneTwoTwoAssignment`. -/
theorem isOneOneTwoTwoAssignment_def (w : Fin 4 → ℕ) :
    IsOneOneTwoTwoAssignment w = (Finset.univ.val.map w = ({1, 1, 2, 2} : Multiset ℕ)) := by
  unfold IsOneOneTwoTwoAssignment
  rfl

/-- Characterization of `IsOneOneTwoTwoAssignment w`: there exist two distinct indices `i ≠ j`
assigned `1`, with the other two indices assigned `2`. -/
theorem isOneOneTwoTwoAssignment_iff_exists_pair (w : Fin 4 → ℕ) :
    IsOneOneTwoTwoAssignment w ↔
      ∃ i j : Fin 4, i ≠ j ∧ w i = 1 ∧ w j = 1 ∧ ∀ k : Fin 4, k ≠ i → k ≠ j → w k = 2 := by
  have huniv : (Finset.univ : Finset (Fin 4)).val =
      (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0 : Multiset (Fin 4)) := by decide
  have h1122 : ({1, 1, 2, 2} : Multiset ℕ) = 1 ::ₘ 1 ::ₘ 2 ::ₘ 2 ::ₘ 0 := by decide
  rw [isOneOneTwoTwoAssignment_def, huniv, h1122]
  simp only [Multiset.map_cons, Multiset.map_zero]
  constructor
  · intro h
    have hcount1 : Multiset.count 1 (w 0 ::ₘ w 1 ::ₘ w 2 ::ₘ w 3 ::ₘ 0) = 2 := by rw [h]; decide
    have hcount2 : Multiset.count 2 (w 0 ::ₘ w 1 ::ₘ w 2 ::ₘ w 3 ::ₘ 0) = 2 := by rw [h]; decide
    have hmem : ∀ k : Fin 4, w k = 1 ∨ w k = 2 := fun k ↦ by
      have hk : w k ∈ (w 0 ::ₘ w 1 ::ₘ w 2 ::ₘ w 3 ::ₘ 0) := by fin_cases k <;> simp
      rw [h] at hk; simpa using hk
    have h0 := hmem 0; have h1 := hmem 1; have h2 := hmem 2; have h3 := hmem 3
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals simp [h0, h1, h2, h3] at hcount1 hcount2
    · exact ⟨0, 1, by decide, h0, h1, fun k hk0 hk1 ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨0, 2, by decide, h0, h2, fun k hk0 hk2 ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨0, 3, by decide, h0, h3, fun k hk0 hk3 ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨1, 2, by decide, h1, h2, fun k hk1 hk2 ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨1, 3, by decide, h1, h3, fun k hk1 hk3 ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨2, 3, by decide, h2, h3, fun k hk2 hk3 ↦ by fin_cases k <;> simp_all⟩
  · rintro ⟨i, j, hij, hi, hj, hrest⟩
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hj hrest
    · rw [hi, hj, hrest 2 (by decide) (by decide), hrest 3 (by decide) (by decide)]
    · rw [hi, hj, hrest 1 (by decide) (by decide), hrest 3 (by decide) (by decide)]; decide
    · rw [hi, hj, hrest 1 (by decide) (by decide), hrest 2 (by decide) (by decide)]; decide
    · rw [hi, hj, hrest 2 (by decide) (by decide), hrest 3 (by decide) (by decide)]
    · rw [hi, hj, hrest 0 (by decide) (by decide), hrest 3 (by decide) (by decide)]; decide
    · rw [hi, hj, hrest 0 (by decide) (by decide), hrest 2 (by decide) (by decide)]; decide
    · rw [hi, hj, hrest 1 (by decide) (by decide), hrest 3 (by decide) (by decide)]; decide
    · rw [hi, hj, hrest 0 (by decide) (by decide), hrest 3 (by decide) (by decide)]; decide
    · rw [hi, hj, hrest 0 (by decide) (by decide), hrest 1 (by decide) (by decide)]; decide
    · rw [hi, hj, hrest 1 (by decide) (by decide), hrest 2 (by decide) (by decide)]; decide
    · rw [hi, hj, hrest 0 (by decide) (by decide), hrest 2 (by decide) (by decide)]; decide
    · rw [hi, hj, hrest 0 (by decide) (by decide), hrest 1 (by decide) (by decide)]; decide

/-- Convenience constructor: a `Fin 4 → ℕ` weight function assigning `1` to `i` and `j` (`i ≠ j`)
and `2` to the other two indices satisfies `IsOneOneTwoTwoAssignment`. -/
theorem isOneOneTwoTwoAssignment_of_card_filter_eq_two (p : Fin 4 → Prop) [DecidablePred p]
    (hcard : (Finset.univ.filter p).card = 2) :
    IsOneOneTwoTwoAssignment (fun i ↦ if p i then 1 else 2) := by
  rw [isOneOneTwoTwoAssignment_iff_exists_pair]
  obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ k : Fin 4, p k ↔ k = i ∨ k = j := fun k ↦ by
    have := Finset.ext_iff.mp hset k
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using this
  refine ⟨i, j, hij, ?_, ?_, fun k hki hkj ↦ ?_⟩
  · simp [(hmem i).mpr (Or.inl rfl)]
  · simp [(hmem j).mpr (Or.inr rfl)]
  · have hnp : ¬ p k := fun hpk ↦ ((hmem k).mp hpk).elim hki hkj
    simp [hnp]

/-- Every perimeter edge `s(i, i + 1)` belongs to `(⊤ : SimpleGraph (Fin 4)).edgeFinset`. -/
theorem mem_k4_perimeter (i : Fin 4) :
    s(i, i + 1) ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  change i ≠ i + 1
  fin_cases i <;> decide

private def k4EdgeSetCycle (S : Finset (Sym2 (Fin 4)))
    (hmem : (fun e : (⊤ : SimpleGraph (Fin 4)).edgeFinset ↦
      if e.1 ∈ S then (1 : ZMod 2) else 0) ∈ (⊤ : SimpleGraph (Fin 4)).cycleSpace) :
    (⊤ : SimpleGraph (Fin 4)).cycleSpace :=
  ⟨fun e ↦ if e.1 ∈ S then 1 else 0, hmem⟩

private lemma k4_triangle_mem (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (fun e : (⊤ : SimpleGraph (Fin 4)).edgeFinset ↦
      if e.1 ∈ ({s(a, b), s(b, c), s(c, a)} : Finset (Sym2 (Fin 4))) then (1 : ZMod 2) else 0) ∈
      (⊤ : SimpleGraph (Fin 4)).cycleSpace := by
  rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
  ext v
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    try (exfalso; first | exact hab rfl | exact hbc rfl | exact hca rfl)
  all_goals fin_cases v <;> decide

private lemma k4_fourCycle_mem (a b c d : Fin 4)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d) :
    (fun e : (⊤ : SimpleGraph (Fin 4)).edgeFinset ↦
      if e.1 ∈ ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 4)))
      then (1 : ZMod 2) else 0) ∈ (⊤ : SimpleGraph (Fin 4)).cycleSpace := by
  rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
  ext v
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    try (exfalso; first
      | exact hab rfl | exact hbc rfl | exact hcd rfl
      | exact hda rfl | exact hac rfl | exact hbd rfl)
  all_goals fin_cases v <;> decide

private lemma isCycleBasis_of_three_chords [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [Fintype H.edgeSet] (hcyc : H.cyclomaticNumber = 3)
    (c : Fin 3 → H.cycleSpace) (e : Fin 3 → H.edgeFinset)
    (hdiag : ∀ r s : Fin 3, (c r).1 (e s) = if r = s then 1 else 0) :
    IsCycleBasis H {c 0, c 1, c 2} := by
  classical
  have hinj : Injective c := by
    intro r s hEq
    by_contra hne
    have h1 : (c r).1 (e r) = 1 := by simpa using hdiag r r
    have h0 : (c s).1 (e r) = 0 := by simpa [Ne.symm hne] using hdiag s r
    rw [hEq, h0] at h1
    exact zero_ne_one h1
  have hcard : ({c 0, c 1, c 2} : Finset H.cycleSpace).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hinj.ne (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hinj.ne (by decide), hinj.ne (by decide)⟩
  rw [isCycleBasis_iff_linearIndependent_and_card, hcard, hcyc]
  refine ⟨?_, rfl⟩
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have heval : ∀ r : Fin 3, (∑ j ∈ s, g j • (j : H.cycleSpace)).1 (e r) = 0 := fun r ↦ by
    rw [hsum]; rfl
  have hsum_val : ∀ (S : Finset ({c 0, c 1, c 2} : Finset H.cycleSpace)) (r : Fin 3),
      (∑ j ∈ S, g j • (j : H.cycleSpace)).1 (e r) = ∑ j ∈ S, g j * (j : H.cycleSpace).1 (e r) := by
    intro S r
    induction S using Finset.induction with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change g a * (a : H.cycleSpace).1 (e r) + (∑ j ∈ t, g j • (j : H.cycleSpace)).1 (e r) = _
      rw [ih]
  have hi_mem : i.1 = c 0 ∨ i.1 = c 1 ∨ i.1 = c 2 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using i.2
  have hsolve : ∀ r : Fin 3, i.1 = c r → g i = 0 := by
    intro r hir
    have h0 := heval r
    rw [hsum_val] at h0
    rw [Finset.sum_eq_single i] at h0
    · rw [hir, hdiag r r] at h0; simpa using h0
    · intro j _ hji
      have hj_mem : j.1 = c 0 ∨ j.1 = c 1 ∨ j.1 = c 2 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using j.2
      have hne_val : j.1 ≠ c r := fun hEq ↦ hji (Subtype.ext (hEq.trans hir.symm))
      rcases hj_mem with hj | hj | hj
      · have hr0 : (0 : Fin 3) ≠ r := fun h ↦ hne_val (hj.trans (congrArg c h))
        rw [hj, hdiag 0 r, ite_eq_right hr0, mul_zero]
      · have hr1 : (1 : Fin 3) ≠ r := fun h ↦ hne_val (hj.trans (congrArg c h))
        rw [hj, hdiag 1 r, ite_eq_right hr1, mul_zero]
      · have hr2 : (2 : Fin 3) ≠ r := fun h ↦ hne_val (hj.trans (congrArg c h))
        rw [hj, hdiag 2 r, ite_eq_right hr2, mul_zero]
    · intro hnot; exact (hnot hi).elim
  rcases hi_mem with h0 | h1 | h2
  · exact hsolve 0 h0
  · exact hsolve 1 h1
  · exact hsolve 2 h2

private lemma edgeCharge_triple_le [DecidableEq V] {H : SimpleGraph V} [Fintype H.edgeSet]
    (c : Fin 3 → H.cycleSpace) (e : H.edgeFinset) :
    edgeCharge {c 0, c 1, c 2} e ≤
      (if (c 0).1 e ≠ 0 then 1 else 0) + (if (c 1).1 e ≠ 0 then 1 else 0) +
        (if (c 2).1 e ≠ 0 then 1 else 0) := by
  classical
  have hsingle : ∀ d : H.cycleSpace,
      ({x ∈ ({d} : Finset H.cycleSpace) | x.1 e ≠ 0}).card ≤ if d.1 e ≠ 0 then 1 else 0 := by
    intro d
    by_cases h : d.1 e ≠ 0
    · rw [ite_eq_left h]
      exact (Finset.card_filter_le _ _).trans (by simp)
    · rw [ite_eq_right h, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact h
  rw [edgeCharge_def]
  have h1 : ({c 0, c 1, c 2} : Finset H.cycleSpace) = ({c 0} ∪ {c 1}) ∪ {c 2} := by ext x; simp
  rw [h1, Finset.filter_union, Finset.filter_union]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (hsingle _) (hsingle _)))
      (hsingle _))

/-- Helper for the consecutive weight-1 case of `K_4` basis construction: star spanning tree at
`a + 3`. -/
private lemma exists_k4_cycleBasis_consecutive (a : Fin 4) :
    ∃ B : Finset (⊤ : SimpleGraph (Fin 4)).cycleSpace,
      IsCycleBasis (⊤ : SimpleGraph (Fin 4)) B ∧
      edgeCharge B ⟨s(a, a + 1), mem_k4_perimeter a⟩ ≤ 1 ∧
      edgeCharge B ⟨s(a + 1, a + 1 + 1), mem_k4_perimeter (a + 1)⟩ ≤ 1 ∧
      edgeCharge B ⟨s(a + 2, a + 2 + 1), mem_k4_perimeter (a + 2)⟩ ≤ 2 ∧
      edgeCharge B ⟨s(a + 3, a + 3 + 1), mem_k4_perimeter (a + 3)⟩ ≤ 2 ∧
      (∀ e : (⊤ : SimpleGraph (Fin 4)).edgeFinset, edgeCharge B e ≤ 3) := by
  have hcyc : (⊤ : SimpleGraph (Fin 4)).cyclomaticNumber = 3 :=
    SimpleGraph.cyclomaticNumber_completeGraph_fin_four
  have h01 : a ≠ a + 1 := by fin_cases a <;> decide
  have h12 : a + 1 ≠ a + 2 := by fin_cases a <;> decide
  have h23 : a + 2 ≠ a + 3 := by fin_cases a <;> decide
  have h30 : a + 3 ≠ a := by fin_cases a <;> decide
  have h02 : a ≠ a + 2 := by fin_cases a <;> decide
  have h13 : a + 1 ≠ a + 3 := by fin_cases a <;> decide
  let S0 : Finset (Sym2 (Fin 4)) := {s(a, a + 1), s(a + 1, a + 3), s(a + 3, a)}
  let S1 : Finset (Sym2 (Fin 4)) := {s(a + 1, a + 2), s(a + 2, a + 3), s(a + 3, a + 1)}
  let S2 : Finset (Sym2 (Fin 4)) := {s(a, a + 2), s(a + 2, a + 3), s(a + 3, a)}
  let c : Fin 3 → (⊤ : SimpleGraph (Fin 4)).cycleSpace :=
    ![k4EdgeSetCycle S0 (k4_triangle_mem a (a + 1) (a + 3) h01 h13 h30),
      k4EdgeSetCycle S1 (k4_triangle_mem (a + 1) (a + 2) (a + 3) h12 h23 h13.symm),
      k4EdgeSetCycle S2 (k4_triangle_mem a (a + 2) (a + 3) h02 h23 h30)]
  let ch : Fin 3 → (⊤ : SimpleGraph (Fin 4)).edgeFinset :=
    ![⟨s(a, a + 1), by rw [SimpleGraph.mem_edgeFinset]; exact h01⟩,
      ⟨s(a + 1, a + 2), by rw [SimpleGraph.mem_edgeFinset]; exact h12⟩,
      ⟨s(a, a + 2), by rw [SimpleGraph.mem_edgeFinset]; exact h02⟩]
  have hdiag : ∀ r s : Fin 3, (c r).1 (ch s) = if r = s then 1 else 0 := by
    intro r s
    fin_cases a <;> fin_cases r <;> fin_cases s <;> decide +revert
  refine ⟨{c 0, c 1, c 2}, isCycleBasis_of_three_chords hcyc c ch hdiag, ?_, ?_, ?_, ?_, ?_⟩
  · refine (edgeCharge_triple_le c _).trans ?_; fin_cases a <;> decide +revert
  · refine (edgeCharge_triple_le c _).trans ?_; fin_cases a <;> decide +revert
  · refine (edgeCharge_triple_le c _).trans ?_; fin_cases a <;> decide +revert
  · refine (edgeCharge_triple_le c _).trans ?_; fin_cases a <;> decide +revert
  · intro e; refine (edgeCharge_triple_le c e).trans ?_; split_ifs <;> omega

/-- Helper for the opposite weight-1 case of `K_4` basis construction: path spanning tree
`a + 1 - a + 2 - a - a + 3`. -/
private lemma exists_k4_cycleBasis_opposite (a : Fin 4) :
    ∃ B : Finset (⊤ : SimpleGraph (Fin 4)).cycleSpace,
      IsCycleBasis (⊤ : SimpleGraph (Fin 4)) B ∧
      edgeCharge B ⟨s(a, a + 1), mem_k4_perimeter a⟩ ≤ 1 ∧
      edgeCharge B ⟨s(a + 1, a + 1 + 1), mem_k4_perimeter (a + 1)⟩ ≤ 2 ∧
      edgeCharge B ⟨s(a + 2, a + 2 + 1), mem_k4_perimeter (a + 2)⟩ ≤ 1 ∧
      edgeCharge B ⟨s(a + 3, a + 3 + 1), mem_k4_perimeter (a + 3)⟩ ≤ 2 ∧
      (∀ e : (⊤ : SimpleGraph (Fin 4)).edgeFinset, edgeCharge B e ≤ 3) := by
  have hcyc : (⊤ : SimpleGraph (Fin 4)).cyclomaticNumber = 3 :=
    SimpleGraph.cyclomaticNumber_completeGraph_fin_four
  have h01 : a ≠ a + 1 := by fin_cases a <;> decide
  have h12 : a + 1 ≠ a + 2 := by fin_cases a <;> decide
  have h23 : a + 2 ≠ a + 3 := by fin_cases a <;> decide
  have h30 : a + 3 ≠ a := by fin_cases a <;> decide
  have h02 : a ≠ a + 2 := by fin_cases a <;> decide
  have h13 : a + 1 ≠ a + 3 := by fin_cases a <;> decide
  let S0 : Finset (Sym2 (Fin 4)) := {s(a, a + 1), s(a + 1, a + 2), s(a + 2, a)}
  let S1 : Finset (Sym2 (Fin 4)) := {s(a + 2, a + 3), s(a + 3, a), s(a, a + 2)}
  let S2 : Finset (Sym2 (Fin 4)) :=
    {s(a + 1, a + 2), s(a + 2, a), s(a, a + 3), s(a + 3, a + 1)}
  let c : Fin 3 → (⊤ : SimpleGraph (Fin 4)).cycleSpace :=
    ![k4EdgeSetCycle S0 (k4_triangle_mem a (a + 1) (a + 2) h01 h12 h02.symm),
      k4EdgeSetCycle S1 (k4_triangle_mem (a + 2) (a + 3) a h23 h30 h02),
      k4EdgeSetCycle S2
        (k4_fourCycle_mem (a + 1) (a + 2) a (a + 3) h12 h02.symm h30.symm h13.symm h01.symm h23)]
  let ch : Fin 3 → (⊤ : SimpleGraph (Fin 4)).edgeFinset :=
    ![⟨s(a, a + 1), by rw [SimpleGraph.mem_edgeFinset]; exact h01⟩,
      ⟨s(a + 2, a + 3), by rw [SimpleGraph.mem_edgeFinset]; exact h23⟩,
      ⟨s(a + 1, a + 3), by rw [SimpleGraph.mem_edgeFinset]; exact h13⟩]
  have hdiag : ∀ r s : Fin 3, (c r).1 (ch s) = if r = s then 1 else 0 := by
    intro r s
    fin_cases a <;> fin_cases r <;> fin_cases s <;> decide +revert
  refine ⟨{c 0, c 1, c 2}, isCycleBasis_of_three_chords hcyc c ch hdiag, ?_, ?_, ?_, ?_, ?_⟩
  · refine (edgeCharge_triple_le c _).trans ?_; fin_cases a <;> decide +revert
  · refine (edgeCharge_triple_le c _).trans ?_; fin_cases a <;> decide +revert
  · refine (edgeCharge_triple_le c _).trans ?_; fin_cases a <;> decide +revert
  · refine (edgeCharge_triple_le c _).trans ?_; fin_cases a <;> decide +revert
  · intro e; refine (edgeCharge_triple_le c e).trans ?_; split_ifs <;> omega

/-- For any `{1, 1, 2, 2}` weight assignment `w : Fin 4 → ℕ` to the four perimeter edges
`s(i, i + 1)` of `K_4` (`⊤ : SimpleGraph (Fin 4)`), there exists a cycle basis `B` of `K_4` in which
every perimeter edge `s(i, i + 1)` has charge `≤ w i` and every edge of `K_4` has charge `≤ 3`. -/
theorem exists_k4_cycleBasis_of_perimeter_weights {w : Fin 4 → ℕ}
    (hw : IsOneOneTwoTwoAssignment w) :
    ∃ B : Finset (⊤ : SimpleGraph (Fin 4)).cycleSpace,
      IsCycleBasis (⊤ : SimpleGraph (Fin 4)) B ∧
      (∀ i : Fin 4, edgeCharge B ⟨s(i, i + 1), mem_k4_perimeter i⟩ ≤ w i) ∧
      (∀ e : (⊤ : SimpleGraph (Fin 4)).edgeFinset, edgeCharge B e ≤ 3) := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := (isOneOneTwoTwoAssignment_iff_exists_pair w).mp hw
  have hconsec : ∀ a : Fin 4, w a = 1 → w (a + 1) = 1 → w (a + 2) = 2 → w (a + 3) = 2 →
      ∃ B : Finset (⊤ : SimpleGraph (Fin 4)).cycleSpace,
        IsCycleBasis (⊤ : SimpleGraph (Fin 4)) B ∧
        (∀ k : Fin 4, edgeCharge B ⟨s(k, k + 1), mem_k4_perimeter k⟩ ≤ w k) ∧
        (∀ e : (⊤ : SimpleGraph (Fin 4)).edgeFinset, edgeCharge B e ≤ 3) :=
    fun a h0' h1' h2' h3' ↦ by
      obtain ⟨B, hB, h0, h1, h2, h3, hall⟩ := exists_k4_cycleBasis_consecutive a
      refine ⟨B, hB, fun k ↦ ?_, hall⟩
      have hk : k = a ∨ k = a + 1 ∨ k = a + 2 ∨ k = a + 3 := by
        fin_cases a <;> fin_cases k <;> decide
      rcases hk with rfl | rfl | rfl | rfl; exacts [h0' ▸ h0, h1' ▸ h1, h2' ▸ h2, h3' ▸ h3]
  have hoppos : ∀ a : Fin 4, w a = 1 → w (a + 1) = 2 → w (a + 2) = 1 → w (a + 3) = 2 →
      ∃ B : Finset (⊤ : SimpleGraph (Fin 4)).cycleSpace,
        IsCycleBasis (⊤ : SimpleGraph (Fin 4)) B ∧
        (∀ k : Fin 4, edgeCharge B ⟨s(k, k + 1), mem_k4_perimeter k⟩ ≤ w k) ∧
        (∀ e : (⊤ : SimpleGraph (Fin 4)).edgeFinset, edgeCharge B e ≤ 3) :=
    fun a h0' h1' h2' h3' ↦ by
      obtain ⟨B, hB, h0, h1, h2, h3, hall⟩ := exists_k4_cycleBasis_opposite a
      refine ⟨B, hB, fun k ↦ ?_, hall⟩
      have hk : k = a ∨ k = a + 1 ∨ k = a + 2 ∨ k = a + 3 := by
        fin_cases a <;> fin_cases k <;> decide
      rcases hk with rfl | rfl | rfl | rfl; exacts [h0' ▸ h0, h1' ▸ h1, h2' ▸ h2, h3' ▸ h3]
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact hconsec 0 hi hj (hrest 2 (by decide) (by decide)) (hrest 3 (by decide) (by decide))
  · exact hoppos 0 hi (hrest 1 (by decide) (by decide)) hj (hrest 3 (by decide) (by decide))
  · exact hconsec 3 hj hi (hrest 1 (by decide) (by decide)) (hrest 2 (by decide) (by decide))
  · exact hconsec 0 hj hi (hrest 2 (by decide) (by decide)) (hrest 3 (by decide) (by decide))
  · exact hconsec 1 hi hj (hrest 3 (by decide) (by decide)) (hrest 0 (by decide) (by decide))
  · exact hoppos 1 hi (hrest 2 (by decide) (by decide)) hj (hrest 0 (by decide) (by decide))
  · exact hoppos 0 hj (hrest 1 (by decide) (by decide)) hi (hrest 3 (by decide) (by decide))
  · exact hconsec 1 hj hi (hrest 3 (by decide) (by decide)) (hrest 0 (by decide) (by decide))
  · exact hconsec 2 hi hj (hrest 0 (by decide) (by decide)) (hrest 1 (by decide) (by decide))
  · exact hconsec 3 hi hj (hrest 1 (by decide) (by decide)) (hrest 2 (by decide) (by decide))
  · exact hoppos 1 hj (hrest 2 (by decide) (by decide)) hi (hrest 0 (by decide) (by decide))
  · exact hconsec 2 hj hi (hrest 0 (by decide) (by decide)) (hrest 1 (by decide) (by decide))

private lemma poppySubgraph_edge_cases {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    {e : Sym2 V} (he : e ∈ P.poppySubgraph.edgeSet) :
    (∃ i : Fin 4, e ∈ (P.skirt i).edges) ∨ e = s(P.u 0, P.u 2) ∨ e = s(P.u 1, P.u 3) := by
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeSet, poppySubgraph_adj_iff P] at he
  rcases he.1 with hcyc | hx_ab
  · exact Or.inl ((P.mem_cycleEdgeSet_surroundingCycle_iff _).mp hcyc)
  · exact Or.inr (Sym2.mem_iff.mp (P.crossing_eq ▸ hx_ab))

private lemma crossing_chord_notMem_skirt_edges {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x) (i : Fin 4) :
    s(P.u 0, P.u 2) ∉ (P.skirt i).edges ∧ s(P.u 1, P.u 3) ∉ (P.skirt i).edges :=
  ⟨fun hm ↦ ((P.skirt i).adj_of_mem_edges hm).2 ⟨s(P.u 1, P.u 3), P.crossing_eq ▸ x.2⟩,
    fun hm ↦ ((P.skirt i).adj_of_mem_edges hm).2
      ⟨s(P.u 0, P.u 2), Sym2.eq_swap ▸ (P.crossing_eq ▸ x.2)⟩⟩

private lemma poppySubgraph_adj_02 {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    P.poppySubgraph.Adj (P.u 0) (P.u 2) :=
  (poppySubgraph_adj_iff P _ _).mpr ⟨Or.inr (P.crossing_eq ▸ Sym2.mem_mk_left _ _), P.adj_02.ne⟩

private lemma poppySubgraph_adj_13 {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    P.poppySubgraph.Adj (P.u 1) (P.u 3) :=
  (poppySubgraph_adj_iff P _ _).mpr ⟨Or.inr (P.crossing_eq ▸ Sym2.mem_mk_right _ _), P.adj_13.ne⟩

private lemma poppySubgraph_adj_cyc {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    {a b : V} (hab : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle) :
    P.poppySubgraph.Adj a b :=
  (poppySubgraph_adj_iff P a b).mpr
    ⟨Or.inl hab, (P.isSimpleCycle_surroundingCycle.adj_of_mem_cycleEdgeSet hab).ne⟩

private lemma cyclomaticNumber_poppySubgraph [Fintype V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype P.poppySubgraph.edgeSet] :
    P.poppySubgraph.cyclomaticNumber = 3 := by
  classical
  let Cset : Finset V := P.surroundingCycle.toFinset
  have hCset_card : Cset.card = P.surroundingCycle.length :=
    List.toFinset_card_of_nodup P.nodup_surroundingCycle
  have hreach_u0 : ∀ v ∈ P.surroundingCycle, P.poppySubgraph.Reachable (P.u 0) v := by
    intro v hv
    by_cases hv0 : v = P.u 0
    · subst hv0; exact .rfl
    · obtain ⟨p₁, _, _, _, _, _, hp₁_cov, _⟩ :=
        P.isSimpleCycle_surroundingCycle.split_at (P.u_mem_surroundingCycle 0) hv (Ne.symm hv0)
      exact ⟨p₁.transfer P.poppySubgraph fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        exact poppySubgraph_adj_cyc P ((hp₁_cov _).mpr (Or.inl he))⟩
  have hisol : ∀ v ∉ P.surroundingCycle, ∀ w : V, ¬ P.poppySubgraph.Adj v w := by
    intro v hv w hadj
    rcases poppySubgraph_edge_cases P (P.poppySubgraph.mem_edgeSet.mpr hadj) with
      ⟨i, hi⟩ | hEq | hEq
    · exact hv ((P.mem_surroundingCycle_iff v).mpr ⟨i, Walk.fst_mem_support_of_mem_edges _ hi⟩)
    · rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact hv (P.u_mem_surroundingCycle _)
    · rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact hv (P.u_mem_surroundingCycle _)
  let fOpt : V → Option {v : V // v ∉ Cset} := fun v ↦
    if hv : v ∈ Cset then none else some ⟨v, hv⟩
  let toOpt : P.poppySubgraph.ConnectedComponent → Option {v : V // v ∉ Cset} :=
    SimpleGraph.ConnectedComponent.lift fOpt fun u v p _ ↦ by
      cases p with
      | nil => rfl
      | cons hadj tail =>
        have hu : u ∈ Cset := by by_contra hnu; exact hisol u (by simpa [Cset] using hnu) _ hadj
        have hv : v ∈ Cset := by
          by_contra hnv
          cases hrev : tail.reverse with
          | nil => exact hisol v (by simpa [Cset] using hnv) u hadj.symm
          | cons hadj' _ => exact hisol v (by simpa [Cset] using hnv) _ hadj'
        dsimp only [fOpt]; simp [hu, hv]
  let ofOpt : Option {v : V // v ∉ Cset} → P.poppySubgraph.ConnectedComponent
    | none => P.poppySubgraph.connectedComponentMk (P.u 0)
    | some ⟨v, _⟩ => P.poppySubgraph.connectedComponentMk v
  let compEquiv : P.poppySubgraph.ConnectedComponent ≃ Option {v : V // v ∉ Cset} :=
    { toFun := toOpt
      invFun := ofOpt
      left_inv := fun K ↦ SimpleGraph.ConnectedComponent.ind (fun v ↦ by
        change ofOpt (fOpt v) = P.poppySubgraph.connectedComponentMk v
        dsimp only [fOpt]
        split_ifs with hv
        · exact SimpleGraph.ConnectedComponent.sound (hreach_u0 v (List.mem_toFinset.mp hv))
        · rfl) K
      right_inv := fun o ↦ by
        cases o with
        | none =>
          have h0 : P.u 0 ∈ Cset := List.mem_toFinset.mpr (P.u_mem_surroundingCycle 0)
          change fOpt (P.u 0) = none
          dsimp only [fOpt]; simp [h0]
        | some v =>
          rcases v with ⟨v, hv⟩
          change fOpt v = some ⟨v, hv⟩
          dsimp only [fOpt]; simp [hv] }
  have hcomp_card : Nat.card P.poppySubgraph.ConnectedComponent =
      Fintype.card V - P.surroundingCycle.length + 1 := by
    rw [Nat.card_congr compEquiv, Nat.card_eq_fintype_card, Fintype.card_option]
    have hcompl : Fintype.card {v : V // v ∉ Cset} = (Finset.univ \ Cset).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun v ↦ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩
          invFun := fun v ↦ ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ Cset), Finset.card_univ,
      hCset_card]
  have hch_ne : s(P.u 0, P.u 2) ≠ s(P.u 1, P.u 3) := fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (by decide : (0 : Fin 4) ≠ 1) (P.u_inj h1)
    · exact (by decide : (0 : Fin 4) ≠ 3) (P.u_inj h1)
  have h02_not_W : s(P.u 0, P.u 2) ∉ P.closedWalk.edges := fun hm ↦
    (P.closedWalk.adj_of_mem_edges hm).2 ⟨s(P.u 1, P.u 3), P.crossing_eq ▸ x.2⟩
  have h13_not_W : s(P.u 1, P.u 3) ∉ P.closedWalk.edges := fun hm ↦
    (P.closedWalk.adj_of_mem_edges hm).2 ⟨s(P.u 0, P.u 2), Sym2.eq_swap ▸ (P.crossing_eq ▸ x.2)⟩
  have hedge_eq : P.poppySubgraph.edgeFinset =
      insert s(P.u 0, P.u 2) (insert s(P.u 1, P.u 3) P.closedWalk.edges.toFinset) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, List.mem_toFinset]
    constructor
    · intro he
      rcases poppySubgraph_edge_cases P he with ⟨i, hi⟩ | rfl | rfl
      · right; right; rw [closedWalk_eq P]
        simp only [Walk.edges_append, List.mem_append]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> simp [hi]
      · left; rfl
      · right; left; rfl
    · rintro (rfl | rfl | hW)
      · exact poppySubgraph_adj_02 P
      · exact poppySubgraph_adj_13 P
      · have hC : e ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle := by
          rw [P.mem_cycleEdgeSet_surroundingCycle_iff]; rw [closedWalk_eq P] at hW
          simp only [Walk.edges_append, List.mem_append] at hW
          rcases hW with ((h | h) | h | h)
          exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
        induction e using Sym2.ind with | _ a b => exact poppySubgraph_adj_cyc P hC
  have hedge_card : P.poppySubgraph.edgeFinset.card = P.surroundingCycle.length + 2 := by
    rw [hedge_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      List.toFinset_card_of_nodup P.isCycle_closedWalk.edges_nodup, Walk.length_edges]
    · have hlen : P.surroundingCycle.length = P.closedWalk.length := by
        rw [← P.support_dropLast_closedWalk, List.length_dropLast, Walk.length_support]; omega
      omega
    · simpa using h13_not_W
    · simp [hch_ne, h02_not_W]
  have hle_V : P.surroundingCycle.length ≤ Fintype.card V := by
    rw [← hCset_card]; exact Finset.card_le_univ Cset
  have hcyc_id := P.poppySubgraph.cyclomaticNumber_add_card_verts
  omega

/-- Lift a cycle vector `c : (⊤ : SimpleGraph (Fin 4)).cycleSpace` of $K_4$ to
`P.poppySubgraph.cycleSpace` by replacing each perimeter edge `s(i, i + 1)` with the skirt walk
`P.skirt i` and keeping the two crossing chords `s(P.u 0, P.u 2)` and `s(P.u 1, P.u 3)`. -/
private noncomputable def liftK4CycleToPoppy [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype P.poppySubgraph.edgeSet] (c : (⊤ : SimpleGraph (Fin 4)).cycleSpace) :
    P.poppySubgraph.cycleSpace := by
  classical
  let e02 : (⊤ : SimpleGraph (Fin 4)).edgeFinset := ⟨s(0, 2), by decide⟩
  let e13 : (⊤ : SimpleGraph (Fin 4)).edgeFinset := ⟨s(1, 3), by decide⟩
  let val : P.poppySubgraph.edgeFinset → ZMod 2 := fun e ↦
    if h02 : e.1 = s(P.u 0, P.u 2) then c.1 e02
    else if h13 : e.1 = s(P.u 1, P.u 3) then c.1 e13
    else if hsk : ∃ i : Fin 4, e.1 ∈ (P.skirt i).edges then
      c.1 ⟨s(hsk.choose, hsk.choose + 1), mem_k4_perimeter hsk.choose⟩
    else 0
  have hval_skirt : ∀ (i : Fin 4) (e : P.poppySubgraph.edgeFinset),
      e.1 ∈ (P.skirt i).edges → val e = c.1 ⟨s(i, i + 1), mem_k4_perimeter i⟩ := by
    intro i e hei
    have hne02 : e.1 ≠ s(P.u 0, P.u 2) := fun hEq ↦
      (crossing_chord_notMem_skirt_edges P i).1 (hEq ▸ hei)
    have hne13 : e.1 ≠ s(P.u 1, P.u 3) := fun hEq ↦
      (crossing_chord_notMem_skirt_edges P i).2 (hEq ▸ hei)
    dsimp only [val]
    rw [dite_eq_right hne02, dite_eq_right hne13, dite_eq_left ⟨i, hei⟩]
    have hEq : (⟨i, hei⟩ : ∃ j : Fin 4, e.1 ∈ (P.skirt j).edges).choose = i := by
      by_contra hne
      exact P.disjoint_edges_skirt hne (⟨i, hei⟩ : ∃ j : Fin 4, e.1 ∈ (P.skirt j).edges).choose_spec
        hei
    exact congrArg c.1 (Subtype.ext (by simp [hEq]))
  have hval_02 : ∀ (e : P.poppySubgraph.edgeFinset), e.1 = s(P.u 0, P.u 2) → val e = c.1 e02 := by
    intro e hEq; dsimp only [val]; rw [dite_eq_left hEq]
  have hval_13 : ∀ (e : P.poppySubgraph.edgeFinset), e.1 = s(P.u 1, P.u 3) → val e = c.1 e13 := by
    intro e hEq
    have hne : e.1 ≠ s(P.u 0, P.u 2) := by
      rw [hEq]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (by decide : (1 : Fin 4) ≠ 0) (P.u_inj h1)
      · exact (by decide : (1 : Fin 4) ≠ 2) (P.u_inj h1)
    dsimp only [val]; rw [dite_eq_right hne, dite_eq_left hEq]
  have hmem : val ∈ P.poppySubgraph.cycleSpace := by
    rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
    ext v
    rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply]
    have hpop_adj_02 : s(P.u 0, P.u 2) ∈ P.poppySubgraph.edgeFinset :=
      P.poppySubgraph.mem_edgeFinset.mpr (poppySubgraph_adj_02 P)
    have hpop_adj_13 : s(P.u 1, P.u 3) ∈ P.poppySubgraph.edgeFinset :=
      P.poppySubgraph.mem_edgeFinset.mpr (poppySubgraph_adj_13 P)
    let E_sk : Fin 4 → Finset P.poppySubgraph.edgeFinset := fun i ↦
      Finset.univ.filter fun e : P.poppySubgraph.edgeFinset ↦ e.1 ∈ (P.skirt i).edges
    let E_ch : Finset P.poppySubgraph.edgeFinset :=
      {⟨s(P.u 0, P.u 2), hpop_adj_02⟩, ⟨s(P.u 1, P.u 3), hpop_adj_13⟩}
    have hch_ne : (⟨s(P.u 0, P.u 2), hpop_adj_02⟩ : P.poppySubgraph.edgeFinset) ≠
        ⟨s(P.u 1, P.u 3), hpop_adj_13⟩ := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (by decide : (0 : Fin 4) ≠ 1) (P.u_inj h1)
      · exact (by decide : (0 : Fin 4) ≠ 3) (P.u_inj h1)
    have hdisj_sk : ∀ i j : Fin 4, i ≠ j → Disjoint (E_sk i) (E_sk j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun e hi hj ↦
        P.disjoint_edges_skirt hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hdisj_ch : ∀ i : Fin 4, Disjoint (E_sk i) E_ch := fun i ↦
      Finset.disjoint_left.mpr fun e hi hch ↦ by
        rcases Finset.mem_insert.mp hch with rfl | h13
        · exact (crossing_chord_notMem_skirt_edges P i).1 (Finset.mem_filter.mp hi).2
        · rcases Finset.mem_singleton.mp h13 with rfl
          exact (crossing_chord_notMem_skirt_edges P i).2 (Finset.mem_filter.mp hi).2
    have huniv : (Finset.univ : Finset P.poppySubgraph.edgeFinset) =
        E_ch ∪ (Finset.univ : Finset (Fin 4)).biUnion E_sk := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        true_and, true_iff, E_ch, E_sk, Finset.mem_insert, Finset.mem_singleton]
      rcases poppySubgraph_edge_cases P (P.poppySubgraph.mem_edgeFinset.mp e.2) with
        ⟨i, hi⟩ | h02 | h13
      · exact Or.inr ⟨i, hi⟩
      · exact Or.inl (Or.inl (Subtype.ext h02))
      · exact Or.inl (Or.inr (Subtype.ext h13))
    have hdisj_union : Disjoint E_ch ((Finset.univ : Finset (Fin 4)).biUnion E_sk) :=
      Finset.disjoint_left.mpr fun e he_ch he_bi ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he_bi
        exact Finset.disjoint_left.mp (hdisj_ch i) hi he_ch
    have hsum_split : (∑ e : P.poppySubgraph.edgeFinset, if v ∈ e.1 then val e else 0) =
        (if v ∈ s(P.u 0, P.u 2) then c.1 e02 else 0) +
        (if v ∈ s(P.u 1, P.u 3) then c.1 e13 else 0) +
        ∑ i : Fin 4, ∑ e ∈ E_sk i, if v ∈ e.1 then val e else 0 := by
      conv_lhs => rw [huniv]
      rw [Finset.sum_union hdisj_union, Finset.sum_pair hch_ne,
        Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj_sk i j hij)]
      rw [hval_02 _ rfl, hval_13 _ rfl]
    have hpath_parity : ∀ {H : SimpleGraph V} {a b : V} (p : H.Walk a b), p.IsPath →
        ((p.edges.filter fun e ↦ decide (v ∈ e)).length : ZMod 2) =
          if v = a ∨ v = b then (if a = b then 0 else 1) else 0 := by
      intro H a b p hp
      induction p with
      | nil => simp
      | @cons x y z hxy tail ih =>
        have htail_path : tail.IsPath := hp.of_cons
        have hx_not_tail : x ∉ tail.support := (List.nodup_cons.mp hp.support_nodup).1
        have hxz_ne : x ≠ z := fun h ↦ hx_not_tail (h ▸ tail.end_mem_support)
        have hnot_x_edges : ∀ e ∈ tail.edges, x ∉ e := fun e he hxe ↦ by
          induction e using Sym2.ind with | _ c d =>
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact hx_not_tail (Walk.fst_mem_support_of_mem_edges tail he)
          · exact hx_not_tail (Walk.snd_mem_support_of_mem_edges tail he)
        rw [Walk.edges_cons, List.filter_cons]
        have hih := ih htail_path
        by_cases hvx : v = x
        · subst hvx
          have hemp : (tail.edges.filter fun e ↦ decide (v ∈ e)) = [] :=
            List.filter_eq_nil_iff.mpr fun e he ↦ by simp [hnot_x_edges e he]
          simp [hemp, hxz_ne]
        · by_cases hvy : v = y
          · subst hvy
            have hxv : x ≠ v := Ne.symm hvx
            simp only [Sym2.mem_iff, or_true, decide_true, List.length_cons, Nat.cast_add,
              Nat.cast_one, hih, true_or, ↓reduceIte]
            by_cases hyz : v = z
            · subst hyz; simp [hvx, hxv]
            · simp only [hyz, or_false, ↓reduceIte, hvx]; decide
          · have hv_not : v ∉ s(x, y) := by simp [hvx, hvy]
            have hyv : y ≠ v := Ne.symm hvy
            simp only [hv_not, decide_false, Bool.false_eq_true, ↓reduceIte, hih]
            by_cases hvz : v = z
            · subst hvz; simp [hvx, hvy, hyv, hxz_ne]
            · simp [hvx, hvy, hvz]
    have hskirt_sum : ∀ i : Fin 4,
        (∑ e ∈ E_sk i, if v ∈ e.1 then val e else 0) =
          if v ∈ s(P.u i, P.u (i + 1)) then c.1 ⟨s(i, i + 1), mem_k4_perimeter i⟩ else 0 := by
      intro i
      have hcongr : (∑ e ∈ E_sk i, if v ∈ e.1 then val e else 0) =
          ∑ e ∈ E_sk i, if v ∈ e.1 then c.1 ⟨s(i, i + 1), mem_k4_perimeter i⟩ else 0 :=
        Finset.sum_congr rfl fun e he ↦ by
          rw [hval_skirt i e (Finset.mem_filter.mp he).2]
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : (E_sk i |>.filter fun e ↦ v ∈ e.1).card =
          ((P.skirt i).edges.filter fun e ↦ decide (v ∈ e)).length := by
        have hnd : ((P.skirt i).edges.filter fun e ↦ decide (v ∈ e)).Nodup :=
          (P.skirt_isPath i).edges_nodup.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun e _ ↦ e.1)
          (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
        · obtain ⟨he_sk, hve⟩ := Finset.mem_filter.mp he
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨(Finset.mem_filter.mp he_sk).2, by simp [hve]⟩
        · rw [List.mem_toFinset, List.mem_filter] at he
          have heC : e ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle :=
            (P.mem_cycleEdgeSet_surroundingCycle_iff e).mpr ⟨i, he.1⟩
          have he_pop : e ∈ P.poppySubgraph.edgeFinset := by
            rw [P.poppySubgraph.mem_edgeFinset]
            induction e using Sym2.ind with | _ a b => exact poppySubgraph_adj_cyc P heC
          exact ⟨⟨e, he_pop⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩, of_decide_eq_true he.2⟩, rfl⟩
      rw [hcard_eq, hpath_parity (P.skirt i) (P.skirt_isPath i)]
      have hne_u : P.u i ≠ P.u (i + 1) := P.u_inj.ne (by fin_cases i <;> decide)
      simp only [hne_u, ↓reduceIte, Sym2.mem_iff]
      split_ifs <;> simp
    rw [hsum_split]
    simp_rw [hskirt_sum]
    by_cases hv : ∃ k : Fin 4, v = P.u k
    · obtain ⟨k, rfl⟩ := hv
      have hk4 : (⊤ : SimpleGraph (Fin 4)).modTwoBoundary c.1 k = 0 :=
        congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary c.1).mp c.2) k
      rw [SimpleGraph.modTwoBoundary_apply] at hk4
      have hk4_edges : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeFinset) =
          {e02, e13, ⟨s(0, 1), mem_k4_perimeter 0⟩, ⟨s(1, 2), mem_k4_perimeter 1⟩,
           ⟨s(2, 3), mem_k4_perimeter 2⟩, ⟨s(3, 0), mem_k4_perimeter 3⟩} := by decide
      rw [hk4_edges] at hk4
      have hsum6 : ∀ f : (⊤ : SimpleGraph (Fin 4)).edgeFinset → ZMod 2,
          ∑ e ∈ ({e02, e13, ⟨s(0, 1), mem_k4_perimeter 0⟩, ⟨s(1, 2), mem_k4_perimeter 1⟩,
            ⟨s(2, 3), mem_k4_perimeter 2⟩, ⟨s(3, 0), mem_k4_perimeter 3⟩} :
              Finset (⊤ : SimpleGraph (Fin 4)).edgeFinset), f e =
            f e02 + f e13 + f ⟨s(0, 1), mem_k4_perimeter 0⟩ + f ⟨s(1, 2), mem_k4_perimeter 1⟩ +
              f ⟨s(2, 3), mem_k4_perimeter 2⟩ + f ⟨s(3, 0), mem_k4_perimeter 3⟩ := by
        intro f
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      rw [hsum6] at hk4
      have hmem_sym2 : ∀ a b : Fin 4, P.u k ∈ s(P.u a, P.u b) ↔ k ∈ s(a, b) := fun a b ↦ by
        simp [P.u_inj.eq_iff]
      simp only [Fin.sum_univ_four, hmem_sym2]
      have hlhs : ((if k ∈ s(0, 2) then c.1 e02 else 0) +
          (if k ∈ s(1, 3) then c.1 e13 else 0)) +
          (∑ i : Fin 4, if k ∈ s(i, i + 1) then c.1 ⟨s(i, i + 1), mem_k4_perimeter i⟩ else 0) =
          (if k ∈ e02.1 then c.1 e02 else 0) + (if k ∈ e13.1 then c.1 e13 else 0) +
          (if k ∈ (⟨s(0, 1), mem_k4_perimeter 0⟩ : (⊤ : SimpleGraph (Fin 4)).edgeFinset).1
            then c.1 ⟨s(0, 1), mem_k4_perimeter 0⟩ else 0) +
          (if k ∈ (⟨s(1, 2), mem_k4_perimeter 1⟩ : (⊤ : SimpleGraph (Fin 4)).edgeFinset).1
            then c.1 ⟨s(1, 2), mem_k4_perimeter 1⟩ else 0) +
          (if k ∈ (⟨s(2, 3), mem_k4_perimeter 2⟩ : (⊤ : SimpleGraph (Fin 4)).edgeFinset).1
            then c.1 ⟨s(2, 3), mem_k4_perimeter 2⟩ else 0) +
          (if k ∈ (⟨s(3, 0), mem_k4_perimeter 3⟩ : (⊤ : SimpleGraph (Fin 4)).edgeFinset).1
            then c.1 ⟨s(3, 0), mem_k4_perimeter 3⟩ else 0) := by
        rw [Fin.sum_univ_four]
        dsimp only [e02, e13, Fin.isValue]
        have h3 : (3 : Fin 4) + 1 = 0 := rfl
        have h2 : (2 : Fin 4) + 1 = 3 := rfl
        have h1 : (1 : Fin 4) + 1 = 2 := rfl
        have h0 : (0 : Fin 4) + 1 = 1 := rfl
        simp only [h0, h1, h2, h3]
        ring
      have hgoal : ((if k ∈ s(0, 2) then c.1 e02 else 0) +
          (if k ∈ s(1, 3) then c.1 e13 else 0)) +
          (∑ i : Fin 4, if k ∈ s(i, i + 1) then c.1 ⟨s(i, i + 1), mem_k4_perimeter i⟩ else 0) = 0 :=
        hlhs.trans hk4
      simpa only [Fin.sum_univ_four] using hgoal
    · push Not at hv
      have hnot_pair : ∀ a b : Fin 4, v ∉ s(P.u a, P.u b) := fun a b hm ↦ by
        rcases Sym2.mem_iff.mp hm with rfl | rfl
        · exact hv a rfl
        · exact hv b rfl
      simp [hnot_pair]
  exact ⟨val, hmem⟩

private lemma liftK4CycleToPoppy_apply_skirt [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype P.poppySubgraph.edgeSet] (c : (⊤ : SimpleGraph (Fin 4)).cycleSpace)
    (i : Fin 4) (e : P.poppySubgraph.edgeFinset) (hei : e.1 ∈ (P.skirt i).edges) :
    (liftK4CycleToPoppy P c).1 e = c.1 ⟨s(i, i + 1), mem_k4_perimeter i⟩ := by
  classical
  have hne02 : e.1 ≠ s(P.u 0, P.u 2) := fun hEq ↦
    (crossing_chord_notMem_skirt_edges P i).1 (hEq ▸ hei)
  have hne13 : e.1 ≠ s(P.u 1, P.u 3) := fun hEq ↦
    (crossing_chord_notMem_skirt_edges P i).2 (hEq ▸ hei)
  dsimp only [liftK4CycleToPoppy]
  rw [dite_eq_right hne02, dite_eq_right hne13, dite_eq_left ⟨i, hei⟩]
  have hEq : (⟨i, hei⟩ : ∃ j : Fin 4, e.1 ∈ (P.skirt j).edges).choose = i := by
    by_contra hne
    exact P.disjoint_edges_skirt hne (⟨i, hei⟩ : ∃ j : Fin 4, e.1 ∈ (P.skirt j).edges).choose_spec
      hei
  exact congrArg c.1 (Subtype.ext (by simp [hEq]))

private lemma liftK4CycleToPoppy_apply_02 [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype P.poppySubgraph.edgeSet] (c : (⊤ : SimpleGraph (Fin 4)).cycleSpace)
    (e : P.poppySubgraph.edgeFinset) (he : e.1 = s(P.u 0, P.u 2)) :
    (liftK4CycleToPoppy P c).1 e = c.1 ⟨s(0, 2), by decide⟩ := by
  classical
  dsimp only [liftK4CycleToPoppy]
  rw [dite_eq_left he]

private lemma liftK4CycleToPoppy_apply_13 [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype P.poppySubgraph.edgeSet] (c : (⊤ : SimpleGraph (Fin 4)).cycleSpace)
    (e : P.poppySubgraph.edgeFinset) (he : e.1 = s(P.u 1, P.u 3)) :
    (liftK4CycleToPoppy P c).1 e = c.1 ⟨s(1, 3), by decide⟩ := by
  classical
  have hne : e.1 ≠ s(P.u 0, P.u 2) := by
    rw [he]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (by decide : (1 : Fin 4) ≠ 0) (P.u_inj h1)
    · exact (by decide : (1 : Fin 4) ≠ 2) (P.u_inj h1)
  dsimp only [liftK4CycleToPoppy]
  rw [dite_eq_right hne, dite_eq_left he]

private noncomputable def liftK4CycleToPoppyLinear [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype P.poppySubgraph.edgeSet] :
    (⊤ : SimpleGraph (Fin 4)).cycleSpace →ₗ[ZMod 2] P.poppySubgraph.cycleSpace where
  toFun := liftK4CycleToPoppy P
  map_add' c₁ c₂ := by
    ext e
    rcases poppySubgraph_edge_cases P (P.poppySubgraph.mem_edgeFinset.mp e.2) with
      ⟨i, hi⟩ | h02 | h13
    · simp only [Submodule.coe_add, Pi.add_apply, liftK4CycleToPoppy_apply_skirt P _ i e hi]
    · simp only [Submodule.coe_add, Pi.add_apply, liftK4CycleToPoppy_apply_02 P _ e h02]
    · simp only [Submodule.coe_add, Pi.add_apply, liftK4CycleToPoppy_apply_13 P _ e h13]
  map_smul' r c := by
    ext e
    rcases poppySubgraph_edge_cases P (P.poppySubgraph.mem_edgeFinset.mp e.2) with
      ⟨i, hi⟩ | h02 | h13
    · simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply,
        liftK4CycleToPoppy_apply_skirt P _ i e hi]
    · simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply,
        liftK4CycleToPoppy_apply_02 P _ e h02]
    · simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply,
        liftK4CycleToPoppy_apply_13 P _ e h13]

private lemma liftK4CycleToPoppyLinear_injective [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype P.poppySubgraph.edgeSet] :
    Injective (liftK4CycleToPoppyLinear P) := by
  intro c₁ c₂ hEq
  have hpop_adj_02 : s(P.u 0, P.u 2) ∈ P.poppySubgraph.edgeFinset :=
    P.poppySubgraph.mem_edgeFinset.mpr (poppySubgraph_adj_02 P)
  have hpop_adj_13 : s(P.u 1, P.u 3) ∈ P.poppySubgraph.edgeFinset :=
    P.poppySubgraph.mem_edgeFinset.mpr (poppySubgraph_adj_13 P)
  have hsk_pick : ∀ i : Fin 4, ∃ e : P.poppySubgraph.edgeFinset, e.1 ∈ (P.skirt i).edges := by
    intro i
    have hpos : 0 < (P.skirt i).edges.length := by
      rw [Walk.length_edges]; exact P.one_le_length_skirt i
    let e0 : Sym2 V := (P.skirt i).edges[0]'hpos
    have he0_mem : e0 ∈ (P.skirt i).edges := List.getElem_mem hpos
    have he0C : e0 ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle :=
      (P.mem_cycleEdgeSet_surroundingCycle_iff e0).mpr ⟨i, he0_mem⟩
    have he0_pop : e0 ∈ P.poppySubgraph.edgeFinset := by
      rw [P.poppySubgraph.mem_edgeFinset]
      generalize he0_def : e0 = e0' at he0C ⊢
      induction e0' using Sym2.ind with | _ a b => exact poppySubgraph_adj_cyc P he0C
    exact ⟨⟨e0, he0_pop⟩, he0_mem⟩
  have h02 : c₁.1 ⟨s(0, 2), by decide⟩ = c₂.1 ⟨s(0, 2), by decide⟩ := by
    have h := congrFun (congrArg Subtype.val hEq) ⟨s(P.u 0, P.u 2), hpop_adj_02⟩
    simpa [liftK4CycleToPoppyLinear, liftK4CycleToPoppy_apply_02] using h
  have h13 : c₁.1 ⟨s(1, 3), by decide⟩ = c₂.1 ⟨s(1, 3), by decide⟩ := by
    have h := congrFun (congrArg Subtype.val hEq) ⟨s(P.u 1, P.u 3), hpop_adj_13⟩
    simpa [liftK4CycleToPoppyLinear, liftK4CycleToPoppy_apply_13] using h
  have hper : ∀ i : Fin 4,
      c₁.1 ⟨s(i, i + 1), mem_k4_perimeter i⟩ = c₂.1 ⟨s(i, i + 1), mem_k4_perimeter i⟩ := by
    intro i
    obtain ⟨e, hei⟩ := hsk_pick i
    have h := congrFun (congrArg Subtype.val hEq) e
    simpa [liftK4CycleToPoppyLinear, liftK4CycleToPoppy_apply_skirt P _ i e hei] using h
  ext ⟨e, he⟩
  have he_cases : e = s(0, 2) ∨ e = s(1, 3) ∨ ∃ i : Fin 4, e = s(i, i + 1) := by
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := (⊤ : SimpleGraph (Fin 4)).mem_edgeFinset.mp he
    fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
    exacts [.inr (.inr ⟨0, by decide⟩), .inl (by decide), .inr (.inr ⟨3, by decide⟩),
      .inr (.inr ⟨0, by decide⟩), .inr (.inr ⟨1, by decide⟩), .inr (.inl (by decide)),
      .inl (by decide), .inr (.inr ⟨1, by decide⟩), .inr (.inr ⟨2, by decide⟩),
      .inr (.inr ⟨3, by decide⟩), .inr (.inl (by decide)), .inr (.inr ⟨2, by decide⟩)]
  rcases he_cases with rfl | rfl | ⟨i, rfl⟩
  exacts [h02, h13, hper i]

/-- For any crossing poppy `P : CrossingPoppy hD x` on a finite graph and any `{1, 1, 2, 2}` weight
assignment `w : Fin 4 → ℕ` to the four skirt walks of `P`, there exists a cycle basis `B` of
`P.poppySubgraph` in which every edge on `P.skirt i` has charge `≤ w i` and every edge of
`P.poppySubgraph` has charge `≤ 3`. -/
theorem CrossingPoppy.exists_cycleBasis_of_skirt_weights [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype P.poppySubgraph.edgeSet] {w : Fin 4 → ℕ} (hw : IsOneOneTwoTwoAssignment w) :
    ∃ B : Finset P.poppySubgraph.cycleSpace,
      IsCycleBasis P.poppySubgraph B ∧
      (∀ (i : Fin 4) (e : P.poppySubgraph.edgeFinset),
        e.1 ∈ (P.skirt i).edges → edgeCharge B e ≤ w i) ∧
      (∀ e : P.poppySubgraph.edgeFinset, edgeCharge B e ≤ 3) := by
  classical
  cases nonempty_fintype V
  obtain ⟨B₀, hB₀_basis, hB₀_per, hB₀_all⟩ := exists_k4_cycleBasis_of_perimeter_weights hw
  let L := liftK4CycleToPoppyLinear P
  have hL_inj : Injective L := liftK4CycleToPoppyLinear_injective P
  let B : Finset P.poppySubgraph.cycleSpace := B₀.image L
  have hB_card : B.card = 3 := by
    rw [Finset.card_image_of_injective B₀ hL_inj, hB₀_basis.card_eq,
      SimpleGraph.cyclomaticNumber_completeGraph_fin_four]
  have hB_li : LinearIndependent (ZMod 2) ((↑) : B → P.poppySubgraph.cycleSpace) := by
    let eqvB : ↥B₀ ≃ ↥B :=
      { toFun := fun c ↦ ⟨L c.1, Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩⟩
        invFun := fun d ↦
          ⟨(Finset.mem_image.mp d.2).choose, (Finset.mem_image.mp d.2).choose_spec.1⟩
        left_inv := fun c ↦ Subtype.ext (hL_inj (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩)).choose_spec.2)
        right_inv := fun d ↦ Subtype.ext (Finset.mem_image.mp d.2).choose_spec.2 }
    have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hL_inj
    have hli0 := ((LinearMap.linearIndependent_iff L hker).mpr hB₀_basis.1).comp
      eqvB.symm eqvB.symm.injective
    have hcomp : ((L ∘ ((↑) : B₀ → (⊤ : SimpleGraph (Fin 4)).cycleSpace)) ∘ eqvB.symm) =
        ((↑) : B → P.poppySubgraph.cycleSpace) :=
      funext fun d ↦ (Finset.mem_image.mp d.2).choose_spec.2
    rwa [hcomp] at hli0
  have hB_basis : IsCycleBasis P.poppySubgraph B :=
    (isCycleBasis_iff_linearIndependent_and_card P.poppySubgraph B).mpr
      ⟨hB_li, hB_card.trans (cyclomaticNumber_poppySubgraph P).symm⟩
  have hch_eq : ∀ (e : P.poppySubgraph.edgeFinset) (e₀ : (⊤ : SimpleGraph (Fin 4)).edgeFinset),
      (∀ c : (⊤ : SimpleGraph (Fin 4)).cycleSpace, (L c).1 e = c.1 e₀) →
      edgeCharge B e = edgeCharge B₀ e₀ := fun e e₀ hval ↦ by
    rw [edgeCharge_def, edgeCharge_def]
    have hfilt : B.filter (fun d ↦ d.1 e ≠ 0) = (B₀.filter fun c ↦ c.1 e₀ ≠ 0).image L := by
      ext d; simp only [Finset.mem_filter, Finset.mem_image, B]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨c, hcB, rfl⟩, hne⟩; exact ⟨c, ⟨hcB, by rwa [hval] at hne⟩, rfl⟩
      · rintro ⟨c, ⟨hcB, hne⟩, rfl⟩; exact ⟨⟨c, hcB, rfl⟩, by rwa [hval]⟩
    rw [hfilt, Finset.card_image_of_injective _ hL_inj]
  refine ⟨B, hB_basis, fun i e hei ↦ ?_, fun e ↦ ?_⟩
  · rw [hch_eq e ⟨s(i, i + 1), mem_k4_perimeter i⟩
      (fun c ↦ liftK4CycleToPoppy_apply_skirt P c i e hei)]; exact hB₀_per i
  · rcases poppySubgraph_edge_cases P (P.poppySubgraph.mem_edgeFinset.mp e.2) with
      ⟨i, hei⟩ | h02 | h13
    · rw [hch_eq e ⟨s(i, i + 1), mem_k4_perimeter i⟩
        (fun c ↦ liftK4CycleToPoppy_apply_skirt P c i e hei)]; exact hB₀_all _
    · rw [hch_eq e ⟨s(0, 2), by decide⟩ (fun c ↦ liftK4CycleToPoppy_apply_02 P c e h02)]
      exact hB₀_all _
    · rw [hch_eq e ⟨s(1, 3), by decide⟩ (fun c ↦ liftK4CycleToPoppy_apply_13 P c e h13)]
      exact hB₀_all _

end WeightBoundedPoppyBases

end Papers.arxiv_2412_18595
