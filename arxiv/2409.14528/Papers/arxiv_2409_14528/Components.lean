module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Caputi, Carlo Collari, Sabino Di
   Trani, "Multipath matroids, digraph colourings, and the Tutte polynomial", arXiv:2409.14528,
   https://arxiv.org/abs/2409.14528, DOI: https://doi.org/10.1016/j.disc.2026.115320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14528.Classification
public import Papers.arxiv_2409_14528.MultipathComponents

/-!
# Connected Components and Section 4.1 Examples

This module formalizes Section 4.1 after `thm:boom`:
- Transitive tournaments `T_n` (`n > 2`) are not MP-digraphs
  (`ex_transitiveTournament_not_matroid`);
- Figure `fig:noeqioriented`: a digraph with an unoriented non-component cycle that is nevertheless
  an MP-digraph (`noEquiorientedGraph`, `ex_noEquioriented_isMultipathMatroid`);
- Theorem `thm:components`: `M_G = M_{G₁} ⊕ ⋯ ⊕ M_{G_k}` for connected components
  (`thm_components_binary`, `thm_components`);
- Figure `fig:isoM`: two digraphs not isomorphic even up to edge reversal whose multipath matroids
  and path posets are isomorphic (`figIsoMA`, `figIsoMY`, `ex_figIsoM_not_iso`,
  `ex_figIsoM_not_iso_reverse`, `ex_figIsoM_matroid_iso`).

All declarations live strictly inside `namespace Papers.arxiv_2409_14528`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid Function
open scoped Graph Matroid

namespace MPDigraph

variable {V E : Type*}

/-! ### 1. Connected Components (`thm:components`) -/

/-- If `G` is a disjoint union of subgraphs `G₁, G₂` (vertex-disjoint, partitioning `E(G)`),
then `I ⊆ E(G)` is a multipath iff `I ∩ E(G₁)` and `I ∩ E(G₂)` are multipaths of `G₁, G₂`. -/
theorem isMultipathSet_iff_of_disjoint_components {G G₁ G₂ : MPDigraph V E}
    (h1 : G₁.IsSubgraph G) (h2 : G₂.IsSubgraph G)
    (hVdisj : Disjoint G₁.vertexSet G₂.vertexSet)
    (hEunion : G.edgeSet = G₁.edgeSet ∪ G₂.edgeSet) (I : Set E) :
    G.IsMultipathSet I ↔
      I ⊆ G.edgeSet ∧ G₁.IsMultipathSet (I ∩ G₁.edgeSet) ∧ G₂.IsMultipathSet (I ∩ G₂.edgeSet) := by
  constructor
  · intro hI
    exact ⟨hI.1, (h1.isMultipathSet_iff inter_subset_right).mpr (hI.subset inter_subset_left),
      (h2.isMultipathSet_iff inter_subset_right).mpr (hI.subset inter_subset_left)⟩
  · rintro ⟨hIG, hI1, hI2⟩
    refine ⟨hIG, ?_, ?_, ?_⟩
    · intro e he; rw [restrictEdges_edgeSet] at he
      rw [restrictEdges_src, restrictEdges_tgt]
      rcases hEunion ▸ he.1 with he1 | he2
      · have h1R : e ∈ (G₁.restrictEdges (I ∩ G₁.edgeSet)).edgeSet := by
          rw [restrictEdges_edgeSet]; exact ⟨he1, he.2, he1⟩
        have hne := hI1.2.1 e h1R
        rw [restrictEdges_src, restrictEdges_tgt, (h1.2.2 e he1).1, (h1.2.2 e he1).2] at hne
        exact hne
      · have h2R : e ∈ (G₂.restrictEdges (I ∩ G₂.edgeSet)).edgeSet := by
          rw [restrictEdges_edgeSet]; exact ⟨he2, he.2, he2⟩
        have hne := hI2.2.1 e h2R
        rw [restrictEdges_src, restrictEdges_tgt, (h2.2.2 e he2).1, (h2.2.2 e he2).2] at hne
        exact hne
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ hs₁ hs₂
        rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_src] at hs₁ hs₂
        rcases hEunion ▸ he₁.1 with h1a | h2a <;> rcases hEunion ▸ he₂.1 with h1b | h2b
        · have hv1 : v ∈ (G₁.restrictEdges (I ∩ G₁.edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]; exact hs₁ ▸ (h1.2.2 e₁ h1a).1 ▸ G₁.src_mem h1a
          exact (outdeg_le_one_iff _ _).mp (hI1.2.2.1 v hv1).1
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨h1a, he₁.2, h1a⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨h1b, he₂.2, h1b⟩)
            ((restrictEdges_src _ _ _).trans ((h1.2.2 e₁ h1a).1.trans hs₁))
            ((restrictEdges_src _ _ _).trans ((h1.2.2 e₂ h1b).1.trans hs₂))
        · exact absurd (by
              have h := G₁.src_mem h1a; change G₁.src e₁ ∈ G₁.vertexSet at h
              rwa [(h1.2.2 e₁ h1a).1, hs₁] at h)
            (Set.disjoint_right.mp hVdisj (by
              have h := G₂.src_mem h2b; change G₂.src e₂ ∈ G₂.vertexSet at h
              rwa [(h2.2.2 e₂ h2b).1, hs₂] at h))
        · exact absurd (by
              have h := G₁.src_mem h1b; change G₁.src e₂ ∈ G₁.vertexSet at h
              rwa [(h1.2.2 e₂ h1b).1, hs₂] at h)
            (Set.disjoint_right.mp hVdisj (by
              have h := G₂.src_mem h2a; change G₂.src e₁ ∈ G₂.vertexSet at h
              rwa [(h2.2.2 e₁ h2a).1, hs₁] at h))
        · have hv2 : v ∈ (G₂.restrictEdges (I ∩ G₂.edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]
            have h := G₂.src_mem h2a; change G₂.src e₁ ∈ G₂.vertexSet at h
            rwa [(h2.2.2 e₁ h2a).1, hs₁] at h
          exact (outdeg_le_one_iff _ _).mp (hI2.2.2.1 v hv2).1
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨h2a, he₁.2, h2a⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨h2b, he₂.2, h2b⟩)
            ((restrictEdges_src _ _ _).trans ((h2.2.2 e₁ h2a).1.trans hs₁))
            ((restrictEdges_src _ _ _).trans ((h2.2.2 e₂ h2b).1.trans hs₂))
      · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ ht₁ ht₂
        rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_tgt] at ht₁ ht₂
        rcases hEunion ▸ he₁.1 with h1a | h2a <;> rcases hEunion ▸ he₂.1 with h1b | h2b
        · have hv1 : v ∈ (G₁.restrictEdges (I ∩ G₁.edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]
            have h := G₁.tgt_mem h1a; change G₁.tgt e₁ ∈ G₁.vertexSet at h
            rwa [(h1.2.2 e₁ h1a).2, ht₁] at h
          exact (indeg_le_one_iff _ _).mp (hI1.2.2.1 v hv1).2
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨h1a, he₁.2, h1a⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨h1b, he₂.2, h1b⟩)
            ((restrictEdges_tgt _ _ _).trans ((h1.2.2 e₁ h1a).2.trans ht₁))
            ((restrictEdges_tgt _ _ _).trans ((h1.2.2 e₂ h1b).2.trans ht₂))
        · exact absurd (by
              have h := G₁.tgt_mem h1a; change G₁.tgt e₁ ∈ G₁.vertexSet at h
              rwa [(h1.2.2 e₁ h1a).2, ht₁] at h)
            (Set.disjoint_right.mp hVdisj (by
              have h := G₂.tgt_mem h2b; change G₂.tgt e₂ ∈ G₂.vertexSet at h
              rwa [(h2.2.2 e₂ h2b).2, ht₂] at h))
        · exact absurd (by
              have h := G₁.tgt_mem h1b; change G₁.tgt e₂ ∈ G₁.vertexSet at h
              rwa [(h1.2.2 e₂ h1b).2, ht₂] at h)
            (Set.disjoint_right.mp hVdisj (by
              have h := G₂.tgt_mem h2a; change G₂.tgt e₁ ∈ G₂.vertexSet at h
              rwa [(h2.2.2 e₁ h2a).2, ht₁] at h))
        · have hv2 : v ∈ (G₂.restrictEdges (I ∩ G₂.edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]
            have h := G₂.tgt_mem h2a; change G₂.tgt e₁ ∈ G₂.vertexSet at h
            rwa [(h2.2.2 e₁ h2a).2, ht₁] at h
          exact (indeg_le_one_iff _ _).mp (hI2.2.2.1 v hv2).2
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨h2a, he₁.2, h2a⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨h2b, he₂.2, h2b⟩)
            ((restrictEdges_tgt _ _ _).trans ((h2.2.2 e₁ h2a).2.trans ht₁))
            ((restrictEdges_tgt _ _ _).trans ((h2.2.2 e₂ h2b).2.trans ht₂))
    · intro C hC hCcyc
      obtain ⟨e₀, he₀⟩ := hCcyc.edgeSet_nonempty
      have he₀R := hC.2.1 he₀; rw [restrictEdges_edgeSet] at he₀R
      have hside : ∀ {A B : MPDigraph V E}, A.IsSubgraph G → B.IsSubgraph G →
          Disjoint A.vertexSet B.vertexSet → G.edgeSet = A.edgeSet ∪ B.edgeSet →
          e₀ ∈ A.edgeSet → A.IsMultipathSet (I ∩ A.edgeSet) → False := by
        intro A B hA hB hABV hABE he₀A hIA
        have hCV : C.vertexSet ⊆ A.vertexSet := by
          intro v hv
          have hv₀ : C.src e₀ ∈ A.vertexSet := by
            have hs0 := (hC.2.2 e₀ he₀).1; rw [restrictEdges_src] at hs0
            rw [hs0, ← (hA.2.2 e₀ he₀A).1]; exact A.src_mem he₀A
          have hr : C.toGraph.Reachable (C.src e₀) v :=
            hCcyc.2.1.reachable (by rw [toGraph_vertexSet]; exact C.src_mem he₀)
              (by rw [toGraph_vertexSet]; exact hv)
          obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
          have hwalk : ∀ {a b}, C.toGraph.Walk a b → a ∈ A.vertexSet → b ∈ A.vertexSet := by
            intro a b w
            induction w with
            | nil => intro ha; exact ha
            | @cons a b c f hf w' ih =>
              intro ha; apply ih
              rw [toGraph_isLink] at hf
              have hfR := hC.2.1 hf.1; rw [restrictEdges_edgeSet] at hfR
              have ⟨hsf, htf⟩ := hC.2.2 f hf.1
              rw [restrictEdges_src] at hsf; rw [restrictEdges_tgt] at htf
              rcases hABE ▸ hfR.1 with hfA | hfB
              · rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [htf, ← (hA.2.2 f hfA).2]; exact A.tgt_mem hfA
                · rw [hsf, ← (hA.2.2 f hfA).1]; exact A.src_mem hfA
              · exfalso
                rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Set.disjoint_left.mp hABV ha
                    (by have h := B.src_mem hfB; change B.src f ∈ B.vertexSet at h
                        rwa [(hB.2.2 f hfB).1, ← hsf] at h)
                · exact Set.disjoint_left.mp hABV ha
                    (by have h := B.tgt_mem hfB; change B.tgt f ∈ B.vertexSet at h
                        rwa [(hB.2.2 f hfB).2, ← htf] at h)
          exact hwalk w hv₀
        have hCA : C.IsSubgraph (A.restrictEdges (I ∩ A.edgeSet)) := by
          refine ⟨by rw [restrictEdges_vertexSet]; exact hCV, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
          · have hfR := hC.2.1 hf; rw [restrictEdges_edgeSet] at hfR
            have hfA : f ∈ A.edgeSet := by
              rcases hABE ▸ hfR.1 with h | h
              · exact h
              · exfalso
                have hs := (hC.2.2 f hf).1; rw [restrictEdges_src] at hs
                exact Set.disjoint_left.mp hABV (hCV (C.src_mem hf))
                  (by have h1 := B.src_mem h; change B.src f ∈ B.vertexSet at h1
                      rwa [(hB.2.2 f h).1, ← hs] at h1)
            rw [restrictEdges_edgeSet]; exact ⟨hfA, hfR.2, hfA⟩
          · have hfR := hC.2.1 hf; rw [restrictEdges_edgeSet] at hfR
            have hfA : f ∈ A.edgeSet := by
              rcases hABE ▸ hfR.1 with h | h
              · exact h
              · exfalso
                have hs := (hC.2.2 f hf).1; rw [restrictEdges_src] at hs
                exact Set.disjoint_left.mp hABV (hCV (C.src_mem hf))
                  (by have h1 := B.src_mem h; change B.src f ∈ B.vertexSet at h1
                      rwa [(hB.2.2 f h).1, ← hs] at h1)
            have ⟨hs, ht⟩ := hC.2.2 f hf
            rw [restrictEdges_src] at hs; rw [restrictEdges_tgt] at ht
            rw [restrictEdges_src, restrictEdges_tgt, (hA.2.2 f hfA).1, (hA.2.2 f hfA).2]
            exact ⟨hs, ht⟩
        exact hIA.2.2.2 C hCA hCcyc
      rcases hEunion ▸ he₀R.1 with he₀1 | he₀2
      · exact hside h1 h2 hVdisj hEunion he₀1 hI1
      · exact hside h2 h1 hVdisj.symm (by rw [union_comm]; exact hEunion) he₀2 hI2

/-- Theorem `thm:components` (binary step): if an MP-digraph `G` decomposes into two vertex-disjoint
subgraphs `G₁, G₂` partitioning `E(G)`, then `M_G = M_{G₁} ⊕ M_{G₂}`. -/
theorem thm_components_binary {G G₁ G₂ : MPDigraph V E} (hG : G.IsMPDigraph)
    (h1 : G₁.IsSubgraph G) (h2 : G₂.IsSubgraph G)
    (hVdisj : Disjoint G₁.vertexSet G₂.vertexSet)
    (hEunion : G.edgeSet = G₁.edgeSet ∪ G₂.edgeSet) :
    ∃ (h1MP : G₁.IsMPDigraph) (h2MP : G₂.IsMPDigraph)
      (hdisj : Disjoint (G₁.multipathMatroid h1MP).E (G₂.multipathMatroid h2MP).E),
      G.multipathMatroid hG =
        (G₁.multipathMatroid h1MP).disjointSum (G₂.multipathMatroid h2MP) hdisj := by
  have h1MP : G₁.IsMPDigraph := (thm_boom G₁).mp (rmk_circ h1 ((thm_boom G).mpr hG))
  have h2MP : G₂.IsMPDigraph := (thm_boom G₂).mp (rmk_circ h2 ((thm_boom G).mpr hG))
  have hdisj : Disjoint (G₁.multipathMatroid h1MP).E (G₂.multipathMatroid h2MP).E := by
    rw [multipathMatroid_ground, multipathMatroid_ground, Set.disjoint_left]
    intro e he1 he2
    exact Set.disjoint_left.mp hVdisj (G₁.src_mem he1)
      (by have h := G₂.src_mem he2; change G₂.src e ∈ G₂.vertexSet at h
          rwa [(h2.2.2 e he2).1, ← (h1.2.2 e he1).1] at h)
  refine ⟨h1MP, h2MP, hdisj, Matroid.ext_indep ?_ fun I _ ↦ ?_⟩
  · rw [multipathMatroid_ground, Matroid.disjointSum_ground_eq, multipathMatroid_ground,
      multipathMatroid_ground, hEunion]
  · rw [multipathMatroid_indep_iff, Matroid.disjointSum_indep_iff, multipathMatroid_ground,
      multipathMatroid_ground, multipathMatroid_indep_iff, multipathMatroid_indep_iff,
      isMultipathSet_iff_of_disjoint_components h1 h2 hVdisj hEunion, ← hEunion]
    tauto

/-- Theorem `thm:components` (indexed family): if an MP-digraph `G` is partitioned by a family `K`
of pairwise vertex-disjoint subgraphs, then `M_G = ⨁_i M_{K_i}`. -/
theorem thm_components {ι : Type*} {G : MPDigraph V E} (hG : G.IsMPDigraph)
    (K : ι → MPDigraph V E) (hsub : ∀ i, (K i).IsSubgraph G)
    (hVdisj : Pairwise (fun i j ↦ Disjoint (K i).vertexSet (K j).vertexSet))
    (hEunion : G.edgeSet = ⋃ i, (K i).edgeSet) :
    ∃ (hK : ∀ i, (K i).IsMPDigraph)
      (hdisj : Pairwise (Disjoint on fun i ↦ ((K i).multipathMatroid (hK i)).E)),
      G.multipathMatroid hG =
        Matroid.disjointSigma (fun i ↦ (K i).multipathMatroid (hK i)) hdisj := by
  have hK : ∀ i, (K i).IsMPDigraph := fun i ↦
    (thm_boom (K i)).mp (rmk_circ (hsub i) ((thm_boom G).mpr hG))
  have hdisj : Pairwise (Disjoint on fun i ↦ ((K i).multipathMatroid (hK i)).E) := by
    intro i j hij
    change Disjoint ((K i).multipathMatroid (hK i)).E ((K j).multipathMatroid (hK j)).E
    rw [multipathMatroid_ground, multipathMatroid_ground, Set.disjoint_left]
    intro e hei hej
    exact Set.disjoint_left.mp (hVdisj hij) ((K i).src_mem hei)
      (by have h := (K j).src_mem hej; change (K j).src e ∈ (K j).vertexSet at h
          rwa [((hsub j).2.2 e hej).1, ← ((hsub i).2.2 e hei).1] at h)
  refine ⟨hK, hdisj, Matroid.ext_indep ?_ fun I _ ↦ ?_⟩
  · simp [hEunion]
  · rw [multipathMatroid_indep_iff, Matroid.disjointSigma_indep_iff]
    simp only [multipathMatroid_ground, multipathMatroid_indep_iff]
    constructor
    · intro hI
      exact ⟨fun i ↦ ((hsub i).isMultipathSet_iff inter_subset_right).mpr
        (hI.subset inter_subset_left), hEunion ▸ hI.1⟩
    · rintro ⟨hall, hIG⟩
      rw [← hEunion] at hIG
      refine ⟨hIG, ?_, ?_, ?_⟩
      · intro e he; rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src, restrictEdges_tgt]
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hEunion ▸ he.1)
        have hR : e ∈ ((K i).restrictEdges (I ∩ (K i).edgeSet)).edgeSet := by
          rw [restrictEdges_edgeSet]; exact ⟨hi, he.2, hi⟩
        have hne := (hall i).2.1 e hR
        rw [restrictEdges_src, restrictEdges_tgt, ((hsub i).2.2 e hi).1,
          ((hsub i).2.2 e hi).2] at hne
        exact hne
      · intro v _
        constructor
        · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ hs₁ hs₂
          rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_src] at hs₁ hs₂
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hEunion ▸ he₁.1)
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hEunion ▸ he₂.1)
          have hij : i = j := by
            by_contra hne
            exact Set.disjoint_left.mp (hVdisj hne)
              (by have h := (K i).src_mem hi; change (K i).src e₁ ∈ (K i).vertexSet at h
                  rwa [((hsub i).2.2 e₁ hi).1, hs₁] at h)
              (by have h := (K j).src_mem hj; change (K j).src e₂ ∈ (K j).vertexSet at h
                  rwa [((hsub j).2.2 e₂ hj).1, hs₂] at h)
          subst hij
          have hv : v ∈ ((K i).restrictEdges (I ∩ (K i).edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]
            have h := (K i).src_mem hi; change (K i).src e₁ ∈ (K i).vertexSet at h
            rwa [((hsub i).2.2 e₁ hi).1, hs₁] at h
          exact (outdeg_le_one_iff _ _).mp ((hall i).2.2.1 v hv).1
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨hi, he₁.2, hi⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨hj, he₂.2, hj⟩)
            ((restrictEdges_src _ _ _).trans (((hsub i).2.2 e₁ hi).1.trans hs₁))
            ((restrictEdges_src _ _ _).trans (((hsub i).2.2 e₂ hj).1.trans hs₂))
        · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ ht₁ ht₂
          rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_tgt] at ht₁ ht₂
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hEunion ▸ he₁.1)
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hEunion ▸ he₂.1)
          have hij : i = j := by
            by_contra hne
            exact Set.disjoint_left.mp (hVdisj hne)
              (by have h := (K i).tgt_mem hi; change (K i).tgt e₁ ∈ (K i).vertexSet at h
                  rwa [((hsub i).2.2 e₁ hi).2, ht₁] at h)
              (by have h := (K j).tgt_mem hj; change (K j).tgt e₂ ∈ (K j).vertexSet at h
                  rwa [((hsub j).2.2 e₂ hj).2, ht₂] at h)
          subst hij
          have hv : v ∈ ((K i).restrictEdges (I ∩ (K i).edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]
            have h := (K i).tgt_mem hi; change (K i).tgt e₁ ∈ (K i).vertexSet at h
            rwa [((hsub i).2.2 e₁ hi).2, ht₁] at h
          exact (indeg_le_one_iff _ _).mp ((hall i).2.2.1 v hv).2
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨hi, he₁.2, hi⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨hj, he₂.2, hj⟩)
            ((restrictEdges_tgt _ _ _).trans (((hsub i).2.2 e₁ hi).2.trans ht₁))
            ((restrictEdges_tgt _ _ _).trans (((hsub i).2.2 e₂ hj).2.trans ht₂))
      · intro C hC hCcyc
        obtain ⟨e₀, he₀⟩ := hCcyc.edgeSet_nonempty
        have he₀R := hC.2.1 he₀; rw [restrictEdges_edgeSet] at he₀R
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hEunion ▸ he₀R.1)
        have hCV : C.vertexSet ⊆ (K i).vertexSet := by
          intro v hv
          have hv₀ : C.src e₀ ∈ (K i).vertexSet := by
            have hs0 := (hC.2.2 e₀ he₀).1; rw [restrictEdges_src] at hs0
            rw [hs0, ← ((hsub i).2.2 e₀ hi).1]; exact (K i).src_mem hi
          have hr : C.toGraph.Reachable (C.src e₀) v :=
            hCcyc.2.1.reachable (by rw [toGraph_vertexSet]; exact C.src_mem he₀)
              (by rw [toGraph_vertexSet]; exact hv)
          obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
          have hwalk : ∀ {a b}, C.toGraph.Walk a b → a ∈ (K i).vertexSet →
              b ∈ (K i).vertexSet := by
            intro a b w
            induction w with
            | nil => intro ha; exact ha
            | @cons a b c f hf w' ih =>
              intro ha; apply ih
              rw [toGraph_isLink] at hf
              have hfR := hC.2.1 hf.1; rw [restrictEdges_edgeSet] at hfR
              obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hEunion ▸ hfR.1)
              have ⟨hsf, htf⟩ := hC.2.2 f hf.1
              rw [restrictEdges_src] at hsf; rw [restrictEdges_tgt] at htf
              have hij : i = j := by
                by_contra hne
                rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Set.disjoint_left.mp (hVdisj hne) ha
                    (by have h := (K j).src_mem hj; change (K j).src f ∈ (K j).vertexSet at h
                        rwa [((hsub j).2.2 f hj).1, ← hsf] at h)
                · exact Set.disjoint_left.mp (hVdisj hne) ha
                    (by have h := (K j).tgt_mem hj; change (K j).tgt f ∈ (K j).vertexSet at h
                        rwa [((hsub j).2.2 f hj).2, ← htf] at h)
              subst hij
              rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [htf, ← ((hsub i).2.2 f hj).2]; exact (K i).tgt_mem hj
              · rw [hsf, ← ((hsub i).2.2 f hj).1]; exact (K i).src_mem hj
          exact hwalk w hv₀
        have hCK : C.IsSubgraph ((K i).restrictEdges (I ∩ (K i).edgeSet)) := by
          refine ⟨by rw [restrictEdges_vertexSet]; exact hCV, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
          · have hfR := hC.2.1 hf; rw [restrictEdges_edgeSet] at hfR
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hEunion ▸ hfR.1)
            have hij : i = j := by
              by_contra hne
              have hs := (hC.2.2 f hf).1; rw [restrictEdges_src] at hs
              exact Set.disjoint_left.mp (hVdisj hne) (hCV (C.src_mem hf))
                (by have h := (K j).src_mem hj; change (K j).src f ∈ (K j).vertexSet at h
                    rwa [((hsub j).2.2 f hj).1, ← hs] at h)
            subst hij
            rw [restrictEdges_edgeSet]; exact ⟨hj, hfR.2, hj⟩
          · have hfR := hC.2.1 hf; rw [restrictEdges_edgeSet] at hfR
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hEunion ▸ hfR.1)
            have hij : i = j := by
              by_contra hne
              have hs := (hC.2.2 f hf).1; rw [restrictEdges_src] at hs
              exact Set.disjoint_left.mp (hVdisj hne) (hCV (C.src_mem hf))
                (by have h := (K j).src_mem hj; change (K j).src f ∈ (K j).vertexSet at h
                    rwa [((hsub j).2.2 f hj).1, ← hs] at h)
            subst hij
            have ⟨hs, ht⟩ := hC.2.2 f hf
            rw [restrictEdges_src] at hs; rw [restrictEdges_tgt] at ht
            rw [restrictEdges_src, restrictEdges_tgt, ((hsub i).2.2 f hj).1,
              ((hsub i).2.2 f hj).2]
            exact ⟨hs, ht⟩
        exact (hall i).2.2.2 C hCK hCcyc

/-! ### 2. Section 4.1 Examples -/

/-- Transitive tournament `T_n` on `n` vertices with edges `(i, j)` for `i < j`. -/
def transitiveTournament (n : ℕ) : MPDigraph (Fin n) {p : Fin n × Fin n // p.1 < p.2} where
  toMultigraph := { src := fun e ↦ e.1.1, tgt := fun e ↦ e.1.2 }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop _ _ hs ht _ := Subtype.ext (Prod.ext hs ht)

/-- Example (Section 4.1, L1020): for `n > 2`, the transitive tournament `T_n` does not yield a
multipath matroid (it contains Figure 5(A), `subfig:avoidingA`). -/
theorem ex_transitiveTournament_not_matroid {n : ℕ} (hn : 2 < n) :
    ¬ (transitiveTournament n).IsMultipathMatroid := by
  rw [thm_boom]
  intro hMP
  apply hMP.1.1
  let v0 : Fin n := ⟨1, by omega⟩
  let v1 : Fin n := ⟨0, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by simp [v0, v1]
  have h02 : v0 ≠ v2 := by simp [v0, v2]
  have h12 : v1 ≠ v2 := by simp [v1, v2]
  refine ⟨v0, v1, v2, h01, h02, h12,
    ⟨h01.symm, ⟨(v1, v0), by simp [v0, v1]⟩, mem_univ _, rfl, rfl⟩,
    ⟨h02, ⟨(v0, v2), by simp [v0, v2]⟩, mem_univ _, rfl, rfl⟩,
    ⟨h12, ⟨(v1, v2), by simp [v1, v2]⟩, mem_univ _, rfl, rfl⟩⟩

private def noEqSrc : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 1

private def noEqTgt : Fin 5 → Fin 5
  | 0 => 1
  | 1 => 3
  | 2 => 1
  | 3 => 0
  | 4 => 4

/-- Figure `fig:noeqioriented`: 5 vertices (`0=a₁, 1=a₂, 2=b₁, 3=b₂, 4=c₂`) and 5 edges
(`a₁→a₂`, `b₁→b₂`, `b₂→a₂`, `b₁→a₁`, `a₂→c₂`). -/
def noEquiorientedGraph : MPDigraph (Fin 5) (Fin 5) where
  toMultigraph := { src := noEqSrc, tgt := noEqTgt }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop := by decide

private def noEqRank : Fin 5 → ℕ
  | 2 => 0
  | 0 => 1
  | 3 => 1
  | 1 => 2
  | 4 => 3

/-- Example (Section 4.1, Figure `fig:noeqioriented`): `noEquiorientedGraph` has a non-coherently
oriented underlying 4-cycle that is not a connected component, yet is an MP-digraph and yields a
multipath matroid. -/
theorem ex_noEquioriented_isMultipathMatroid :
    noEquiorientedGraph.IsMultipathMatroid := by
  have hrank : ∀ e : Fin 5, noEqRank (noEquiorientedGraph.src e) <
      noEqRank (noEquiorientedGraph.tgt e) := by decide
  have hnoCyc : ∀ I : Set (Fin 5), ∀ C : MPDigraph (Fin 5) (Fin 5),
      C.IsSubgraph (noEquiorientedGraph.restrictEdges I) → ¬ C.IsCoherentCycleGraph := by
    intro I C hC hCcyc
    have hstep : ∀ v ∈ C.vertexSet, ∃ w ∈ C.vertexSet, noEqRank v < noEqRank w := by
      intro v hv
      have hout : 0 < C.outdeg v := by rw [(hCcyc.2.2 v hv).1]; exact Nat.zero_lt_one
      obtain ⟨e, heC, hse⟩ := (C.outdeg_pos_iff v).mp hout
      have ⟨hs, ht⟩ := hC.2.2 e heC
      rw [restrictEdges_src] at hs; rw [restrictEdges_tgt] at ht
      refine ⟨C.tgt e, C.tgt_mem heC, ?_⟩
      rw [← hse, hs, ht]; exact hrank e
    have hlt4 : ∀ v : Fin 5, noEqRank v ≤ 3 := by decide
    obtain ⟨v₀, hv₀⟩ := hCcyc.1
    obtain ⟨v₁, hv₁, h01⟩ := hstep v₀ hv₀
    obtain ⟨v₂, hv₂, h12⟩ := hstep v₁ hv₁
    obtain ⟨v₃, hv₃, h23⟩ := hstep v₂ hv₂
    obtain ⟨v₄, _, h34⟩ := hstep v₃ hv₃
    have := hlt4 v₄; omega
  -- Its circuits are `{1, 3}` (at source `2`) and `{0, 2}` (at sink `1`), so `I` is a multipath
  -- iff `¬ (1 ∈ I ∧ 3 ∈ I) ∧ ¬ (0 ∈ I ∧ 2 ∈ I)`.
  have hMP_iff : ∀ I : Set (Fin 5),
      noEquiorientedGraph.IsMultipathSet I ↔ ¬ (1 ∈ I ∧ 3 ∈ I) ∧ ¬ (0 ∈ I ∧ 2 ∈ I) := by
    intro I
    constructor
    · intro hI
      refine ⟨fun ⟨h1, h3⟩ ↦ ?_, fun ⟨h0, h2⟩ ↦ ?_⟩
      · have hle := (outdeg_le_one_iff _ _).mp
          (hI.2.2.1 2 (by rw [restrictEdges_vertexSet]; exact mem_univ _)).1
          1 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h1⟩)
          3 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h3⟩)
          (by rw [restrictEdges_src]; rfl) (by rw [restrictEdges_src]; rfl)
        exact absurd hle (by decide)
      · have hle := (indeg_le_one_iff _ _).mp
          (hI.2.2.1 1 (by rw [restrictEdges_vertexSet]; exact mem_univ _)).2
          0 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h0⟩)
          2 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h2⟩)
          (by rw [restrictEdges_tgt]; rfl) (by rw [restrictEdges_tgt]; rfl)
        exact absurd hle (by decide)
    · rintro ⟨h13, h02⟩
      refine ⟨subset_univ _, ?_, ?_, hnoCyc I⟩
      · intro e _ hst
        rw [restrictEdges_src, restrictEdges_tgt] at hst
        fin_cases e <;> cases hst
      · intro v _
        constructor
        · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ hs₁ hs₂
          rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_src] at hs₁ hs₂
          fin_cases e₁ <;> fin_cases e₂ <;> first
            | rfl
            | (exfalso; exact h13 ⟨he₁.2, he₂.2⟩)
            | (exfalso; exact h13 ⟨he₂.2, he₁.2⟩)
            | (exfalso; exact absurd (hs₁.trans hs₂.symm) (by decide))
        · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ ht₁ ht₂
          rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_tgt] at ht₁ ht₂
          fin_cases e₁ <;> fin_cases e₂ <;> first
            | rfl
            | (exfalso; exact h02 ⟨he₁.2, he₂.2⟩)
            | (exfalso; exact h02 ⟨he₂.2, he₁.2⟩)
            | (exfalso; exact absurd (ht₁.trans ht₂.symm) (by decide))
  have h12d : Disjoint (Matroid.unifOn ({1, 3} : Set (Fin 5)) 1).E
      (Matroid.unifOn ({0, 2} : Set (Fin 5)) 1).E := by
    rw [Matroid.unifOn_ground, Matroid.unifOn_ground, Set.disjoint_left]
    intro x hx; fin_cases x <;> simp_all
  let M12 := (Matroid.unifOn ({1, 3} : Set (Fin 5)) 1).disjointSum
    (Matroid.unifOn ({0, 2} : Set (Fin 5)) 1) h12d
  have h123d : Disjoint M12.E (Matroid.unifOn ({4} : Set (Fin 5)) 1).E := by
    rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.unifOn_ground,
      Matroid.unifOn_ground, Set.disjoint_left]
    intro x hx; fin_cases x <;> simp_all
  refine ⟨M12.disjointSum (Matroid.unifOn ({4} : Set (Fin 5)) 1) h123d, ?_, fun I ↦ ?_⟩
  · ext x
    rw [Matroid.disjointSum_ground_eq, Matroid.disjointSum_ground_eq,
      Matroid.unifOn_ground, Matroid.unifOn_ground, Matroid.unifOn_ground]
    change x ∈ ({1, 3} ∪ {0, 2}) ∪ ({4} : Set (Fin 5)) ↔ x ∈ (Set.univ : Set (Fin 5))
    fin_cases x <;> simp
  · rw [hMP_iff, Matroid.disjointSum_indep_iff, Matroid.disjointSum_indep_iff,
      Matroid.disjointSum_ground_eq]
    simp only [Matroid.unifOn_ground, Matroid.unifOn_indep_iff, Nat.cast_one]
    have hcard : ∀ (a b : Fin 5), a ≠ b → ∀ J : Set (Fin 5),
        (J ∩ {a, b}).encard ≤ 1 ↔ ¬ (a ∈ J ∧ b ∈ J) := by
      intro a b hab J
      constructor
      · rintro hle ⟨ha, hb⟩
        have hsub : ({a, b} : Set (Fin 5)) ⊆ J ∩ {a, b} := by
          intro x hx; rcases hx with rfl | rfl <;> simp [ha, hb]
        have h2 : (2 : ℕ∞) ≤ 1 := by
          calc (2 : ℕ∞) = ({a, b} : Set (Fin 5)).encard := (Set.encard_pair hab).symm
            _ ≤ (J ∩ {a, b}).encard := Set.encard_le_encard hsub
            _ ≤ 1 := hle
        exact absurd h2 (by decide)
      · intro hnot
        by_cases ha : a ∈ J
        · have hb : b ∉ J := fun hb ↦ hnot ⟨ha, hb⟩
          have hsub : J ∩ {a, b} ⊆ {a} := by
            intro x ⟨hxJ, hx⟩; rcases hx with rfl | rfl
            · rfl
            · exact absurd hxJ hb
          exact (Set.encard_le_encard hsub).trans (by simp)
        · have hsub : J ∩ {a, b} ⊆ {b} := by
            intro x ⟨hxJ, hx⟩; rcases hx with rfl | rfl
            · exact absurd hxJ ha
            · rfl
          exact (Set.encard_le_encard hsub).trans (by simp)
    have h4 : (I ∩ {4}).encard ≤ 1 := (Set.encard_le_encard inter_subset_right).trans (by simp)
    have hsub1 : I ∩ ({1, 3} ∪ {0, 2}) ∩ {1, 3} = I ∩ {1, 3} := by
      ext x; simp only [mem_inter_iff, mem_union]; tauto
    have hsub2 : I ∩ ({1, 3} ∪ {0, 2}) ∩ {0, 2} = I ∩ {0, 2} := by
      ext x; simp only [mem_inter_iff, mem_union]; tauto
    rw [hsub1, hsub2, hcard 1 3 (by decide), hcard 0 2 (by decide)]
    have huniv : I ⊆ ({1, 3} ∪ {0, 2}) ∪ ({4} : Set (Fin 5)) := by
      intro x _; fin_cases x <;> simp
    simp only [inter_subset_right, h4, huniv, true_and, and_true]

private def figASrc : Fin 3 → Fin 4
  | 0 => 1
  | 1 => 1
  | 2 => 2

private def figATgt : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 3

private def figYSrc : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 1

private def figYTgt : Fin 3 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3

/-- Figure `fig:isoM` (left): 4-vertex path `0 ← 1 → 2 → 3`. -/
def figIsoMA : MPDigraph (Fin 4) (Fin 3) where
  toMultigraph := { src := figASrc, tgt := figATgt }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop := by decide

/-- Figure `fig:isoM` (right): 4-vertex Y-tree `0 → 1`, `1 → 2`, `1 → 3`. -/
def figIsoMY : MPDigraph (Fin 4) (Fin 3) where
  toMultigraph := { src := figYSrc, tgt := figYTgt }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop := by decide

/-- `figIsoMA` and `figIsoMY` are not isomorphic as digraphs (vertex `1` of `figIsoMY` is
incident to all 3 edges, whereas no vertex of `figIsoMA` is). -/
theorem ex_figIsoM_not_iso : IsEmpty (DigraphIso figIsoMA figIsoMY) := by
  refine ⟨fun φ ↦ ?_⟩
  let v := φ.vertexEquiv.symm ⟨1, mem_univ _⟩
  have hall : ∀ e : Fin 3, figIsoMA.src e = v.1 ∨ figIsoMA.tgt e = v.1 := by
    intro e
    have hY : figIsoMY.src (φ.edgeEquiv ⟨e, mem_univ _⟩).1 = 1 ∨
        figIsoMY.tgt (φ.edgeEquiv ⟨e, mem_univ _⟩).1 = 1 := by
      have : ∀ f : Fin 3, figIsoMY.src f = 1 ∨ figIsoMY.tgt f = 1 := by decide
      exact this _
    rcases hY with hs | ht
    · left
      have h1 := φ.map_src ⟨e, mem_univ _⟩
      have h2 : φ.vertexEquiv ⟨figIsoMA.src e, mem_univ _⟩ = ⟨1, mem_univ _⟩ :=
        Subtype.ext (h1.trans hs)
      exact congrArg Subtype.val (φ.vertexEquiv.eq_symm_apply.mpr h2)
    · right
      have h1 := φ.map_tgt ⟨e, mem_univ _⟩
      have h2 : φ.vertexEquiv ⟨figIsoMA.tgt e, mem_univ _⟩ = ⟨1, mem_univ _⟩ :=
        Subtype.ext (h1.trans ht)
      exact congrArg Subtype.val (φ.vertexEquiv.eq_symm_apply.mpr h2)
  have hno : ∀ u : Fin 4, ¬ ∀ e : Fin 3, figIsoMA.src e = u ∨ figIsoMA.tgt e = u := by decide
  exact hno v.1 hall

/-- `figIsoMA` is not isomorphic to `figIsoMY.reverse` either. -/
theorem ex_figIsoM_not_iso_reverse : IsEmpty (DigraphIso figIsoMA figIsoMY.reverse) := by
  refine ⟨fun φ ↦ ?_⟩
  have h1rev : (1 : Fin 4) ∈ figIsoMY.reverse.vertexSet := by
    rw [reverse_vertexSet]; exact mem_univ _
  let v := φ.vertexEquiv.symm ⟨1, h1rev⟩
  have hall : ∀ e : Fin 3, figIsoMA.src e = v.1 ∨ figIsoMA.tgt e = v.1 := by
    intro e
    have hY : figIsoMY.reverse.src (φ.edgeEquiv ⟨e, mem_univ _⟩).1 = 1 ∨
        figIsoMY.reverse.tgt (φ.edgeEquiv ⟨e, mem_univ _⟩).1 = 1 := by
      rw [reverse_src, reverse_tgt]
      have : ∀ f : Fin 3, figIsoMY.tgt f = 1 ∨ figIsoMY.src f = 1 := by decide
      exact this _
    rcases hY with hs | ht
    · left
      have h1 := φ.map_src ⟨e, mem_univ _⟩
      have h2 : φ.vertexEquiv ⟨figIsoMA.src e, mem_univ _⟩ = ⟨1, h1rev⟩ :=
        Subtype.ext (h1.trans hs)
      exact congrArg Subtype.val (φ.vertexEquiv.eq_symm_apply.mpr h2)
    · right
      have h1 := φ.map_tgt ⟨e, mem_univ _⟩
      have h2 : φ.vertexEquiv ⟨figIsoMA.tgt e, mem_univ _⟩ = ⟨1, h1rev⟩ :=
        Subtype.ext (h1.trans ht)
      exact congrArg Subtype.val (φ.vertexEquiv.eq_symm_apply.mpr h2)
  have hno : ∀ u : Fin 4, ¬ ∀ e : Fin 3, figIsoMA.src e = u ∨ figIsoMA.tgt e = u := by decide
  exact hno v.1 hall

private lemma figIsoMA_isMultipathSet_iff (I : Set (Fin 3)) :
    figIsoMA.IsMultipathSet I ↔ ¬ (0 ∈ I ∧ 1 ∈ I) := by
  constructor
  · rintro hI ⟨h0, h1⟩
    have := (outdeg_le_one_iff _ _).mp
      (hI.2.2.1 1 (by rw [restrictEdges_vertexSet]; exact mem_univ _)).1
      0 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h0⟩)
      1 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h1⟩)
      (by rw [restrictEdges_src]; rfl) (by rw [restrictEdges_src]; rfl)
    exact absurd this (by decide)
  · intro h01
    refine ⟨subset_univ _, ?_, ?_, ?_⟩
    · intro e _ hst; rw [restrictEdges_src, restrictEdges_tgt] at hst; fin_cases e <;> cases hst
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ hs₁ hs₂
        rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_src] at hs₁ hs₂
        fin_cases e₁ <;> fin_cases e₂ <;> first
          | rfl
          | (exfalso; exact h01 ⟨he₁.2, he₂.2⟩)
          | (exfalso; exact h01 ⟨he₂.2, he₁.2⟩)
          | (exfalso; exact absurd (hs₁.trans hs₂.symm) (by decide))
      · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ ht₁ ht₂
        rw [restrictEdges_tgt] at ht₁ ht₂
        fin_cases e₁ <;> fin_cases e₂ <;> first
          | rfl
          | (exfalso; exact absurd (ht₁.trans ht₂.symm) (by decide))
    · intro C hC hCcyc
      obtain ⟨e, heC⟩ := hCcyc.edgeSet_nonempty
      have h2 := hCcyc.2.2 (C.src e) (C.src_mem heC)
      have h3 := hCcyc.2.2 (C.tgt e) (C.tgt_mem heC)
      have hin0 : ∀ w : Fin 4, C.indeg w ≤ figIsoMA.indeg w := fun w ↦
        (hC.trans (figIsoMA.restrictEdges_isSpanningSubgraph I).1).indeg_le w
      have hout0 : ∀ w : Fin 4, C.outdeg w ≤ figIsoMA.outdeg w := fun w ↦
        (hC.trans (figIsoMA.restrictEdges_isSpanningSubgraph I).1).outdeg_le w
      have ⟨hs, ht⟩ := hC.2.2 e heC; rw [restrictEdges_src] at hs; rw [restrictEdges_tgt] at ht
      have h1 := hin0 (C.src e); have h4 := hout0 (C.tgt e)
      rw [h2.2] at h1; rw [h3.1] at h4; rw [hs] at h1; rw [ht] at h4
      fin_cases e
      · have h0 : figIsoMA.outdeg 0 = 0 := by
          rw [outdeg_eq_zero_iff]; intro f _ hf; fin_cases f <;> cases hf
        change 1 ≤ figIsoMA.outdeg 0 at h4; omega
      · have h0 : figIsoMA.indeg 1 = 0 := by
          rw [indeg_eq_zero_iff]; intro f _ hf; fin_cases f <;> cases hf
        change 1 ≤ figIsoMA.indeg 1 at h1; omega
      · have h0 : figIsoMA.outdeg 3 = 0 := by
          rw [outdeg_eq_zero_iff]; intro f _ hf; fin_cases f <;> cases hf
        change 1 ≤ figIsoMA.outdeg 3 at h4; omega

private lemma figIsoMY_isMultipathSet_iff (I : Set (Fin 3)) :
    figIsoMY.IsMultipathSet I ↔ ¬ (1 ∈ I ∧ 2 ∈ I) := by
  constructor
  · rintro hI ⟨h1, h2⟩
    have := (outdeg_le_one_iff _ _).mp
      (hI.2.2.1 1 (by rw [restrictEdges_vertexSet]; exact mem_univ _)).1
      1 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h1⟩)
      2 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h2⟩)
      (by rw [restrictEdges_src]; rfl) (by rw [restrictEdges_src]; rfl)
    exact absurd this (by decide)
  · intro h12
    refine ⟨subset_univ _, ?_, ?_, ?_⟩
    · intro e _ hst; rw [restrictEdges_src, restrictEdges_tgt] at hst; fin_cases e <;> cases hst
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ hs₁ hs₂
        rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_src] at hs₁ hs₂
        fin_cases e₁ <;> fin_cases e₂ <;> first
          | rfl
          | (exfalso; exact h12 ⟨he₁.2, he₂.2⟩)
          | (exfalso; exact h12 ⟨he₂.2, he₁.2⟩)
          | (exfalso; exact absurd (hs₁.trans hs₂.symm) (by decide))
      · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ ht₁ ht₂
        rw [restrictEdges_tgt] at ht₁ ht₂
        fin_cases e₁ <;> fin_cases e₂ <;> first
          | rfl
          | (exfalso; exact absurd (ht₁.trans ht₂.symm) (by decide))
    · intro C hC hCcyc
      obtain ⟨e, heC⟩ := hCcyc.edgeSet_nonempty
      have h2 := hCcyc.2.2 (C.src e) (C.src_mem heC)
      have h3 := hCcyc.2.2 (C.tgt e) (C.tgt_mem heC)
      have hin0 : ∀ w : Fin 4, C.indeg w ≤ figIsoMY.indeg w := fun w ↦
        (hC.trans (figIsoMY.restrictEdges_isSpanningSubgraph I).1).indeg_le w
      have hout0 : ∀ w : Fin 4, C.outdeg w ≤ figIsoMY.outdeg w := fun w ↦
        (hC.trans (figIsoMY.restrictEdges_isSpanningSubgraph I).1).outdeg_le w
      have ⟨hs, ht⟩ := hC.2.2 e heC; rw [restrictEdges_src] at hs; rw [restrictEdges_tgt] at ht
      have h1 := hin0 (C.src e); have h4 := hout0 (C.tgt e)
      rw [h2.2] at h1; rw [h3.1] at h4; rw [hs] at h1; rw [ht] at h4
      fin_cases e
      · have h0 : figIsoMY.indeg 0 = 0 := by
          rw [indeg_eq_zero_iff]; intro f _ hf; fin_cases f <;> cases hf
        change 1 ≤ figIsoMY.indeg 0 at h1; omega
      · have h0 : figIsoMY.outdeg 2 = 0 := by
          rw [outdeg_eq_zero_iff]; intro f _ hf; fin_cases f <;> cases hf
        change 1 ≤ figIsoMY.outdeg 2 at h4; omega
      · have h0 : figIsoMY.outdeg 3 = 0 := by
          rw [outdeg_eq_zero_iff]; intro f _ hf; fin_cases f <;> cases hf
        change 1 ≤ figIsoMY.outdeg 3 at h4; omega

/-- Figure `fig:isoM`: both digraphs are MP-digraphs and have isomorphic multipath matroids
(and isomorphic path posets), showing `M_G` does not determine `G` even up to edge reversal. -/
theorem ex_figIsoM_matroid_iso :
    ∃ (hA : figIsoMA.IsMPDigraph) (hY : figIsoMY.IsMPDigraph),
      (figIsoMA.multipathMatroid hA).IsIso (figIsoMY.multipathMatroid hY) := by
  have h12d : Disjoint (Matroid.unifOn ({0, 1} : Set (Fin 3)) 1).E
      (Matroid.unifOn ({2} : Set (Fin 3)) 1).E := by
    rw [Matroid.unifOn_ground, Matroid.unifOn_ground, Set.disjoint_left]
    intro x hx; fin_cases x <;> simp_all
  have hA_mm : figIsoMA.IsMultipathMatroid := by
    refine ⟨(Matroid.unifOn ({0, 1} : Set (Fin 3)) 1).disjointSum
      (Matroid.unifOn ({2} : Set (Fin 3)) 1) h12d, ?_, fun I ↦ ?_⟩
    · ext x
      rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.unifOn_ground]
      change x ∈ {0, 1} ∪ ({2} : Set (Fin 3)) ↔ x ∈ (Set.univ : Set (Fin 3))
      fin_cases x <;> simp
    · rw [figIsoMA_isMultipathSet_iff, Matroid.disjointSum_indep_iff]
      simp only [Matroid.unifOn_ground, Matroid.unifOn_indep_iff, Nat.cast_one]
      have h2 : (I ∩ {2}).encard ≤ 1 := (Set.encard_le_encard inter_subset_right).trans (by simp)
      have huniv : I ⊆ {0, 1} ∪ ({2} : Set (Fin 3)) := by intro x _; fin_cases x <;> simp
      have h01 : (I ∩ {0, 1}).encard ≤ 1 ↔ ¬ (0 ∈ I ∧ 1 ∈ I) := by
        constructor
        · rintro hle ⟨h0, h1⟩
          have hsub : ({0, 1} : Set (Fin 3)) ⊆ I ∩ {0, 1} := by
            intro x hx; rcases hx with rfl | rfl <;> simp [h0, h1]
          have hle2 : (2 : ℕ∞) ≤ 1 := by
            calc (2 : ℕ∞) = ({0, 1} : Set (Fin 3)).encard := (Set.encard_pair (by decide)).symm
              _ ≤ (I ∩ {0, 1}).encard := Set.encard_le_encard hsub
              _ ≤ 1 := hle
          exact absurd hle2 (by decide)
        · intro hnot
          by_cases h0 : 0 ∈ I
          · have h1 : 1 ∉ I := fun h ↦ hnot ⟨h0, h⟩
            have hsub : I ∩ {0, 1} ⊆ {0} := by
              intro x ⟨hxI, hx⟩
              rcases hx with rfl | rfl
              · rfl
              · exact absurd hxI h1
            exact (Set.encard_le_encard hsub).trans (by simp)
          · have hsub : I ∩ {0, 1} ⊆ {1} := by
              intro x ⟨hxI, hx⟩
              rcases hx with rfl | rfl
              · exact absurd hxI h0
              · rfl
            exact (Set.encard_le_encard hsub).trans (by simp)
      rw [h01]; simp only [inter_subset_right, h2, huniv, true_and, and_true]
  have hY_mm : figIsoMY.IsMultipathMatroid := by
    have h0d : Disjoint (Matroid.unifOn ({1, 2} : Set (Fin 3)) 1).E
        (Matroid.unifOn ({0} : Set (Fin 3)) 1).E := by
      rw [Matroid.unifOn_ground, Matroid.unifOn_ground, Set.disjoint_left]
      intro x hx; fin_cases x <;> simp_all
    refine ⟨(Matroid.unifOn ({1, 2} : Set (Fin 3)) 1).disjointSum
      (Matroid.unifOn ({0} : Set (Fin 3)) 1) h0d, ?_, fun I ↦ ?_⟩
    · ext x
      rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.unifOn_ground]
      change x ∈ {1, 2} ∪ ({0} : Set (Fin 3)) ↔ x ∈ (Set.univ : Set (Fin 3))
      fin_cases x <;> simp
    · rw [figIsoMY_isMultipathSet_iff, Matroid.disjointSum_indep_iff]
      simp only [Matroid.unifOn_ground, Matroid.unifOn_indep_iff, Nat.cast_one]
      have h0 : (I ∩ {0}).encard ≤ 1 := (Set.encard_le_encard inter_subset_right).trans (by simp)
      have huniv : I ⊆ {1, 2} ∪ ({0} : Set (Fin 3)) := by intro x _; fin_cases x <;> simp
      have h12 : (I ∩ {1, 2}).encard ≤ 1 ↔ ¬ (1 ∈ I ∧ 2 ∈ I) := by
        constructor
        · rintro hle ⟨h1, h2⟩
          have hsub : ({1, 2} : Set (Fin 3)) ⊆ I ∩ {1, 2} := by
            intro x hx; rcases hx with rfl | rfl <;> simp [h1, h2]
          have hle2 : (2 : ℕ∞) ≤ 1 := by
            calc (2 : ℕ∞) = ({1, 2} : Set (Fin 3)).encard := (Set.encard_pair (by decide)).symm
              _ ≤ (I ∩ {1, 2}).encard := Set.encard_le_encard hsub
              _ ≤ 1 := hle
          exact absurd hle2 (by decide)
        · intro hnot
          by_cases h1 : 1 ∈ I
          · have h2 : 2 ∉ I := fun h ↦ hnot ⟨h1, h⟩
            have hsub : I ∩ {1, 2} ⊆ {1} := by
              intro x ⟨hxI, hx⟩
              rcases hx with rfl | rfl
              · rfl
              · exact absurd hxI h2
            exact (Set.encard_le_encard hsub).trans (by simp)
          · have hsub : I ∩ {1, 2} ⊆ {2} := by
              intro x ⟨hxI, hx⟩
              rcases hx with rfl | rfl
              · exact absurd hxI h1
              · rfl
            exact (Set.encard_le_encard hsub).trans (by simp)
      rw [h12]; simp only [inter_subset_right, h0, huniv, true_and, and_true]
  have hA : figIsoMA.IsMPDigraph := (thm_boom _).mp hA_mm
  have hY : figIsoMY.IsMPDigraph := (thm_boom _).mp hY_mm
  let eEq : (figIsoMA.multipathMatroid hA).E ≃ (figIsoMY.multipathMatroid hY).E :=
    Equiv.subtypeEquiv (Equiv.swap (0 : Fin 3) 2) (fun _ ↦ by
      rw [multipathMatroid_ground, multipathMatroid_ground]; rfl)
  refine ⟨hA, hY, ⟨Matroid.Iso.mk eEq (Matroid.ext_indep (by simp) fun I _ ↦ ?_)⟩⟩
  rw [Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff,
    Matroid.restrictSubtype_indep_iff, multipathMatroid_indep_iff, multipathMatroid_indep_iff,
    figIsoMA_isMultipathSet_iff, figIsoMY_isMultipathSet_iff]
  constructor
  · rintro h ⟨h1, h2⟩
    apply h
    refine ⟨?_, ?_⟩
    · rcases h2 with ⟨⟨x, hx⟩, hxI, hxeq⟩
      have hx2 : x = 2 := hxeq
      exact ⟨eEq.symm ⟨x, hx⟩, ⟨⟨x, hx⟩, hxI, rfl⟩, by
        change Equiv.swap (0 : Fin 3) 2 x = 0; rw [hx2]; decide⟩
    · rcases h1 with ⟨⟨x, hx⟩, hxI, hxeq⟩
      have hx1 : x = 1 := hxeq
      exact ⟨eEq.symm ⟨x, hx⟩, ⟨⟨x, hx⟩, hxI, rfl⟩, by
        change Equiv.swap (0 : Fin 3) 2 x = 1; rw [hx1]; decide⟩
  · rintro h ⟨h0, h1⟩
    apply h
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨⟨x, hx⟩, hxI, hxeq⟩
      have hx1 : x = 1 := hxeq
      have hmem : eEq ⟨x, hx⟩ ∈ I := by
        rcases hxI with ⟨y, hyI, hyEq⟩
        exact (eEq.symm_apply_eq.mp hyEq).symm ▸ hyI
      exact ⟨eEq ⟨x, hx⟩, hmem, by change Equiv.swap (0 : Fin 3) 2 x = 1; rw [hx1]; decide⟩
    · rcases h0 with ⟨⟨x, hx⟩, hxI, hxeq⟩
      have hx0 : x = 0 := hxeq
      have hmem : eEq ⟨x, hx⟩ ∈ I := by
        rcases hxI with ⟨y, hyI, hyEq⟩
        exact (eEq.symm_apply_eq.mp hyEq).symm ▸ hyI
      exact ⟨eEq ⟨x, hx⟩, hmem, by change Equiv.swap (0 : Fin 3) 2 x = 2; rw [hx0]; decide⟩

end MPDigraph

end Papers.arxiv_2409_14528
