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
# Dynamical Regions and Dynamical Modules

This module formalizes Section 3.3 of the paper:
- Boundary complementarity of dynamical regions (`IsDynamicalRegion.boundary_complementary`);
- Splitting of multipaths along a dynamical region (`IsDynamicalRegion.isMultipathSet_iff`);
- Closure of dynamical regions under connected components of intersections and differences
  (`IsDynamicalRegion.inter_component`, `IsDynamicalRegion.sdiff_component`);
- Existence and uniqueness of the dynamical module containing each edge
  (`exists_unique_dynamicalModule`), giving a unique decomposition of `E(G)` into dynamical
  modules;
- Theorem `thm:modules`: `P(G) ≃o ∏ i, P(R_i)` for any partition of `E(G)` into dynamical regions
  (in particular, the dynamical modules of `G`);
- Corollary `thm:modulesmatroid`: `M_G = ⨁ i, M_{R_i}` for an MP-digraph `G`.

All declarations live strictly inside `namespace Papers.«arxiv-2409.14528»`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid Function
open scoped Graph Matroid

namespace MPDigraph

variable {V E : Type*}

private lemma exists_incident_edge_of_connected {K : MPDigraph V E}
    (hconn : K.Connected) (hne : K.edgeSet.Nonempty) {v : V} (hv : v ∈ K.vertexSet) :
    ∃ e ∈ K.edgeSet, K.src e = v ∨ K.tgt e = v := by
  obtain ⟨e₁, he₁⟩ := hne
  by_cases heq : v = K.src e₁
  · exact ⟨e₁, he₁, Or.inl heq.symm⟩
  · have hr : K.toGraph.Reachable (K.src e₁) v :=
      hconn.reachable (by rw [toGraph_vertexSet]; exact K.src_mem he₁)
        (by rw [toGraph_vertexSet]; exact hv)
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    have hlast : ∀ {a b} (w : K.toGraph.Walk a b), a ≠ b →
        ∃ e ∈ K.edgeSet, K.src e = b ∨ K.tgt e = b := by
      intro a b w
      induction w with
      | nil => intro h; exact absurd rfl h
      | @cons a b c f hf w' ih =>
        intro _
        by_cases hbc : b = c
        · subst hbc; rw [toGraph_isLink] at hf
          rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨f, hf.1, Or.inr rfl⟩
          · exact ⟨f, hf.1, Or.inl rfl⟩
        · exact ih hbc
    exact hlast w (Ne.symm heq)

private lemma cycle_subset_connectedComponent {H K C : MPDigraph V E}
    (hKcomp : K.IsConnectedComponentOf H) (hCH : C.IsSubgraph H)
    (hCcyc : C.IsCoherentCycleGraph) {e₀ : E} (he₀K : e₀ ∈ K.edgeSet) (he₀C : e₀ ∈ C.edgeSet) :
    C.IsSubgraph K := by
  have hCVK : C.vertexSet ⊆ K.vertexSet := by
    intro v hv
    have hv₀ : C.src e₀ ∈ K.vertexSet :=
      ((hCH.2.2 e₀ he₀C).1.trans (hKcomp.1.2.2 e₀ he₀K).1.symm) ▸ K.src_mem he₀K
    have hr : C.toGraph.Reachable (C.src e₀) v :=
      hCcyc.2.1.reachable (by rw [toGraph_vertexSet]; exact C.src_mem he₀C)
        (by rw [toGraph_vertexSet]; exact hv)
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    have hwalk : ∀ {a b}, C.toGraph.Walk a b → a ∈ K.vertexSet → b ∈ K.vertexSet := by
      intro a b w
      induction w with
      | nil => intro ha; exact ha
      | @cons a b c f hf w' ih =>
        intro ha; apply ih
        rw [toGraph_isLink] at hf
        have ⟨hsf, htf⟩ := hCH.2.2 f hf.1
        rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hfK := hKcomp.2.2 f (hCH.2.1 hf.1) (Or.inl (hsf ▸ ha))
          rw [htf, ← (hKcomp.1.2.2 f hfK).2]; exact K.tgt_mem hfK
        · have hfK := hKcomp.2.2 f (hCH.2.1 hf.1) (Or.inr (htf ▸ ha))
          rw [hsf, ← (hKcomp.1.2.2 f hfK).1]; exact K.src_mem hfK
    exact hwalk w hv₀
  refine ⟨hCVK, fun f hf ↦ hKcomp.2.2 f (hCH.2.1 hf)
      (Or.inl ((hCH.2.2 f hf).1 ▸ hCVK (C.src_mem hf))), fun f hf ↦ ?_⟩
  have hfK := hKcomp.2.2 f (hCH.2.1 hf) (Or.inl ((hCH.2.2 f hf).1 ▸ hCVK (C.src_mem hf)))
  exact ⟨(hCH.2.2 f hf).1.trans (hKcomp.1.2.2 f hfK).1.symm,
    (hCH.2.2 f hf).2.trans (hKcomp.1.2.2 f hfK).2.symm⟩

/-- If `R` is a dynamical region of `G`, then at every vertex `v ∈ G.boundary R`, `R` and
`G.complement R` have strictly complementary edge directions: either
`R.indeg v = 0 ∧ (G.complement R).outdeg v = 0` or
`R.outdeg v = 0 ∧ (G.complement R).indeg v = 0`. -/
theorem IsDynamicalRegion.boundary_complementary {G R : MPDigraph V E}
    (hR : G.IsDynamicalRegion R) {v : V} (hv : v ∈ G.boundary R) :
    (R.indeg v = 0 ∧ (G.complement R).outdeg v = 0) ∨
      (R.outdeg v = 0 ∧ (G.complement R).indeg v = 0) := by
  have ⟨hG_u, hR_s, hC_s⟩ := hR.2.2.2.1 v hv
  have hG_in_pos : 0 < G.indeg v := hG_u.2.1
  have hG_out_pos : 0 < G.outdeg v := hG_u.2.2
  rcases hR_s.2 with hRin0 | hRout0
  · left
    refine ⟨hRin0, ?_⟩
    rcases hC_s.2 with hCin0 | hCout0
    · exfalso
      obtain ⟨e, heG, hte⟩ := (G.indeg_pos_iff v).mp hG_in_pos
      by_cases heR : e ∈ R.edgeSet
      · exact absurd ((R.indeg_eq_zero_iff v).mp hRin0 e heR)
          (not_not.mpr ((hR.1.2.2 e heR).2.trans hte))
      · have heC : e ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨heG, heR⟩
        exact absurd ((G.complement R).indeg_eq_zero_iff v |>.mp hCin0 e heC)
          (not_not.mpr ((complement_tgt _ _ _).trans hte))
    · exact hCout0
  · right
    refine ⟨hRout0, ?_⟩
    rcases hC_s.2 with hCin0 | hCout0
    · exact hCin0
    · exfalso
      obtain ⟨e, heG, hse⟩ := (G.outdeg_pos_iff v).mp hG_out_pos
      by_cases heR : e ∈ R.edgeSet
      · exact absurd ((R.outdeg_eq_zero_iff v).mp hRout0 e heR)
          (not_not.mpr ((hR.1.2.2 e heR).1.trans hse))
      · have heC : e ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨heG, heR⟩
        exact absurd ((G.complement R).outdeg_eq_zero_iff v |>.mp hCout0 e heC)
          (not_not.mpr ((complement_src _ _ _).trans hse))

/-- Key splitting theorem for dynamical regions: if `R` is a dynamical region of `G`, then
`I ⊆ E(G)` is a multipath of `G` iff `I ∩ E(R)` is a multipath of `R` and
`I ∩ E(C_G(R))` is a multipath of `C_G(R)`. -/
theorem IsDynamicalRegion.isMultipathSet_iff {G R : MPDigraph V E}
    (hR : G.IsDynamicalRegion R) (I : Set E) :
    G.IsMultipathSet I ↔
      I ⊆ G.edgeSet ∧ R.IsMultipathSet (I ∩ R.edgeSet) ∧
        (G.complement R).IsMultipathSet (I ∩ (G.complement R).edgeSet) := by
  have hCsub : (G.complement R).IsSubgraph G := G.complement_isSubgraph R
  constructor
  · intro hI
    exact ⟨hI.1, (hR.1.isMultipathSet_iff inter_subset_right).mpr (hI.subset inter_subset_left),
      (hCsub.isMultipathSet_iff inter_subset_right).mpr (hI.subset inter_subset_left)⟩
  · rintro ⟨hIG, hIR, hIC⟩
    refine ⟨hIG, ?_, ?_, ?_⟩
    · intro e he; rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src, restrictEdges_tgt]
      by_cases heR : e ∈ R.edgeSet
      · have hne := hIR.2.1 e (by rw [restrictEdges_edgeSet]; exact ⟨heR, he.2, heR⟩)
        rw [restrictEdges_src, restrictEdges_tgt, (hR.1.2.2 e heR).1, (hR.1.2.2 e heR).2] at hne
        exact hne
      · have heC : e ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨he.1, heR⟩
        have hne := hIC.2.1 e (by rw [restrictEdges_edgeSet]; exact ⟨heC, he.2, heC⟩)
        rw [restrictEdges_src, restrictEdges_tgt, complement_src, complement_tgt] at hne
        exact hne
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ hs₁ hs₂
        rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_src] at hs₁ hs₂
        by_cases h1R : e₁ ∈ R.edgeSet <;> by_cases h2R : e₂ ∈ R.edgeSet
        · have hvR : v ∈ (R.restrictEdges (I ∩ R.edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]; exact hs₁ ▸ (hR.1.2.2 e₁ h1R).1 ▸ R.src_mem h1R
          exact (outdeg_le_one_iff _ _).mp (hIR.2.2.1 v hvR).1
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨h1R, he₁.2, h1R⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨h2R, he₂.2, h2R⟩)
            ((restrictEdges_src _ _ _).trans ((hR.1.2.2 e₁ h1R).1.trans hs₁))
            ((restrictEdges_src _ _ _).trans ((hR.1.2.2 e₂ h2R).1.trans hs₂))
        · exfalso
          have h2C : e₂ ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨he₂.1, h2R⟩
          have hvB : v ∈ G.boundary R :=
            ⟨hs₁ ▸ (hR.1.2.2 e₁ h1R).1 ▸ R.src_mem h1R,
             hs₂ ▸ (complement_src _ _ _).symm ▸ (G.complement R).src_mem h2C⟩
          rcases hR.boundary_complementary hvB with ⟨_, hCout0⟩ | ⟨hRout0, _⟩
          · exact ((G.complement R).outdeg_eq_zero_iff v).mp hCout0 e₂ h2C
              ((complement_src _ _ _).trans hs₂)
          · exact (R.outdeg_eq_zero_iff v).mp hRout0 e₁ h1R ((hR.1.2.2 e₁ h1R).1.trans hs₁)
        · exfalso
          have h1C : e₁ ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨he₁.1, h1R⟩
          have hvB : v ∈ G.boundary R :=
            ⟨hs₂ ▸ (hR.1.2.2 e₂ h2R).1 ▸ R.src_mem h2R,
             hs₁ ▸ (complement_src _ _ _).symm ▸ (G.complement R).src_mem h1C⟩
          rcases hR.boundary_complementary hvB with ⟨_, hCout0⟩ | ⟨hRout0, _⟩
          · exact ((G.complement R).outdeg_eq_zero_iff v).mp hCout0 e₁ h1C
              ((complement_src _ _ _).trans hs₁)
          · exact (R.outdeg_eq_zero_iff v).mp hRout0 e₂ h2R ((hR.1.2.2 e₂ h2R).1.trans hs₂)
        · have h1C : e₁ ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨he₁.1, h1R⟩
          have h2C : e₂ ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨he₂.1, h2R⟩
          have hvC : v ∈ ((G.complement R).restrictEdges
              (I ∩ (G.complement R).edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]
            exact hs₁ ▸ (complement_src _ _ _).symm ▸ (G.complement R).src_mem h1C
          exact (outdeg_le_one_iff _ _).mp (hIC.2.2.1 v hvC).1
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨h1C, he₁.2, h1C⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨h2C, he₂.2, h2C⟩)
            ((restrictEdges_src _ _ _).trans ((complement_src _ _ _).trans hs₁))
            ((restrictEdges_src _ _ _).trans ((complement_src _ _ _).trans hs₂))
      · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ ht₁ ht₂
        rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_tgt] at ht₁ ht₂
        by_cases h1R : e₁ ∈ R.edgeSet <;> by_cases h2R : e₂ ∈ R.edgeSet
        · have hvR : v ∈ (R.restrictEdges (I ∩ R.edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]; exact ht₁ ▸ (hR.1.2.2 e₁ h1R).2 ▸ R.tgt_mem h1R
          exact (indeg_le_one_iff _ _).mp (hIR.2.2.1 v hvR).2
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨h1R, he₁.2, h1R⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨h2R, he₂.2, h2R⟩)
            ((restrictEdges_tgt _ _ _).trans ((hR.1.2.2 e₁ h1R).2.trans ht₁))
            ((restrictEdges_tgt _ _ _).trans ((hR.1.2.2 e₂ h2R).2.trans ht₂))
        · exfalso
          have h2C : e₂ ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨he₂.1, h2R⟩
          have hvB : v ∈ G.boundary R :=
            ⟨ht₁ ▸ (hR.1.2.2 e₁ h1R).2 ▸ R.tgt_mem h1R,
             ht₂ ▸ (complement_tgt _ _ _).symm ▸ (G.complement R).tgt_mem h2C⟩
          rcases hR.boundary_complementary hvB with ⟨hRin0, _⟩ | ⟨_, hCin0⟩
          · exact (R.indeg_eq_zero_iff v).mp hRin0 e₁ h1R ((hR.1.2.2 e₁ h1R).2.trans ht₁)
          · exact ((G.complement R).indeg_eq_zero_iff v).mp hCin0 e₂ h2C
              ((complement_tgt _ _ _).trans ht₂)
        · exfalso
          have h1C : e₁ ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨he₁.1, h1R⟩
          have hvB : v ∈ G.boundary R :=
            ⟨ht₂ ▸ (hR.1.2.2 e₂ h2R).2 ▸ R.tgt_mem h2R,
             ht₁ ▸ (complement_tgt _ _ _).symm ▸ (G.complement R).tgt_mem h1C⟩
          rcases hR.boundary_complementary hvB with ⟨hRin0, _⟩ | ⟨_, hCin0⟩
          · exact (R.indeg_eq_zero_iff v).mp hRin0 e₂ h2R ((hR.1.2.2 e₂ h2R).2.trans ht₂)
          · exact ((G.complement R).indeg_eq_zero_iff v).mp hCin0 e₁ h1C
              ((complement_tgt _ _ _).trans ht₁)
        · have h1C : e₁ ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨he₁.1, h1R⟩
          have h2C : e₂ ∈ (G.complement R).edgeSet := by rw [complement_edgeSet]; exact ⟨he₂.1, h2R⟩
          have hvC : v ∈ ((G.complement R).restrictEdges
              (I ∩ (G.complement R).edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]
            exact ht₁ ▸ (complement_tgt _ _ _).symm ▸ (G.complement R).tgt_mem h1C
          exact (indeg_le_one_iff _ _).mp (hIC.2.2.1 v hvC).2
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨h1C, he₁.2, h1C⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨h2C, he₂.2, h2C⟩)
            ((restrictEdges_tgt _ _ _).trans ((complement_tgt _ _ _).trans ht₁))
            ((restrictEdges_tgt _ _ _).trans ((complement_tgt _ _ _).trans ht₂))
    · intro C hC hCcyc
      by_cases hmeet : ∃ e ∈ R.edgeSet, e ∈ C.edgeSet
      · have hCR : C.IsSubgraph R :=
          hR.2.2.2.2 C (hC.trans (G.restrictEdges_isSpanningSubgraph I).1) hCcyc hmeet
        have hCR' : C.IsSubgraph (R.restrictEdges (I ∩ R.edgeSet)) :=
          ⟨by rw [restrictEdges_vertexSet]; exact hCR.1, fun e he ↦ by
            have heR := hC.2.1 he; rw [restrictEdges_edgeSet] at heR ⊢
            exact ⟨hCR.2.1 he, heR.2, hCR.2.1 he⟩,
            fun e he ↦ by rw [restrictEdges_src, restrictEdges_tgt]; exact hCR.2.2 e he⟩
        exact hIR.2.2.2 C hCR' hCcyc
      · push Not at hmeet
        have hCC : C.IsSubgraph ((G.complement R).restrictEdges
            (I ∩ (G.complement R).edgeSet)) := by
          refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
          · rw [restrictEdges_vertexSet, complement_vertexSet]
            have hout : 0 < C.outdeg v := by rw [(hCcyc.2.2 v hv).1]; exact Nat.zero_lt_one
            obtain ⟨e, heC, hse⟩ := (C.outdeg_pos_iff v).mp hout
            have heR := hC.2.1 heC; rw [restrictEdges_edgeSet] at heR
            have henotR : e ∉ R.edgeSet := fun h ↦ hmeet e h heC
            have hvG := hC.1 hv; rw [restrictEdges_vertexSet] at hvG
            refine ⟨hvG, e, ⟨heR.1, henotR⟩, Or.inl ?_⟩
            have hs := (hC.2.2 e heC).1; rw [restrictEdges_src] at hs; exact hs.symm.trans hse
          · have heR := hC.2.1 he; rw [restrictEdges_edgeSet] at heR
            have henotR : e ∉ R.edgeSet := fun h ↦ hmeet e h he
            rw [restrictEdges_edgeSet, complement_edgeSet]
            exact ⟨⟨heR.1, henotR⟩, heR.2, heR.1, henotR⟩
          · have ⟨hs, ht⟩ := hC.2.2 e he
            rw [restrictEdges_src] at hs; rw [restrictEdges_tgt] at ht
            rw [restrictEdges_src, restrictEdges_tgt, complement_src, complement_tgt]
            exact ⟨hs, ht⟩
        exact hIC.2.2.2 C hCC hCcyc

/-- Every dynamical region `R` of `G` has no isolated vertices, so `V(R) = V(G.edgeSpan E(R))`. -/
theorem IsDynamicalRegion.vertexSet_eq_edgeSpan {G R : MPDigraph V E}
    (hR : G.IsDynamicalRegion R) :
    R.vertexSet = (G.edgeSpan R.edgeSet).vertexSet := by
  ext v
  rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr hR.1.2.1]
  constructor
  · intro hv
    obtain ⟨e, heR, hs | ht⟩ := exists_incident_edge_of_connected hR.2.1 hR.2.2.1 hv
    · exact ⟨hR.1.1 hv, e, heR, Or.inl ((hR.1.2.2 e heR).1.symm.trans hs)⟩
    · exact ⟨hR.1.1 hv, e, heR, Or.inr ((hR.1.2.2 e heR).2.symm.trans ht)⟩
  · rintro ⟨_, e, heR, hinc⟩
    have ⟨hs, ht⟩ := hR.1.2.2 e heR
    rcases hinc with rfl | rfl
    · exact hs ▸ R.src_mem heR
    · exact ht ▸ R.tgt_mem heR

/-- Every connected component with at least one edge of the intersection `R ∩ S` of two dynamical
regions is again a dynamical region (Section 3.3, L480). -/
theorem IsDynamicalRegion.inter_component {G R S K : MPDigraph V E}
    (hR : G.IsDynamicalRegion R) (hS : G.IsDynamicalRegion S)
    (hKcomp : K.IsConnectedComponentOf (G.edgeSpan (R.edgeSet ∩ S.edgeSet)))
    (hKne : K.edgeSet.Nonempty) :
    G.IsDynamicalRegion K := by
  have hKsubG : K.IsSubgraph G := hKcomp.1.trans (G.edgeSpan_isSubgraph _)
  have hKE_R : K.edgeSet ⊆ R.edgeSet := fun e he ↦ by
    have h := hKcomp.1.2.1 he; rw [edgeSpan_edgeSet] at h; exact h.2.1
  have hKE_S : K.edgeSet ⊆ S.edgeSet := fun e he ↦ by
    have h := hKcomp.1.2.1 he; rw [edgeSpan_edgeSet] at h; exact h.2.2
  have hKV_R : K.vertexSet ⊆ R.vertexSet := by
    intro v hv
    rw [hR.vertexSet_eq_edgeSpan, edgeSpan_vertexSet, Set.inter_eq_right.mpr hR.1.2.1]
    have hvRS := hKcomp.1.1 hv; rw [edgeSpan_vertexSet] at hvRS
    obtain ⟨hvG, e, ⟨_, heR, _⟩, hinc⟩ := hvRS; exact ⟨hvG, e, heR, hinc⟩
  have hKV_S : K.vertexSet ⊆ S.vertexSet := by
    intro v hv
    rw [hS.vertexSet_eq_edgeSpan, edgeSpan_vertexSet, Set.inter_eq_right.mpr hS.1.2.1]
    have hvRS := hKcomp.1.1 hv; rw [edgeSpan_vertexSet] at hvRS
    obtain ⟨hvG, e, ⟨_, _, heS⟩, hinc⟩ := hvRS; exact ⟨hvG, e, heS, hinc⟩
  refine ⟨hKsubG, hKcomp.2.1, hKne, ?_, ?_⟩
  · intro v ⟨hvK, hvCK⟩
    rw [complement_vertexSet] at hvCK
    obtain ⟨hvG, e₀, ⟨he₀G, he₀notK⟩, hinc₀⟩ := hvCK
    have he₀_not_RS : ¬ (e₀ ∈ R.edgeSet ∧ e₀ ∈ S.edgeSet) := by
      rintro ⟨h1, h2⟩
      have he₀RS : e₀ ∈ (G.edgeSpan (R.edgeSet ∩ S.edgeSet)).edgeSet := by
        rw [edgeSpan_edgeSet]; exact ⟨he₀G, h1, h2⟩
      exact he₀notK (hKcomp.2.2 e₀ he₀RS (by
        rcases hinc₀ with h | h <;> [exact Or.inl (by rw [edgeSpan_src, h]; exact hvK);
          exact Or.inr (by rw [edgeSpan_tgt, h]; exact hvK)]))
    have hv_bdy : v ∈ G.boundary R ∨ v ∈ G.boundary S := by
      by_cases h1 : e₀ ∈ R.edgeSet
      · right; refine ⟨hKV_S hvK, ?_⟩
        rw [complement_vertexSet]
        exact ⟨hvG, e₀, ⟨he₀G, fun h2 ↦ he₀_not_RS ⟨h1, h2⟩⟩, hinc₀⟩
      · left; refine ⟨hKV_R hvK, ?_⟩
        rw [complement_vertexSet]
        exact ⟨hvG, e₀, ⟨he₀G, h1⟩, hinc₀⟩
    have hKsubR : K.IsSubgraph R :=
      ⟨hKV_R, hKE_R, fun e he ↦ ⟨(hKsubG.2.2 e he).1.trans (hR.1.2.2 e (hKE_R he)).1.symm,
        (hKsubG.2.2 e he).2.trans (hR.1.2.2 e (hKE_R he)).2.symm⟩⟩
    have hKsubS : K.IsSubgraph S :=
      ⟨hKV_S, hKE_S, fun e he ↦ ⟨(hKsubG.2.2 e he).1.trans (hS.1.2.2 e (hKE_S he)).1.symm,
        (hKsubG.2.2 e he).2.trans (hS.1.2.2 e (hKE_S he)).2.symm⟩⟩
    have hGu : G.IsUnstableVertex v := by
      rcases hv_bdy with h | h
      · exact (hR.2.2.2.1 v h).1
      · exact (hS.2.2.2.1 v h).1
    have hKs : K.IsStableVertex v := by
      refine ⟨hvK, ?_⟩
      rcases hv_bdy with h | h
      · rcases (hR.2.2.2.1 v h).2.1.2 with h0 | h0
        · left; have := hKsubR.indeg_le v; omega
        · right; have := hKsubR.outdeg_le v; omega
      · rcases (hS.2.2.2.1 v h).2.1.2 with h0 | h0
        · left; have := hKsubS.indeg_le v; omega
        · right; have := hKsubS.outdeg_le v; omega
    have hCKs : (G.complement K).IsStableVertex v := by
      refine ⟨by rw [complement_vertexSet]; exact ⟨hvG, e₀, ⟨he₀G, he₀notK⟩, hinc₀⟩, ?_⟩
      obtain ⟨e₁, he₁K, hs₁ | ht₁⟩ := exists_incident_edge_of_connected hKcomp.2.1 hKne hvK
      · right; rw [outdeg_eq_zero_iff]; intro f hfCK hsf
        rw [complement_edgeSet] at hfCK; rw [complement_src] at hsf
        have hf_not_RS : ¬ (f ∈ R.edgeSet ∧ f ∈ S.edgeSet) := by
          rintro ⟨h1, h2⟩
          have hfRS : f ∈ (G.edgeSpan (R.edgeSet ∩ S.edgeSet)).edgeSet := by
            rw [edgeSpan_edgeSet]; exact ⟨hfCK.1, h1, h2⟩
          exact hfCK.2 (hKcomp.2.2 f hfRS (Or.inl (by rw [edgeSpan_src, hsf]; exact hvK)))
        have hRout_pos : 0 < R.outdeg v :=
          (R.outdeg_pos_iff v).mpr ⟨e₁, hKE_R he₁K, (hKsubR.2.2 e₁ he₁K).1.symm.trans hs₁⟩
        have hSout_pos : 0 < S.outdeg v :=
          (S.outdeg_pos_iff v).mpr ⟨e₁, hKE_S he₁K, (hKsubS.2.2 e₁ he₁K).1.symm.trans hs₁⟩
        by_cases hfR : f ∈ R.edgeSet
        · have hfnotS : f ∉ S.edgeSet := fun h ↦ hf_not_RS ⟨hfR, h⟩
          have hvBS : v ∈ G.boundary S :=
            ⟨hKV_S hvK, by rw [complement_vertexSet]; exact ⟨hvG, f, ⟨hfCK.1, hfnotS⟩, Or.inl hsf⟩⟩
          rcases hS.boundary_complementary hvBS with ⟨_, hCSout0⟩ | ⟨hSout0, _⟩
          · exact ((G.complement S).outdeg_eq_zero_iff v).mp hCSout0 f
              (by rw [complement_edgeSet]; exact ⟨hfCK.1, hfnotS⟩)
              ((complement_src _ _ _).trans hsf)
          · omega
        · have hvBR : v ∈ G.boundary R :=
            ⟨hKV_R hvK, by rw [complement_vertexSet]; exact ⟨hvG, f, ⟨hfCK.1, hfR⟩, Or.inl hsf⟩⟩
          rcases hR.boundary_complementary hvBR with ⟨_, hCRout0⟩ | ⟨hRout0, _⟩
          · exact ((G.complement R).outdeg_eq_zero_iff v).mp hCRout0 f
              (by rw [complement_edgeSet]; exact ⟨hfCK.1, hfR⟩)
              ((complement_src _ _ _).trans hsf)
          · omega
      · left; rw [indeg_eq_zero_iff]; intro f hfCK htf
        rw [complement_edgeSet] at hfCK; rw [complement_tgt] at htf
        have hf_not_RS : ¬ (f ∈ R.edgeSet ∧ f ∈ S.edgeSet) := by
          rintro ⟨h1, h2⟩
          have hfRS : f ∈ (G.edgeSpan (R.edgeSet ∩ S.edgeSet)).edgeSet := by
            rw [edgeSpan_edgeSet]; exact ⟨hfCK.1, h1, h2⟩
          exact hfCK.2 (hKcomp.2.2 f hfRS (Or.inr (by rw [edgeSpan_tgt, htf]; exact hvK)))
        have hRin_pos : 0 < R.indeg v :=
          (R.indeg_pos_iff v).mpr ⟨e₁, hKE_R he₁K, (hKsubR.2.2 e₁ he₁K).2.symm.trans ht₁⟩
        have hSin_pos : 0 < S.indeg v :=
          (S.indeg_pos_iff v).mpr ⟨e₁, hKE_S he₁K, (hKsubS.2.2 e₁ he₁K).2.symm.trans ht₁⟩
        by_cases hfR : f ∈ R.edgeSet
        · have hfnotS : f ∉ S.edgeSet := fun h ↦ hf_not_RS ⟨hfR, h⟩
          have hvBS : v ∈ G.boundary S :=
            ⟨hKV_S hvK, by rw [complement_vertexSet]; exact ⟨hvG, f, ⟨hfCK.1, hfnotS⟩, Or.inr htf⟩⟩
          rcases hS.boundary_complementary hvBS with ⟨hSin0, _⟩ | ⟨_, hCSin0⟩
          · omega
          · exact ((G.complement S).indeg_eq_zero_iff v).mp hCSin0 f
              (by rw [complement_edgeSet]; exact ⟨hfCK.1, hfnotS⟩)
              ((complement_tgt _ _ _).trans htf)
        · have hvBR : v ∈ G.boundary R :=
            ⟨hKV_R hvK, by rw [complement_vertexSet]; exact ⟨hvG, f, ⟨hfCK.1, hfR⟩, Or.inr htf⟩⟩
          rcases hR.boundary_complementary hvBR with ⟨hRin0, _⟩ | ⟨_, hCRin0⟩
          · omega
          · exact ((G.complement R).indeg_eq_zero_iff v).mp hCRin0 f
              (by rw [complement_edgeSet]; exact ⟨hfCK.1, hfR⟩)
              ((complement_tgt _ _ _).trans htf)
    exact ⟨hGu, hKs, hCKs⟩
  · intro C hCG hCcyc ⟨e₀, he₀K, he₀C⟩
    have hCR : C.IsSubgraph R := hR.2.2.2.2 C hCG hCcyc ⟨e₀, hKE_R he₀K, he₀C⟩
    have hCS : C.IsSubgraph S := hS.2.2.2.2 C hCG hCcyc ⟨e₀, hKE_S he₀K, he₀C⟩
    have hCsubRS : C.IsSubgraph (G.edgeSpan (R.edgeSet ∩ S.edgeSet)) := by
      refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
      · rw [edgeSpan_vertexSet]
        have hout : 0 < C.outdeg v := by rw [(hCcyc.2.2 v hv).1]; exact Nat.zero_lt_one
        obtain ⟨e, heC, hse⟩ := (C.outdeg_pos_iff v).mp hout
        exact ⟨hCG.1 hv, e, ⟨hCG.2.1 heC, hCR.2.1 heC, hCS.2.1 heC⟩,
          Or.inl ((hCG.2.2 e heC).1.symm.trans hse)⟩
      · rw [edgeSpan_edgeSet]; exact ⟨hCG.2.1 he, hCR.2.1 he, hCS.2.1 he⟩
      · rw [edgeSpan_src, edgeSpan_tgt]; exact hCG.2.2 e he
    exact cycle_subset_connectedComponent hKcomp hCsubRS hCcyc he₀K he₀C

/-- Every connected component with at least one edge of `R \ S` (for dynamical regions `R, S`)
is again a dynamical region of `G`. -/
theorem IsDynamicalRegion.sdiff_component {G R S K : MPDigraph V E}
    (hR : G.IsDynamicalRegion R) (hS : G.IsDynamicalRegion S)
    (hKcomp : K.IsConnectedComponentOf (G.edgeSpan (R.edgeSet \ S.edgeSet)))
    (hKne : K.edgeSet.Nonempty) :
    G.IsDynamicalRegion K := by
  have hKsubG : K.IsSubgraph G := hKcomp.1.trans (G.edgeSpan_isSubgraph _)
  have hKE_R : K.edgeSet ⊆ R.edgeSet := fun e he ↦ by
    have h := hKcomp.1.2.1 he; rw [edgeSpan_edgeSet] at h; exact h.2.1
  have hKE_notS : Disjoint K.edgeSet S.edgeSet := Set.disjoint_left.mpr fun e heK heS ↦ by
    have h := hKcomp.1.2.1 heK; rw [edgeSpan_edgeSet] at h; exact h.2.2 heS
  have hKV_R : K.vertexSet ⊆ R.vertexSet := by
    intro v hv
    rw [hR.vertexSet_eq_edgeSpan, edgeSpan_vertexSet, Set.inter_eq_right.mpr hR.1.2.1]
    have hvD := hKcomp.1.1 hv; rw [edgeSpan_vertexSet] at hvD
    obtain ⟨hvG, e, ⟨_, heR, _⟩, hinc⟩ := hvD; exact ⟨hvG, e, heR, hinc⟩
  have hKsubR : K.IsSubgraph R :=
    ⟨hKV_R, hKE_R, fun e he ↦ ⟨(hKsubG.2.2 e he).1.trans (hR.1.2.2 e (hKE_R he)).1.symm,
      (hKsubG.2.2 e he).2.trans (hR.1.2.2 e (hKE_R he)).2.symm⟩⟩
  have hKsubCS : K.IsSubgraph (G.complement S) := by
    refine ⟨fun v hv ↦ ?_, fun e he ↦ by
        rw [complement_edgeSet]; exact ⟨hKsubG.2.1 he, Set.disjoint_left.mp hKE_notS he⟩,
      fun e he ↦ by rw [complement_src, complement_tgt]; exact hKsubG.2.2 e he⟩
    have hvD := hKcomp.1.1 hv; rw [edgeSpan_vertexSet] at hvD
    obtain ⟨hvG, e, ⟨heG, _, henotS⟩, hinc⟩ := hvD
    rw [complement_vertexSet]; exact ⟨hvG, e, ⟨heG, henotS⟩, hinc⟩
  refine ⟨hKsubG, hKcomp.2.1, hKne, ?_, ?_⟩
  · intro v ⟨hvK, hvCK⟩
    rw [complement_vertexSet] at hvCK
    obtain ⟨hvG, e₀, ⟨he₀G, he₀notK⟩, hinc₀⟩ := hvCK
    have he₀_not_diff : ¬ (e₀ ∈ R.edgeSet ∧ e₀ ∉ S.edgeSet) := by
      rintro ⟨h1, h2⟩
      have he₀D : e₀ ∈ (G.edgeSpan (R.edgeSet \ S.edgeSet)).edgeSet := by
        rw [edgeSpan_edgeSet]; exact ⟨he₀G, h1, h2⟩
      exact he₀notK (hKcomp.2.2 e₀ he₀D (by
        rcases hinc₀ with h | h <;> [exact Or.inl (by rw [edgeSpan_src, h]; exact hvK);
          exact Or.inr (by rw [edgeSpan_tgt, h]; exact hvK)]))
    have hv_bdy : v ∈ G.boundary R ∨ v ∈ G.boundary S := by
      by_cases h1 : e₀ ∈ R.edgeSet
      · right
        have he₀S : e₀ ∈ S.edgeSet := by by_contra h; exact he₀_not_diff ⟨h1, h⟩
        refine ⟨by
          rw [hS.vertexSet_eq_edgeSpan, edgeSpan_vertexSet, Set.inter_eq_right.mpr hS.1.2.1]
          exact ⟨hvG, e₀, he₀S, hinc₀⟩, hKsubCS.1 hvK⟩
      · left
        refine ⟨hKV_R hvK, by rw [complement_vertexSet]; exact ⟨hvG, e₀, ⟨he₀G, h1⟩, hinc₀⟩⟩
    have hGu : G.IsUnstableVertex v := by
      rcases hv_bdy with h | h
      · exact (hR.2.2.2.1 v h).1
      · exact (hS.2.2.2.1 v h).1
    have hKs : K.IsStableVertex v := by
      refine ⟨hvK, ?_⟩
      rcases hv_bdy with h | h
      · rcases (hR.2.2.2.1 v h).2.1.2 with h0 | h0
        · left; have := hKsubR.indeg_le v; omega
        · right; have := hKsubR.outdeg_le v; omega
      · rcases (hS.2.2.2.1 v h).2.2.2 with h0 | h0
        · left; have := hKsubCS.indeg_le v; omega
        · right; have := hKsubCS.outdeg_le v; omega
    have hCKs : (G.complement K).IsStableVertex v := by
      refine ⟨by rw [complement_vertexSet]; exact ⟨hvG, e₀, ⟨he₀G, he₀notK⟩, hinc₀⟩, ?_⟩
      obtain ⟨e₁, he₁K, hs₁ | ht₁⟩ := exists_incident_edge_of_connected hKcomp.2.1 hKne hvK
      · right; rw [outdeg_eq_zero_iff]; intro f hfCK hsf
        rw [complement_edgeSet] at hfCK; rw [complement_src] at hsf
        have hf_not_diff : ¬ (f ∈ R.edgeSet ∧ f ∉ S.edgeSet) := by
          rintro ⟨h1, h2⟩
          have hfD : f ∈ (G.edgeSpan (R.edgeSet \ S.edgeSet)).edgeSet := by
            rw [edgeSpan_edgeSet]; exact ⟨hfCK.1, h1, h2⟩
          exact hfCK.2 (hKcomp.2.2 f hfD (Or.inl (by rw [edgeSpan_src, hsf]; exact hvK)))
        have hRout_pos : 0 < R.outdeg v :=
          (R.outdeg_pos_iff v).mpr ⟨e₁, hKE_R he₁K, (hKsubR.2.2 e₁ he₁K).1.symm.trans hs₁⟩
        have hCSout_pos : 0 < (G.complement S).outdeg v :=
          ((G.complement S).outdeg_pos_iff v).mpr
            ⟨e₁, hKsubCS.2.1 he₁K, (hKsubCS.2.2 e₁ he₁K).1.symm.trans hs₁⟩
        by_cases hfR : f ∈ R.edgeSet
        · have hfS : f ∈ S.edgeSet := by by_contra h; exact hf_not_diff ⟨hfR, h⟩
          have hvBS : v ∈ G.boundary S :=
            ⟨by rw [hS.vertexSet_eq_edgeSpan, edgeSpan_vertexSet, Set.inter_eq_right.mpr hS.1.2.1]
                exact ⟨hvG, f, hfS, Or.inl hsf⟩, hKsubCS.1 hvK⟩
          rcases hS.boundary_complementary hvBS with ⟨_, hCSout0⟩ | ⟨hSout0, _⟩
          · omega
          · exact (S.outdeg_eq_zero_iff v).mp hSout0 f hfS ((hS.1.2.2 f hfS).1.trans hsf)
        · have hvBR : v ∈ G.boundary R :=
            ⟨hKV_R hvK, by rw [complement_vertexSet]; exact ⟨hvG, f, ⟨hfCK.1, hfR⟩, Or.inl hsf⟩⟩
          rcases hR.boundary_complementary hvBR with ⟨_, hCRout0⟩ | ⟨hRout0, _⟩
          · exact ((G.complement R).outdeg_eq_zero_iff v).mp hCRout0 f
              (by rw [complement_edgeSet]; exact ⟨hfCK.1, hfR⟩)
              ((complement_src _ _ _).trans hsf)
          · omega
      · left; rw [indeg_eq_zero_iff]; intro f hfCK htf
        rw [complement_edgeSet] at hfCK; rw [complement_tgt] at htf
        have hf_not_diff : ¬ (f ∈ R.edgeSet ∧ f ∉ S.edgeSet) := by
          rintro ⟨h1, h2⟩
          have hfD : f ∈ (G.edgeSpan (R.edgeSet \ S.edgeSet)).edgeSet := by
            rw [edgeSpan_edgeSet]; exact ⟨hfCK.1, h1, h2⟩
          exact hfCK.2 (hKcomp.2.2 f hfD (Or.inr (by rw [edgeSpan_tgt, htf]; exact hvK)))
        have hRin_pos : 0 < R.indeg v :=
          (R.indeg_pos_iff v).mpr ⟨e₁, hKE_R he₁K, (hKsubR.2.2 e₁ he₁K).2.symm.trans ht₁⟩
        have hCSin_pos : 0 < (G.complement S).indeg v :=
          ((G.complement S).indeg_pos_iff v).mpr
            ⟨e₁, hKsubCS.2.1 he₁K, (hKsubCS.2.2 e₁ he₁K).2.symm.trans ht₁⟩
        by_cases hfR : f ∈ R.edgeSet
        · have hfS : f ∈ S.edgeSet := by by_contra h; exact hf_not_diff ⟨hfR, h⟩
          have hvBS : v ∈ G.boundary S :=
            ⟨by rw [hS.vertexSet_eq_edgeSpan, edgeSpan_vertexSet, Set.inter_eq_right.mpr hS.1.2.1]
                exact ⟨hvG, f, hfS, Or.inr htf⟩, hKsubCS.1 hvK⟩
          rcases hS.boundary_complementary hvBS with ⟨hSin0, _⟩ | ⟨_, hCSin0⟩
          · exact (S.indeg_eq_zero_iff v).mp hSin0 f hfS ((hS.1.2.2 f hfS).2.trans htf)
          · omega
        · have hvBR : v ∈ G.boundary R :=
            ⟨hKV_R hvK, by rw [complement_vertexSet]; exact ⟨hvG, f, ⟨hfCK.1, hfR⟩, Or.inr htf⟩⟩
          rcases hR.boundary_complementary hvBR with ⟨hRin0, _⟩ | ⟨_, hCRin0⟩
          · omega
          · exact ((G.complement R).indeg_eq_zero_iff v).mp hCRin0 f
              (by rw [complement_edgeSet]; exact ⟨hfCK.1, hfR⟩)
              ((complement_tgt _ _ _).trans htf)
    exact ⟨hGu, hKs, hCKs⟩
  · intro C hCG hCcyc ⟨e₀, he₀K, he₀C⟩
    have hCR : C.IsSubgraph R := hR.2.2.2.2 C hCG hCcyc ⟨e₀, hKE_R he₀K, he₀C⟩
    have hCnotS : Disjoint C.edgeSet S.edgeSet := Set.disjoint_left.mpr fun e heC heS ↦ by
      have hCS : C.IsSubgraph S := hS.2.2.2.2 C hCG hCcyc ⟨e, heS, heC⟩
      exact Set.disjoint_left.mp hKE_notS he₀K (hCS.2.1 he₀C)
    have hCsubD : C.IsSubgraph (G.edgeSpan (R.edgeSet \ S.edgeSet)) := by
      refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
      · rw [edgeSpan_vertexSet]
        have hout : 0 < C.outdeg v := by rw [(hCcyc.2.2 v hv).1]; exact Nat.zero_lt_one
        obtain ⟨e, heC, hse⟩ := (C.outdeg_pos_iff v).mp hout
        exact ⟨hCG.1 hv, e, ⟨hCG.2.1 heC, hCR.2.1 heC, Set.disjoint_left.mp hCnotS heC⟩,
          Or.inl ((hCG.2.2 e heC).1.symm.trans hse)⟩
      · rw [edgeSpan_edgeSet]; exact ⟨hCG.2.1 he, hCR.2.1 he, Set.disjoint_left.mp hCnotS he⟩
      · rw [edgeSpan_src, edgeSpan_tgt]; exact hCG.2.2 e he
    exact cycle_subset_connectedComponent hKcomp hCsubD hCcyc he₀K he₀C

/-- Every edge `e ∈ E(G)` lies in a unique dynamical module (up to edge-set equality) of `G`
(Section 3.3, L486, cf. [terzo, Lemma 4.10]). -/
theorem exists_unique_dynamicalModule (G : MPDigraph V E) {e : E} (he : e ∈ G.edgeSet) :
    (∃ M : MPDigraph V E, G.IsDynamicalModule M ∧ e ∈ M.edgeSet) ∧
      ∀ M₁ M₂ : MPDigraph V E, G.IsDynamicalModule M₁ → G.IsDynamicalModule M₂ →
        e ∈ M₁.edgeSet → e ∈ M₂.edgeSet → M₁.edgeSet = M₂.edgeSet := by
  classical
  constructor
  · obtain ⟨K₀, hK₀comp, hv₀⟩ := G.exists_connectedComponent (G.src_mem he)
    have heK₀ : e ∈ K₀.edgeSet := hK₀comp.2.2 e he (Or.inl hv₀)
    have hK₀reg : G.IsDynamicalRegion K₀ := by
      refine ⟨hK₀comp.1, hK₀comp.2.1, ⟨e, heK₀⟩, ?_, ?_⟩
      · intro v ⟨hv1, hv2⟩
        rw [complement_vertexSet] at hv2
        obtain ⟨_, f, ⟨hfG, hfnotK⟩, hsf | htf⟩ := hv2
        · exact absurd (hK₀comp.2.2 f hfG (Or.inl (hsf.symm ▸ hv1))) hfnotK
        · exact absurd (hK₀comp.2.2 f hfG (Or.inr (htf.symm ▸ hv1))) hfnotK
      · intro C hCG hCcyc ⟨e₁, he₁K, he₁C⟩
        exact cycle_subset_connectedComponent hK₀comp hCG hCcyc he₁K he₁C
    have hex : ∃ n, ∃ R : MPDigraph V E,
        G.IsDynamicalRegion R ∧ e ∈ R.edgeSet ∧ R.edgeSet.ncard = n :=
      ⟨K₀.edgeSet.ncard, K₀, hK₀reg, heK₀, rfl⟩
    obtain ⟨M, hMreg, heM, hMcard⟩ := Nat.find_spec hex
    refine ⟨M, ⟨hMreg, fun S hSreg hSM ↦ ?_⟩, heM⟩
    by_contra hnot
    by_cases heS : e ∈ S.edgeSet
    · have hlt : S.edgeSet.ncard < M.edgeSet.ncard :=
        Set.ncard_lt_ncard ⟨hSM, hnot⟩ M.edgeSet_finite
      rw [hMcard] at hlt
      exact Nat.find_min hex hlt ⟨S, hSreg, heS, rfl⟩
    · have hvD : G.src e ∈ (G.edgeSpan (M.edgeSet \ S.edgeSet)).vertexSet := by
        rw [edgeSpan_vertexSet]; exact ⟨G.src_mem he, e, ⟨he, heM, heS⟩, Or.inl rfl⟩
      obtain ⟨K, hKcomp, hvK⟩ :=
        (G.edgeSpan (M.edgeSet \ S.edgeSet)).exists_connectedComponent hvD
      have heK : e ∈ K.edgeSet := hKcomp.2.2 e (by rw [edgeSpan_edgeSet]; exact ⟨he, heM, heS⟩)
        (Or.inl (by rw [edgeSpan_src]; exact hvK))
      have hKreg : G.IsDynamicalRegion K := hMreg.sdiff_component hSreg hKcomp ⟨e, heK⟩
      have hKE_sub : K.edgeSet ⊆ M.edgeSet := fun a ha ↦ by
        have h := hKcomp.1.2.1 ha; rw [edgeSpan_edgeSet] at h; exact h.2.1
      obtain ⟨eS, heS'⟩ := hSreg.2.2.1
      have hnot_sub : ¬ M.edgeSet ⊆ K.edgeSet := fun h ↦ by
        have h1 := hKcomp.1.2.1 (h (hSM heS')); rw [edgeSpan_edgeSet] at h1; exact h1.2.2 heS'
      have hlt : K.edgeSet.ncard < M.edgeSet.ncard :=
        Set.ncard_lt_ncard ⟨hKE_sub, hnot_sub⟩ M.edgeSet_finite
      rw [hMcard] at hlt
      exact Nat.find_min hex hlt ⟨K, hKreg, heK, rfl⟩
  · intro M₁ M₂ hM₁ hM₂ he₁ he₂
    have hvI : G.src e ∈ (G.edgeSpan (M₁.edgeSet ∩ M₂.edgeSet)).vertexSet := by
      rw [edgeSpan_vertexSet]; exact ⟨G.src_mem he, e, ⟨he, he₁, he₂⟩, Or.inl rfl⟩
    obtain ⟨K, hKcomp, hvK⟩ :=
      (G.edgeSpan (M₁.edgeSet ∩ M₂.edgeSet)).exists_connectedComponent hvI
    have heK : e ∈ K.edgeSet := hKcomp.2.2 e (by rw [edgeSpan_edgeSet]; exact ⟨he, he₁, he₂⟩)
      (Or.inl (by rw [edgeSpan_src]; exact hvK))
    have hKreg : G.IsDynamicalRegion K := hM₁.1.inter_component hM₂.1 hKcomp ⟨e, heK⟩
    have hK1 : K.edgeSet ⊆ M₁.edgeSet := fun a ha ↦ by
      have h := hKcomp.1.2.1 ha; rw [edgeSpan_edgeSet] at h; exact h.2.1
    have hK2 : K.edgeSet ⊆ M₂.edgeSet := fun a ha ↦ by
      have h := hKcomp.1.2.1 ha; rw [edgeSpan_edgeSet] at h; exact h.2.2
    have h1K := hM₁.2 K hKreg hK1
    have h2K := hM₂.2 K hKreg hK2
    exact Subset.antisymm (h1K.trans hK2) (h2K.trans hK1)

/-- Multipaths split across any partition of `E(G)` into dynamical regions. -/
theorem isMultipathSet_iff_of_dynamical_partition {ι : Type*} {G : MPDigraph V E}
    (R : ι → MPDigraph V E) (hreg : ∀ i, G.IsDynamicalRegion (R i))
    (hdisj : Pairwise (Disjoint on fun i ↦ (R i).edgeSet))
    (hunion : G.edgeSet = ⋃ i, (R i).edgeSet) (I : Set E) :
    G.IsMultipathSet I ↔ I ⊆ G.edgeSet ∧ ∀ i, (R i).IsMultipathSet (I ∩ (R i).edgeSet) := by
  constructor
  · intro hI
    exact ⟨hI.1, fun i ↦ ((hreg i).1.isMultipathSet_iff inter_subset_right).mpr
      (hI.subset inter_subset_left)⟩
  · rintro ⟨hIG, hall⟩
    refine ⟨hIG, ?_, ?_, ?_⟩
    · intro e he; rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src, restrictEdges_tgt]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion ▸ he.1)
      have hne := (hall i).2.1 e (by rw [restrictEdges_edgeSet]; exact ⟨hi, he.2, hi⟩)
      rw [restrictEdges_src, restrictEdges_tgt, ((hreg i).1.2.2 e hi).1,
        ((hreg i).1.2.2 e hi).2] at hne
      exact hne
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ hs₁ hs₂
        rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_src] at hs₁ hs₂
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion ▸ he₁.1)
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hunion ▸ he₂.1)
        by_cases hij : i = j
        · subst hij
          have hv : v ∈ ((R i).restrictEdges (I ∩ (R i).edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]
            have h := (R i).src_mem hi; change (R i).src e₁ ∈ (R i).vertexSet at h
            rwa [((hreg i).1.2.2 e₁ hi).1, hs₁] at h
          exact (outdeg_le_one_iff _ _).mp ((hall i).2.2.1 v hv).1
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨hi, he₁.2, hi⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨hj, he₂.2, hj⟩)
            ((restrictEdges_src _ _ _).trans (((hreg i).1.2.2 e₁ hi).1.trans hs₁))
            ((restrictEdges_src _ _ _).trans (((hreg i).1.2.2 e₂ hj).1.trans hs₂))
        · exfalso
          have he₂not : e₂ ∉ (R i).edgeSet := Set.disjoint_right.mp (hdisj hij) hj
          have hvR : v ∈ (R i).vertexSet := by
            have h := (R i).src_mem hi; change (R i).src e₁ ∈ (R i).vertexSet at h
            rwa [((hreg i).1.2.2 e₁ hi).1, hs₁] at h
          have hvG : v ∈ G.vertexSet := by
            have h := G.src_mem he₂.1; change G.src e₂ ∈ G.vertexSet at h
            rwa [hs₂] at h
          have hvB : v ∈ G.boundary (R i) :=
            ⟨hvR, by rw [complement_vertexSet]; exact ⟨hvG, e₂, ⟨he₂.1, he₂not⟩, Or.inl hs₂⟩⟩
          rcases (hreg i).boundary_complementary hvB with ⟨_, hCout0⟩ | ⟨hRout0, _⟩
          · exact ((G.complement (R i)).outdeg_eq_zero_iff v).mp hCout0 e₂
              (by rw [complement_edgeSet]; exact ⟨he₂.1, he₂not⟩)
              ((complement_src _ _ _).trans hs₂)
          · exact ((R i).outdeg_eq_zero_iff v).mp hRout0 e₁ hi
              (((hreg i).1.2.2 e₁ hi).1.trans hs₁)
      · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ ht₁ ht₂
        rw [restrictEdges_edgeSet] at he₁ he₂; rw [restrictEdges_tgt] at ht₁ ht₂
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion ▸ he₁.1)
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hunion ▸ he₂.1)
        by_cases hij : i = j
        · subst hij
          have hv : v ∈ ((R i).restrictEdges (I ∩ (R i).edgeSet)).vertexSet := by
            rw [restrictEdges_vertexSet]
            have h := (R i).tgt_mem hi; change (R i).tgt e₁ ∈ (R i).vertexSet at h
            rwa [((hreg i).1.2.2 e₁ hi).2, ht₁] at h
          exact (indeg_le_one_iff _ _).mp ((hall i).2.2.1 v hv).2
            e₁ (by rw [restrictEdges_edgeSet]; exact ⟨hi, he₁.2, hi⟩)
            e₂ (by rw [restrictEdges_edgeSet]; exact ⟨hj, he₂.2, hj⟩)
            ((restrictEdges_tgt _ _ _).trans (((hreg i).1.2.2 e₁ hi).2.trans ht₁))
            ((restrictEdges_tgt _ _ _).trans (((hreg i).1.2.2 e₂ hj).2.trans ht₂))
        · exfalso
          have he₂not : e₂ ∉ (R i).edgeSet := Set.disjoint_right.mp (hdisj hij) hj
          have hvR : v ∈ (R i).vertexSet := by
            have h := (R i).tgt_mem hi; change (R i).tgt e₁ ∈ (R i).vertexSet at h
            rwa [((hreg i).1.2.2 e₁ hi).2, ht₁] at h
          have hvG : v ∈ G.vertexSet := by
            have h := G.tgt_mem he₂.1; change G.tgt e₂ ∈ G.vertexSet at h
            rwa [ht₂] at h
          have hvB : v ∈ G.boundary (R i) :=
            ⟨hvR, by rw [complement_vertexSet]; exact ⟨hvG, e₂, ⟨he₂.1, he₂not⟩, Or.inr ht₂⟩⟩
          rcases (hreg i).boundary_complementary hvB with ⟨hRin0, _⟩ | ⟨_, hCin0⟩
          · exact ((R i).indeg_eq_zero_iff v).mp hRin0 e₁ hi
              (((hreg i).1.2.2 e₁ hi).2.trans ht₁)
          · exact ((G.complement (R i)).indeg_eq_zero_iff v).mp hCin0 e₂
              (by rw [complement_edgeSet]; exact ⟨he₂.1, he₂not⟩)
              ((complement_tgt _ _ _).trans ht₂)
    · intro C hC hCcyc
      obtain ⟨e₀, he₀⟩ := hCcyc.edgeSet_nonempty
      have he₀R := hC.2.1 he₀; rw [restrictEdges_edgeSet] at he₀R
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion ▸ he₀R.1)
      have hCR : C.IsSubgraph (R i) :=
        (hreg i).2.2.2.2 C (hC.trans (G.restrictEdges_isSpanningSubgraph I).1) hCcyc ⟨e₀, hi, he₀⟩
      have hCR' : C.IsSubgraph ((R i).restrictEdges (I ∩ (R i).edgeSet)) :=
        ⟨by rw [restrictEdges_vertexSet]; exact hCR.1, fun e he ↦ by
          have heR := hC.2.1 he; rw [restrictEdges_edgeSet] at heR ⊢
          exact ⟨hCR.2.1 he, heR.2, hCR.2.1 he⟩,
          fun e he ↦ by rw [restrictEdges_src, restrictEdges_tgt]; exact hCR.2.2 e he⟩
      exact (hall i).2.2.2 C hCR' hCcyc

/-- Theorem `thm:modules`: if `R₁, ..., R_k` are dynamical regions (in particular, the dynamical
modules) partitioning `E(G)`, then the path poset `P(G)` is order-isomorphic to the product
`∏ i, P(R_i)`. -/
def thm_modules {ι : Type*} {G : MPDigraph V E}
    (R : ι → MPDigraph V E) (hreg : ∀ i, G.IsDynamicalRegion (R i))
    (hdisj : Pairwise (Disjoint on fun i ↦ (R i).edgeSet))
    (hunion : G.edgeSet = ⋃ i, (R i).edgeSet) :
    G.PathPoset ≃o ∀ i, (R i).PathPoset := by
  have hiff := isMultipathSet_iff_of_dynamical_partition R hreg hdisj hunion
  refine
    { toFun := fun I i ↦ ⟨I.1 ∩ (R i).edgeSet, ((hiff I.1).mp I.2).2 i⟩
      invFun := fun f ↦ ⟨⋃ i, (f i).1, (hiff _).mpr ⟨?_, fun i ↦ ?_⟩⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · rw [hunion]; exact Set.iUnion_mono fun i ↦ (f i).2.1
  · have heq : (⋃ j, (f j).1) ∩ (R i).edgeSet = (f i).1 := by
      ext e; simp only [mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨⟨j, hj⟩, hi⟩
        have hij : j = i := by
          by_contra hne; exact Set.disjoint_left.mp (hdisj hne) ((f j).2.1 hj) hi
        rwa [hij] at hj
      · intro hi; exact ⟨⟨i, hi⟩, (f i).2.1 hi⟩
    rw [heq]; exact (f i).2
  · intro ⟨I, hI⟩
    apply Subtype.ext
    ext e; simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨_, he, _⟩; exact he
    · intro he; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion ▸ hI.1 he); exact ⟨i, he, hi⟩
  · intro f
    funext i; apply Subtype.ext
    ext e; simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨j, hj⟩, hi⟩
      have hij : j = i := by
        by_contra hne; exact Set.disjoint_left.mp (hdisj hne) ((f j).2.1 hj) hi
      rwa [hij] at hj
    · intro hi; exact ⟨⟨i, hi⟩, (f i).2.1 hi⟩
  · intro ⟨I, hI⟩ ⟨J, hJ⟩
    change (∀ i, I ∩ (R i).edgeSet ⊆ J ∩ (R i).edgeSet) ↔ I ⊆ J
    constructor
    · intro h e he
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion ▸ hI.1 he)
      exact (h i ⟨he, hi⟩).1
    · intro h i e ⟨he, hi⟩; exact ⟨h he, hi⟩

/-- Corollary `thm:modulesmatroid`: if `G` is an MP-digraph and `R_i` are dynamical regions
(in particular, its dynamical modules) partitioning `E(G)`, then `M_G = ⨁_i M_{R_i}`. -/
theorem thm_modulesmatroid {ι : Type*} {G : MPDigraph V E} (hG : G.IsMPDigraph)
    (R : ι → MPDigraph V E) (hreg : ∀ i, G.IsDynamicalRegion (R i))
    (hdisj : Pairwise (Disjoint on fun i ↦ (R i).edgeSet))
    (hunion : G.edgeSet = ⋃ i, (R i).edgeSet) :
    ∃ (hR : ∀ i, (R i).IsMPDigraph)
      (hEdisj : Pairwise (Disjoint on fun i ↦ ((R i).multipathMatroid (hR i)).E)),
      G.multipathMatroid hG =
        Matroid.disjointSigma (fun i ↦ (R i).multipathMatroid (hR i)) hEdisj := by
  have hR : ∀ i, (R i).IsMPDigraph := fun i ↦
    (thm_boom (R i)).mp (rmk_circ (hreg i).1 ((thm_boom G).mpr hG))
  have hEdisj : Pairwise (Disjoint on fun i ↦ ((R i).multipathMatroid (hR i)).E) := by
    intro i j hij
    change Disjoint ((R i).multipathMatroid (hR i)).E ((R j).multipathMatroid (hR j)).E
    rw [multipathMatroid_ground, multipathMatroid_ground]; exact hdisj hij
  refine ⟨hR, hEdisj, Matroid.ext_indep ?_ fun I _ ↦ ?_⟩
  · simp [hunion]
  · rw [multipathMatroid_indep_iff, Matroid.disjointSigma_indep_iff]
    simp only [multipathMatroid_ground, multipathMatroid_indep_iff]
    rw [isMultipathSet_iff_of_dynamical_partition R hreg hdisj hunion, hunion]
    tauto

end MPDigraph

end Papers.arxiv_2409_14528
