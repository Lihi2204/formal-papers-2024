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

public import Papers.arxiv_2409_14528.ExamplesAndCircuits

/-!
# Edge Reversal, Loopless Reduction (`rmk:looped`), and Lemma `lem:C2`

This module establishes the structural prerequisites for the classification of multipath matroids:
- Reversal invariance (`reverse_isMultipathSet_iff`, `reverse_isMultipathMatroid_iff`,
  `reverse_isMPDigraph_iff`);
- Remark `rmk:looped` (loopless reduction `M_G = M_{\widetilde{G}} ⊕ loopyOn L`);
- Edge-pair characterizations of linear sinks and linear sources (`isLinearSink_edgeSpan_iff`,
  `isLinearSource_edgeSpan_iff`);
- Lemma `lem:C2` (union of a linear sink/source and a unique coherent cycle).

All declarations live strictly inside `namespace Papers.«arxiv-2409.14528»`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid
open scoped Graph Matroid

namespace MPDigraph

variable {V E : Type*}

/-! ### 1. Reversal Invariance and Loopless Reduction (`rmk:looped`) -/

theorem reverse_outEdges (G : MPDigraph V E) (v : V) :
    G.reverse.outEdges v = G.inEdges v := by
  ext e; simp [mem_outEdges, mem_inEdges]

theorem reverse_inEdges (G : MPDigraph V E) (v : V) :
    G.reverse.inEdges v = G.outEdges v := by
  ext e; simp [mem_outEdges, mem_inEdges]

theorem reverse_outdeg (G : MPDigraph V E) (v : V) : G.reverse.outdeg v = G.indeg v := by
  rw [outdeg_def, indeg_def, reverse_outEdges]

theorem reverse_indeg (G : MPDigraph V E) (v : V) : G.reverse.indeg v = G.outdeg v := by
  rw [indeg_def, outdeg_def, reverse_inEdges]

theorem reverse_toGraph (G : MPDigraph V E) : G.reverse.toGraph = G.toGraph := by
  ext v : 1
  · simp [toGraph_vertexSet]
  · simp only [toGraph_isLink, reverse_edgeSet, reverse_src, reverse_tgt]
    constructor <;> rintro ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨he, by tauto⟩

theorem reverse_isSubgraph_iff {H G : MPDigraph V E} :
    H.reverse.IsSubgraph G.reverse ↔ H.IsSubgraph G := by
  constructor
  · rintro ⟨hV, hE, hst⟩
    rw [reverse_vertexSet, reverse_vertexSet] at hV
    rw [reverse_edgeSet, reverse_edgeSet] at hE
    refine ⟨hV, hE, fun e he ↦ ?_⟩
    have h1 := hst e (by rw [reverse_edgeSet]; exact he)
    rw [reverse_src, reverse_src, reverse_tgt, reverse_tgt] at h1
    exact ⟨h1.2, h1.1⟩
  · rintro ⟨hV, hE, hst⟩
    refine ⟨by rw [reverse_vertexSet, reverse_vertexSet]; exact hV,
      by rw [reverse_edgeSet, reverse_edgeSet]; exact hE, fun e he ↦ ?_⟩
    rw [reverse_edgeSet] at he
    rw [reverse_src, reverse_src, reverse_tgt, reverse_tgt]
    exact ⟨(hst e he).2, (hst e he).1⟩

theorem reverse_connected_iff {G : MPDigraph V E} :
    G.reverse.Connected ↔ G.Connected := by
  change G.reverse.toGraph.Connected ↔ G.toGraph.Connected
  rw [reverse_toGraph]

theorem reverse_isCoherentCycleGraph_iff {C : MPDigraph V E} :
    C.reverse.IsCoherentCycleGraph ↔ C.IsCoherentCycleGraph := by
  constructor
  · rintro ⟨hne, hconn, hdeg⟩
    rw [reverse_vertexSet] at hne
    refine ⟨hne, reverse_connected_iff.mp hconn, fun v hv ↦ ?_⟩
    have h1 := hdeg v (by rw [reverse_vertexSet]; exact hv)
    rw [reverse_outdeg, reverse_indeg] at h1; exact ⟨h1.2, h1.1⟩
  · rintro ⟨hne, hconn, hdeg⟩
    refine ⟨by rw [reverse_vertexSet]; exact hne, reverse_connected_iff.mpr hconn,
      fun v hv ↦ ?_⟩
    rw [reverse_vertexSet] at hv
    rw [reverse_outdeg, reverse_indeg]; exact ⟨(hdeg v hv).2, (hdeg v hv).1⟩

theorem reverse_loopless_iff {H : MPDigraph V E} :
    H.reverse.Loopless ↔ H.Loopless := by
  constructor
  · intro h e he hst
    exact h e (by rw [reverse_edgeSet]; exact he) (by rw [reverse_src, reverse_tgt]; exact hst.symm)
  · intro h e he hst
    rw [reverse_edgeSet] at he; rw [reverse_src, reverse_tgt] at hst
    exact h e he hst.symm

theorem reverse_isMultipathGraph_iff (H : MPDigraph V E) :
    H.reverse.IsMultipathGraph ↔ H.IsMultipathGraph := by
  constructor
  · rintro ⟨hloop, hdeg, hcyc⟩
    refine ⟨reverse_loopless_iff.mp hloop, fun v hv ↦ ?_, fun C hC hCcyc ↦ ?_⟩
    · have h1 := hdeg v (by rw [reverse_vertexSet]; exact hv)
      rw [reverse_outdeg, reverse_indeg] at h1; exact ⟨h1.2, h1.1⟩
    · exact hcyc C.reverse (reverse_isSubgraph_iff.mpr hC)
        (reverse_isCoherentCycleGraph_iff.mpr hCcyc)
  · rintro ⟨hloop, hdeg, hcyc⟩
    refine ⟨reverse_loopless_iff.mpr hloop, fun v hv ↦ ?_, fun C hC hCcyc ↦ ?_⟩
    · rw [reverse_vertexSet] at hv
      rw [reverse_outdeg, reverse_indeg]; exact ⟨(hdeg v hv).2, (hdeg v hv).1⟩
    · have hC' : C.reverse.IsSubgraph H := by
        rw [← reverse_reverse H]; exact reverse_isSubgraph_iff.mpr hC
      exact hcyc C.reverse hC' (reverse_isCoherentCycleGraph_iff.mpr hCcyc)

theorem reverse_restrictEdges (G : MPDigraph V E) (I : Set E) :
    G.reverse.restrictEdges I = (G.restrictEdges I).reverse := by
  apply MPDigraph.ext
  · cases hm : (G.reverse.restrictEdges I).toMultigraph with
    | mk s t =>
      have hs : s = (G.restrictEdges I).reverse.src := funext fun e ↦
        (congrArg (fun m ↦ m.src e) hm.symm).trans (by simp)
      have ht : t = (G.restrictEdges I).reverse.tgt := funext fun e ↦
        (congrArg (fun m ↦ m.tgt e) hm.symm).trans (by simp)
      rw [hs, ht]
  · simp
  · simp

/-- Multipaths are invariant under reversing all edges of `G`. -/
theorem reverse_isMultipathSet_iff (G : MPDigraph V E) (I : Set E) :
    G.reverse.IsMultipathSet I ↔ G.IsMultipathSet I := by
  rw [isMultipathSet_def, isMultipathSet_def, reverse_edgeSet, reverse_restrictEdges,
    reverse_isMultipathGraph_iff]

/-- `G` admits a multipath matroid iff `G.reverse` does (with the exact same matroid). -/
theorem reverse_isMultipathMatroid_iff (G : MPDigraph V E) :
    G.reverse.IsMultipathMatroid ↔ G.IsMultipathMatroid := by
  constructor <;> rintro ⟨M, hME, hMI⟩ <;> refine ⟨M, ?_, fun I ↦ ?_⟩
  · rwa [reverse_edgeSet] at hME
  · rw [hMI, reverse_isMultipathSet_iff]
  · rw [reverse_edgeSet]; exact hME
  · rw [hMI, reverse_isMultipathSet_iff]

theorem reverse_delLoops (G : MPDigraph V E) : G.reverse.delLoops = G.delLoops.reverse := by
  apply MPDigraph.ext
  · cases hm : G.reverse.delLoops.toMultigraph with
    | mk s t =>
      have hs : s = G.delLoops.reverse.src := funext fun e ↦
        (congrArg (fun m ↦ m.src e) hm.symm).trans (by simp)
      have ht : t = G.delLoops.reverse.tgt := funext fun e ↦
        (congrArg (fun m ↦ m.tgt e) hm.symm).trans (by simp)
      rw [hs, ht]
  · simp
  · ext e; simp [ne_comm]

theorem reverse_satisfiesMP1_iff (G : MPDigraph V E) :
    G.reverse.SatisfiesMP1 ↔ G.SatisfiesMP1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [reverse_reverse] at h3 h4; exact ⟨h3, h4, h1, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3, h4, by rwa [reverse_reverse], by rwa [reverse_reverse]⟩

theorem reverse_isConnectedComponentOf_iff {H G : MPDigraph V E} :
    H.reverse.IsConnectedComponentOf G.reverse ↔ H.IsConnectedComponentOf G := by
  constructor
  · rintro ⟨hsub, hconn, hcl⟩
    refine ⟨reverse_isSubgraph_iff.mp hsub, reverse_connected_iff.mp hconn,
      fun e he hinc ↦ ?_⟩
    have h1 := hcl e (by rw [reverse_edgeSet]; exact he) (by
      rw [reverse_src, reverse_tgt, reverse_vertexSet]; exact hinc.symm)
    rwa [reverse_edgeSet] at h1
  · rintro ⟨hsub, hconn, hcl⟩
    refine ⟨reverse_isSubgraph_iff.mpr hsub, reverse_connected_iff.mpr hconn,
      fun e he hinc ↦ ?_⟩
    rw [reverse_edgeSet] at he ⊢
    rw [reverse_src, reverse_tgt, reverse_vertexSet] at hinc
    exact hcl e he hinc.symm

theorem reverse_satisfiesMP2Literal_iff (G : MPDigraph V E) :
    G.reverse.SatisfiesMP2Literal ↔ G.SatisfiesMP2Literal := by
  constructor
  · intro h C hC hCcyc
    have h1 := h C.reverse (reverse_isSubgraph_iff.mpr hC)
      ⟨reverse_loopless_iff.mpr hCcyc.1, reverse_isCoherentCycleGraph_iff.mpr hCcyc.2⟩
    exact reverse_isConnectedComponentOf_iff.mp h1
  · intro h C hC hCcyc
    have h1 : C.reverse.IsSubgraph G := by
      rw [← reverse_reverse G]; exact reverse_isSubgraph_iff.mpr hC
    have h2 : C.reverse.IsNonloopCycleGraph :=
      ⟨reverse_loopless_iff.mpr hCcyc.1, reverse_isCoherentCycleGraph_iff.mpr hCcyc.2⟩
    have h3 := h C.reverse h1 h2
    rw [← reverse_isConnectedComponentOf_iff, reverse_reverse] at h3
    exact h3

theorem reverse_satisfiesMP2_iff (G : MPDigraph V E) :
    G.reverse.SatisfiesMP2 ↔ G.SatisfiesMP2 := by
  change G.reverse.delLoops.SatisfiesMP2Literal ↔ G.delLoops.SatisfiesMP2Literal
  rw [reverse_delLoops, reverse_satisfiesMP2Literal_iff]

theorem reverse_isMPDigraph_iff (G : MPDigraph V E) :
    G.reverse.IsMPDigraph ↔ G.IsMPDigraph := by
  rw [isMPDigraph_def, isMPDigraph_def, reverse_satisfiesMP1_iff, reverse_satisfiesMP2_iff]

/-- Remark `rmk:looped` (part 1): deleting all loops preserves the set of multipaths. -/
theorem delLoops_isMultipathSet_iff (G : MPDigraph V E) (I : Set E) :
    G.delLoops.IsMultipathSet I ↔ G.IsMultipathSet I := by
  have hsub : G.delLoops.IsSubgraph G :=
    ⟨by simp, by intro e he; rw [delLoops_edgeSet] at he; exact he.1, fun _ _ ↦ ⟨by simp, by simp⟩⟩
  constructor
  · intro hI
    exact (hsub.isMultipathSet_iff hI.1).mp hI
  · intro hI
    have hIsub : I ⊆ G.delLoops.edgeSet := by
      intro e he
      rw [delLoops_edgeSet]
      refine ⟨hI.1 he, ?_⟩
      have heR : e ∈ (G.restrictEdges I).edgeSet := by
        rw [restrictEdges_edgeSet]; exact ⟨hI.1 he, he⟩
      simpa using hI.2.1 e heR
    exact (hsub.isMultipathSet_iff hIsub).mpr hI

/-- Remark `rmk:looped` (part 2): `M_G` is a matroid iff `M_{\widetilde{G}}` is a matroid. -/
theorem rmk_looped_iff (G : MPDigraph V E) :
    G.IsMultipathMatroid ↔ G.delLoops.IsMultipathMatroid := by
  constructor
  · rintro ⟨M, hME, hMI⟩
    refine ⟨M ↾ G.delLoops.edgeSet, by simp, fun I ↦ ?_⟩
    rw [Matroid.restrict_indep_iff, hMI, delLoops_isMultipathSet_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ((delLoops_isMultipathSet_iff G I).mpr h).1⟩⟩
  · rintro ⟨M₀, hM₀E, hM₀I⟩
    let L : Set E := {e ∈ G.edgeSet | G.src e = G.tgt e}
    have hdisj : Disjoint M₀.E (Matroid.loopyOn L).E := by
      rw [hM₀E, Matroid.loopyOn_ground, Set.disjoint_left]
      intro e he₁ he₂
      rw [delLoops_edgeSet] at he₁
      exact he₁.2 he₂.2
    refine ⟨M₀.disjointSum (Matroid.loopyOn L) hdisj, ?_, fun I ↦ ?_⟩
    · rw [Matroid.disjointSum_ground_eq, hM₀E, Matroid.loopyOn_ground, delLoops_edgeSet]
      ext e; simp only [mem_union, mem_ofPred_eq, L]
      by_cases hst : G.src e = G.tgt e <;> tauto
    · rw [Matroid.disjointSum_indep_iff, hM₀E, Matroid.loopyOn_ground, Matroid.loopyOn_indep_iff,
        hM₀I, delLoops_isMultipathSet_iff]
      constructor
      · rintro ⟨h1, h2, hsub⟩
        have hIeq : I ∩ G.delLoops.edgeSet = I := by
          ext e; simp only [mem_inter_iff, and_iff_left_iff_imp]
          intro he
          rcases hsub he with h | h
          · exact h
          · exact absurd (Set.mem_inter he h) (h2.symm ▸ Set.notMem_empty e)
        rwa [hIeq] at h1
      · intro hI
        have hIsub : I ⊆ G.delLoops.edgeSet := ((delLoops_isMultipathSet_iff G I).mpr hI).1
        refine ⟨by rwa [Set.inter_eq_left.mpr hIsub], ?_, hIsub.trans subset_union_left⟩
        ext e; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro he hL
        have h1 := hIsub he; rw [delLoops_edgeSet] at h1
        exact h1.2 hL.2

/-- Remark `rmk:looped` (direct sum identity): given `M_G` and `M_{\widetilde{G}}`,
`M_G = M_{\widetilde{G}} ⊕ loopyOn L` where `L` is the set of loops of `G`. -/
theorem rmk_looped_directSum {G : MPDigraph V E} {M M₀ : Matroid E}
    (hME : M.E = G.edgeSet) (hMI : ∀ I, M.Indep I ↔ G.IsMultipathSet I)
    (hM₀E : M₀.E = G.delLoops.edgeSet) (hM₀I : ∀ I, M₀.Indep I ↔ G.delLoops.IsMultipathSet I) :
    ∃ (hdisj : Disjoint M₀.E (Matroid.loopyOn {e ∈ G.edgeSet | G.src e = G.tgt e}).E),
      M = M₀.disjointSum (Matroid.loopyOn {e ∈ G.edgeSet | G.src e = G.tgt e}) hdisj := by
  let L : Set E := {e ∈ G.edgeSet | G.src e = G.tgt e}
  have hdisj : Disjoint M₀.E (Matroid.loopyOn L).E := by
    rw [hM₀E, Matroid.loopyOn_ground, Set.disjoint_left]
    intro e he₁ he₂; rw [delLoops_edgeSet] at he₁; exact he₁.2 he₂.2
  refine ⟨hdisj, Matroid.ext_indep ?_ fun I _ ↦ ?_⟩
  · rw [hME, Matroid.disjointSum_ground_eq, hM₀E, Matroid.loopyOn_ground, delLoops_edgeSet]
    ext e; simp only [mem_union, mem_ofPred_eq]
    by_cases hst : G.src e = G.tgt e <;> tauto
  · rw [hMI, Matroid.disjointSum_indep_iff, hM₀E, Matroid.loopyOn_ground, Matroid.loopyOn_indep_iff,
      hM₀I, delLoops_isMultipathSet_iff]
    constructor
    · intro hI
      have hIsub : I ⊆ G.delLoops.edgeSet := ((delLoops_isMultipathSet_iff G I).mpr hI).1
      refine ⟨by rwa [Set.inter_eq_left.mpr hIsub], ?_, hIsub.trans subset_union_left⟩
      ext e; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro he hL; have h1 := hIsub he; rw [delLoops_edgeSet] at h1; exact h1.2 hL.2
    · rintro ⟨h1, h2, hsub⟩
      have hIeq : I ∩ G.delLoops.edgeSet = I := by
        ext e; simp only [mem_inter_iff, and_iff_left_iff_imp]
        intro he
        rcases hsub he with h | h
        · exact h
        · exact absurd (Set.mem_inter he h) (h2.symm ▸ Set.notMem_empty e)
      rwa [hIeq] at h1

/-! ### 2. Structural Helpers for Linear Sinks/Sources and Coherent Cycles -/

/-- A linear sink edge set `A ⊆ G.edgeSet` consists of two distinct edges sharing a target. -/
theorem isLinearSink_edgeSpan_iff {G : MPDigraph V E} {A : Set E} (hAG : A ⊆ G.edgeSet) :
    (G.edgeSpan A).IsLinearSink ↔
      ∃ a₁ a₂ : E, a₁ ≠ a₂ ∧ A = {a₁, a₂} ∧ G.tgt a₁ = G.tgt a₂ ∧
        G.src a₁ ≠ G.tgt a₁ ∧ G.src a₂ ≠ G.tgt a₂ := by
  have hE : (G.edgeSpan A).edgeSet = A := by rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hAG]
  constructor
  · rintro ⟨⟨hloop, v, _, _, _, hall⟩, hcard⟩
    rw [hE] at hcard
    obtain ⟨a₁, a₂, hne, hA⟩ := Set.ncard_eq_two.mp hcard
    have h1 : a₁ ∈ (G.edgeSpan A).edgeSet := hE.symm ▸ hA.symm ▸ Or.inl rfl
    have h2 : a₂ ∈ (G.edgeSpan A).edgeSet := hE.symm ▸ hA.symm ▸ Or.inr rfl
    have ht : G.tgt a₁ = G.tgt a₂ := by
      have h := (hall a₁ h1).trans (hall a₂ h2).symm
      rwa [edgeSpan_tgt, edgeSpan_tgt] at h
    exact ⟨a₁, a₂, hne, hA, ht, by simpa using hloop a₁ h1, by simpa using hloop a₂ h2⟩
  · rintro ⟨a₁, a₂, hne, rfl, ht, hl1, hl2⟩
    have hvmem : G.tgt a₁ ∈ (G.edgeSpan {a₁, a₂}).vertexSet := by
      rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr hAG]
      exact ⟨G.tgt_mem (hAG (Or.inl rfl)), a₁, Or.inl rfl, Or.inr rfl⟩
    refine ⟨⟨?_, G.tgt a₁, hvmem, ?_, ?_, ?_⟩, ?_⟩
    · intro e he; rw [hE] at he; rcases he with rfl | rfl <;> simpa using ‹_›
    · refine ⟨hvmem, fun e he _ ↦ ?_⟩
      rw [hE] at he; rcases he with rfl | rfl
      · exact ⟨edgeSpan_tgt _ _ _, by simpa using hl1⟩
      · exact ⟨(edgeSpan_tgt _ _ _).trans ht.symm, by simpa using hl2⟩
    · intro w hw hws
      rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr hAG] at hw
      obtain ⟨_, e, he, hsw | htw⟩ := hw
      · have h1 := (hws.2 e (hE.symm ▸ he) (Or.inl ((edgeSpan_src _ _ _).trans hsw))).1
        have h2 := (hws.2 e (hE.symm ▸ he) (Or.inl ((edgeSpan_src _ _ _).trans hsw))).2
        rw [edgeSpan_tgt] at h1 h2; rw [edgeSpan_src] at h2
        exact absurd (hsw.trans h1.symm) h2
      · rcases he with rfl | rfl
        · exact htw.symm
        · exact htw.symm.trans ht.symm
    · intro e he; rw [hE] at he; rcases he with rfl | rfl
      · exact edgeSpan_tgt _ _ _
      · exact (edgeSpan_tgt _ _ _).trans ht.symm
    · rw [hE, Set.ncard_pair hne]

/-- A linear source edge set `A ⊆ G.edgeSet` consists of two distinct edges sharing a source. -/
theorem isLinearSource_edgeSpan_iff {G : MPDigraph V E} {A : Set E} (hAG : A ⊆ G.edgeSet) :
    (G.edgeSpan A).IsLinearSource ↔
      ∃ a₁ a₂ : E, a₁ ≠ a₂ ∧ A = {a₁, a₂} ∧ G.src a₁ = G.src a₂ ∧
        G.src a₁ ≠ G.tgt a₁ ∧ G.src a₂ ≠ G.tgt a₂ := by
  have hE : (G.edgeSpan A).edgeSet = A := by rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hAG]
  constructor
  · rintro ⟨⟨hloop, v, _, _, _, hall⟩, hcard⟩
    rw [hE] at hcard
    obtain ⟨a₁, a₂, hne, hA⟩ := Set.ncard_eq_two.mp hcard
    have h1 : a₁ ∈ (G.edgeSpan A).edgeSet := hE.symm ▸ hA.symm ▸ Or.inl rfl
    have h2 : a₂ ∈ (G.edgeSpan A).edgeSet := hE.symm ▸ hA.symm ▸ Or.inr rfl
    have hs : G.src a₁ = G.src a₂ := by
      have h := (hall a₁ h1).trans (hall a₂ h2).symm
      rwa [edgeSpan_src, edgeSpan_src] at h
    exact ⟨a₁, a₂, hne, hA, hs, by simpa using hloop a₁ h1, by simpa using hloop a₂ h2⟩
  · rintro ⟨a₁, a₂, hne, rfl, hs, hl1, hl2⟩
    have hvmem : G.src a₁ ∈ (G.edgeSpan {a₁, a₂}).vertexSet := by
      rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr hAG]
      exact ⟨G.src_mem (hAG (Or.inl rfl)), a₁, Or.inl rfl, Or.inl rfl⟩
    refine ⟨⟨?_, G.src a₁, hvmem, ?_, ?_, ?_⟩, ?_⟩
    · intro e he; rw [hE] at he; rcases he with rfl | rfl <;> simpa using ‹_›
    · refine ⟨hvmem, fun e he _ ↦ ?_⟩
      rw [hE] at he; rcases he with rfl | rfl
      · exact ⟨edgeSpan_src _ _ _, by simpa using hl1⟩
      · exact ⟨(edgeSpan_src _ _ _).trans hs.symm, by simpa using hl2⟩
    · intro w hw hws
      rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr hAG] at hw
      obtain ⟨_, e, he, hsw | htw⟩ := hw
      · rcases he with rfl | rfl
        · exact hsw.symm
        · exact hsw.symm.trans hs.symm
      · have h1 := (hws.2 e (hE.symm ▸ he) (Or.inr ((edgeSpan_tgt _ _ _).trans htw))).1
        have h2 := (hws.2 e (hE.symm ▸ he) (Or.inr ((edgeSpan_tgt _ _ _).trans htw))).2
        rw [edgeSpan_src] at h1 h2; rw [edgeSpan_tgt] at h2
        exact absurd (h1.trans htw.symm) h2
    · intro e he; rw [hE] at he; rcases he with rfl | rfl
      · exact edgeSpan_src _ _ _
      · exact (edgeSpan_src _ _ _).trans hs.symm
    · rw [hE, Set.ncard_pair hne]

/-- Adding any chord `f = (w, u) ∉ B` whose endpoints lie in a coherently oriented cycle
`edgeSpan B` creates a second coherently oriented cycle containing `f`. -/
private lemma exists_cycle_containing_chord {G : MPDigraph V E} {B : Set E} (hBG : B ⊆ G.edgeSet)
    (hB : (G.edgeSpan B).IsCoherentCycleGraph) {f : E} (hfG : f ∈ G.edgeSet) (hfB : f ∉ B)
    (hsf : G.src f ∈ (G.edgeSpan B).vertexSet) (htf : G.tgt f ∈ (G.edgeSpan B).vertexSet) :
    ∃ C' : MPDigraph V E, C'.IsSubgraph (G.restrictEdges (insert f B)) ∧
      C'.IsCoherentCycleGraph ∧ f ∈ C'.edgeSet := by
  classical
  set C := G.edgeSpan B
  have hCE : C.edgeSet = B := by simp [C, Set.inter_eq_right.mpr hBG]
  have hnext : ∀ v ∈ C.vertexSet, ∃ e ∈ B, G.src e = v ∧ G.tgt e ∈ C.vertexSet := by
    intro v hv
    have hout : 0 < C.outdeg v := by rw [(hB.2.2 v hv).1]; exact Nat.zero_lt_one
    obtain ⟨e, he, hs⟩ := (C.outdeg_pos_iff v).mp hout
    exact ⟨e, hCE ▸ he, (edgeSpan_src _ _ _).symm.trans hs,
      (edgeSpan_tgt _ _ _).symm ▸ C.tgt_mem he⟩
  let stepV : {v // v ∈ C.vertexSet} → {v // v ∈ C.vertexSet} := fun x ↦
    let h := hnext x.1 x.2
    ⟨G.tgt h.choose, h.choose_spec.2.2⟩
  let stepE : {v // v ∈ C.vertexSet} → E := fun x ↦ (hnext x.1 x.2).choose
  have hstepE_mem : ∀ x, stepE x ∈ B := fun x ↦ (hnext x.1 x.2).choose_spec.1
  have hstepE_src : ∀ x, G.src (stepE x) = x.1 := fun x ↦ (hnext x.1 x.2).choose_spec.2.1
  have hstepE_tgt : ∀ x, G.tgt (stepE x) = (stepV x).1 := fun _ ↦ rfl
  let seqV : ℕ → {v // v ∈ C.vertexSet} := fun n ↦ stepV^[n] ⟨G.tgt f, htf⟩
  have hstepV_inj : Function.Injective stepV := by
    intro x y hxy
    have ht : C.tgt (stepE x) = C.tgt (stepE y) := by
      rw [edgeSpan_tgt, edgeSpan_tgt, hstepE_tgt, hstepE_tgt]; exact congrArg Subtype.val hxy
    have hle : C.indeg (C.tgt (stepE x)) ≤ 1 := by
      rw [(hB.2.2 _ (C.tgt_mem (hCE.symm ▸ hstepE_mem x))).2]
    have heeq : stepE x = stepE y := (C.indeg_le_one_iff _).mp hle
      (stepE x) (hCE.symm ▸ hstepE_mem x) (stepE y) (hCE.symm ▸ hstepE_mem y) rfl ht.symm
    exact Subtype.ext ((hstepE_src x).symm.trans ((congrArg G.src heeq).trans (hstepE_src y)))
  have hreach : ∃ k, (seqV k).1 = G.src f := by
    have : Finite {v // v ∈ C.vertexSet} := C.vertexSet_finite.to_subtype
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seqV
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hp_pos : 0 < j - i := by omega
    have hp_eq : seqV (j - i) = seqV 0 := by
      have hiter : stepV^[i] (seqV (j - i)) = stepV^[i] (seqV 0) := by
        simp only [seqV, ← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, Nat.add_zero]
        exact heq.symm
      exact (Function.Injective.iterate hstepV_inj i) hiter
    set p := j - i
    let Vs : Set V := {v | ∃ k < p, (seqV k).1 = v}
    let Es : Set E := {e | ∃ k < p, stepE (seqV k) = e}
    have hVs_sub : Vs ⊆ C.vertexSet := by rintro v ⟨k, _, rfl⟩; exact (seqV k).2
    have hEs_sub : Es ⊆ C.edgeSet := by rintro e ⟨k, _, rfl⟩; exact hCE.symm ▸ hstepE_mem (seqV k)
    let D : MPDigraph V E :=
      { toMultigraph := G.toMultigraph
        vertexSet := Vs
        edgeSet := Es
        vertexSet_finite := C.vertexSet_finite.subset hVs_sub
        edgeSet_finite := C.edgeSet_finite.subset hEs_sub
        src_mem := by rintro e ⟨k, hk, rfl⟩; exact ⟨k, hk, (hstepE_src _).symm⟩
        tgt_mem := by
          rintro e ⟨k, hk, rfl⟩
          by_cases hk1 : k + 1 < p
          · exact ⟨k + 1, hk1, by simp [seqV, Function.iterate_succ_apply', hstepE_tgt]⟩
          · refine ⟨0, hp_pos, ?_⟩
            have hkp : k + 1 = p := by omega
            have hst : stepV (seqV k) = seqV 0 := by
              rw [← hp_eq, ← hkp]; simp [seqV, Function.iterate_succ_apply']
            exact (congrArg Subtype.val hst.symm).trans (hstepE_tgt _).symm
        simple_nonloop := fun h₁ h₂ ↦
          G.simple_nonloop (hBG (hCE ▸ hEs_sub h₁)) (hBG (hCE ▸ hEs_sub h₂)) }
    have hDsub : D.IsSubgraph C :=
      ⟨hVs_sub, hEs_sub, fun _ _ ↦ ⟨(edgeSpan_src G B _).symm, (edgeSpan_tgt G B _).symm⟩⟩
    have hDcyc : D.IsCoherentCycleGraph := by
      refine ⟨⟨(seqV 0).1, 0, hp_pos, rfl⟩, ?_, ?_⟩
      · rw [connected_iff_forall_reachable]
        refine ⟨⟨(seqV 0).1, 0, hp_pos, rfl⟩, fun x y hx hy ↦ ?_⟩
        have hr0 : ∀ k < p, D.toGraph.Reachable (seqV 0).1 (seqV k).1 := by
          intro k
          induction k with
          | zero =>
            intro _; exact Graph.Reachable.refl (by rw [toGraph_vertexSet]; exact ⟨0, hp_pos, rfl⟩)
          | succ k ih =>
            intro hk
            have hstep : D.toGraph.IsLink (stepE (seqV k)) (seqV k).1 (seqV (k + 1)).1 := by
              rw [toGraph_isLink]
              refine ⟨⟨k, by omega, rfl⟩, Or.inl ⟨hstepE_src _, ?_⟩⟩
              change G.tgt (stepE (seqV k)) = (seqV (k + 1)).1
              rw [hstepE_tgt]; simp [seqV, Function.iterate_succ_apply']
            exact (ih (by omega)).trans hstep.reachable
        obtain ⟨kx, hkx, rfl⟩ := hx
        obtain ⟨ky, hky, rfl⟩ := hy
        exact (hr0 kx hkx).symm.trans (hr0 ky hky)
      · rintro v ⟨k, hk, rfl⟩
        have hout_pos : 0 < D.outdeg (seqV k).1 :=
          (D.outdeg_pos_iff _).mpr ⟨stepE (seqV k), ⟨k, hk, rfl⟩, hstepE_src _⟩
        have hout_le : D.outdeg (seqV k).1 ≤ 1 := by
          have h1 := hDsub.outdeg_le (seqV k).1; rw [(hB.2.2 _ (seqV k).2).1] at h1; exact h1
        have hin_pos : 0 < D.indeg (seqV k).1 := by
          rw [indeg_pos_iff]
          by_cases hk0 : k = 0
          · subst hk0
            refine ⟨stepE (seqV (p - 1)), ⟨p - 1, by omega, rfl⟩, ?_⟩
            have hst : stepV (seqV (p - 1)) = seqV 0 := by
              have h1 : (p - 1) + 1 = p := by omega
              rw [← hp_eq, ← h1]; simp [seqV, Function.iterate_succ_apply']
            exact (hstepE_tgt _).trans (congrArg Subtype.val hst)
          · refine ⟨stepE (seqV (k - 1)), ⟨k - 1, by omega, rfl⟩, ?_⟩
            have hst : stepV (seqV (k - 1)) = seqV k := by
              have h1 : (k - 1) + 1 = k := by omega
              rw [← h1]; simp [seqV, Function.iterate_succ_apply']
            exact (hstepE_tgt _).trans (congrArg Subtype.val hst)
        have hin_le : D.indeg (seqV k).1 ≤ 1 := by
          have h1 := hDsub.indeg_le (seqV k).1; rw [(hB.2.2 _ (seqV k).2).2] at h1; exact h1
        exact ⟨by omega, by omega⟩
    have hDV : D.vertexSet = C.vertexSet := (hDcyc.eq_of_isSubgraph hB hDsub).1
    obtain ⟨k, _, hk⟩ := hDV.symm ▸ hsf
    exact ⟨k, hk⟩
  let m := Nat.find hreach
  have hm_eq : (seqV m).1 = G.src f := Nat.find_spec hreach
  let Vs' : Set V := {v | ∃ k ≤ m, (seqV k).1 = v}
  let Es' : Set E := insert f {e | ∃ k < m, stepE (seqV k) = e}
  have hVs'_sub : Vs' ⊆ G.vertexSet := by
    rintro v ⟨k, _, rfl⟩; exact (G.edgeSpan_isSubgraph B).1 (seqV k).2
  have hEs'_sub : Es' ⊆ (G.restrictEdges (insert f B)).edgeSet := by
    rintro e (rfl | ⟨k, _, rfl⟩)
    · rw [restrictEdges_edgeSet]; exact ⟨hfG, Or.inl rfl⟩
    · rw [restrictEdges_edgeSet]; exact ⟨hBG (hstepE_mem _), Or.inr (hstepE_mem _)⟩
  have hseq_inj : ∀ k₁ ≤ m, ∀ k₂ ≤ m, (seqV k₁).1 = (seqV k₂).1 → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heqv
    have heqs : seqV k₁ = seqV k₂ := Subtype.ext heqv
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ hk₂ k₁ hk₁ heqv.symm heqs.symm (Ne.symm hne) (by omega)
    have h0 : seqV 0 = seqV (k₂ - k₁) := by
      apply Function.Injective.iterate hstepV_inj k₁
      simpa only [seqV, ← Function.iterate_add_apply, Nat.add_zero,
        Nat.add_sub_cancel' hlt.le] using heqs
    have hm' : seqV (m - (k₂ - k₁)) = seqV m := by
      have hsum : m = (m - (k₂ - k₁)) + (k₂ - k₁) := by omega
      have h0' : stepV^[k₂ - k₁] ⟨G.tgt f, htf⟩ = ⟨G.tgt f, htf⟩ := h0.symm
      change stepV^[m - (k₂ - k₁)] ⟨G.tgt f, htf⟩ = stepV^[m] ⟨G.tgt f, htf⟩
      conv_rhs => rw [hsum, Function.iterate_add_apply, h0']
    exact Nat.find_min hreach (m := m - (k₂ - k₁)) (by omega) (by rw [hm', hm_eq])
  let C' : MPDigraph V E :=
    { toMultigraph := G.toMultigraph
      vertexSet := Vs'
      edgeSet := Es'
      vertexSet_finite := G.vertexSet_finite.subset hVs'_sub
      edgeSet_finite := (G.restrictEdges (insert f B)).edgeSet_finite.subset hEs'_sub
      src_mem := by
        rintro e (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨m, le_rfl, hm_eq⟩
        · exact ⟨k, by omega, (hstepE_src _).symm⟩
      tgt_mem := by
        rintro e (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨0, Nat.zero_le _, rfl⟩
        · exact ⟨k + 1, by omega, by simp [seqV, Function.iterate_succ_apply', hstepE_tgt]⟩
      simple_nonloop := fun h₁ h₂ ↦ by
        have h1' := hEs'_sub h₁; rw [restrictEdges_edgeSet] at h1'
        have h2' := hEs'_sub h₂; rw [restrictEdges_edgeSet] at h2'
        exact G.simple_nonloop h1'.1 h2'.1 }
  refine ⟨C', ⟨by simpa [C'] using hVs'_sub, hEs'_sub, fun _ _ ↦ ⟨by simp [C'], by simp [C']⟩⟩,
    ?_, Or.inl rfl⟩
  refine ⟨⟨(seqV 0).1, 0, Nat.zero_le _, rfl⟩, ?_, ?_⟩
  · rw [connected_iff_forall_reachable]
    refine ⟨⟨(seqV 0).1, 0, Nat.zero_le _, rfl⟩, fun x y hx hy ↦ ?_⟩
    have hr0 : ∀ k ≤ m, C'.toGraph.Reachable (seqV 0).1 (seqV k).1 := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Graph.Reachable.refl (by rw [toGraph_vertexSet]; exact ⟨0, Nat.zero_le _, rfl⟩)
      | succ k ih =>
        intro hk
        have hstep : C'.toGraph.IsLink (stepE (seqV k)) (seqV k).1 (seqV (k + 1)).1 := by
          rw [toGraph_isLink]
          refine ⟨Or.inr ⟨k, by omega, rfl⟩, Or.inl ⟨hstepE_src _, ?_⟩⟩
          change G.tgt (stepE (seqV k)) = (seqV (k + 1)).1
          rw [hstepE_tgt]; simp [seqV, Function.iterate_succ_apply']
        exact (ih (by omega)).trans hstep.reachable
    obtain ⟨kx, hkx, rfl⟩ := hx
    obtain ⟨ky, hky, rfl⟩ := hy
    exact (hr0 kx hkx).symm.trans (hr0 ky hky)
  · intro v ⟨k, hk, hkv⟩; subst hkv
    constructor
    · by_cases hkm : k = m
      · subst hkm
        rw [outdeg_def]
        have : C'.outEdges (seqV m).1 = {f} := by
          ext e; simp only [mem_outEdges, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | ⟨j, hj, rfl⟩, hs⟩
            · rfl
            · have := hseq_inj j (by omega) m le_rfl ((hstepE_src _).symm.trans hs)
              omega
          · rintro rfl; exact ⟨Or.inl rfl, hm_eq.symm⟩
        rw [this, Set.ncard_singleton]
      · rw [outdeg_def]
        have : C'.outEdges (seqV k).1 = {stepE (seqV k)} := by
          ext e; simp only [mem_outEdges, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | ⟨j, hj, rfl⟩, hs⟩
            · have := hseq_inj k hk m le_rfl (hs.symm.trans hm_eq.symm)
              exact absurd this hkm
            · have := hseq_inj j (by omega) k hk ((hstepE_src _).symm.trans hs)
              subst this; rfl
          · rintro rfl; exact ⟨Or.inr ⟨k, by omega, rfl⟩, hstepE_src _⟩
        rw [this, Set.ncard_singleton]
    · by_cases hk0 : k = 0
      · subst hk0
        rw [indeg_def]
        have : C'.inEdges (seqV 0).1 = {f} := by
          ext e; simp only [mem_inEdges, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | ⟨j, hj, rfl⟩, ht⟩
            · rfl
            · have hj1 : (seqV (j + 1)).1 = (seqV 0).1 := by
                simpa [seqV, Function.iterate_succ_apply', hstepE_tgt] using ht
              have := hseq_inj (j + 1) (by omega) 0 (Nat.zero_le _) hj1
              omega
          · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
        rw [this, Set.ncard_singleton]
      · rw [indeg_def]
        have : C'.inEdges (seqV k).1 = {stepE (seqV (k - 1))} := by
          ext e; simp only [mem_inEdges, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | ⟨j, hj, rfl⟩, ht⟩
            · have := hseq_inj k hk 0 (Nat.zero_le _) ht.symm
              exact absurd this hk0
            · have hj1 : (seqV (j + 1)).1 = (seqV k).1 := by
                simpa [seqV, Function.iterate_succ_apply', hstepE_tgt] using ht
              have := hseq_inj (j + 1) (by omega) k hk hj1
              have : j = k - 1 := by omega
              subst this; rfl
          · rintro rfl
            refine ⟨Or.inr ⟨k - 1, by omega, rfl⟩, ?_⟩
            have h1 : (k - 1) + 1 = k := by omega
            have hst : stepV (seqV (k - 1)) = seqV k := by
              rw [← h1]; simp [seqV, Function.iterate_succ_apply']
            exact (hstepE_tgt _).trans (congrArg Subtype.val hst)
        rw [this, Set.ncard_singleton]

/-! ### 3. Lemma `lem:C2` -/

/-- Lemma `lem:C2` (loopless digraph): if `A` is a linear sink or linear source, `B` is a
coherently oriented cycle with `(A ∩ B).Nonempty`, and `edgeSpan B` is the unique coherently
oriented cycle in `G.restrictEdges (A ∪ B)`, then there exists `x ∈ A ∩ B` such that
`(A ∪ B) \ {x}` is a multipath. -/
theorem lem_C2 {G : MPDigraph V E} (hloop : G.Loopless) {A B : Set E}
    (hAG : A ⊆ G.edgeSet) (hBG : B ⊆ G.edgeSet)
    (hA : (G.edgeSpan A).IsLinearSink ∨ (G.edgeSpan A).IsLinearSource)
    (hB : (G.edgeSpan B).IsCoherentCycleGraph)
    (hAB : (A ∩ B).Nonempty)
    (huniq : ∀ C : MPDigraph V E, C.IsSubgraph (G.restrictEdges (A ∪ B)) →
      C.IsCoherentCycleGraph → C.edgeSet = B) :
    ∃ x ∈ A ∩ B, G.IsMultipathSet ((A ∪ B) \ {x}) := by
  suffices hsink : ∀ {G : MPDigraph V E}, G.Loopless → ∀ {A B : Set E},
      A ⊆ G.edgeSet → B ⊆ G.edgeSet → (G.edgeSpan A).IsLinearSink →
      (G.edgeSpan B).IsCoherentCycleGraph → (A ∩ B).Nonempty →
      (∀ C : MPDigraph V E, C.IsSubgraph (G.restrictEdges (A ∪ B)) →
        C.IsCoherentCycleGraph → C.edgeSet = B) →
      ∃ x ∈ A ∩ B, G.IsMultipathSet ((A ∪ B) \ {x}) by
    rcases hA with hAs | hAs
    · exact hsink hloop hAG hBG hAs hB hAB huniq
    · have hloop' : G.reverse.Loopless := reverse_loopless_iff.mpr hloop
      have hAG' : A ⊆ G.reverse.edgeSet := by rw [reverse_edgeSet]; exact hAG
      have hBG' : B ⊆ G.reverse.edgeSet := by rw [reverse_edgeSet]; exact hBG
      have hAs' : (G.reverse.edgeSpan A).IsLinearSink := by
        obtain ⟨a₁, a₂, hne, hAeq, hs, hl1, hl2⟩ := (isLinearSource_edgeSpan_iff hAG).mp hAs
        exact (isLinearSink_edgeSpan_iff hAG').mpr
          ⟨a₁, a₂, hne, hAeq, by simpa using hs, by simpa using hl1.symm, by simpa using hl2.symm⟩
      have hB' : (G.reverse.edgeSpan B).IsCoherentCycleGraph := by
        have hEq : G.reverse.edgeSpan B = (G.edgeSpan B).reverse := by
          apply MPDigraph.ext
          · cases hm : (G.reverse.edgeSpan B).toMultigraph with
            | mk s t =>
              have hs : s = (G.edgeSpan B).reverse.src := funext fun e ↦
                (congrArg (fun m ↦ m.src e) hm.symm).trans (by simp)
              have ht : t = (G.edgeSpan B).reverse.tgt := funext fun e ↦
                (congrArg (fun m ↦ m.tgt e) hm.symm).trans (by simp)
              rw [hs, ht]
          · ext v; simp [or_comm]
          · simp
        rw [hEq, reverse_isCoherentCycleGraph_iff]; exact hB
      have huniq' : ∀ C : MPDigraph V E, C.IsSubgraph (G.reverse.restrictEdges (A ∪ B)) →
          C.IsCoherentCycleGraph → C.edgeSet = B := by
        intro C hC hCcyc
        rw [reverse_restrictEdges] at hC
        have hC' : C.reverse.IsSubgraph (G.restrictEdges (A ∪ B)) := by
          rw [← reverse_reverse (G.restrictEdges (A ∪ B))]
          exact reverse_isSubgraph_iff.mpr hC
        have hres := huniq C.reverse hC' (reverse_isCoherentCycleGraph_iff.mpr hCcyc)
        rwa [reverse_edgeSet] at hres
      obtain ⟨x, hx, hmp⟩ := hsink hloop' hAG' hBG' hAs' hB' hAB huniq'
      exact ⟨x, hx, (reverse_isMultipathSet_iff G _).mp hmp⟩
  clear hloop hAG hBG hA hB hAB huniq G A B
  intro G hloop A B hAG hBG hA hB hAB huniq
  obtain ⟨a₁, a₂, hne, rfl, ht, _, _⟩ := (isLinearSink_edgeSpan_iff hAG).mp hA
  obtain ⟨x, hxA, hxB⟩ := hAB
  -- Choose ordering `e₁, e₂` of `{a₁, a₂}` with `e₁ ∈ B`.
  obtain ⟨e₁, e₂, he12, hpair, hte, he1B⟩ :
      ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ ({a₁, a₂} : Set E) = {e₁, e₂} ∧ G.tgt e₁ = G.tgt e₂ ∧ e₁ ∈ B := by
    rcases hxA with h1 | h2
    · exact ⟨a₁, a₂, hne, rfl, ht, h1 ▸ hxB⟩
    · exact ⟨a₂, a₁, hne.symm, Set.pair_comm a₁ a₂, ht.symm, h2 ▸ hxB⟩
  rw [hpair] at hAG huniq ⊢
  have he2_notB : e₂ ∉ B := by
    intro he2B
    have hCE : (G.edgeSpan B).edgeSet = B := by rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hBG]
    have hle : (G.edgeSpan B).indeg (G.tgt e₁) ≤ 1 := by
      have hv : G.tgt e₁ ∈ (G.edgeSpan B).vertexSet :=
        (edgeSpan_tgt G B e₁).symm ▸ (G.edgeSpan B).tgt_mem (hCE.symm ▸ he1B)
      rw [(hB.2.2 _ hv).2]
    exact he12 ((indeg_le_one_iff _ _).mp hle e₁ (hCE.symm ▸ he1B) e₂ (hCE.symm ▸ he2B)
      (edgeSpan_tgt _ _ _) ((edgeSpan_tgt _ _ _).trans hte.symm))
  have hsrc2_notV : G.src e₂ ∉ (G.edgeSpan B).vertexSet := by
    intro hsrc2V
    have hCE : (G.edgeSpan B).edgeSet = B := by rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hBG]
    have htgt2V : G.tgt e₂ ∈ (G.edgeSpan B).vertexSet := by
      rw [← hte]; exact (edgeSpan_tgt G B e₁).symm ▸ (G.edgeSpan B).tgt_mem (hCE.symm ▸ he1B)
    obtain ⟨C', hC'sub, hC'cyc, he2C'⟩ := exists_cycle_containing_chord hBG hB
      (hAG (Or.inr rfl)) he2_notB hsrc2V htgt2V
    have hsubAB : (G.restrictEdges (insert e₂ B)).IsSubgraph (G.restrictEdges ({e₁, e₂} ∪ B)) :=
      G.restrictEdges_isSubgraph_mono (fun e he ↦ by
        rcases he with rfl | heB
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr heB)
    have hEq := huniq C' (hC'sub.trans hsubAB) hC'cyc
    exact he2_notB (hEq ▸ he2C')
  refine ⟨e₁, ⟨Or.inl rfl, he1B⟩, ?_⟩
  set S : Set E := ({e₁, e₂} ∪ B) \ {e₁}
  have hSG : S ⊆ G.edgeSet := Set.sdiff_subset.trans (union_subset hAG hBG)
  have hS_eq : S = insert e₂ (B \ {e₁}) := by
    ext e; simp only [S, Set.mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨(rfl | rfl) | heB, hne1⟩
      · exact absurd rfl hne1
      · exact Or.inl rfl
      · exact Or.inr ⟨heB, hne1⟩
    · rintro (rfl | ⟨heB, hne1⟩)
      · exact ⟨Or.inl (Or.inr rfl), he12.symm⟩
      · exact ⟨Or.inr heB, hne1⟩
  have hCE : (G.edgeSpan B).edgeSet = B := by rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hBG]
  refine ⟨hSG, fun e he ↦ by
      rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src, restrictEdges_tgt]
      exact hloop e he.1,
    fun v _ ↦ ?_, ?_⟩
  · constructor
    · rw [outdeg_le_one_iff]; intro a ha b hb hsa hsb
      rw [restrictEdges_edgeSet] at ha hb
      rw [restrictEdges_src] at hsa hsb
      rw [hS_eq] at ha hb
      rcases ha.2 with rfl | ⟨haB, _⟩ <;> rcases hb.2 with rfl | ⟨hbB, _⟩
      · rfl
      · exfalso; apply hsrc2_notV
        rw [hsa, ← hsb]
        exact (edgeSpan_src G B b).symm ▸ (G.edgeSpan B).src_mem (hCE.symm ▸ hbB)
      · exfalso; apply hsrc2_notV
        rw [hsb, ← hsa]
        exact (edgeSpan_src G B a).symm ▸ (G.edgeSpan B).src_mem (hCE.symm ▸ haB)
      · have hle : (G.edgeSpan B).outdeg v ≤ 1 := by
          have hv : v ∈ (G.edgeSpan B).vertexSet :=
            hsa ▸ (edgeSpan_src G B a).symm ▸ (G.edgeSpan B).src_mem (hCE.symm ▸ haB)
          rw [(hB.2.2 v hv).1]
        exact (outdeg_le_one_iff _ _).mp hle a (hCE.symm ▸ haB) b (hCE.symm ▸ hbB)
          ((edgeSpan_src _ _ _).trans hsa) ((edgeSpan_src _ _ _).trans hsb)
    · rw [indeg_le_one_iff]; intro a ha b hb hta htb
      rw [restrictEdges_edgeSet] at ha hb
      rw [restrictEdges_tgt] at hta htb
      rw [hS_eq] at ha hb
      rcases ha.2 with rfl | ⟨haB, hne1⟩ <;> rcases hb.2 with rfl | ⟨hbB, hne2⟩
      · rfl
      · exfalso
        have hle : (G.edgeSpan B).indeg v ≤ 1 := by
          have hv : v ∈ (G.edgeSpan B).vertexSet :=
            htb ▸ (edgeSpan_tgt G B b).symm ▸ (G.edgeSpan B).tgt_mem (hCE.symm ▸ hbB)
          rw [(hB.2.2 v hv).2]
        have heq := (indeg_le_one_iff _ _).mp hle e₁ (hCE.symm ▸ he1B) b (hCE.symm ▸ hbB)
          ((edgeSpan_tgt _ _ _).trans (hte.trans hta)) ((edgeSpan_tgt _ _ _).trans htb)
        exact hne2 heq.symm
      · exfalso
        have hle : (G.edgeSpan B).indeg v ≤ 1 := by
          have hv : v ∈ (G.edgeSpan B).vertexSet :=
            hta ▸ (edgeSpan_tgt G B a).symm ▸ (G.edgeSpan B).tgt_mem (hCE.symm ▸ haB)
          rw [(hB.2.2 v hv).2]
        have heq := (indeg_le_one_iff _ _).mp hle e₁ (hCE.symm ▸ he1B) a (hCE.symm ▸ haB)
          ((edgeSpan_tgt _ _ _).trans (hte.trans htb)) ((edgeSpan_tgt _ _ _).trans hta)
        exact hne1 heq.symm
      · have hle : (G.edgeSpan B).indeg v ≤ 1 := by
          have hv : v ∈ (G.edgeSpan B).vertexSet :=
            hta ▸ (edgeSpan_tgt G B a).symm ▸ (G.edgeSpan B).tgt_mem (hCE.symm ▸ haB)
          rw [(hB.2.2 v hv).2]
        exact (indeg_le_one_iff _ _).mp hle a (hCE.symm ▸ haB) b (hCE.symm ▸ hbB)
          ((edgeSpan_tgt _ _ _).trans hta) ((edgeSpan_tgt _ _ _).trans htb)
  · intro C hC hCcyc
    have hEq := huniq C (hC.trans (G.restrictEdges_isSubgraph_mono Set.sdiff_subset)) hCcyc
    have he1C : e₁ ∈ C.edgeSet := hEq.symm ▸ he1B
    have h1 := hC.2.1 he1C
    rw [restrictEdges_edgeSet] at h1
    exact h1.2.2 rfl

end MPDigraph

end Papers.arxiv_2409_14528
