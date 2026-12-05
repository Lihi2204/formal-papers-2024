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

public import Papers.arxiv_2409_14528.Defs
public import PaperLib.Combinatorics.Matroid.UniformTutte

/-!
# Multipath Basics, Digons, Minimal Non-Multipaths, and Circuit Characterization

This module establishes the core API for `MPDigraph` degrees, subgraphs, coherent cycles,
and multipaths, and formalizes:
- Remark `rem:digons` (distinct coherently oriented 2-cycles are edge-disjoint);
- Remark `rmk:loopsareloops` (matroid loops of `M_G` coincide with digraph loops of `G`);
- Proposition `prop:minimal` (minimal non-multipaths are linear sinks, linear sources, or
  coherently oriented cycles);
- Corollary `cor:circ` (circuits of a multipath matroid);
- Remark `rmk:circ` (heredity of multipath matroids under taking subgraphs).

All declarations live strictly inside `namespace Papers.«arxiv-2409.14528»`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid
open scoped Graph Matroid

namespace MPDigraph

section BasicLemmas

variable {V E : Type*}

theorem outEdges_finite (G : MPDigraph V E) (v : V) : (G.outEdges v).Finite :=
  G.edgeSet_finite.subset fun _ h ↦ h.1

theorem inEdges_finite (G : MPDigraph V E) (v : V) : (G.inEdges v).Finite :=
  G.edgeSet_finite.subset fun _ h ↦ h.1

theorem outdeg_le_one_iff (G : MPDigraph V E) (v : V) :
    G.outdeg v ≤ 1 ↔
      ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, G.src e₁ = v → G.src e₂ = v → e₁ = e₂ := by
  rw [outdeg_def, Set.ncard_le_one_iff (G.outEdges_finite v)]
  constructor
  · intro h e₁ he₁ e₂ he₂ hs₁ hs₂; exact h ⟨he₁, hs₁⟩ ⟨he₂, hs₂⟩
  · intro h _ _ he₁ he₂; exact h _ he₁.1 _ he₂.1 he₁.2 he₂.2

theorem indeg_le_one_iff (G : MPDigraph V E) (v : V) :
    G.indeg v ≤ 1 ↔
      ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, G.tgt e₁ = v → G.tgt e₂ = v → e₁ = e₂ := by
  rw [indeg_def, Set.ncard_le_one_iff (G.inEdges_finite v)]
  constructor
  · intro h e₁ he₁ e₂ he₂ ht₁ ht₂; exact h ⟨he₁, ht₁⟩ ⟨he₂, ht₂⟩
  · intro h _ _ he₁ he₂; exact h _ he₁.1 _ he₂.1 he₁.2 he₂.2

theorem outdeg_pos_iff (G : MPDigraph V E) (v : V) :
    0 < G.outdeg v ↔ ∃ e ∈ G.edgeSet, G.src e = v := by
  rw [outdeg_def, Set.ncard_pos (G.outEdges_finite v)]
  exact Iff.rfl

theorem indeg_pos_iff (G : MPDigraph V E) (v : V) :
    0 < G.indeg v ↔ ∃ e ∈ G.edgeSet, G.tgt e = v := by
  rw [indeg_def, Set.ncard_pos (G.inEdges_finite v)]
  exact Iff.rfl

theorem outdeg_eq_zero_iff (G : MPDigraph V E) (v : V) :
    G.outdeg v = 0 ↔ ∀ e ∈ G.edgeSet, G.src e ≠ v := by
  rw [outdeg_def, Set.ncard_eq_zero (G.outEdges_finite v), Set.eq_empty_iff_forall_notMem]
  simp

theorem indeg_eq_zero_iff (G : MPDigraph V E) (v : V) :
    G.indeg v = 0 ↔ ∀ e ∈ G.edgeSet, G.tgt e ≠ v := by
  rw [indeg_def, Set.ncard_eq_zero (G.inEdges_finite v), Set.eq_empty_iff_forall_notMem]
  simp

theorem connected_iff_forall_reachable (G : MPDigraph V E) :
    G.Connected ↔ G.vertexSet.Nonempty ∧
      ∀ ⦃x y : V⦄, x ∈ G.vertexSet → y ∈ G.vertexSet → G.toGraph.Reachable x y := by
  rw [connected_def, Graph.connected_iff_forall_reachable, toGraph_vertexSet]

theorem IsSubgraph.refl (G : MPDigraph V E) : G.IsSubgraph G :=
  ⟨Subset.rfl, Subset.rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem IsSubgraph.trans {H₁ H₂ H₃ : MPDigraph V E}
    (h₁₂ : H₁.IsSubgraph H₂) (h₂₃ : H₂.IsSubgraph H₃) : H₁.IsSubgraph H₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun e he ↦
    let ⟨hs₁, ht₁⟩ := h₁₂.2.2 e he
    let ⟨hs₂, ht₂⟩ := h₂₃.2.2 e (h₁₂.2.1 he)
    ⟨hs₁.trans hs₂, ht₁.trans ht₂⟩⟩

theorem IsSubgraph.loopless {H G : MPDigraph V E} (h : H.IsSubgraph G) (hG : G.Loopless) :
    H.Loopless := by
  intro e he
  obtain ⟨hs, ht⟩ := h.2.2 e he
  rw [hs, ht]
  exact hG e (h.2.1 he)

theorem IsSubgraph.outEdges_subset {H G : MPDigraph V E} (h : H.IsSubgraph G) (v : V) :
    H.outEdges v ⊆ G.outEdges v := fun e ⟨he, hs⟩ ↦
  ⟨h.2.1 he, (h.2.2 e he).1.symm.trans hs⟩

theorem IsSubgraph.inEdges_subset {H G : MPDigraph V E} (h : H.IsSubgraph G) (v : V) :
    H.inEdges v ⊆ G.inEdges v := fun e ⟨he, ht⟩ ↦
  ⟨h.2.1 he, (h.2.2 e he).2.symm.trans ht⟩

theorem IsSubgraph.outdeg_le {H G : MPDigraph V E} (h : H.IsSubgraph G) (v : V) :
    H.outdeg v ≤ G.outdeg v := by
  rw [outdeg_def, outdeg_def]
  exact Set.ncard_le_ncard (h.outEdges_subset v) (G.outEdges_finite v)

theorem IsSubgraph.indeg_le {H G : MPDigraph V E} (h : H.IsSubgraph G) (v : V) :
    H.indeg v ≤ G.indeg v := by
  rw [indeg_def, indeg_def]
  exact Set.ncard_le_ncard (h.inEdges_subset v) (G.inEdges_finite v)

theorem IsMultipathGraph.mono_subgraph {H₁ H₂ : MPDigraph V E}
    (h : H₁.IsSubgraph H₂) (h₂ : H₂.IsMultipathGraph) : H₁.IsMultipathGraph :=
  ⟨h.loopless h₂.1,
   fun v hv ↦ ⟨(h.outdeg_le v).trans (h₂.2.1 v (h.1 hv)).1,
               (h.indeg_le v).trans (h₂.2.1 v (h.1 hv)).2⟩,
   fun C hC ↦ h₂.2.2 C (hC.trans h)⟩

theorem restrictEdges_isSubgraph_mono (G : MPDigraph V E) {J I : Set E} (hJI : J ⊆ I) :
    (G.restrictEdges J).IsSubgraph (G.restrictEdges I) :=
  ⟨by simp, by simp [Set.inter_subset_inter_right G.edgeSet hJI], fun _ _ ↦ by simp⟩

theorem IsMultipathSet.subset {G : MPDigraph V E} {I J : Set E}
    (hI : G.IsMultipathSet I) (hJI : J ⊆ I) : G.IsMultipathSet J :=
  ⟨hJI.trans hI.1, hI.2.mono_subgraph (G.restrictEdges_isSubgraph_mono hJI)⟩

theorem isMultipathSet_empty (G : MPDigraph V E) : G.IsMultipathSet ∅ := by
  refine ⟨empty_subset _, ?_, ?_, ?_⟩
  · intro e he; simp at he
  · intro v _
    constructor
    · have h0 : (G.restrictEdges ∅).outdeg v = 0 := by
        rw [outdeg_eq_zero_iff]; intro e he; simp at he
      omega
    · have h0 : (G.restrictEdges ∅).indeg v = 0 := by
        rw [indeg_eq_zero_iff]; intro e he; simp at he
      omega
  · intro C hC hcyc
    obtain ⟨v, hv⟩ := hcyc.1
    have hout : 0 < C.outdeg v := by rw [(hcyc.2.2 v hv).1]; exact Nat.zero_lt_one
    obtain ⟨e, he, _⟩ := (C.outdeg_pos_iff v).mp hout
    have := hC.2.1 he
    simp at this

/-- Every vertex in a coherently oriented cycle is the source of an edge in the cycle. -/
theorem IsCoherentCycleGraph.edgeSet_nonempty {C : MPDigraph V E} (hC : C.IsCoherentCycleGraph) :
    C.edgeSet.Nonempty := by
  obtain ⟨v, hv⟩ := hC.1
  have hout : 0 < C.outdeg v := by rw [(hC.2.2 v hv).1]; exact Nat.zero_lt_one
  obtain ⟨e, he, _⟩ := (C.outdeg_pos_iff v).mp hout
  exact ⟨e, he⟩

/-- In a coherently oriented cycle, any subgraph which is also a coherently oriented cycle must
have the same vertex set and edge set. -/
theorem IsCoherentCycleGraph.eq_of_isSubgraph {C₁ C₂ : MPDigraph V E}
    (h₁ : C₁.IsCoherentCycleGraph) (h₂ : C₂.IsCoherentCycleGraph)
    (hsub : C₁.IsSubgraph C₂) :
    C₁.vertexSet = C₂.vertexSet ∧ C₁.edgeSet = C₂.edgeSet := by
  have hclopen : ∀ e ∈ C₂.edgeSet, C₂.src e ∈ C₁.vertexSet → e ∈ C₁.edgeSet := by
    intro e he hs
    have h1 : C₁.outdeg (C₂.src e) = 1 := (h₁.2.2 _ hs).1
    obtain ⟨e₁, he₁, hs₁⟩ := (C₁.outdeg_pos_iff _).mp (by rw [h1]; exact Nat.zero_lt_one)
    have h2 : C₂.outdeg (C₂.src e) ≤ 1 := by rw [(h₂.2.2 _ (hsub.1 hs)).1]
    have heq := (C₂.outdeg_le_one_iff _).mp h2 e he e₁ (hsub.2.1 he₁) rfl
      ((hsub.2.2 e₁ he₁).1.symm.trans hs₁)
    exact heq ▸ he₁
  have hclopen_in : ∀ e ∈ C₂.edgeSet, C₂.tgt e ∈ C₁.vertexSet → e ∈ C₁.edgeSet := by
    intro e he ht
    have h1 : C₁.indeg (C₂.tgt e) = 1 := (h₁.2.2 _ ht).2
    obtain ⟨e₁, he₁, ht₁⟩ := (C₁.indeg_pos_iff _).mp (by rw [h1]; exact Nat.zero_lt_one)
    have h2 : C₂.indeg (C₂.tgt e) ≤ 1 := by rw [(h₂.2.2 _ (hsub.1 ht)).2]
    have heq := (C₂.indeg_le_one_iff _).mp h2 e he e₁ (hsub.2.1 he₁) rfl
      ((hsub.2.2 e₁ he₁).2.symm.trans ht₁)
    exact heq ▸ he₁
  have hV : C₁.vertexSet = C₂.vertexSet := by
    refine Subset.antisymm hsub.1 fun w hw ↦ ?_
    obtain ⟨v₀, hv₀⟩ := h₁.1
    have hreach : C₂.toGraph.Reachable v₀ w :=
      h₂.2.1.reachable (by simpa using hsub.1 hv₀) (by simpa using hw)
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
    clear hreach hw
    revert hv₀
    induction p with
    | nil => exact fun h ↦ h
    | @cons a b c f hf p' ih =>
      intro ha
      apply ih
      rw [toGraph_isLink] at hf
      rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hf1 := hclopen f hf.1 ha
        rw [← (hsub.2.2 f hf1).2]; exact C₁.tgt_mem hf1
      · have hf1 := hclopen_in f hf.1 ha
        rw [← (hsub.2.2 f hf1).1]; exact C₁.src_mem hf1
  refine ⟨hV, Subset.antisymm hsub.2.1 fun e he ↦ hclopen e he (hV ▸ C₂.src_mem he)⟩

/-- A coherently oriented cycle with at least two edges is loopless. -/
theorem IsCoherentCycleGraph.loopless_of_two_le_ncard {C : MPDigraph V E}
    (hC : C.IsCoherentCycleGraph) (h2 : 2 ≤ C.edgeSet.ncard) : C.Loopless := by
  intro e he hst
  let L : MPDigraph V E :=
    { toMultigraph := C.toMultigraph
      vertexSet := {C.src e}
      edgeSet := {e}
      vertexSet_finite := Set.finite_singleton _
      edgeSet_finite := Set.finite_singleton _
      src_mem := fun h ↦ Set.mem_singleton_iff.mpr (by rw [Set.mem_singleton_iff.mp h])
      tgt_mem := fun h ↦
        Set.mem_singleton_iff.mpr (by rw [Set.mem_singleton_iff.mp h]; exact hst.symm)
      simple_nonloop := fun h₁ h₂ _ _ _ ↦ by
        rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂] }
  have hLsub : L.IsSubgraph C :=
    ⟨Set.singleton_subset_iff.mpr (C.src_mem he), Set.singleton_subset_iff.mpr he,
      fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hLcyc : L.IsCoherentCycleGraph := by
    refine ⟨⟨C.src e, rfl⟩,
      Graph.connected_of_vertexSet_eq_singleton (x := C.src e) (by simp [L]), ?_⟩
    intro v hv
    simp only [L, mem_singleton_iff] at hv
    subst hv
    constructor
    · rw [outdeg_def]
      have : L.outEdges (C.src e) = {e} := by
        ext a; simp only [mem_outEdges, mem_singleton_iff, L]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]⟩⟩
      rw [this, Set.ncard_singleton]
    · rw [indeg_def]
      have : L.inEdges (C.src e) = {e} := by
        ext a; simp only [mem_inEdges, mem_singleton_iff, L]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; exact hst.symm⟩⟩
      rw [this, Set.ncard_singleton]
  have hEq := (hLcyc.eq_of_isSubgraph hC hLsub).2
  have hcard : C.edgeSet.ncard = 1 := by rw [← hEq]; simp [L]
  omega

/-- A singleton `{e}` is a multipath edge set iff `e ∈ E(G)` is not a loop. -/
theorem isMultipathSet_singleton_iff (G : MPDigraph V E) (e : E) :
    G.IsMultipathSet {e} ↔ e ∈ G.edgeSet ∧ G.src e ≠ G.tgt e := by
  constructor
  · intro ⟨hsub, hmp⟩
    have he : e ∈ G.edgeSet := hsub rfl
    have heR : e ∈ (G.restrictEdges {e}).edgeSet := by rw [restrictEdges_edgeSet]; exact ⟨he, rfl⟩
    exact ⟨he, by simpa using hmp.1 e heR⟩
  · rintro ⟨he, hne⟩
    refine ⟨Set.singleton_subset_iff.mpr he, ?_, ?_, ?_⟩
    · intro a ha; rw [restrictEdges_edgeSet] at ha
      rw [Set.mem_singleton_iff.mp ha.2]; simpa using hne
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ _ _
        rw [restrictEdges_edgeSet] at he₁ he₂
        rw [Set.mem_singleton_iff.mp he₁.2, Set.mem_singleton_iff.mp he₂.2]
      · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ _ _
        rw [restrictEdges_edgeSet] at he₁ he₂
        rw [Set.mem_singleton_iff.mp he₁.2, Set.mem_singleton_iff.mp he₂.2]
    · intro C hC hcyc
      obtain ⟨a, ha⟩ := hcyc.edgeSet_nonempty
      have haR := hC.2.1 ha; rw [restrictEdges_edgeSet] at haR
      have hae : a = e := haR.2
      subst hae
      have hst : C.src a = G.src a ∧ C.tgt a = G.tgt a := by simpa using hC.2.2 a ha
      have hout : 0 < C.outdeg (C.tgt a) := by
        rw [(hcyc.2.2 _ (C.tgt_mem ha)).1]; exact Nat.zero_lt_one
      obtain ⟨b, hb, hsb⟩ := (C.outdeg_pos_iff _).mp hout
      have hbR := hC.2.1 hb; rw [restrictEdges_edgeSet] at hbR
      have hba : b = a := hbR.2
      subst hba
      exact hne (hst.1.symm.trans (hsb.trans hst.2))

/-- Remark `rmk:loopsareloops`: in a multipath matroid `M_G`, an edge `e` is a matroid loop iff
it is a digraph loop in `G`. -/
theorem rmk_loopsareloops {G : MPDigraph V E} {M : Matroid E}
    (hE : M.E = G.edgeSet) (hI : ∀ I : Set E, M.Indep I ↔ G.IsMultipathSet I) (e : E) :
    M.IsLoop e ↔ G.IsLoopEdge e := by
  rw [← Matroid.singleton_dep, Matroid.dep_iff, Set.singleton_subset_iff, hE, hI,
    isMultipathSet_singleton_iff, isLoopEdge_def]
  tauto

/-- Remark `rem:digons`: two distinct coherently oriented cycles of length `2` in `G` have
disjoint edge sets. -/
theorem rem_digons {G : MPDigraph V E} {C₁ C₂ : MPDigraph V E}
    (h₁sub : C₁.IsSubgraph G) (h₂sub : C₂.IsSubgraph G)
    (h₁ : C₁.IsCoherentCycleGraph) (h₂ : C₂.IsCoherentCycleGraph)
    (hc₁ : C₁.edgeSet.ncard = 2) (hc₂ : C₂.edgeSet.ncard = 2)
    (hne : C₁.edgeSet ≠ C₂.edgeSet) :
    Disjoint C₁.edgeSet C₂.edgeSet := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  have hl₁ : C₁.Loopless := h₁.loopless_of_two_le_ncard (by omega)
  have hne_st : G.src e ≠ G.tgt e := by
    rw [← (h₁sub.2.2 e he₁).1, ← (h₁sub.2.2 e he₁).2]; exact hl₁ e he₁
  have extract_other : ∀ {C : MPDigraph V E}, C.IsSubgraph G → C.IsCoherentCycleGraph →
      C.edgeSet.ncard = 2 → e ∈ C.edgeSet →
      ∃ f ∈ C.edgeSet, f ≠ e ∧ G.src f = G.tgt e ∧ G.tgt f = G.src e ∧ C.edgeSet = {e, f} := by
    intro C hCsub hCcyc hCcard heC
    have hout : 0 < C.outdeg (C.tgt e) := by
      rw [(hCcyc.2.2 _ (C.tgt_mem heC)).1]; exact Nat.zero_lt_one
    obtain ⟨f, hfC, hsf⟩ := (C.outdeg_pos_iff _).mp hout
    have hfe : f ≠ e := fun h ↦ by
      subst h
      exact hne_st ((hCsub.2.2 f heC).1.symm.trans (hsf.trans (hCsub.2.2 f heC).2))
    have hpair : C.edgeSet = {e, f} := by
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ C.edgeSet_finite).symm
      · intro x hx; rcases hx with rfl | rfl <;> assumption
      · rw [hCcard, Set.ncard_pair hfe.symm]
    have hin : 0 < C.indeg (C.src e) := by
      rw [(hCcyc.2.2 _ (C.src_mem heC)).2]; exact Nat.zero_lt_one
    obtain ⟨g, hgC, htg⟩ := (C.indeg_pos_iff _).mp hin
    have hge : g ≠ e := fun h ↦ by
      subst h
      exact hne_st ((hCsub.2.2 g heC).1.symm.trans (htg.symm.trans (hCsub.2.2 g heC).2))
    have hgf : g = f := by
      have : g ∈ ({e, f} : Set E) := hpair ▸ hgC
      rcases this with rfl | rfl
      · exact absurd rfl hge
      · rfl
    have htf : C.tgt f = C.src e := hgf ▸ htg
    exact ⟨f, hfC, hfe, (hCsub.2.2 f hfC).1.symm.trans (hsf.trans (hCsub.2.2 e heC).2),
      (hCsub.2.2 f hfC).2.symm.trans (htf.trans (hCsub.2.2 e heC).1), hpair⟩
  obtain ⟨f₁, hf₁, -, hs₁, ht₁, hE₁⟩ := extract_other h₁sub h₁ hc₁ he₁
  obtain ⟨f₂, hf₂, -, hs₂, ht₂, hE₂⟩ := extract_other h₂sub h₂ hc₂ he₂
  have hf₁_ne : G.src f₁ ≠ G.tgt f₁ := by rw [hs₁, ht₁]; exact hne_st.symm
  have hf_eq : f₁ = f₂ := G.simple_nonloop (h₁sub.2.1 hf₁) (h₂sub.2.1 hf₂)
    (hs₁.trans hs₂.symm) (ht₁.trans ht₂.symm) hf₁_ne
  exact hne (hE₁.trans (by rw [hf_eq, ← hE₂]))

end BasicLemmas

/-! ### 2. Proposition `prop:minimal`, Corollary `cor:circ`, and Remark `rmk:circ` -/

section MinimalCircuits

variable {V E : Type*}

theorem edgeSpan_of_coherentCycle {G C : MPDigraph V E}
    (hC : C.IsSubgraph G) (hcyc : C.IsCoherentCycleGraph) :
    (G.edgeSpan C.edgeSet).IsCoherentCycleGraph := by
  have hE : (G.edgeSpan C.edgeSet).edgeSet = C.edgeSet := by
    rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hC.2.1]
  have hV : (G.edgeSpan C.edgeSet).vertexSet = C.vertexSet := by
    ext v
    simp only [edgeSpan_vertexSet, Set.inter_eq_right.mpr hC.2.1, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, e, he, rfl | rfl⟩
      · rw [← (hC.2.2 e he).1]; exact C.src_mem he
      · rw [← (hC.2.2 e he).2]; exact C.tgt_mem he
    · intro hv
      have hout : 0 < C.outdeg v := by rw [(hcyc.2.2 v hv).1]; exact Nat.zero_lt_one
      obtain ⟨e, he, hs⟩ := (C.outdeg_pos_iff v).mp hout
      exact ⟨hC.1 hv, e, he, Or.inl ((hC.2.2 e he).1.symm.trans hs)⟩
  have htoGraph : (G.edgeSpan C.edgeSet).toGraph = C.toGraph := by
    refine Graph.ext (by rw [toGraph_vertexSet, toGraph_vertexSet, hV]) fun e x y ↦ ?_
    simp only [toGraph_isLink, hE, edgeSpan_src, edgeSpan_tgt]
    constructor <;> rintro ⟨he, hst⟩ <;> refine ⟨he, ?_⟩
    · obtain ⟨hs, ht⟩ := hC.2.2 e he; rwa [hs, ht]
    · obtain ⟨hs, ht⟩ := hC.2.2 e he; rwa [← hs, ← ht]
  refine ⟨hV ▸ hcyc.1, by rw [connected_def, htoGraph]; exact hcyc.2.1, fun v hv ↦ ?_⟩
  rw [hV] at hv
  have hout : (G.edgeSpan C.edgeSet).outEdges v = C.outEdges v := by
    ext e; simp only [mem_outEdges, hE, edgeSpan_src]
    exact ⟨fun ⟨he, hs⟩ ↦ ⟨he, (hC.2.2 e he).1.trans hs⟩,
      fun ⟨he, hs⟩ ↦ ⟨he, (hC.2.2 e he).1.symm.trans hs⟩⟩
  have hin : (G.edgeSpan C.edgeSet).inEdges v = C.inEdges v := by
    ext e; simp only [mem_inEdges, hE, edgeSpan_tgt]
    exact ⟨fun ⟨he, ht⟩ ↦ ⟨he, (hC.2.2 e he).2.trans ht⟩,
      fun ⟨he, ht⟩ ↦ ⟨he, (hC.2.2 e he).2.symm.trans ht⟩⟩
  rw [outdeg_def, indeg_def, hout, hin, ← outdeg_def, ← indeg_def]
  exact hcyc.2.2 v hv

theorem isLinearSink_pair {G : MPDigraph V E} (hloop : G.Loopless)
    {e₁ e₂ : E} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet) (hne : e₁ ≠ e₂)
    (ht : G.tgt e₁ = G.tgt e₂) :
    (G.edgeSpan {e₁, e₂}).IsLinearSink := by
  set H := G.edgeSpan {e₁, e₂}
  have hE : H.edgeSet = {e₁, e₂} := by
    rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr (Set.pair_subset he₁ he₂)]
  have hVmem : G.tgt e₁ ∈ H.vertexSet := by
    rw [edgeSpan_vertexSet]
    exact ⟨G.tgt_mem he₁, e₁, ⟨he₁, Or.inl rfl⟩, Or.inr rfl⟩
  have hs₁ne : G.src e₁ ≠ G.tgt e₁ := hloop e₁ he₁
  have hs₂ne : G.src e₂ ≠ G.tgt e₁ := by rw [ht]; exact hloop e₂ he₂
  refine ⟨⟨(G.edgeSpan_isSubgraph _).loopless hloop, G.tgt e₁, hVmem, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨hVmem, fun e he _ ↦ ?_⟩
    rw [hE] at he
    simp only [H, edgeSpan_src, edgeSpan_tgt]
    rcases he with rfl | rfl
    · exact ⟨rfl, hs₁ne⟩
    · exact ⟨ht.symm, by rw [← ht]; exact hs₂ne⟩
  · intro w hw hwsink
    rw [edgeSpan_vertexSet] at hw
    obtain ⟨_, e, ⟨_, he⟩, hvw⟩ := hw
    have htw := (hwsink.2 e (hE.symm ▸ he) (by simpa [H] using hvw)).1
    simp only [H, edgeSpan_tgt] at htw
    rcases he with rfl | rfl
    · exact htw.symm
    · exact htw.symm.trans ht.symm
  · intro e he
    rw [hE] at he
    simp only [H, edgeSpan_tgt]
    rcases he with rfl | rfl
    · rfl
    · exact ht.symm
  · rw [hE, Set.ncard_pair hne]

theorem isLinearSource_pair {G : MPDigraph V E} (hloop : G.Loopless)
    {e₁ e₂ : E} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet) (hne : e₁ ≠ e₂)
    (hs : G.src e₁ = G.src e₂) :
    (G.edgeSpan {e₁, e₂}).IsLinearSource := by
  set H := G.edgeSpan {e₁, e₂}
  have hE : H.edgeSet = {e₁, e₂} := by
    rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr (Set.pair_subset he₁ he₂)]
  have hVmem : G.src e₁ ∈ H.vertexSet := by
    rw [edgeSpan_vertexSet]
    exact ⟨G.src_mem he₁, e₁, ⟨he₁, Or.inl rfl⟩, Or.inl rfl⟩
  have ht₁ne : G.src e₁ ≠ G.tgt e₁ := hloop e₁ he₁
  have ht₂ne : G.src e₁ ≠ G.tgt e₂ := by rw [hs]; exact hloop e₂ he₂
  refine ⟨⟨(G.edgeSpan_isSubgraph _).loopless hloop, G.src e₁, hVmem, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨hVmem, fun e he _ ↦ ?_⟩
    rw [hE] at he
    simp only [H, edgeSpan_src, edgeSpan_tgt]
    rcases he with rfl | rfl
    · exact ⟨rfl, ht₁ne⟩
    · exact ⟨hs.symm, by rw [← hs]; exact ht₂ne⟩
  · intro w hw hwsrc
    rw [edgeSpan_vertexSet] at hw
    obtain ⟨_, e, ⟨_, he⟩, hvw⟩ := hw
    have hsw := (hwsrc.2 e (hE.symm ▸ he) (by simpa [H] using hvw)).1
    simp only [H, edgeSpan_src] at hsw
    rcases he with rfl | rfl
    · exact hsw.symm
    · exact hsw.symm.trans hs.symm
  · intro e he
    rw [hE] at he
    simp only [H, edgeSpan_src]
    rcases he with rfl | rfl
    · rfl
    · exact hs.symm
  · rw [hE, Set.ncard_pair hne]

theorem not_isMultipathSet_of_circuit {G : MPDigraph V E} {S : Set E}
    (hS : G.IsMultipathCircuitSet S) : ¬ G.IsMultipathSet S := by
  rintro ⟨_, hmp⟩
  have hsub : (G.edgeSpan S).IsSubgraph (G.restrictEdges S) :=
    ⟨fun _ h ↦ by rw [edgeSpan_vertexSet] at h; rw [restrictEdges_vertexSet]; exact h.1,
     by simp, fun _ _ ↦ by simp⟩
  have hmp' : (G.edgeSpan S).IsMultipathGraph := hmp.mono_subgraph hsub
  rcases hS.2 with hsink | hsrc | hcyc
  · obtain ⟨⟨_, v, hv, _, _, hall⟩, hcard⟩ := hsink
    have hin : (G.edgeSpan S).inEdges v = (G.edgeSpan S).edgeSet := by
      ext e; simp only [mem_inEdges, and_iff_left_iff_imp]; exact hall e
    have hle := (hmp'.2.1 v hv).2
    rw [indeg_def, hin, hcard] at hle
    omega
  · obtain ⟨⟨_, v, hv, _, _, hall⟩, hcard⟩ := hsrc
    have hout : (G.edgeSpan S).outEdges v = (G.edgeSpan S).edgeSet := by
      ext e; simp only [mem_outEdges, and_iff_left_iff_imp]; exact hall e
    have hle := (hmp'.2.1 v hv).1
    rw [outdeg_def, hout, hcard] at hle
    omega
  · exact hmp'.2.2 (G.edgeSpan S) (IsSubgraph.refl _) hcyc

theorem proper_subset_isMultipathSet_of_circuit {G : MPDigraph V E} {S T : Set E}
    (hS : G.IsMultipathCircuitSet S) (hTS : T ⊂ S) : G.IsMultipathSet T := by
  have hTsub : T ⊆ G.edgeSet := hTS.1.trans hS.1
  have hSfin : S.Finite := G.edgeSet_finite.subset hS.1
  have hTcard : T.ncard < S.ncard := Set.ncard_lt_ncard hTS hSfin
  have hEspan : (G.edgeSpan S).edgeSet = S := by
    rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hS.1]
  have ncard_le_one_elim : ∀ {U : Set E}, U.Finite → U.ncard ≤ 1 →
      U = ∅ ∨ ∃ e, U = {e} := by
    intro U hU hle
    by_cases hUe : U = ∅
    · exact Or.inl hUe
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hUe
      refine Or.inr ⟨e, Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr he)⟩
      exact (Set.ncard_le_one_iff hU).mp hle hx he
  rcases hS.2 with hsink | hsrc | hcyc
  · have hScard : S.ncard = 2 := by rw [← hEspan]; exact hsink.2
    have hTle : T.ncard ≤ 1 := by omega
    rcases ncard_le_one_elim (hSfin.subset hTS.1) hTle with rfl | ⟨e, rfl⟩
    · exact G.isMultipathSet_empty
    · rw [isMultipathSet_singleton_iff]
      have heS : e ∈ S := hTS.1 (Set.mem_singleton e)
      exact ⟨hS.1 heS, by simpa using hsink.1.1 e (hEspan.symm ▸ heS)⟩
  · have hScard : S.ncard = 2 := by rw [← hEspan]; exact hsrc.2
    have hTle : T.ncard ≤ 1 := by omega
    rcases ncard_le_one_elim (hSfin.subset hTS.1) hTle with rfl | ⟨e, rfl⟩
    · exact G.isMultipathSet_empty
    · rw [isMultipathSet_singleton_iff]
      have heS : e ∈ S := hTS.1 (Set.mem_singleton e)
      exact ⟨hS.1 heS, by simpa using hsrc.1.1 e (hEspan.symm ▸ heS)⟩
  · by_cases hS1 : S.ncard ≤ 1
    · have hT0 : T = ∅ := (Set.ncard_eq_zero (hSfin.subset hTS.1)).mp (by omega)
      rw [hT0]; exact G.isMultipathSet_empty
    · have hS2 : 2 ≤ (G.edgeSpan S).edgeSet.ncard := by rw [hEspan]; omega
      have hloopless : (G.edgeSpan S).Loopless := hcyc.loopless_of_two_le_ncard hS2
      refine ⟨hTsub, ?_, ?_, ?_⟩
      · intro e he
        rw [restrictEdges_edgeSet] at he
        simpa using hloopless e (hEspan.symm ▸ hTS.1 he.2)
      · intro v _
        by_cases hv : v ∈ (G.edgeSpan S).vertexSet
        · have hsub : (G.restrictEdges T).outEdges v ⊆ (G.edgeSpan S).outEdges v := by
            intro e he; rw [mem_outEdges, restrictEdges_edgeSet, restrictEdges_src] at he
            exact ⟨hEspan.symm ▸ hTS.1 he.1.2, by simpa using he.2⟩
          have hsub' : (G.restrictEdges T).inEdges v ⊆ (G.edgeSpan S).inEdges v := by
            intro e he; rw [mem_inEdges, restrictEdges_edgeSet, restrictEdges_tgt] at he
            exact ⟨hEspan.symm ▸ hTS.1 he.1.2, by simpa using he.2⟩
          rw [outdeg_def, indeg_def]
          have h1 := (hcyc.2.2 v hv).1; rw [outdeg_def] at h1
          have h2 := (hcyc.2.2 v hv).2; rw [indeg_def] at h2
          exact ⟨(Set.ncard_le_ncard hsub ((G.edgeSpan S).outEdges_finite v)).trans h1.le,
                 (Set.ncard_le_ncard hsub' ((G.edgeSpan S).inEdges_finite v)).trans h2.le⟩
        · constructor
          · have h0 : (G.restrictEdges T).outdeg v = 0 := by
              rw [outdeg_eq_zero_iff]; intro e he hs
              rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src] at hs
              apply hv; rw [edgeSpan_vertexSet]
              exact ⟨hs ▸ G.src_mem he.1, e, ⟨he.1, hTS.1 he.2⟩, Or.inl hs⟩
            omega
          · have h0 : (G.restrictEdges T).indeg v = 0 := by
              rw [indeg_eq_zero_iff]; intro e he ht
              rw [restrictEdges_edgeSet] at he; rw [restrictEdges_tgt] at ht
              apply hv; rw [edgeSpan_vertexSet]
              exact ⟨ht ▸ G.tgt_mem he.1, e, ⟨he.1, hTS.1 he.2⟩, Or.inr ht⟩
            omega
      · intro C hC hCcyc
        have hCsubS : C.IsSubgraph (G.edgeSpan S) := by
          refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
          · have hout : 0 < C.outdeg v := by rw [(hCcyc.2.2 v hv).1]; exact Nat.zero_lt_one
            obtain ⟨e, he, hs⟩ := (C.outdeg_pos_iff v).mp hout
            have heT := hC.2.1 he; rw [restrictEdges_edgeSet] at heT
            rw [edgeSpan_vertexSet]
            have hvG : v ∈ G.vertexSet := by
              have := hC.1 hv; rwa [restrictEdges_vertexSet] at this
            have hse := (hC.2.2 e he).1; rw [restrictEdges_src] at hse
            exact ⟨hvG, e, ⟨heT.1, hTS.1 heT.2⟩, Or.inl (hse.symm.trans hs)⟩
          · have heT := hC.2.1 he; rw [restrictEdges_edgeSet] at heT
            exact hEspan.symm ▸ hTS.1 heT.2
          · simpa using hC.2.2 e he
        have hEq := (hCcyc.eq_of_isSubgraph hcyc hCsubS).2
        have hST : S ⊆ T := by
          rw [← hEspan, ← hEq]
          intro e he
          have heT := hC.2.1 he; rw [restrictEdges_edgeSet] at heT
          exact heT.2
        exact hTS.2 hST

/-- Proposition `prop:minimal`: a subset `S ⊆ E(G)` is minimal among non-multipath edge sets of
`G` iff its edge-induced subgraph is a linear sink, a linear source, or a coherently oriented
cycle (possibly a loop). -/
theorem prop_minimal (G : MPDigraph V E) (S : Set E) :
    Minimal (fun T : Set E ↦ T ⊆ G.edgeSet ∧ ¬ G.IsMultipathSet T) S ↔
      G.IsMultipathCircuitSet S := by
  constructor
  · rintro ⟨⟨hSG, hnotmp⟩, hmin⟩
    by_cases hloop : (G.restrictEdges S).Loopless
    · by_cases hdeg : ∀ v ∈ (G.restrictEdges S).vertexSet,
          (G.restrictEdges S).outdeg v ≤ 1 ∧ (G.restrictEdges S).indeg v ≤ 1
      · have hex : ∃ C : MPDigraph V E,
            C.IsSubgraph (G.restrictEdges S) ∧ C.IsCoherentCycleGraph := by
          by_contra hno
          push Not at hno
          exact hnotmp ⟨hSG, hloop, hdeg, hno⟩
        obtain ⟨C, hCsub, hCcyc⟩ := hex
        have hCS : C.edgeSet ⊆ S := fun e he ↦ by
          have := hCsub.2.1 he; rw [restrictEdges_edgeSet] at this; exact this.2
        have hCspan : G.IsMultipathCircuitSet C.edgeSet :=
          ⟨hCS.trans hSG, Or.inr (Or.inr (edgeSpan_of_coherentCycle
            (hCsub.trans (G.restrictEdges_isSpanningSubgraph S).1) hCcyc))⟩
        have hSC : S ⊆ C.edgeSet :=
          hmin ⟨hCS.trans hSG, not_isMultipathSet_of_circuit hCspan⟩ hCS
        rwa [Subset.antisymm hSC hCS]
      · push Not at hdeg
        obtain ⟨v, _, hbad⟩ := hdeg
        by_cases hout : (G.restrictEdges S).outdeg v ≤ 1
        · have hin : ¬ (G.restrictEdges S).indeg v ≤ 1 := Nat.not_le.mpr (hbad hout)
          rw [indeg_le_one_iff] at hin
          push Not at hin
          obtain ⟨e₁, he₁, e₂, he₂, ht₁, ht₂, hne⟩ := hin
          have he₁' := he₁; rw [restrictEdges_edgeSet] at he₁'
          have he₂' := he₂; rw [restrictEdges_edgeSet] at he₂'
          have hpair : ({e₁, e₂} : Set E) ⊆ S := Set.pair_subset he₁'.2 he₂'.2
          have hpairG : ({e₁, e₂} : Set E) ⊆ G.edgeSet := hpair.trans hSG
          have hsink : (G.edgeSpan {e₁, e₂}).IsLinearSink := by
            have h1 := isLinearSink_pair hloop he₁ he₂ hne (ht₁.trans ht₂.symm)
            have hEinter : (G.restrictEdges S).edgeSet ∩ {e₁, e₂} = G.edgeSet ∩ {e₁, e₂} := by
              rw [restrictEdges_edgeSet, Set.inter_eq_right.mpr hSG,
                Set.inter_eq_right.mpr hpair, Set.inter_eq_right.mpr hpairG]
            have hEq : (G.restrictEdges S).edgeSpan {e₁, e₂} = G.edgeSpan {e₁, e₂} := by
              ext : 1
              · simp
              · simp only [edgeSpan_vertexSet, restrictEdges_vertexSet, restrictEdges_src,
                  restrictEdges_tgt, hEinter]
              · simp only [edgeSpan_edgeSet, hEinter]
            rwa [hEq] at h1
          have hcirc : G.IsMultipathCircuitSet {e₁, e₂} := ⟨hpairG, Or.inl hsink⟩
          have hSsub := hmin ⟨hpairG, not_isMultipathSet_of_circuit hcirc⟩ hpair
          rwa [Subset.antisymm hSsub hpair]
        · rw [outdeg_le_one_iff] at hout
          push Not at hout
          obtain ⟨e₁, he₁, e₂, he₂, hs₁, hs₂, hne⟩ := hout
          have he₁' := he₁; rw [restrictEdges_edgeSet] at he₁'
          have he₂' := he₂; rw [restrictEdges_edgeSet] at he₂'
          have hpair : ({e₁, e₂} : Set E) ⊆ S := Set.pair_subset he₁'.2 he₂'.2
          have hpairG : ({e₁, e₂} : Set E) ⊆ G.edgeSet := hpair.trans hSG
          have hsrc : (G.edgeSpan {e₁, e₂}).IsLinearSource := by
            have h1 := isLinearSource_pair hloop he₁ he₂ hne (hs₁.trans hs₂.symm)
            have hEinter : (G.restrictEdges S).edgeSet ∩ {e₁, e₂} = G.edgeSet ∩ {e₁, e₂} := by
              rw [restrictEdges_edgeSet, Set.inter_eq_right.mpr hSG,
                Set.inter_eq_right.mpr hpair, Set.inter_eq_right.mpr hpairG]
            have hEq : (G.restrictEdges S).edgeSpan {e₁, e₂} = G.edgeSpan {e₁, e₂} := by
              ext : 1
              · simp
              · simp only [edgeSpan_vertexSet, restrictEdges_vertexSet, restrictEdges_src,
                  restrictEdges_tgt, hEinter]
              · simp only [edgeSpan_edgeSet, hEinter]
            rwa [hEq] at h1
          have hcirc : G.IsMultipathCircuitSet {e₁, e₂} := ⟨hpairG, Or.inr (Or.inl hsrc)⟩
          have hSsub := hmin ⟨hpairG, not_isMultipathSet_of_circuit hcirc⟩ hpair
          rwa [Subset.antisymm hSsub hpair]
    · rw [loopless_def] at hloop
      push Not at hloop
      obtain ⟨e, he, hst⟩ := hloop
      rw [restrictEdges_edgeSet] at he
      rw [restrictEdges_src, restrictEdges_tgt] at hst
      have heG : e ∈ G.edgeSet := he.1
      have heS : e ∈ S := he.2
      have hcyc : (G.edgeSpan {e}).IsCoherentCycleGraph := by
        have hE : (G.edgeSpan {e}).edgeSet = {e} := by
          rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr heG)]
        have hV : (G.edgeSpan {e}).vertexSet = {G.src e} := by
          ext v; rw [edgeSpan_vertexSet]
          simp only [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr heG),
            mem_singleton_iff, exists_eq_left, hst, or_self]
          exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ G.tgt_mem heG, h.symm⟩⟩
        refine ⟨⟨G.src e, hV.symm ▸ rfl⟩,
          Graph.connected_of_vertexSet_eq_singleton (by rw [toGraph_vertexSet, hV]), ?_⟩
        intro v hv
        rw [hV, mem_singleton_iff] at hv; subst hv
        constructor
        · rw [outdeg_def]
          have : (G.edgeSpan {e}).outEdges (G.src e) = {e} := by
            ext a; rw [mem_outEdges, hE, edgeSpan_src, mem_singleton_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]⟩⟩
          rw [this, Set.ncard_singleton]
        · rw [indeg_def]
          have : (G.edgeSpan {e}).inEdges (G.src e) = {e} := by
            ext a; rw [mem_inEdges, hE, edgeSpan_tgt, mem_singleton_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; exact hst.symm⟩⟩
          rw [this, Set.ncard_singleton]
      have hcirc : G.IsMultipathCircuitSet {e} :=
        ⟨Set.singleton_subset_iff.mpr heG, Or.inr (Or.inr hcyc)⟩
      have hSsub := hmin ⟨Set.singleton_subset_iff.mpr heG,
        not_isMultipathSet_of_circuit hcirc⟩ (Set.singleton_subset_iff.mpr heS)
      rwa [Subset.antisymm hSsub (Set.singleton_subset_iff.mpr heS)]
  · intro hS
    refine ⟨⟨hS.1, not_isMultipathSet_of_circuit hS⟩, fun T hT hTS ↦ ?_⟩
    by_contra hnot
    exact hT.2 (proper_subset_isMultipathSet_of_circuit hS ⟨hTS, hnot⟩)

/-- Corollary `cor:circ`: if `M` is the multipath matroid of `G`, then the circuits of `M` are
precisely the candidate circuit sets `G.IsMultipathCircuitSet`. -/
theorem cor_circ {G : MPDigraph V E} {M : Matroid E}
    (hE : M.E = G.edgeSet) (hI : ∀ I : Set E, M.Indep I ↔ G.IsMultipathSet I) (C : Set E) :
    M.IsCircuit C ↔ G.IsMultipathCircuitSet C := by
  rw [← G.prop_minimal C, Matroid.isCircuit_def]
  have hEq : M.Dep = fun T : Set E ↦ T ⊆ G.edgeSet ∧ ¬ G.IsMultipathSet T := by
    ext T; rw [Matroid.dep_iff, hE, hI, and_comm]
  rw [hEq]

/-- Every multipath of a subgraph `H ≤ G` is a multipath of `G`, and conversely any multipath of
`G` whose edges lie in `E(H)` is a multipath of `H`. -/
theorem IsSubgraph.isMultipathSet_iff {H G : MPDigraph V E} (h : H.IsSubgraph G) {I : Set E}
    (hIH : I ⊆ H.edgeSet) :
    H.IsMultipathSet I ↔ G.IsMultipathSet I := by
  have hsubHG : (H.restrictEdges I).IsSubgraph (G.restrictEdges I) :=
    ⟨by simpa using h.1,
     by simp only [restrictEdges_edgeSet]; exact Set.inter_subset_inter_left I h.2.1,
     fun e he ↦ by rw [restrictEdges_edgeSet] at he; simpa using h.2.2 e he.1⟩
  constructor
  · intro ⟨_, hHmp⟩
    refine ⟨hIH.trans h.2.1, ?_, ?_, ?_⟩
    · intro e he
      rw [restrictEdges_edgeSet] at he
      have heH : e ∈ (H.restrictEdges I).edgeSet := by
        rw [restrictEdges_edgeSet]; exact ⟨hIH he.2, he.2⟩
      have ⟨hs, ht⟩ := h.2.2 e (hIH he.2)
      rw [restrictEdges_src, restrictEdges_tgt, ← hs, ← ht]
      simpa using hHmp.1 e heH
    · intro v _
      by_cases hv : v ∈ H.vertexSet
      · have hout : (G.restrictEdges I).outEdges v = (H.restrictEdges I).outEdges v := by
          ext e; simp only [mem_outEdges, restrictEdges_edgeSet, restrictEdges_src]
          constructor
          · rintro ⟨⟨_, heI⟩, hs⟩
            exact ⟨⟨hIH heI, heI⟩, (h.2.2 e (hIH heI)).1.trans hs⟩
          · rintro ⟨⟨heH, heI⟩, hs⟩
            exact ⟨⟨h.2.1 heH, heI⟩, (h.2.2 e heH).1.symm.trans hs⟩
        have hin : (G.restrictEdges I).inEdges v = (H.restrictEdges I).inEdges v := by
          ext e; simp only [mem_inEdges, restrictEdges_edgeSet, restrictEdges_tgt]
          constructor
          · rintro ⟨⟨_, heI⟩, ht⟩
            exact ⟨⟨hIH heI, heI⟩, (h.2.2 e (hIH heI)).2.trans ht⟩
          · rintro ⟨⟨heH, heI⟩, ht⟩
            exact ⟨⟨h.2.1 heH, heI⟩, (h.2.2 e heH).2.symm.trans ht⟩
        rw [outdeg_def, indeg_def, hout, hin, ← outdeg_def, ← indeg_def]
        exact hHmp.2.1 v (by rwa [restrictEdges_vertexSet])
      · constructor
        · have h0 : (G.restrictEdges I).outdeg v = 0 := by
            rw [outdeg_eq_zero_iff]; intro e he hs
            rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src] at hs
            exact hv (hs ▸ (h.2.2 e (hIH he.2)).1 ▸ H.src_mem (hIH he.2))
          omega
        · have h0 : (G.restrictEdges I).indeg v = 0 := by
            rw [indeg_eq_zero_iff]; intro e he ht
            rw [restrictEdges_edgeSet] at he; rw [restrictEdges_tgt] at ht
            exact hv (ht ▸ (h.2.2 e (hIH he.2)).2 ▸ H.tgt_mem (hIH he.2))
          omega
    · intro C hC hCcyc
      have hCsubH : C.IsSubgraph (H.restrictEdges I) := by
        refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
        · have hout : 0 < C.outdeg v := by rw [(hCcyc.2.2 v hv).1]; exact Nat.zero_lt_one
          obtain ⟨e, he, hs⟩ := (C.outdeg_pos_iff v).mp hout
          have heI := hC.2.1 he; rw [restrictEdges_edgeSet] at heI
          have heH := hIH heI.2
          have h1 := (hC.2.2 e he).1; rw [restrictEdges_src] at h1
          have h2 := (h.2.2 e heH).1
          rw [restrictEdges_vertexSet, ← hs, h1, ← h2]
          exact H.src_mem heH
        · have heI := hC.2.1 he; rw [restrictEdges_edgeSet] at heI
          rw [restrictEdges_edgeSet]; exact ⟨hIH heI.2, heI.2⟩
        · have heI := hC.2.1 he; rw [restrictEdges_edgeSet] at heI
          have heH := hIH heI.2
          have ⟨h1, h2⟩ := hC.2.2 e he
          rw [restrictEdges_src] at h1; rw [restrictEdges_tgt] at h2
          have ⟨h3, h4⟩ := h.2.2 e heH
          rw [restrictEdges_src, restrictEdges_tgt]
          exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
      exact hHmp.2.2 C hCsubH hCcyc
  · intro ⟨_, hGmp⟩
    exact ⟨hIH, hGmp.mono_subgraph hsubHG⟩

/-- Remark `rmk:circ`: if `H ≤ G` is a subgraph and `G` yields a multipath matroid, then `H` also
yields a multipath matroid (obtained by restricting `M_G` to `E(H)`). -/
theorem rmk_circ {H G : MPDigraph V E} (h : H.IsSubgraph G) (hG : G.IsMultipathMatroid) :
    H.IsMultipathMatroid := by
  obtain ⟨M, hME, hMI⟩ := hG
  refine ⟨M ↾ H.edgeSet, Matroid.restrict_ground_eq, fun I ↦ ?_⟩
  rw [Matroid.restrict_indep_iff, hMI]
  constructor
  · rintro ⟨hIG, hIH⟩; exact (h.isMultipathSet_iff hIH).mpr hIG
  · intro hIH; exact ⟨(h.isMultipathSet_iff hIH.1).mp hIH, hIH.1⟩

end MinimalCircuits

end MPDigraph

end Papers.arxiv_2409_14528
