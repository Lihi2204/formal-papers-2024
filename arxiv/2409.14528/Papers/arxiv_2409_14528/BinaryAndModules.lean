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

public import Papers.arxiv_2409_14528.Components
public import Papers.arxiv_2409_14528.DynamicalModules
public import Papers.arxiv_2409_14528.MatroidsTutte

/-!
# Binary Property and Dynamical-Module Classification of Multipath Matroids

This module formalizes the first half of Section 4.2 of the paper:
- Theorem (L1119): every multipath matroid `M_G` is binary (`thm_isBinary`), via Welsh's
  symmetric-difference circuit criterion;
- Transitivity of dynamical regions (`IsDynamicalRegion.trans`) and self-modularity
  (`IsDynamicalModule.self`);
- Proposition `prop:modules`: a connected loopless MP-digraph that is not a coherently oriented
  cycle and has a unique dynamical module is a sink or a source (`prop_modules`);
- Corollary `cor:modules`: its multipath matroid equals `unifOn E(G) 1` (`cor_modules`);
- Corollary `cor:dinregions`: dynamical modules of a connected loopless non-cycle MP-digraph are
  sinks, sources, or single edges (`cor_dinregions`).

All declarations live strictly inside `namespace Papers.«arxiv-2409.14528»`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid Function
open scoped Graph Matroid

namespace MPDigraph

variable {V E : Type*}

/-! ### 1. Multipath Matroids Are Binary (Theorem, Section 4.2, L1119) -/

private lemma loop_singleton_isCircuit {G : MPDigraph V E} (hG : G.IsMPDigraph)
    {e : E} (he : e ∈ G.edgeSet) (hst : G.src e = G.tgt e) :
    (G.multipathMatroid hG).IsCircuit {e} := by
  rw [multipathMatroid_isCircuit_iff]
  refine ⟨singleton_subset_iff.mpr he, Or.inr (Or.inr ?_)⟩
  have hVeq : (G.edgeSpan {e}).vertexSet = {G.src e} := by
    ext v; rw [edgeSpan_vertexSet, inter_eq_right.mpr (singleton_subset_iff.mpr he)]
    constructor
    · rintro ⟨_, f, rfl, h | h⟩
      · exact h.symm
      · exact (hst.trans h).symm
    · rintro rfl; exact ⟨G.src_mem he, e, rfl, Or.inl rfl⟩
  have hEeq : (G.edgeSpan {e}).edgeSet = {e} := by
    rw [edgeSpan_edgeSet, inter_eq_right.mpr (singleton_subset_iff.mpr he)]
  refine ⟨⟨G.src e, by rw [hVeq]; rfl⟩, ?_, fun v hv ↦ ?_⟩
  · rw [connected_iff_forall_reachable]
    refine ⟨⟨G.src e, by rw [hVeq]; rfl⟩, fun u w hu hw ↦ ?_⟩
    rw [hVeq] at hu hw; rcases hu with rfl; rcases hw with rfl
    exact Graph.Reachable.refl (by rw [toGraph_vertexSet, hVeq]; rfl)
  · rw [hVeq] at hv; rcases hv with rfl
    constructor
    · rw [outdeg_def]
      have : (G.edgeSpan {e}).outEdges (G.src e) = {e} := by
        ext f; simp only [mem_outEdges, edgeSpan_edgeSet, mem_inter_iff,
          mem_singleton_iff, edgeSpan_src]
        exact ⟨fun h ↦ h.1.2, fun h ↦ by subst h; exact ⟨⟨he, rfl⟩, rfl⟩⟩
      rw [this, Set.ncard_singleton]
    · rw [indeg_def]
      have : (G.edgeSpan {e}).inEdges (G.src e) = {e} := by
        ext f; simp only [mem_inEdges, edgeSpan_edgeSet, mem_inter_iff,
          mem_singleton_iff, edgeSpan_tgt]
        exact ⟨fun h ↦ h.1.2, fun h ↦ by subst h; exact ⟨⟨he, rfl⟩, hst.symm⟩⟩
      rw [this, Set.ncard_singleton]

private lemma nonloopCycle_eq_of_isCircuit_inter {G : MPDigraph V E} (hG : G.IsMPDigraph)
    {C₁ C₂ : Set E} (hC₁ : (G.multipathMatroid hG).IsCircuit C₁)
    (hC₂ : (G.multipathMatroid hG).IsCircuit C₂)
    (hcyc₁ : (G.edgeSpan C₁).IsNonloopCycleGraph)
    (hmeet : (C₁ ∩ C₂).Nonempty) : C₁ = C₂ := by
  have h1 := (G.multipathMatroid_isCircuit_iff hG C₁).mp hC₁
  have h2 := (G.multipathMatroid_isCircuit_iff hG C₂).mp hC₂
  obtain ⟨e₀, he₀1, he₀2⟩ := hmeet
  have hsub1 : (G.edgeSpan C₁).IsSubgraph G.delLoops := by
    refine ⟨by rw [delLoops_vertexSet]; exact (G.edgeSpan_isSubgraph C₁).1, fun e he ↦ ?_,
      fun e _ ↦ by rw [delLoops_src, delLoops_tgt, edgeSpan_src, edgeSpan_tgt]; exact ⟨rfl, rfl⟩⟩
    have he' : e ∈ C₁ := by rw [edgeSpan_edgeSet, inter_eq_right.mpr h1.1] at he; exact he
    have hnl := hcyc₁.1 e he; rw [edgeSpan_src, edgeSpan_tgt] at hnl
    rw [delLoops_edgeSet]; exact ⟨h1.1 he', hnl⟩
  have hcomp1 : (G.edgeSpan C₁).IsConnectedComponentOf G.delLoops :=
    hG.2 (G.edgeSpan C₁) hsub1 hcyc₁
  have hC₂_noloop : ∀ e ∈ C₂, G.src e ≠ G.tgt e := by
    intro e he hst
    have hloop := loop_singleton_isCircuit hG (h2.1 he) hst
    have hEq := hloop.eq_of_subset_isCircuit hC₂ (singleton_subset_iff.mpr he)
    have : e₀ = e := by simpa [← hEq] using he₀2
    have hnl0 := hcyc₁.1 e₀ (by rw [edgeSpan_edgeSet]; exact ⟨h1.1 he₀1, he₀1⟩)
    rw [edgeSpan_src, edgeSpan_tgt] at hnl0
    exact hnl0 (this ▸ hst)
  rcases h2.2 with hsink | hsrc | hcyc₂
  · obtain ⟨e₁, e₂, hne, hC₂eq, htgt, _, _⟩ := (isLinearSink_edgeSpan_iff h2.1).mp hsink
    have he1G : e₁ ∈ G.delLoops.edgeSet := by
      rw [delLoops_edgeSet]; exact ⟨h2.1 (by rw [hC₂eq]; simp), hC₂_noloop e₁ (by rw [hC₂eq]; simp)⟩
    have he2G : e₂ ∈ G.delLoops.edgeSet := by
      rw [delLoops_edgeSet]; exact ⟨h2.1 (by rw [hC₂eq]; simp), hC₂_noloop e₂ (by rw [hC₂eq]; simp)⟩
    have he₀1' : e₀ ∈ (G.edgeSpan C₁).edgeSet := by rw [edgeSpan_edgeSet]; exact ⟨h1.1 he₀1, he₀1⟩
    have h12_in : e₁ ∈ (G.edgeSpan C₁).edgeSet ∧ e₂ ∈ (G.edgeSpan C₁).edgeSet := by
      rw [hC₂eq] at he₀2
      rcases he₀2 with rfl | rfl
      · refine ⟨he₀1', hcomp1.2.2 e₂ he2G (Or.inr ?_)⟩
        rw [delLoops_tgt, ← htgt, ← edgeSpan_tgt G C₁]; exact (G.edgeSpan C₁).tgt_mem he₀1'
      · refine ⟨hcomp1.2.2 e₁ he1G (Or.inr ?_), he₀1'⟩
        rw [delLoops_tgt, htgt, ← edgeSpan_tgt G C₁]; exact (G.edgeSpan C₁).tgt_mem he₀1'
    have hdeg := (hcyc₁.2.2.2 (G.tgt e₁)
      ((edgeSpan_tgt G C₁ e₁) ▸ (G.edgeSpan C₁).tgt_mem h12_in.1)).2
    have hle : (G.edgeSpan C₁).indeg (G.tgt e₁) ≤ 1 := by omega
    have := (indeg_le_one_iff _ _).mp hle e₁ h12_in.1 e₂ h12_in.2
      (edgeSpan_tgt G C₁ e₁) ((edgeSpan_tgt G C₁ e₂).trans htgt.symm)
    exact absurd this hne
  · obtain ⟨e₁, e₂, hne, hC₂eq, hsrc, _, _⟩ := (isLinearSource_edgeSpan_iff h2.1).mp hsrc
    have he1G : e₁ ∈ G.delLoops.edgeSet := by
      rw [delLoops_edgeSet]; exact ⟨h2.1 (by rw [hC₂eq]; simp), hC₂_noloop e₁ (by rw [hC₂eq]; simp)⟩
    have he2G : e₂ ∈ G.delLoops.edgeSet := by
      rw [delLoops_edgeSet]; exact ⟨h2.1 (by rw [hC₂eq]; simp), hC₂_noloop e₂ (by rw [hC₂eq]; simp)⟩
    have he₀1' : e₀ ∈ (G.edgeSpan C₁).edgeSet := by rw [edgeSpan_edgeSet]; exact ⟨h1.1 he₀1, he₀1⟩
    have h12_in : e₁ ∈ (G.edgeSpan C₁).edgeSet ∧ e₂ ∈ (G.edgeSpan C₁).edgeSet := by
      rw [hC₂eq] at he₀2
      rcases he₀2 with rfl | rfl
      · refine ⟨he₀1', hcomp1.2.2 e₂ he2G (Or.inl ?_)⟩
        rw [delLoops_src, ← hsrc, ← edgeSpan_src G C₁]; exact (G.edgeSpan C₁).src_mem he₀1'
      · refine ⟨hcomp1.2.2 e₁ he1G (Or.inl ?_), he₀1'⟩
        rw [delLoops_src, hsrc, ← edgeSpan_src G C₁]; exact (G.edgeSpan C₁).src_mem he₀1'
    have hdeg := (hcyc₁.2.2.2 (G.src e₁)
      ((edgeSpan_src G C₁ e₁) ▸ (G.edgeSpan C₁).src_mem h12_in.1)).1
    have hle : (G.edgeSpan C₁).outdeg (G.src e₁) ≤ 1 := by omega
    have := (outdeg_le_one_iff _ _).mp hle e₁ h12_in.1 e₂ h12_in.2
      (edgeSpan_src G C₁ e₁) ((edgeSpan_src G C₁ e₂).trans hsrc.symm)
    exact absurd this hne
  · have hsub2 : (G.edgeSpan C₂).IsSubgraph G.delLoops := by
      refine ⟨by rw [delLoops_vertexSet]; exact (G.edgeSpan_isSubgraph C₂).1, fun e he ↦ ?_,
        fun e _ ↦ by rw [delLoops_src, delLoops_tgt, edgeSpan_src, edgeSpan_tgt]; exact ⟨rfl, rfl⟩⟩
      have he' : e ∈ C₂ := by rw [edgeSpan_edgeSet, inter_eq_right.mpr h2.1] at he; exact he
      rw [delLoops_edgeSet]; exact ⟨h2.1 he', hC₂_noloop e he'⟩
    have hC₂_sub_C₁ : C₂ ⊆ C₁ := by
      intro e he
      have he' : e ∈ (G.edgeSpan C₂).edgeSet := by rw [edgeSpan_edgeSet]; exact ⟨h2.1 he, he⟩
      have he₀2' : e₀ ∈ (G.edgeSpan C₂).edgeSet := by rw [edgeSpan_edgeSet]; exact ⟨h2.1 he₀2, he₀2⟩
      have hv₀ : (G.edgeSpan C₂).src e₀ ∈ (G.edgeSpan C₁).vertexSet := by
        rw [edgeSpan_src, ← edgeSpan_src G C₁]
        exact (G.edgeSpan C₁).src_mem (by rw [edgeSpan_edgeSet]; exact ⟨h1.1 he₀1, he₀1⟩)
      have hr : (G.edgeSpan C₂).toGraph.Reachable
          ((G.edgeSpan C₂).src e₀) ((G.edgeSpan C₂).src e) :=
        hcyc₂.2.1.reachable (by rw [toGraph_vertexSet]; exact (G.edgeSpan C₂).src_mem he₀2')
          (by rw [toGraph_vertexSet]; exact (G.edgeSpan C₂).src_mem he')
      obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
      have hwalk : ∀ {a b}, (G.edgeSpan C₂).toGraph.Walk a b →
          a ∈ (G.edgeSpan C₁).vertexSet → b ∈ (G.edgeSpan C₁).vertexSet := by
        intro a b w
        induction w with
        | nil => intro ha; exact ha
        | @cons a b c f hf w' ih =>
          intro ha; apply ih
          rw [toGraph_isLink] at hf
          have hfG := hsub2.2.1 hf.1
          rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hf1 := hcomp1.2.2 f hfG
              (Or.inl (by rw [delLoops_src, ← edgeSpan_src G C₂]; exact ha))
            rw [edgeSpan_tgt, ← edgeSpan_tgt G C₁]; exact (G.edgeSpan C₁).tgt_mem hf1
          · have hf1 := hcomp1.2.2 f hfG
              (Or.inr (by rw [delLoops_tgt, ← edgeSpan_tgt G C₂]; exact ha))
            rw [edgeSpan_src, ← edgeSpan_src G C₁]; exact (G.edgeSpan C₁).src_mem hf1
      have hv : (G.edgeSpan C₂).src e ∈ (G.edgeSpan C₁).vertexSet := hwalk w hv₀
      have he1 := hcomp1.2.2 e (hsub2.2.1 he')
        (Or.inl (by rw [delLoops_src, ← edgeSpan_src G C₂]; exact hv))
      rw [edgeSpan_edgeSet, inter_eq_right.mpr h1.1] at he1; exact he1
    exact (hC₂.eq_of_subset_isCircuit hC₁ hC₂_sub_C₁).symm

/-- Theorem (Section 4.2, L1119): every multipath matroid `M_G` of an MP-digraph `G` is binary. -/
theorem thm_isBinary (G : MPDigraph V E) (hG : G.IsMPDigraph) :
    (G.multipathMatroid hG).IsBinary := by
  have : (G.multipathMatroid hG).Finite := G.multipathMatroid_finite hG
  rw [isBinary_iff_forall_isCircuit_symmDiff]
  intro C₁ C₂ hC₁ hC₂ hne
  by_cases hdisj : Disjoint C₁ C₂
  · refine ⟨C₁, hC₁, fun e he ↦ Or.inl ⟨he, Set.disjoint_left.mp hdisj he⟩⟩
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨e₀, he₀1, he₀2⟩ := hdisj
    have h1 := (G.multipathMatroid_isCircuit_iff hG C₁).mp hC₁
    have h2 := (G.multipathMatroid_isCircuit_iff hG C₂).mp hC₂
    have hnotcyc : ∀ {A B : Set E}, (G.multipathMatroid hG).IsCircuit A →
        (G.multipathMatroid hG).IsCircuit B → A ≠ B → (A ∩ B).Nonempty →
        ¬ (G.edgeSpan A).IsCoherentCycleGraph := by
      intro A B hA hB hAB hABne hAcyc
      by_cases hloop : (G.edgeSpan A).Loopless
      · exact hAB (nonloopCycle_eq_of_isCircuit_inter hG hA hB ⟨hloop, hAcyc⟩ hABne)
      · obtain ⟨f, hfA', hst⟩ : ∃ f ∈ (G.edgeSpan A).edgeSet,
            (G.edgeSpan A).src f = (G.edgeSpan A).tgt f := by
          by_contra hall; push Not at hall; exact hloop hall
        have hAsub := ((G.multipathMatroid_isCircuit_iff hG A).mp hA).1
        rw [edgeSpan_edgeSet, inter_eq_right.mpr hAsub] at hfA'
        rw [edgeSpan_src, edgeSpan_tgt] at hst
        have hsing := loop_singleton_isCircuit hG (hAsub hfA') hst
        have hAeq := hsing.eq_of_subset_isCircuit hA (singleton_subset_iff.mpr hfA')
        obtain ⟨x, hxA, hxB⟩ := hABne
        rw [← hAeq] at hxA
        exact hAB (hA.eq_of_subset_isCircuit hB
          (by rw [← hAeq]; exact singleton_subset_iff.mpr (hxA ▸ hxB)))
    have h1not := hnotcyc hC₁ hC₂ hne ⟨e₀, he₀1, he₀2⟩
    have h2not := hnotcyc hC₂ hC₁ hne.symm ⟨e₀, he₀2, he₀1⟩
    have hno_mix : ∀ {A B : Set E}, A ⊆ G.edgeSet → B ⊆ G.edgeSet →
        (G.edgeSpan A).IsLinearSink → (G.edgeSpan B).IsLinearSource →
        ¬ (A ∩ B).Nonempty := by
      intro A B hAG hBG hAsink hBsrc ⟨e, heA, heB⟩
      obtain ⟨a₁, a₂, hane, hAeq, hatgt, hanl₁, hanl₂⟩ := (isLinearSink_edgeSpan_iff hAG).mp hAsink
      obtain ⟨b₁, b₂, hbne, hBeq, hbsrc, hbnl₁, hbnl₂⟩ := (isLinearSource_edgeSpan_iff hBG).mp hBsrc
      have ⟨a, haG, hae, hat, hanl⟩ :
          ∃ a ∈ G.edgeSet, a ≠ e ∧ G.tgt a = G.tgt e ∧ G.src a ≠ G.tgt a := by
        rw [hAeq] at heA
        rcases heA with rfl | rfl
        · exact ⟨a₂, hAG (by rw [hAeq]; simp), hane.symm, hatgt.symm, hanl₂⟩
        · exact ⟨a₁, hAG (by rw [hAeq]; simp), hane, hatgt, hanl₁⟩
      have ⟨b, hbG, hbe, hbs, hbnl⟩ :
          ∃ b ∈ G.edgeSet, b ≠ e ∧ G.src b = G.src e ∧ G.src b ≠ G.tgt b := by
        rw [hBeq] at heB
        rcases heB with rfl | rfl
        · exact ⟨b₂, hBG (by rw [hBeq]; simp), hbne.symm, hbsrc.symm, hbnl₂⟩
        · exact ⟨b₁, hBG (by rw [hBeq]; simp), hbne, hbsrc, hbnl₁⟩
      have henl : G.src e ≠ G.tgt e := by
        rw [hAeq] at heA; rcases heA with rfl | rfl
        · exact hanl₁
        · exact hanl₂
      have heG : e ∈ G.edgeSet := hAG heA
      have hsa_ne : G.src a ≠ G.src e := fun h ↦ hae (G.simple_nonloop haG heG h hat hanl)
      have htb_ne : G.tgt b ≠ G.tgt e := fun h ↦ hbe (G.simple_nonloop hbG heG hbs h hbnl)
      have hane_te : G.src a ≠ G.tgt e := hat ▸ hanl
      by_cases hcross : G.src a = G.tgt b
      · apply hG.1.1
        refine ⟨G.src a, G.src e, G.tgt e, hsa_ne, hane_te, henl,
          ⟨hsa_ne.symm, b, hbG, hbs, hcross.symm⟩,
          ⟨hane_te, a, haG, rfl, hat⟩,
          ⟨henl, e, heG, rfl, rfl⟩⟩
      · apply hG.1.2.1
        refine ⟨G.src a, G.tgt e, G.src e, G.tgt b,
          hane_te, hsa_ne, hcross, henl.symm, htb_ne.symm, hbs ▸ hbnl,
          ⟨hane_te, a, haG, rfl, hat⟩,
          ⟨henl, e, heG, rfl, rfl⟩,
          ⟨hbs ▸ hbnl, b, hbG, hbs, rfl⟩⟩
    rcases h1.2 with h1sink | h1src | h1cyc
    · rcases h2.2 with h2sink | h2src | h2cyc
      · obtain ⟨a₁, a₂, hane, hAeq, hatgt, hanl₁, hanl₂⟩ :=
          (isLinearSink_edgeSpan_iff h1.1).mp h1sink
        obtain ⟨b₁, b₂, hbne, hBeq, hbtgt, hbnl₁, hbnl₂⟩ :=
          (isLinearSink_edgeSpan_iff h2.1).mp h2sink
        have ⟨a, haA, hae, hat, hanl⟩ :
            ∃ a ∈ C₁, a ≠ e₀ ∧ G.tgt a = G.tgt e₀ ∧ G.src a ≠ G.tgt a := by
          rw [hAeq] at he₀1; rcases he₀1 with rfl | rfl
          · exact ⟨a₂, by rw [hAeq]; simp, hane.symm, hatgt.symm, hanl₂⟩
          · exact ⟨a₁, by rw [hAeq]; simp, hane, hatgt, hanl₁⟩
        have ⟨b, hbB, hbe, hbt, hbnl⟩ :
            ∃ b ∈ C₂, b ≠ e₀ ∧ G.tgt b = G.tgt e₀ ∧ G.src b ≠ G.tgt b := by
          rw [hBeq] at he₀2; rcases he₀2 with rfl | rfl
          · exact ⟨b₂, by rw [hBeq]; simp, hbne.symm, hbtgt.symm, hbnl₂⟩
          · exact ⟨b₁, by rw [hBeq]; simp, hbne, hbtgt, hbnl₁⟩
        have hC1eq : C₁ = {e₀, a} := by
          rw [hAeq] at he₀1 haA ⊢
          rcases he₀1 with rfl | rfl <;> rcases haA with rfl | rfl
          · exact absurd rfl hae
          · rfl
          · rw [Set.pair_comm]
          · exact absurd rfl hae
        have hC2eq : C₂ = {e₀, b} := by
          rw [hBeq] at he₀2 hbB ⊢
          rcases he₀2 with rfl | rfl <;> rcases hbB with rfl | rfl
          · exact absurd rfl hbe
          · rfl
          · rw [Set.pair_comm]
          · exact absurd rfl hbe
        have hab : a ≠ b := fun h ↦ hne (by rw [hC1eq, hC2eq, h])
        refine ⟨{a, b}, ?_, ?_⟩
        · rw [multipathMatroid_isCircuit_iff]
          refine ⟨pair_subset (h1.1 haA) (h2.1 hbB), Or.inl ?_⟩
          rw [isLinearSink_edgeSpan_iff (pair_subset (h1.1 haA) (h2.1 hbB))]
          exact ⟨a, b, hab, rfl, hat.trans hbt.symm, hanl, hbnl⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact Or.inl ⟨haA, by rw [hC2eq]; simp [hae, hab]⟩
          · exact Or.inr ⟨hbB, by rw [hC1eq]; simp [hbe, hab.symm]⟩
      · exact absurd ⟨e₀, he₀1, he₀2⟩ (hno_mix h1.1 h2.1 h1sink h2src)
      · exact absurd h2cyc h2not
    · rcases h2.2 with h2sink | h2src | h2cyc
      · exact absurd ⟨e₀, he₀2, he₀1⟩ (hno_mix h2.1 h1.1 h2sink h1src)
      · obtain ⟨a₁, a₂, hane, hAeq, hasrc, hanl₁, hanl₂⟩ :=
          (isLinearSource_edgeSpan_iff h1.1).mp h1src
        obtain ⟨b₁, b₂, hbne, hBeq, hbsrc, hbnl₁, hbnl₂⟩ :=
          (isLinearSource_edgeSpan_iff h2.1).mp h2src
        have ⟨a, haA, hae, has, hanl⟩ :
            ∃ a ∈ C₁, a ≠ e₀ ∧ G.src a = G.src e₀ ∧ G.src a ≠ G.tgt a := by
          rw [hAeq] at he₀1; rcases he₀1 with rfl | rfl
          · exact ⟨a₂, by rw [hAeq]; simp, hane.symm, hasrc.symm, hanl₂⟩
          · exact ⟨a₁, by rw [hAeq]; simp, hane, hasrc, hanl₁⟩
        have ⟨b, hbB, hbe, hbs, hbnl⟩ :
            ∃ b ∈ C₂, b ≠ e₀ ∧ G.src b = G.src e₀ ∧ G.src b ≠ G.tgt b := by
          rw [hBeq] at he₀2; rcases he₀2 with rfl | rfl
          · exact ⟨b₂, by rw [hBeq]; simp, hbne.symm, hbsrc.symm, hbnl₂⟩
          · exact ⟨b₁, by rw [hBeq]; simp, hbne, hbsrc, hbnl₁⟩
        have hC1eq : C₁ = {e₀, a} := by
          rw [hAeq] at he₀1 haA ⊢
          rcases he₀1 with rfl | rfl <;> rcases haA with rfl | rfl
          · exact absurd rfl hae
          · rfl
          · rw [Set.pair_comm]
          · exact absurd rfl hae
        have hC2eq : C₂ = {e₀, b} := by
          rw [hBeq] at he₀2 hbB ⊢
          rcases he₀2 with rfl | rfl <;> rcases hbB with rfl | rfl
          · exact absurd rfl hbe
          · rfl
          · rw [Set.pair_comm]
          · exact absurd rfl hbe
        have hab : a ≠ b := fun h ↦ hne (by rw [hC1eq, hC2eq, h])
        refine ⟨{a, b}, ?_, ?_⟩
        · rw [multipathMatroid_isCircuit_iff]
          refine ⟨pair_subset (h1.1 haA) (h2.1 hbB), Or.inr (Or.inl ?_)⟩
          rw [isLinearSource_edgeSpan_iff (pair_subset (h1.1 haA) (h2.1 hbB))]
          exact ⟨a, b, hab, rfl, has.trans hbs.symm, hanl, hbnl⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact Or.inl ⟨haA, by rw [hC2eq]; simp [hae, hab]⟩
          · exact Or.inr ⟨hbB, by rw [hC1eq]; simp [hbe, hab.symm]⟩
      · exact absurd h2cyc h2not
    · exact absurd h1cyc h1not

/-! ### 2. Classification of Dynamical Modules (`prop:modules`, `cor:modules`, `cor:dinregions`) -/

/-- A dynamical region `S` of a dynamical region `M` of `G` is itself a dynamical region of `G`. -/
theorem IsDynamicalRegion.trans {G M S : MPDigraph V E}
    (hM : G.IsDynamicalRegion M) (hS : M.IsDynamicalRegion S) :
    G.IsDynamicalRegion S := by
  have hSG : S.IsSubgraph G := hS.1.trans hM.1
  refine ⟨hSG, hS.2.1, hS.2.2.1, ?_, ?_⟩
  · intro v ⟨hvS, hvCGS⟩
    rw [complement_vertexSet] at hvCGS
    obtain ⟨hvG, e₀, ⟨he₀G, he₀notS⟩, hinc₀⟩ := hvCGS
    by_cases hvMS : v ∈ M.boundary S
    · have ⟨hMu, hSs, hCMSs⟩ := hS.2.2.2.1 v hvMS
      have hGu : G.IsUnstableVertex v :=
        ⟨hvG, lt_of_lt_of_le hMu.2.1 (hM.1.indeg_le v), lt_of_lt_of_le hMu.2.2 (hM.1.outdeg_le v)⟩
      have hnot_bdyM : v ∉ G.boundary M := fun hvBM ↦ by
        rcases (hM.2.2.2.1 v hvBM).2.1.2 with h0 | h0
        · have := hMu.2.1; omega
        · have := hMu.2.2; omega
      have hinc_in_M : ∀ f ∈ G.edgeSet, (G.src f = v ∨ G.tgt f = v) → f ∈ M.edgeSet := by
        intro f hfG hincf
        by_contra hfnotM
        exact hnot_bdyM ⟨hS.1.1 hvS,
          by rw [complement_vertexSet]; exact ⟨hvG, f, ⟨hfG, hfnotM⟩, hincf⟩⟩
      refine ⟨hGu, hSs,
        ⟨by rw [complement_vertexSet]; exact ⟨hvG, e₀, ⟨he₀G, he₀notS⟩, hinc₀⟩, ?_⟩⟩
      rcases hCMSs.2 with h0 | h0
      · left; rw [indeg_eq_zero_iff]; intro f hfCGS htf
        rw [complement_edgeSet] at hfCGS; rw [complement_tgt] at htf
        have hfM := hinc_in_M f hfCGS.1 (Or.inr htf)
        exact ((M.complement S).indeg_eq_zero_iff v).mp h0 f
          (by rw [complement_edgeSet]; exact ⟨hfM, hfCGS.2⟩)
          ((complement_tgt _ _ _).trans ((hM.1.2.2 f hfM).2.trans htf))
      · right; rw [outdeg_eq_zero_iff]; intro f hfCGS hsf
        rw [complement_edgeSet] at hfCGS; rw [complement_src] at hsf
        have hfM := hinc_in_M f hfCGS.1 (Or.inl hsf)
        exact ((M.complement S).outdeg_eq_zero_iff v).mp h0 f
          (by rw [complement_edgeSet]; exact ⟨hfM, hfCGS.2⟩)
          ((complement_src _ _ _).trans ((hM.1.2.2 f hfM).1.trans hsf))
    · have hno_MS : ∀ f ∈ M.edgeSet, f ∉ S.edgeSet → G.src f ≠ v ∧ G.tgt f ≠ v := by
        intro f hfM hfnotS
        have ⟨hs, ht⟩ := hM.1.2.2 f hfM
        constructor
        · intro h; exact hvMS ⟨hvS, by
            rw [complement_vertexSet]
            exact ⟨hS.1.1 hvS, f, ⟨hfM, hfnotS⟩, Or.inl (hs.trans h)⟩⟩
        · intro h; exact hvMS ⟨hvS, by
            rw [complement_vertexSet]
            exact ⟨hS.1.1 hvS, f, ⟨hfM, hfnotS⟩, Or.inr (ht.trans h)⟩⟩
      have he₀notM : e₀ ∉ M.edgeSet := fun he₀M ↦ by
        have h := hno_MS e₀ he₀M he₀notS
        rcases hinc₀ with h1 | h1
        · exact h.1 h1
        · exact h.2 h1
      have hvBM : v ∈ G.boundary M :=
        ⟨hS.1.1 hvS, by rw [complement_vertexSet]; exact ⟨hvG, e₀, ⟨he₀G, he₀notM⟩, hinc₀⟩⟩
      have ⟨hGu, hMs, hCGMs⟩ := hM.2.2.2.1 v hvBM
      have hSs : S.IsStableVertex v := by
        refine ⟨hvS, ?_⟩
        rcases hMs.2 with h0 | h0
        · left; have := hS.1.indeg_le v; omega
        · right; have := hS.1.outdeg_le v; omega
      refine ⟨hGu, hSs,
        ⟨by rw [complement_vertexSet]; exact ⟨hvG, e₀, ⟨he₀G, he₀notS⟩, hinc₀⟩, ?_⟩⟩
      rcases hCGMs.2 with h0 | h0
      · left; rw [indeg_eq_zero_iff]; intro f hfCGS htf
        rw [complement_edgeSet] at hfCGS; rw [complement_tgt] at htf
        have hfnotM : f ∉ M.edgeSet := fun hfM ↦ (hno_MS f hfM hfCGS.2).2 htf
        exact ((G.complement M).indeg_eq_zero_iff v).mp h0 f
          (by rw [complement_edgeSet]; exact ⟨hfCGS.1, hfnotM⟩) ((complement_tgt _ _ _).trans htf)
      · right; rw [outdeg_eq_zero_iff]; intro f hfCGS hsf
        rw [complement_edgeSet] at hfCGS; rw [complement_src] at hsf
        have hfnotM : f ∉ M.edgeSet := fun hfM ↦ (hno_MS f hfM hfCGS.2).1 hsf
        exact ((G.complement M).outdeg_eq_zero_iff v).mp h0 f
          (by rw [complement_edgeSet]; exact ⟨hfCGS.1, hfnotM⟩) ((complement_src _ _ _).trans hsf)
  · intro C hCG hCcyc ⟨e, heS, heC⟩
    have hCM : C.IsSubgraph M := hM.2.2.2.2 C hCG hCcyc ⟨e, hS.1.2.1 heS, heC⟩
    exact hS.2.2.2.2 C hCM hCcyc ⟨e, heS, heC⟩

/-- If `M` is a dynamical module of `G`, then `M` is a dynamical module of itself. -/
theorem IsDynamicalModule.self {G M : MPDigraph V E} (hM : G.IsDynamicalModule M) :
    M.IsDynamicalModule M := by
  refine ⟨⟨IsSubgraph.refl M, hM.1.2.1, hM.1.2.2.1, ?_, fun C hC _ _ ↦ hC⟩, fun S hS hSM ↦ ?_⟩
  · intro v ⟨_, hvCM⟩
    rw [complement_vertexSet] at hvCM
    obtain ⟨_, e, ⟨heM, henotM⟩, _⟩ := hvCM
    exact absurd heM henotM
  · exact hM.2 S (hM.1.trans hS) hSM

/-- A connected loopless MP-digraph that is not a coherently oriented cycle contains no coherently
oriented cycle at all. -/
theorem no_coherentCycle_of_connected_loopless {G : MPDigraph V E}
    (hG : G.IsMPDigraph) (hconn : G.Connected) (hloop : G.Loopless)
    (hnotcyc : ¬ G.IsCoherentCycleGraph) :
    ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph := by
  intro C hCG hCcyc
  have hCnl : C.Loopless := fun e he hst ↦
    hloop e (hCG.2.1 he) ((hCG.2.2 e he).1.symm.trans (hst.trans (hCG.2.2 e he).2))
  have hCsubD : C.IsSubgraph G.delLoops :=
    ⟨by rw [delLoops_vertexSet]; exact hCG.1,
     fun e he ↦ by rw [delLoops_edgeSet]; exact ⟨hCG.2.1 he, hloop e (hCG.2.1 he)⟩,
     fun e he ↦ by rw [delLoops_src, delLoops_tgt]; exact hCG.2.2 e he⟩
  have hCcomp : C.IsConnectedComponentOf G.delLoops := hG.2 C hCsubD ⟨hCnl, hCcyc⟩
  have hdel_eq : G.delLoops.edgeSet = G.edgeSet := by
    ext e; rw [delLoops_edgeSet]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hloop e h⟩⟩
  have hVeq : C.vertexSet = G.vertexSet := by
    refine Subset.antisymm hCG.1 fun v hv ↦ ?_
    obtain ⟨v₀, hv₀⟩ := hCcyc.1
    have hr : G.toGraph.Reachable v₀ v :=
      hconn.reachable (by rw [toGraph_vertexSet]; exact hCG.1 hv₀)
        (by rw [toGraph_vertexSet]; exact hv)
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    have hwalk : ∀ {a b}, G.toGraph.Walk a b → a ∈ C.vertexSet → b ∈ C.vertexSet := by
      intro a b w
      induction w with
      | nil => intro ha; exact ha
      | @cons a b c f hf w' ih =>
        intro ha; apply ih
        rw [toGraph_isLink] at hf
        have hfD : f ∈ G.delLoops.edgeSet := by rw [hdel_eq]; exact hf.1
        rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hfC := hCcomp.2.2 f hfD (Or.inl (by rw [delLoops_src]; exact ha))
          rw [← (hCG.2.2 f hfC).2]; exact C.tgt_mem hfC
        · have hfC := hCcomp.2.2 f hfD (Or.inr (by rw [delLoops_tgt]; exact ha))
          rw [← (hCG.2.2 f hfC).1]; exact C.src_mem hfC
    exact hwalk w hv₀
  have hEeq : C.edgeSet = G.edgeSet := by
    refine Subset.antisymm hCG.2.1 fun e he ↦ ?_
    exact hCcomp.2.2 e (by rw [hdel_eq]; exact he)
      (Or.inl (by rw [delLoops_src, hVeq]; exact G.src_mem he))
  apply hnotcyc
  refine ⟨hVeq ▸ hCcyc.1, hconn, fun v hv ↦ ?_⟩
  have hout : C.outdeg v = G.outdeg v := by
    rw [outdeg_def, outdeg_def]; congr 1; ext e
    simp only [mem_outEdges, hEeq]
    constructor
    · rintro ⟨he, hs⟩; exact ⟨he, (hCG.2.2 e (hEeq.symm ▸ he)).1.symm.trans hs⟩
    · rintro ⟨he, hs⟩; exact ⟨he, (hCG.2.2 e (hEeq.symm ▸ he)).1.trans hs⟩
  have hin : C.indeg v = G.indeg v := by
    rw [indeg_def, indeg_def]; congr 1; ext e
    simp only [mem_inEdges, hEeq]
    constructor
    · rintro ⟨he, ht⟩; exact ⟨he, (hCG.2.2 e (hEeq.symm ▸ he)).2.symm.trans ht⟩
    · rintro ⟨he, ht⟩; exact ⟨he, (hCG.2.2 e (hEeq.symm ▸ he)).2.trans ht⟩
  rw [← hout, ← hin]; exact hCcyc.2.2 v (hVeq.symm ▸ hv)

private lemma inEdges_edgeSpan_isDynamicalRegion {G : MPDigraph V E}
    (hG : G.IsMPDigraph) (hloop : G.Loopless)
    (hnoCyc : ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph)
    {v : V} (hv : 2 ≤ G.indeg v) :
    G.IsDynamicalRegion (G.edgeSpan (G.inEdges v)) := by
  let S := G.edgeSpan (G.inEdges v)
  have hSsub : G.inEdges v ⊆ G.edgeSet := fun _ h ↦ h.1
  have hSE : S.edgeSet = G.inEdges v := by rw [edgeSpan_edgeSet, inter_eq_right.mpr hSsub]
  have hSne : S.edgeSet.Nonempty := by
    rw [hSE]; obtain ⟨e, he, hte⟩ := (G.indeg_pos_iff v).mp (by omega); exact ⟨e, he, hte⟩
  have hSconn : S.Connected := by
    obtain ⟨e₀, he₀⟩ := hSne
    have hvS : v ∈ S.vertexSet := by
      have h := S.tgt_mem he₀; change S.tgt e₀ ∈ S.vertexSet at h
      rw [edgeSpan_tgt] at h
      have ht := (hSE ▸ he₀).2; rwa [ht] at h
    rw [connected_iff_forall_reachable]
    refine ⟨⟨v, hvS⟩, fun a b ha hb ↦ ?_⟩
    have hreach : ∀ u ∈ S.vertexSet, S.toGraph.Reachable u v := by
      intro u hu
      rw [edgeSpan_vertexSet, inter_eq_right.mpr hSsub] at hu
      obtain ⟨_, e, ⟨heG, hte⟩, hsu | htu⟩ := hu
      · have heS : e ∈ S.edgeSet := hSE ▸ ⟨heG, hte⟩
        exact Graph.IsLink.reachable (e := e) (by
          rw [toGraph_isLink]
          exact ⟨heS, Or.inl ⟨(edgeSpan_src _ _ _).trans hsu, (edgeSpan_tgt _ _ _).trans hte⟩⟩)
      · rw [← htu, hte]; exact Graph.Reachable.refl (by rw [toGraph_vertexSet]; exact hvS)
    exact (hreach a ha).trans (hreach b hb).symm
  refine ⟨G.edgeSpan_isSubgraph _, hSconn, hSne, ?_,
    fun C hCG hCcyc _ ↦ absurd hCcyc (hnoCyc C hCG)⟩
  intro w ⟨hwS, hwCS⟩
  rw [complement_vertexSet] at hwCS
  obtain ⟨hwG, f₀, ⟨hf₀G, hf₀notS⟩, hinc₀⟩ := hwCS
  by_cases hwv : w = v
  · subst hwv
    have hSout0 : S.outdeg w = 0 := by
      rw [outdeg_eq_zero_iff]; intro e heS hse
      rw [hSE] at heS; rw [edgeSpan_src] at hse
      exact hloop e heS.1 (hse.trans heS.2.symm)
    have hCSin0 : (G.complement S).indeg w = 0 := by
      rw [indeg_eq_zero_iff]; intro e heCS hte
      rw [complement_edgeSet, hSE] at heCS; rw [complement_tgt] at hte
      exact heCS.2 ⟨heCS.1, hte⟩
    have hf₀out : G.src f₀ = w := by
      rcases hinc₀ with h | h
      · exact h
      · exfalso; rw [hSE] at hf₀notS; exact hf₀notS ⟨hf₀G, h⟩
    refine ⟨⟨hwG, by omega, (G.outdeg_pos_iff w).mpr ⟨f₀, hf₀G, hf₀out⟩⟩,
      ⟨hwS, Or.inr hSout0⟩,
      ⟨by rw [complement_vertexSet]; exact ⟨hwG, f₀, ⟨hf₀G, hf₀notS⟩, hinc₀⟩, Or.inl hCSin0⟩⟩
  · have hwS' := hwS; rw [edgeSpan_vertexSet, inter_eq_right.mpr hSsub] at hwS'
    obtain ⟨_, e₁, ⟨he₁G, hte₁⟩, hse₁ | hte₁'⟩ := hwS'
    · have hCSout0 : (G.complement S).outdeg w = 0 := by
        rw [outdeg_eq_zero_iff]; intro f hfCS hsf
        rw [complement_edgeSet, hSE] at hfCS; rw [complement_src] at hsf
        have hv' : 2 ≤ (G.inEdges v).ncard := by rwa [← indeg_def]
        obtain ⟨e₂, ⟨he₂G, hte₂⟩, he₂ne⟩ : ∃ e₂ ∈ G.inEdges v, e₂ ≠ e₁ := by
          by_contra hall; push Not at hall
          have hsub : G.inEdges v ⊆ {e₁} := fun x hx ↦ hall x hx
          have := Set.ncard_le_ncard hsub (Set.finite_singleton e₁)
          rw [Set.ncard_singleton] at this; omega
        have hsrc_ne : G.src e₂ ≠ w := fun h ↦
          he₂ne (G.simple_nonloop he₂G he₁G (h.trans hse₁.symm)
            (hte₂.trans hte₁.symm) (hloop e₂ he₂G))
        have htf_ne_v : G.tgt f ≠ v := fun h ↦ hfCS.2 ⟨hfCS.1, h⟩
        have htf_ne_w : G.tgt f ≠ w := fun h ↦ hloop f hfCS.1 (hsf.trans h.symm)
        have hse₂_ne_v : G.src e₂ ≠ v := fun h ↦ hloop e₂ he₂G (h.trans hte₂.symm)
        by_cases hcross : G.tgt f = G.src e₂
        · apply hG.1.1
          refine ⟨G.src e₂, w, v, hsrc_ne, hse₂_ne_v, hwv,
            ⟨hsrc_ne.symm, f, hfCS.1, hsf, hcross⟩,
            ⟨hse₂_ne_v, e₂, he₂G, rfl, hte₂⟩,
            ⟨hwv, e₁, he₁G, hse₁, hte₁⟩⟩
        · apply hG.1.2.1
          refine ⟨G.src e₂, v, w, G.tgt f,
            hse₂_ne_v, hsrc_ne, Ne.symm hcross, Ne.symm hwv, Ne.symm htf_ne_v, Ne.symm htf_ne_w,
            ⟨hse₂_ne_v, e₂, he₂G, rfl, hte₂⟩,
            ⟨hwv, e₁, he₁G, hse₁, hte₁⟩,
            ⟨Ne.symm htf_ne_w, f, hfCS.1, hsf, rfl⟩⟩
      have hSin0 : S.indeg w = 0 := by
        rw [indeg_eq_zero_iff]; intro e heS hte
        rw [hSE] at heS; rw [edgeSpan_tgt] at hte
        exact hwv (hte.symm.trans heS.2)
      have hf₀in : G.tgt f₀ = w := by
        rcases hinc₀ with h | h
        · exfalso
          exact ((G.complement S).outdeg_eq_zero_iff w).mp hCSout0 f₀
            (by rw [complement_edgeSet]; exact ⟨hf₀G, hf₀notS⟩) ((complement_src _ _ _).trans h)
        · exact h
      refine ⟨⟨hwG, (G.indeg_pos_iff w).mpr ⟨f₀, hf₀G, hf₀in⟩,
          (G.outdeg_pos_iff w).mpr ⟨e₁, he₁G, hse₁⟩⟩,
        ⟨hwS, Or.inl hSin0⟩,
        ⟨by rw [complement_vertexSet]; exact ⟨hwG, f₀, ⟨hf₀G, hf₀notS⟩, hinc₀⟩, Or.inr hCSout0⟩⟩
    · exact absurd (hte₁'.symm.trans hte₁) hwv

private lemma reverse_isDynamicalRegion_iff {G R : MPDigraph V E} :
    G.reverse.IsDynamicalRegion R.reverse ↔ G.IsDynamicalRegion R := by
  have hcomp : G.reverse.complement R.reverse = (G.complement R).reverse := by
    apply MPDigraph.ext
    · cases hm : (G.reverse.complement R.reverse).toMultigraph with
      | mk s t =>
        have hs : s = (G.complement R).reverse.src := funext fun e ↦
          (congrArg (fun m ↦ m.src e) hm.symm).trans (by
            change (G.reverse.complement R.reverse).src e = (G.complement R).reverse.src e
            simp)
        have ht : t = (G.complement R).reverse.tgt := funext fun e ↦
          (congrArg (fun m ↦ m.tgt e) hm.symm).trans (by
            change (G.reverse.complement R.reverse).tgt e = (G.complement R).reverse.tgt e
            simp)
        rw [hs, ht]
    · ext v; simp only [complement_vertexSet, reverse_vertexSet, reverse_edgeSet, reverse_src,
        reverse_tgt, mem_ofPred_eq, or_comm]
    · ext e; simp
  have hbdy : G.reverse.boundary R.reverse = G.boundary R := by
    change R.reverse.vertexSet ∩ (G.reverse.complement R.reverse).vertexSet =
      R.vertexSet ∩ (G.complement R).vertexSet
    rw [hcomp, reverse_vertexSet, reverse_vertexSet]
  have hst : ∀ H : MPDigraph V E, ∀ v, H.reverse.IsStableVertex v ↔ H.IsStableVertex v :=
    fun H v ↦ by
      change (v ∈ H.reverse.vertexSet ∧ (H.reverse.indeg v = 0 ∨ H.reverse.outdeg v = 0)) ↔
        (v ∈ H.vertexSet ∧ (H.indeg v = 0 ∨ H.outdeg v = 0))
      rw [reverse_vertexSet, reverse_indeg, reverse_outdeg, or_comm]
  have hun : ∀ H : MPDigraph V E, ∀ v, H.reverse.IsUnstableVertex v ↔ H.IsUnstableVertex v :=
    fun H v ↦ by
      change (v ∈ H.reverse.vertexSet ∧ 0 < H.reverse.indeg v ∧ 0 < H.reverse.outdeg v) ↔
        (v ∈ H.vertexSet ∧ 0 < H.indeg v ∧ 0 < H.outdeg v)
      rw [reverse_vertexSet, reverse_indeg, reverse_outdeg, and_comm (a := 0 < H.outdeg v)]
  constructor
  · rintro ⟨hsub, hconn, hne, hb, hcyc⟩
    refine ⟨reverse_isSubgraph_iff.mp hsub, reverse_connected_iff.mp hconn,
      by rwa [reverse_edgeSet] at hne, fun v hv ↦ ?_, fun C hCG hCcyc ⟨e, heR, heC⟩ ↦ ?_⟩
    · have ⟨h1, h2, h3⟩ := hb v (hbdy.symm ▸ hv)
      rw [hcomp] at h3
      exact ⟨(hun G v).mp h1, (hst R v).mp h2, (hst (G.complement R) v).mp h3⟩
    · exact reverse_isSubgraph_iff.mp (hcyc C.reverse (reverse_isSubgraph_iff.mpr hCG)
        (reverse_isCoherentCycleGraph_iff.mpr hCcyc)
        ⟨e, by rw [reverse_edgeSet]; exact heR, by rw [reverse_edgeSet]; exact heC⟩)
  · rintro ⟨hsub, hconn, hne, hb, hcyc⟩
    refine ⟨reverse_isSubgraph_iff.mpr hsub, reverse_connected_iff.mpr hconn,
      by rw [reverse_edgeSet]; exact hne, fun v hv ↦ ?_, fun C hCG hCcyc ⟨e, heR, heC⟩ ↦ ?_⟩
    · have ⟨h1, h2, h3⟩ := hb v (hbdy ▸ hv)
      rw [hcomp]
      exact ⟨(hun G v).mpr h1, (hst R v).mpr h2, (hst (G.complement R) v).mpr h3⟩
    · have hC' : C.reverse.IsSubgraph G := by
        rw [← reverse_reverse G]; exact reverse_isSubgraph_iff.mpr hCG
      have hCR := hcyc C.reverse hC' (reverse_isCoherentCycleGraph_iff.mpr hCcyc)
        ⟨e, by rwa [reverse_edgeSet] at heR, by rw [reverse_edgeSet]; exact heC⟩
      rw [← reverse_reverse C]; exact reverse_isSubgraph_iff.mpr hCR

private lemma singleton_edgeSpan_isDynamicalRegion {G : MPDigraph V E}
    (hloop : G.Loopless)
    (hnoCyc : ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph)
    (hdeg : ∀ v, G.indeg v ≤ 1 ∧ G.outdeg v ≤ 1)
    {e : E} (he : e ∈ G.edgeSet) :
    G.IsDynamicalRegion (G.edgeSpan {e}) := by
  let S := G.edgeSpan {e}
  have hSE : S.edgeSet = {e} := by
    rw [edgeSpan_edgeSet, inter_eq_right.mpr (singleton_subset_iff.mpr he)]
  have hSV : S.vertexSet = {G.src e, G.tgt e} := by
    ext v; rw [edgeSpan_vertexSet, inter_eq_right.mpr (singleton_subset_iff.mpr he)]
    constructor
    · rintro ⟨_, f, rfl, h | h⟩
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (rfl | rfl)
      · exact ⟨G.src_mem he, e, rfl, Or.inl rfl⟩
      · exact ⟨G.tgt_mem he, e, rfl, Or.inr rfl⟩
  have hSconn : S.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨G.src e, by rw [hSV]; simp⟩, fun a b ha hb ↦ ?_⟩
    have hlink : S.toGraph.IsLink e (G.src e) (G.tgt e) := by
      rw [toGraph_isLink]
      exact ⟨by rw [hSE]; rfl, Or.inl ⟨edgeSpan_src _ _ _, edgeSpan_tgt _ _ _⟩⟩
    rw [hSV] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Graph.Reachable.refl (by rw [toGraph_vertexSet, hSV]; simp)
    · exact Graph.IsLink.reachable hlink
    · exact (Graph.IsLink.reachable hlink).symm
    · exact Graph.Reachable.refl (by rw [toGraph_vertexSet, hSV]; simp)
  refine ⟨G.edgeSpan_isSubgraph _, hSconn, ⟨e, by rw [hSE]; rfl⟩, ?_,
    fun C hCG hCcyc _ ↦ absurd hCcyc (hnoCyc C hCG)⟩
  intro w ⟨hwS, hwCS⟩
  rw [complement_vertexSet] at hwCS
  obtain ⟨hwG, f₀, ⟨hf₀G, hf₀notS⟩, hinc₀⟩ := hwCS
  have hf₀ne : f₀ ≠ e := by rw [hSE] at hf₀notS; exact hf₀notS
  rw [hSV] at hwS
  rcases hwS with rfl | rfl
  · have hCSout0 : (G.complement S).outdeg (G.src e) = 0 := by
      rw [outdeg_eq_zero_iff]; intro f hfCS hsf
      rw [complement_edgeSet, hSE] at hfCS; rw [complement_src] at hsf
      exact hfCS.2 ((outdeg_le_one_iff _ _).mp (hdeg (G.src e)).2 f hfCS.1 e he hsf rfl)
    have hSin0 : S.indeg (G.src e) = 0 := by
      rw [indeg_eq_zero_iff]; intro f hfS htf
      rw [hSE] at hfS; have hfe : f = e := hfS; rw [hfe, edgeSpan_tgt] at htf
      exact hloop e he htf.symm
    have hf₀in : G.tgt f₀ = G.src e := by
      rcases hinc₀ with h | h
      · exact absurd ((outdeg_le_one_iff _ _).mp (hdeg (G.src e)).2 f₀ hf₀G e he h rfl) hf₀ne
      · exact h
    refine ⟨⟨hwG, (G.indeg_pos_iff _).mpr ⟨f₀, hf₀G, hf₀in⟩, (G.outdeg_pos_iff _).mpr ⟨e, he, rfl⟩⟩,
      ⟨by rw [hSV]; simp, Or.inl hSin0⟩,
      ⟨by rw [complement_vertexSet]; exact ⟨hwG, f₀, ⟨hf₀G, hf₀notS⟩, hinc₀⟩, Or.inr hCSout0⟩⟩
  · have hCSin0 : (G.complement S).indeg (G.tgt e) = 0 := by
      rw [indeg_eq_zero_iff]; intro f hfCS htf
      rw [complement_edgeSet, hSE] at hfCS; rw [complement_tgt] at htf
      exact hfCS.2 ((indeg_le_one_iff _ _).mp (hdeg (G.tgt e)).1 f hfCS.1 e he htf rfl)
    have hSout0 : S.outdeg (G.tgt e) = 0 := by
      rw [outdeg_eq_zero_iff]; intro f hfS hsf
      rw [hSE] at hfS; have hfe : f = e := hfS; rw [hfe, edgeSpan_src] at hsf
      exact hloop e he hsf
    have hf₀out : G.src f₀ = G.tgt e := by
      rcases hinc₀ with h | h
      · exact h
      · exact absurd ((indeg_le_one_iff _ _).mp (hdeg (G.tgt e)).1 f₀ hf₀G e he h rfl) hf₀ne
    refine ⟨⟨hwG, (G.indeg_pos_iff _).mpr ⟨e, he, rfl⟩,
        (G.outdeg_pos_iff _).mpr ⟨f₀, hf₀G, hf₀out⟩⟩,
      ⟨by rw [hSV]; simp, Or.inr hSout0⟩,
      ⟨by rw [complement_vertexSet]; exact ⟨hwG, f₀, ⟨hf₀G, hf₀notS⟩, hinc₀⟩, Or.inl hCSin0⟩⟩

/-- Proposition `prop:modules`: a connected loopless MP-digraph that is not a coherently oriented
cycle and is a dynamical module of itself (unique dynamical module) is a sink or a source. -/
theorem prop_modules {G : MPDigraph V E} (hG : G.IsMPDigraph) (hconn : G.Connected)
    (hloop : G.Loopless) (hnotcyc : ¬ G.IsCoherentCycleGraph) (hmod : G.IsDynamicalModule G) :
    (∃ v, ∀ e ∈ G.edgeSet, G.tgt e = v) ∨ (∃ v, ∀ e ∈ G.edgeSet, G.src e = v) := by
  have hnoCyc := no_coherentCycle_of_connected_loopless hG hconn hloop hnotcyc
  by_cases hin : ∃ v, 2 ≤ G.indeg v
  · obtain ⟨v, hv⟩ := hin
    have hreg := inEdges_edgeSpan_isDynamicalRegion hG hloop hnoCyc hv
    have hsub := hmod.2 _ hreg (by rw [edgeSpan_edgeSet]; exact inter_subset_left)
    left; refine ⟨v, fun e he ↦ ?_⟩
    have := hsub he; rw [edgeSpan_edgeSet] at this; exact this.2.2
  · by_cases hout : ∃ v, 2 ≤ G.outdeg v
    · obtain ⟨v, hv⟩ := hout
      have hGrev : G.reverse.IsMPDigraph := (reverse_isMPDigraph_iff G).mpr hG
      have hloop_rev : G.reverse.Loopless := reverse_loopless_iff.mpr hloop
      have hnoCyc_rev : ∀ C : MPDigraph V E, C.IsSubgraph G.reverse → ¬ C.IsCoherentCycleGraph := by
        intro C hC hCcyc
        have hC' : C.reverse.IsSubgraph G := by
          rw [← reverse_reverse G]; exact reverse_isSubgraph_iff.mpr hC
        exact hnoCyc C.reverse hC' (reverse_isCoherentCycleGraph_iff.mpr hCcyc)
      have hv_rev : 2 ≤ G.reverse.indeg v := by rw [reverse_indeg]; exact hv
      have hreg_rev := inEdges_edgeSpan_isDynamicalRegion hGrev hloop_rev hnoCyc_rev hv_rev
      have hEq : (G.reverse.edgeSpan (G.reverse.inEdges v)).reverse =
          G.edgeSpan (G.outEdges v) := by
        apply MPDigraph.ext
        · cases hm : (G.reverse.edgeSpan (G.reverse.inEdges v)).reverse.toMultigraph with
          | mk s t =>
            have hs : s = (G.edgeSpan (G.outEdges v)).src := funext fun e ↦
              (congrArg (fun m ↦ m.src e) hm.symm).trans (by
                change (G.reverse.edgeSpan _).reverse.src e = (G.edgeSpan _).src e; simp)
            have ht : t = (G.edgeSpan (G.outEdges v)).tgt := funext fun e ↦
              (congrArg (fun m ↦ m.tgt e) hm.symm).trans (by
                change (G.reverse.edgeSpan _).reverse.tgt e = (G.edgeSpan _).tgt e; simp)
            rw [hs, ht]
        · ext u
          simp only [reverse_vertexSet, edgeSpan_vertexSet, reverse_edgeSet, reverse_src,
            reverse_tgt, reverse_inEdges, mem_ofPred_eq, or_comm]
        · ext e; simp [reverse_inEdges]
      have hreg : G.IsDynamicalRegion (G.edgeSpan (G.outEdges v)) := by
        rw [← reverse_isDynamicalRegion_iff, ← hEq, reverse_reverse]; exact hreg_rev
      have hsub := hmod.2 _ hreg (by rw [edgeSpan_edgeSet]; exact inter_subset_left)
      right; refine ⟨v, fun e he ↦ ?_⟩
      have := hsub he; rw [edgeSpan_edgeSet] at this; exact this.2.2
    · push Not at hin hout
      have hdeg : ∀ v, G.indeg v ≤ 1 ∧ G.outdeg v ≤ 1 := fun v ↦
        ⟨by have := hin v; omega, by have := hout v; omega⟩
      obtain ⟨e₀, he₀⟩ := hmod.1.2.2.1
      have hreg := singleton_edgeSpan_isDynamicalRegion hloop hnoCyc hdeg he₀
      have hsub := hmod.2 _ hreg (by rw [edgeSpan_edgeSet]; exact inter_subset_left)
      left; refine ⟨G.tgt e₀, fun e he ↦ ?_⟩
      have := hsub he; rw [edgeSpan_edgeSet] at this
      have : e = e₀ := this.2; rw [this]

/-- Corollary `cor:modules`: a connected loopless MP-digraph that is not a coherently oriented
cycle and has a unique dynamical module has multipath matroid equal to `unifOn E(G) 1`
(hence isomorphic to `U_{1, |E(G)|}`). -/
theorem cor_modules {G : MPDigraph V E} (hG : G.IsMPDigraph) (hconn : G.Connected)
    (hloop : G.Loopless) (hnotcyc : ¬ G.IsCoherentCycleGraph) (hmod : G.IsDynamicalModule G) :
    G.multipathMatroid hG = Matroid.unifOn G.edgeSet 1 := by
  have hstar := prop_modules hG hconn hloop hnotcyc hmod
  refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
  rw [multipathMatroid_indep_iff, Matroid.unifOn_indep_iff, Nat.cast_one]
  constructor
  · intro hI
    refine ⟨hI.1, ?_⟩
    rw [Set.encard_le_one_iff]
    intro e₁ e₂ he₁ he₂
    rcases hstar with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hvR : v ∈ (G.restrictEdges I).vertexSet := by
        rw [restrictEdges_vertexSet, ← hv e₁ (hI.1 he₁)]; exact G.tgt_mem (hI.1 he₁)
      exact (indeg_le_one_iff _ _).mp (hI.2.2.1 v hvR).2
        e₁ (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 he₁, he₁⟩)
        e₂ (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 he₂, he₂⟩)
        ((restrictEdges_tgt _ _ _).trans (hv e₁ (hI.1 he₁)))
        ((restrictEdges_tgt _ _ _).trans (hv e₂ (hI.1 he₂)))
    · have hvR : v ∈ (G.restrictEdges I).vertexSet := by
        rw [restrictEdges_vertexSet, ← hv e₁ (hI.1 he₁)]; exact G.src_mem (hI.1 he₁)
      exact (outdeg_le_one_iff _ _).mp (hI.2.2.1 v hvR).1
        e₁ (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 he₁, he₁⟩)
        e₂ (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 he₂, he₂⟩)
        ((restrictEdges_src _ _ _).trans (hv e₁ (hI.1 he₁)))
        ((restrictEdges_src _ _ _).trans (hv e₂ (hI.1 he₂)))
  · rintro ⟨hIG, hle⟩
    refine ⟨hIG, ?_, ?_, ?_⟩
    · intro e he; rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src, restrictEdges_tgt]
      exact hloop e he.1
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ _ _
        rw [restrictEdges_edgeSet] at he₁ he₂
        exact Set.encard_le_one_iff.mp hle e₁ e₂ he₁.2 he₂.2
      · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ _ _
        rw [restrictEdges_edgeSet] at he₁ he₂
        exact Set.encard_le_one_iff.mp hle e₁ e₂ he₁.2 he₂.2
    · intro C hC hCcyc
      exact no_coherentCycle_of_connected_loopless hG hconn hloop hnotcyc C
        (hC.trans (G.restrictEdges_isSpanningSubgraph I).1) hCcyc

/-- Corollary `cor:dinregions`: every dynamical module `M` of a connected loopless MP-digraph `G`
that is not a coherently oriented cycle is a sink, a source, or a single edge. -/
theorem cor_dinregions {G M : MPDigraph V E} (hG : G.IsMPDigraph) (hconn : G.Connected)
    (hloop : G.Loopless) (hnotcyc : ¬ G.IsCoherentCycleGraph) (hM : G.IsDynamicalModule M) :
    (∃ v, ∀ e ∈ M.edgeSet, M.tgt e = v) ∨ (∃ v, ∀ e ∈ M.edgeSet, M.src e = v) ∨
      M.edgeSet.ncard = 1 := by
  have hMMP : M.IsMPDigraph := (thm_boom M).mp (rmk_circ hM.1.1 ((thm_boom G).mpr hG))
  have hMloop : M.Loopless := fun e he hst ↦
    hloop e (hM.1.1.2.1 he) ((hM.1.1.2.2 e he).1.symm.trans (hst.trans (hM.1.1.2.2 e he).2))
  have hMnotcyc : ¬ M.IsCoherentCycleGraph :=
    no_coherentCycle_of_connected_loopless hG hconn hloop hnotcyc M hM.1.1
  rcases prop_modules hMMP hM.1.2.1 hMloop hMnotcyc hM.self with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end MPDigraph

end Papers.arxiv_2409_14528
