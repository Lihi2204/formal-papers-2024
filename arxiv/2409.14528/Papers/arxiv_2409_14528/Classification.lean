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

public import Papers.arxiv_2409_14528.ReversalAndLoops
public import PaperLib.Combinatorics.Matroid.CircuitAxioms

/-!
# Classification of Multipath Matroids (Theorem `thm:boom`)

This module formalizes the main classification theorem of Section 4.1 of Caputi–Collari–Di Trani:
- Counterexample to the literal `(MP2)` condition in Theorem `thm:boom` / Theorem 1.1 on a
  coherent 2-cycle with an attached loop (`thm_boom_literal_counterexample`);
- Theorem `thm:boom` for loopless digraphs (`thm_boom_loopless`);
- Repaired Theorem `thm:boom` / Theorem `thm:intro-multipath-matroid`:
  `G.IsMultipathMatroid ↔ G.IsMPDigraph`;
- Canonical `multipathMatroid` construction and its ground, independence, circuit, finiteness,
  uniqueness, and edge-reversal API.

All declarations live strictly inside `namespace Papers.arxiv_2409_14528`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid
open scoped Graph Matroid

namespace MPDigraph

variable {V E : Type*}

/-! ### 1. Counterexample to Literal `(MP2)` -/

/-- Counterexample digraph for the literal `(MP2)` condition in Theorem `thm:boom` / Theorem 1.1:
the coherent 2-cycle `C_2` on `{0, 1}` with an additional loop at vertex `0`. -/
def c2WithLoop : MPDigraph (Fin 2) (Fin 3) where
  toMultigraph :=
    { src := fun e ↦ if e = 1 then 1 else 0
      tgt := fun e ↦ if e = 0 then 1 else 0 }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop := by
    intro e₁ e₂ _ _ hs ht hne
    fin_cases e₁ <;> fin_cases e₂ <;> simp_all

/-- Counterexample to the literal statement of Theorem `thm:boom` / Theorem 1.1
(`matroidi.tex` lines 106–115, 677–684): `c2WithLoop` has a multipath matroid
(`M ≅ U_{1,2} ⊕ U_{0,1}`) and satisfies `(MP1)`, yet violates literal `(MP2)` because its
non-loop coherent 2-cycle `{0, 1}` is not a connected component of `c2WithLoop`. -/
theorem thm_boom_literal_counterexample :
    c2WithLoop.IsMultipathMatroid ∧ c2WithLoop.SatisfiesMP1 ∧
      ¬ c2WithLoop.SatisfiesMP2Literal := by
  let C2 := c2WithLoop.edgeSpan {0, 1}
  have hC2V : C2.vertexSet = Set.univ := by
    ext v; simp only [C2, edgeSpan_vertexSet, mem_ofPred_eq, mem_univ, iff_true]
    refine ⟨mem_univ _, 0, ⟨mem_univ _, Or.inl rfl⟩, ?_⟩
    fin_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hC2cyc : C2.IsCoherentCycleGraph := by
    refine ⟨⟨0, hC2V ▸ mem_univ _⟩, ?_, ?_⟩
    · rw [connected_iff_forall_reachable]
      refine ⟨⟨0, hC2V ▸ mem_univ _⟩, fun x y _ _ ↦ ?_⟩
      have h01 : C2.toGraph.IsLink 0 0 1 := by
        rw [toGraph_isLink, edgeSpan_edgeSet, edgeSpan_src, edgeSpan_tgt]
        exact ⟨⟨mem_univ _, Or.inl rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      fin_cases x <;> fin_cases y
      · exact Graph.Reachable.refl (by rw [toGraph_vertexSet, hC2V]; exact mem_univ _)
      · exact h01.reachable
      · exact h01.symm.reachable
      · exact Graph.Reachable.refl (by rw [toGraph_vertexSet, hC2V]; exact mem_univ _)
    · intro v _
      fin_cases v
      · dsimp only
        constructor
        · rw [outdeg_def]
          have : C2.outEdges 0 = {0} := by
            ext e; fin_cases e <;> simp [C2, mem_outEdges, c2WithLoop]
          change (C2.outEdges 0).ncard = 1; rw [this, Set.ncard_singleton]
        · rw [indeg_def]
          have : C2.inEdges 0 = {1} := by
            ext e; fin_cases e <;> simp [C2, mem_inEdges, c2WithLoop]
          change (C2.inEdges 0).ncard = 1; rw [this, Set.ncard_singleton]
      · dsimp only
        constructor
        · rw [outdeg_def]
          have : C2.outEdges 1 = {1} := by
            ext e; fin_cases e <;> simp [C2, mem_outEdges, c2WithLoop]
          change (C2.outEdges 1).ncard = 1; rw [this, Set.ncard_singleton]
        · rw [indeg_def]
          have : C2.inEdges 1 = {0} := by
            ext e; fin_cases e <;> simp [C2, mem_inEdges, c2WithLoop]
          change (C2.inEdges 1).ncard = 1; rw [this, Set.ncard_singleton]
  have hM : c2WithLoop.IsMultipathMatroid := by
    have hdisj : Disjoint (Matroid.unifOn ({0, 1} : Set (Fin 3)) 1).E
        (Matroid.loopyOn ({2} : Set (Fin 3))).E := by
      rw [Matroid.unifOn_ground, Matroid.loopyOn_ground, Set.disjoint_left]
      intro x hx₁ hx₂; rcases hx₁ with rfl | rfl <;> simp at hx₂
    refine ⟨(Matroid.unifOn ({0, 1} : Set (Fin 3)) 1).disjointSum
        (Matroid.loopyOn ({2} : Set (Fin 3))) hdisj, ?_, fun I ↦ ?_⟩
    · rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.loopyOn_ground]
      ext x; fin_cases x <;> simp [c2WithLoop]
    · rw [Matroid.disjointSum_indep_iff, Matroid.unifOn_ground, Matroid.loopyOn_ground,
        Matroid.unifOn_indep_iff, Matroid.loopyOn_indep_iff]
      constructor
      · rintro ⟨⟨_, hle⟩, h2, _⟩
        have h2not : (2 : Fin 3) ∉ I := fun h ↦
          Set.notMem_empty (2 : Fin 3) (h2 ▸ ⟨h, rfl⟩)
        have hIsub : I ⊆ ({0, 1} : Set (Fin 3)) := by
          intro x hx; fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx h2not
        have hcard : I.ncard ≤ 1 := by
          have h1 := hle
          rw [Set.inter_eq_left.mpr hIsub, ← (Set.toFinite I).cast_ncard_eq] at h1
          exact_mod_cast h1
        rcases Set.eq_empty_or_nonempty I with rfl | ⟨e, he⟩
        · exact c2WithLoop.isMultipathSet_empty
        · have hIeq : I = {e} := by
            ext x; simp only [mem_singleton_iff]
            exact ⟨fun hx ↦ (Set.ncard_le_one_iff (Set.toFinite I)).mp hcard hx he,
              fun h ↦ h ▸ he⟩
          rw [hIeq, isMultipathSet_singleton_iff]
          refine ⟨mem_univ _, ?_⟩
          have he01 : e ∈ ({0, 1} : Set (Fin 3)) := hIsub he
          rcases he01 with rfl | rfl <;> decide
      · intro hI
        have h2not : (2 : Fin 3) ∉ I := fun h2 ↦ by
          have heR : (2 : Fin 3) ∈ (c2WithLoop.restrictEdges I).edgeSet := by
            rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h2⟩
          exact hI.2.1 (2 : Fin 3) heR (by rw [restrictEdges_src, restrictEdges_tgt]; decide)
        have hIsub : I ⊆ ({0, 1} : Set (Fin 3)) := by
          intro x hx; fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx h2not
        have hnotboth : ¬ ((0 : Fin 3) ∈ I ∧ (1 : Fin 3) ∈ I) := by
          rintro ⟨h0, h1⟩
          have hC2sub : C2.IsSubgraph (c2WithLoop.restrictEdges I) := by
            refine ⟨by simp [C2, c2WithLoop], ?_, fun _ _ ↦ ⟨by simp [C2], by simp [C2]⟩⟩
            intro e he; rw [edgeSpan_edgeSet] at he
            rw [restrictEdges_edgeSet]
            exact ⟨mem_univ _, by rcases he.2 with rfl | rfl <;> assumption⟩
          exact hI.2.2.2 C2 hC2sub hC2cyc
        refine ⟨⟨Set.inter_subset_right, ?_⟩, ?_, fun x hx ↦ Or.inl (hIsub hx)⟩
        · rw [Set.inter_eq_left.mpr hIsub, ← (Set.toFinite I).cast_ncard_eq]
          have hcard : I.ncard ≤ 1 := by
            by_cases h0 : (0 : Fin 3) ∈ I
            · have hIeq : I = {0} := by
                ext x; simp only [mem_singleton_iff]
                exact ⟨fun hx ↦ by
                  rcases hIsub hx with rfl | rfl
                  · rfl
                  · exact absurd ⟨h0, hx⟩ hnotboth, fun h ↦ h ▸ h0⟩
              rw [hIeq, Set.ncard_singleton]
            · have hIsub1 : I ⊆ {1} := fun x hx ↦ by
                rcases hIsub hx with rfl | rfl
                · exact absurd hx h0
                · rfl
              exact (Set.ncard_le_ncard hIsub1 (Set.finite_singleton _)).trans
                (by rw [Set.ncard_singleton])
          exact_mod_cast hcard
        · ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
            not_and]
          rintro hx rfl; exact h2not hx
  have hMP1 : c2WithLoop.SatisfiesMP1 := by
    have hnoA : ∀ (v₀ v₁ v₂ : Fin 2), v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ → False := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨v₀, v₁, v₂, h01, h02, h12, _⟩; exact hnoA v₀ v₁ v₂ h01 h02 h12
    · rintro ⟨v₀, v₁, v₂, _, h01, h02, _, h12, _⟩; exact hnoA v₀ v₁ v₂ h01 h02 h12
    · rintro ⟨v₀, v₁, v₂, h01, h02, h12, _⟩; exact hnoA v₀ v₁ v₂ h01 h02 h12
    · rintro ⟨v₀, v₁, v₂, _, h01, h02, _, h12, _⟩; exact hnoA v₀ v₁ v₂ h01 h02 h12
  have hnotMP2 : ¬ c2WithLoop.SatisfiesMP2Literal := by
    intro hMP2
    have hC2nonloop : C2.IsNonloopCycleGraph := by
      refine ⟨?_, hC2cyc⟩
      intro e he; rw [edgeSpan_edgeSet] at he
      rcases he.2 with rfl | rfl <;> rw [edgeSpan_src, edgeSpan_tgt] <;> decide
    have hcomp := hMP2 C2 (c2WithLoop.edgeSpan_isSubgraph _) hC2nonloop
    have h2mem := hcomp.2.2 2 (mem_univ _) (Or.inl (hC2V ▸ mem_univ _))
    rw [edgeSpan_edgeSet] at h2mem
    rcases h2mem.2 with h | h <;> exact absurd h (by decide)
  exact ⟨hM, hMP1, hnotMP2⟩

/-! ### 2. Classification Theorem `thm:boom` -/

private lemma not_containsAvoidingA_of_isMultipathMatroid {G : MPDigraph V E}
    (hM : G.IsMultipathMatroid) : ¬ G.ContainsAvoidingA := by
  rintro ⟨v₀, v₁, v₂, h01, h02, h12, ⟨_, e₀, he₀, hs₀, ht₀⟩, ⟨_, e₁, he₁, hs₁, ht₁⟩,
    ⟨_, e₂, he₂, hs₂, ht₂⟩⟩
  obtain ⟨M, _, hMI⟩ := hM
  have he01 : e₀ ≠ e₁ := fun h ↦ h01 (hs₀.symm.trans ((congrArg G.src h).trans hs₁)).symm
  have he02 : e₀ ≠ e₂ := fun h ↦ h02 (ht₀.symm.trans ((congrArg G.tgt h).trans ht₂))
  have he12 : e₁ ≠ e₂ := fun h ↦ h01 (hs₁.symm.trans ((congrArg G.src h).trans hs₂))
  have hmp2 : G.IsMultipathSet {e₂} :=
    (G.isMultipathSet_singleton_iff e₂).mpr ⟨he₂, hs₂.symm ▸ ht₂.symm ▸ h12⟩
  have hmp01 : G.IsMultipathSet {e₀, e₁} := by
    refine ⟨fun e h ↦ by rcases h with rfl | rfl <;> assumption, ?_, ?_, ?_⟩
    · intro e he; rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src, restrictEdges_tgt]
      rcases he.2 with rfl | rfl
      · exact hs₀.symm ▸ ht₀.symm ▸ h01.symm
      · exact hs₁.symm ▸ ht₁.symm ▸ h02
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro a ha b hb hsa hsb
        rw [restrictEdges_edgeSet] at ha hb; rw [restrictEdges_src] at hsa hsb
        rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
        · rfl
        · exact absurd (hs₀.symm.trans (hsa.trans (hsb.symm.trans hs₁))) h01.symm
        · exact absurd (hs₁.symm.trans (hsa.trans (hsb.symm.trans hs₀))) h01
        · rfl
      · rw [indeg_le_one_iff]; intro a ha b hb hta htb
        rw [restrictEdges_edgeSet] at ha hb; rw [restrictEdges_tgt] at hta htb
        rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
        · rfl
        · exact absurd (ht₀.symm.trans (hta.trans (htb.symm.trans ht₁))) h02
        · exact absurd (ht₁.symm.trans (hta.trans (htb.symm.trans ht₀))) h02.symm
        · rfl
    · intro C hC hCcyc
      obtain ⟨e, he⟩ := hCcyc.edgeSet_nonempty
      have hout : 0 < C.outdeg (C.tgt e) := by
        rw [(hCcyc.2.2 _ (C.tgt_mem he)).1]; exact Nat.zero_lt_one
      obtain ⟨f, hf, hsf⟩ := (C.outdeg_pos_iff _).mp hout
      have he' := hC.2.1 he; rw [restrictEdges_edgeSet] at he'
      have hf' := hC.2.1 hf; rw [restrictEdges_edgeSet] at hf'
      have hst : G.src f = G.tgt e := by
        have h1 := (hC.2.2 f hf).1.symm.trans (hsf.trans (hC.2.2 e he).2)
        rwa [restrictEdges_src, restrictEdges_tgt] at h1
      rcases he'.2 with rfl | rfl <;> rcases hf'.2 with rfl | rfl
      · exact h01 (ht₀.symm.trans (hst.symm.trans hs₀))
      · have hout2 : 0 < C.outdeg (C.tgt f) := by
          rw [(hCcyc.2.2 _ (C.tgt_mem hf)).1]; exact Nat.zero_lt_one
        obtain ⟨g, hg, hsg⟩ := (C.outdeg_pos_iff _).mp hout2
        have hg' := hC.2.1 hg; rw [restrictEdges_edgeSet] at hg'
        have hst2 : G.src g = G.tgt f := by
          have h1 := (hC.2.2 g hg).1.symm.trans (hsg.trans (hC.2.2 f hf).2)
          rwa [restrictEdges_src, restrictEdges_tgt] at h1
        rcases hg'.2 with rfl | rfl
        · exact h12 (hs₀.symm.trans (hst2.trans ht₁))
        · exact h02 (hs₁.symm.trans (hst2.trans ht₁))
      · exact h12 (hs₀.symm.trans (hst.trans ht₁))
      · exact h02 (hs₁.symm.trans (hst.trans ht₁))
  have hlt : ({e₂} : Set E).encard < ({e₀, e₁} : Set E).encard := by
    rw [Set.encard_singleton, Set.encard_pair he01]; exact by decide
  obtain ⟨e, he, hins⟩ := ((hMI _).mpr hmp2).augment ((hMI _).mpr hmp01) hlt
  have hins_mp := (hMI _).mp hins
  rcases he.1 with h0 | h1
  · subst h0
    have hle := (hins_mp.2.2.1 v₁ (by rw [restrictEdges_vertexSet]; exact hs₀ ▸ G.src_mem he₀)).1
    have h0R : e ∈ (G.restrictEdges (insert e {e₂})).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨he₀, Or.inl rfl⟩
    have h2R : e₂ ∈ (G.restrictEdges (insert e {e₂})).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨he₂, Or.inr rfl⟩
    exact he02 ((outdeg_le_one_iff _ _).mp hle e h0R e₂ h2R
      ((restrictEdges_src _ _ _).trans hs₀) ((restrictEdges_src _ _ _).trans hs₂))
  · subst h1
    have hle := (hins_mp.2.2.1 v₂ (by rw [restrictEdges_vertexSet]; exact ht₁ ▸ G.tgt_mem he₁)).2
    have h1R : e ∈ (G.restrictEdges (insert e {e₂})).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨he₁, Or.inl rfl⟩
    have h2R : e₂ ∈ (G.restrictEdges (insert e {e₂})).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨he₂, Or.inr rfl⟩
    exact he12 ((indeg_le_one_iff _ _).mp hle e h1R e₂ h2R
      ((restrictEdges_tgt _ _ _).trans ht₁) ((restrictEdges_tgt _ _ _).trans ht₂))

private lemma not_containsAvoidingB_of_isMultipathMatroid {G : MPDigraph V E}
    (hM : G.IsMultipathMatroid) : ¬ G.ContainsAvoidingB := by
  rintro ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23,
    ⟨_, e₀, he₀, hs₀, ht₀⟩, ⟨_, e₁, he₁, hs₁, ht₁⟩, ⟨_, e₂, he₂, hs₂, ht₂⟩⟩
  obtain ⟨M, _, hMI⟩ := hM
  have he01 : e₀ ≠ e₁ := fun h ↦ h02 (hs₀.symm.trans ((congrArg G.src h).trans hs₁))
  have he02 : e₀ ≠ e₂ := fun h ↦ h02 (hs₀.symm.trans ((congrArg G.src h).trans hs₂))
  have he12 : e₁ ≠ e₂ := fun h ↦ h13 (ht₁.symm.trans ((congrArg G.tgt h).trans ht₂))
  have hmp1 : G.IsMultipathSet {e₁} :=
    (G.isMultipathSet_singleton_iff e₁).mpr ⟨he₁, hs₁.symm ▸ ht₁.symm ▸ h12.symm⟩
  have hmp02 : G.IsMultipathSet {e₀, e₂} := by
    refine ⟨fun e h ↦ by rcases h with rfl | rfl <;> assumption, ?_, ?_, ?_⟩
    · intro e he; rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src, restrictEdges_tgt]
      rcases he.2 with rfl | rfl
      · exact hs₀.symm ▸ ht₀.symm ▸ h01
      · exact hs₂.symm ▸ ht₂.symm ▸ h23
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro a ha b hb hsa hsb
        rw [restrictEdges_edgeSet] at ha hb; rw [restrictEdges_src] at hsa hsb
        rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
        · rfl
        · exact absurd (hs₀.symm.trans (hsa.trans (hsb.symm.trans hs₂))) h02
        · exact absurd (hs₂.symm.trans (hsa.trans (hsb.symm.trans hs₀))) h02.symm
        · rfl
      · rw [indeg_le_one_iff]; intro a ha b hb hta htb
        rw [restrictEdges_edgeSet] at ha hb; rw [restrictEdges_tgt] at hta htb
        rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
        · rfl
        · exact absurd (ht₀.symm.trans (hta.trans (htb.symm.trans ht₂))) h13
        · exact absurd (ht₂.symm.trans (hta.trans (htb.symm.trans ht₀))) h13.symm
        · rfl
    · intro C hC hCcyc
      obtain ⟨e, he⟩ := hCcyc.edgeSet_nonempty
      have hout : 0 < C.outdeg (C.tgt e) := by
        rw [(hCcyc.2.2 _ (C.tgt_mem he)).1]; exact Nat.zero_lt_one
      obtain ⟨f, hf, hsf⟩ := (C.outdeg_pos_iff _).mp hout
      have he' := hC.2.1 he; rw [restrictEdges_edgeSet] at he'
      have hf' := hC.2.1 hf; rw [restrictEdges_edgeSet] at hf'
      have hst : G.src f = G.tgt e := by
        have h1 := (hC.2.2 f hf).1.symm.trans (hsf.trans (hC.2.2 e he).2)
        rwa [restrictEdges_src, restrictEdges_tgt] at h1
      rcases he'.2 with rfl | rfl <;> rcases hf'.2 with rfl | rfl
      · exact h01 (hs₀.symm.trans (hst.trans ht₀))
      · exact h12 (ht₀.symm.trans (hst.symm.trans hs₂))
      · exact h03 (hs₀.symm.trans (hst.trans ht₂))
      · exact h23 (hs₂.symm.trans (hst.trans ht₂))
  have hlt : ({e₁} : Set E).encard < ({e₀, e₂} : Set E).encard := by
    rw [Set.encard_singleton, Set.encard_pair he02]; exact by decide
  obtain ⟨e, he, hins⟩ := ((hMI _).mpr hmp1).augment ((hMI _).mpr hmp02) hlt
  have hins_mp := (hMI _).mp hins
  rcases he.1 with h0 | h2
  · subst h0
    have hle := (hins_mp.2.2.1 v₁ (by rw [restrictEdges_vertexSet]; exact ht₀ ▸ G.tgt_mem he₀)).2
    have h0R : e ∈ (G.restrictEdges (insert e {e₁})).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨he₀, Or.inl rfl⟩
    have h1R : e₁ ∈ (G.restrictEdges (insert e {e₁})).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨he₁, Or.inr rfl⟩
    exact he01 ((indeg_le_one_iff _ _).mp hle e h0R e₁ h1R
      ((restrictEdges_tgt _ _ _).trans ht₀) ((restrictEdges_tgt _ _ _).trans ht₁))
  · subst h2
    have hle := (hins_mp.2.2.1 v₂ (by rw [restrictEdges_vertexSet]; exact hs₂ ▸ G.src_mem he₂)).1
    have h2R : e ∈ (G.restrictEdges (insert e {e₁})).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨he₂, Or.inl rfl⟩
    have h1R : e₁ ∈ (G.restrictEdges (insert e {e₁})).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨he₁, Or.inr rfl⟩
    exact he12.symm ((outdeg_le_one_iff _ _).mp hle e h2R e₁ h1R
      ((restrictEdges_src _ _ _).trans hs₂) ((restrictEdges_src _ _ _).trans hs₁))

/-- Theorem `thm:boom` for loopless digraphs: `(E(G), \Mult(G))` is a matroid iff `G` satisfies
`(MP1)` and literal `(MP2)`. -/
theorem thm_boom_loopless {G : MPDigraph V E} (hloop : G.Loopless) :
    G.IsMultipathMatroid ↔ G.SatisfiesMP1 ∧ G.SatisfiesMP2Literal := by
  constructor
  · intro hM
    have hMP1 : G.SatisfiesMP1 :=
      ⟨not_containsAvoidingA_of_isMultipathMatroid hM,
       not_containsAvoidingB_of_isMultipathMatroid hM,
       not_containsAvoidingA_of_isMultipathMatroid ((reverse_isMultipathMatroid_iff G).mpr hM),
       not_containsAvoidingB_of_isMultipathMatroid ((reverse_isMultipathMatroid_iff G).mpr hM)⟩
    refine ⟨hMP1, fun C hC hCcyc ↦ ⟨hC, hCcyc.2.2.1, fun f hfG hinc ↦ ?_⟩⟩
    by_contra hfC
    suffices htgt : ∀ {G : MPDigraph V E}, G.Loopless → G.IsMultipathMatroid → G.SatisfiesMP1 →
        ∀ {C : MPDigraph V E}, C.IsSubgraph G → C.IsNonloopCycleGraph →
        ∀ {f : E}, f ∈ G.edgeSet → f ∉ C.edgeSet → G.tgt f ∈ C.vertexSet → False by
      rcases hinc with hsf | htf
      · have hC' : C.reverse.IsSubgraph G.reverse := reverse_isSubgraph_iff.mpr hC
        have hCcyc' : C.reverse.IsNonloopCycleGraph :=
          ⟨reverse_loopless_iff.mpr hCcyc.1, reverse_isCoherentCycleGraph_iff.mpr hCcyc.2⟩
        exact htgt (reverse_loopless_iff.mpr hloop)
          ((reverse_isMultipathMatroid_iff G).mpr hM) ((reverse_satisfiesMP1_iff G).mpr hMP1)
          hC' hCcyc' (by rw [reverse_edgeSet]; exact hfG)
          (by rw [reverse_edgeSet]; exact hfC) (by rw [reverse_vertexSet, reverse_tgt]; exact hsf)
      · exact htgt hloop hM hMP1 hC hCcyc hfG hfC htf
    clear hloop hM hMP1 C hC hCcyc f hfG hinc hfC G
    intro G hloop hM hMP1 C hC hCcyc f hfG hfC htf
    obtain ⟨M, hME, hMI⟩ := hM
    have hin : 0 < C.indeg (G.tgt f) := by rw [(hCcyc.2.2.2 _ htf).2]; exact Nat.zero_lt_one
    obtain ⟨e, heC, hte⟩ := (C.indeg_pos_iff _).mp hin
    have heG : e ∈ G.edgeSet := hC.2.1 heC
    have hteG : G.tgt e = G.tgt f := (hC.2.2 e heC).2.symm.trans hte
    have hef : e ≠ f := fun h ↦ hfC (h ▸ heC)
    by_cases hsfC : G.src f ∈ C.vertexSet
    · have hout_w : 0 < C.outdeg (G.src f) := by
        rw [(hCcyc.2.2.2 _ hsfC).1]; exact Nat.zero_lt_one
      obtain ⟨g, hgC, hsg⟩ := (C.outdeg_pos_iff _).mp hout_w
      have hgG : g ∈ G.edgeSet := hC.2.1 hgC
      have hsgG : G.src g = G.src f := (hC.2.2 g hgC).1.symm.trans hsg
      have hfg : f ≠ g := fun h ↦ hfC (h.symm ▸ hgC)
      have hwv : G.src f ≠ G.tgt f := hloop f hfG
      have hzv : G.src e ≠ G.tgt f := hteG ▸ hloop e heG
      have hwu : G.src f ≠ G.tgt g := hsgG ▸ hloop g hgG
      have hzw : G.src e ≠ G.src f := fun h ↦ hef (G.simple_nonloop heG hfG h hteG (hloop e heG))
      have huv : G.tgt g ≠ G.tgt f := fun h ↦
        hfg (G.simple_nonloop hfG hgG hsgG.symm h.symm (hloop f hfG))
      by_cases huz : G.tgt g = G.src e
      · exact hMP1.1 ⟨G.src e, G.src f, G.tgt f, hzw, hzv, hwv,
          ⟨hzw.symm, g, hgG, hsgG, huz⟩, ⟨hzv, e, heG, rfl, hteG⟩, ⟨hwv, f, hfG, rfl, rfl⟩⟩
      · exact hMP1.2.1 ⟨G.src e, G.tgt f, G.src f, G.tgt g,
          hzv, hzw, Ne.symm huz, hwv.symm, huv.symm, hwu,
          ⟨hzv, e, heG, rfl, hteG⟩, ⟨hwv, f, hfG, rfl, rfl⟩, ⟨hwu, g, hgG, hsgG, rfl⟩⟩
    · have hBcyc : (G.edgeSpan C.edgeSet).IsCoherentCycleGraph :=
        edgeSpan_of_coherentCycle hC hCcyc.2
      have hAsub : ({e, f} : Set E) ⊆ G.edgeSet := fun a ha ↦ by
        rcases ha with rfl | rfl <;> assumption
      have hAsink : (G.edgeSpan {e, f}).IsLinearSink :=
        (isLinearSink_edgeSpan_iff hAsub).mpr ⟨e, f, hef, rfl, hteG, hloop e heG, hloop f hfG⟩
      have huniq : ∀ D : MPDigraph V E,
          D.IsSubgraph (G.restrictEdges ({e, f} ∪ C.edgeSet)) →
          D.IsCoherentCycleGraph → D.edgeSet = C.edgeSet := by
        intro D hD hDcyc
        have hfnotD : f ∉ D.edgeSet := by
          intro hfD
          have hsfD : G.src f ∈ D.vertexSet := by
            have h1 := (hD.2.2 f hfD).1; rw [restrictEdges_src] at h1
            exact h1 ▸ D.src_mem hfD
          have hinD : 0 < D.indeg (G.src f) := by
            rw [(hDcyc.2.2 _ hsfD).2]; exact Nat.zero_lt_one
          obtain ⟨a, haD, hta⟩ := (D.indeg_pos_iff _).mp hinD
          have haR := hD.2.1 haD; rw [restrictEdges_edgeSet] at haR
          have htaG : G.tgt a = G.src f := by
            have h1 := (hD.2.2 a haD).2; rw [restrictEdges_tgt] at h1; exact h1.symm.trans hta
          rcases haR.2 with (rfl | rfl) | haC
          · exact hsfC (htaG ▸ hteG ▸ htf)
          · exact hloop a hfG htaG.symm
          · exact hsfC (htaG ▸ (hC.2.2 a haC).2 ▸ C.tgt_mem haC)
        have hDsubC : D.IsSubgraph (G.edgeSpan C.edgeSet) := by
          have hDE : D.edgeSet ⊆ C.edgeSet := fun a haD ↦ by
            have haR := hD.2.1 haD; rw [restrictEdges_edgeSet] at haR
            rcases haR.2 with (rfl | rfl) | haC
            · exact heC
            · exact absurd haD hfnotD
            · exact haC
          refine ⟨fun v hv ↦ ?_, by rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hC.2.1]; exact hDE,
            fun a haD ↦ ?_⟩
          · have houtD : 0 < D.outdeg v := by rw [(hDcyc.2.2 v hv).1]; exact Nat.zero_lt_one
            obtain ⟨a, haD, hsa⟩ := (D.outdeg_pos_iff v).mp houtD
            rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr hC.2.1]
            have hvG : v ∈ G.vertexSet := by
              have h1 := hD.1 hv; rwa [restrictEdges_vertexSet] at h1
            have hsaG : G.src a = v := by
              have h1 := (hD.2.2 a haD).1; rw [restrictEdges_src] at h1; exact h1.symm.trans hsa
            exact ⟨hvG, a, hDE haD, Or.inl hsaG⟩
          · have ⟨hs, ht⟩ := hD.2.2 a haD
            rw [restrictEdges_src] at hs; rw [restrictEdges_tgt] at ht
            rw [edgeSpan_src, edgeSpan_tgt]; exact ⟨hs, ht⟩
        have hEq := (hDcyc.eq_of_isSubgraph hBcyc hDsubC).2
        rwa [edgeSpan_edgeSet, Set.inter_eq_right.mpr hC.2.1] at hEq
      obtain ⟨x, ⟨hxA, hxB⟩, hmp⟩ :=
        lem_C2 hloop hAsub hC.2.1 (Or.inl hAsink) hBcyc ⟨e, Or.inl rfl, heC⟩ huniq
      have hCA : M.IsCircuit {e, f} :=
        (cor_circ hME hMI _).mpr ⟨hAsub, Or.inl hAsink⟩
      have hCB : M.IsCircuit C.edgeSet :=
        (cor_circ hME hMI _).mpr ⟨hC.2.1, Or.inr (Or.inr hBcyc)⟩
      obtain ⟨D, hDsub, hDC, _⟩ :=
        hCA.strong_elimination hCB hxA hxB (Or.inr rfl) hfC
      exact hDC.dep.not_indep (((hMI _).mpr hmp).subset hDsub)
  · rintro ⟨hMP1, hMP2⟩
    have hsub : ∀ C ∈ G.multipathCircuitSets, C ⊆ G.edgeSet := fun _ hC ↦ hC.1
    have hC1 : ∅ ∉ G.multipathCircuitSets := by
      rintro ⟨_, h | h | h⟩
      · have h2 := h.2; rw [edgeSpan_edgeSet, Set.inter_empty, Set.ncard_empty] at h2; omega
      · have h2 := h.2; rw [edgeSpan_edgeSet, Set.inter_empty, Set.ncard_empty] at h2; omega
      · obtain ⟨e, he⟩ := h.edgeSet_nonempty
        rw [edgeSpan_edgeSet, Set.inter_empty] at he; exact Set.notMem_empty e he
    have hC2 : ∀ C₁ ∈ G.multipathCircuitSets, ∀ C₂ ∈ G.multipathCircuitSets,
        C₁ ⊆ C₂ → C₁ = C₂ := fun C₁ h₁ C₂ h₂ hsub12 ↦
      Subset.antisymm hsub12 (((G.prop_minimal C₂).mpr h₂).2
        ⟨h₁.1, not_isMultipathSet_of_circuit h₁⟩ hsub12)
    have hC3 : ∀ C₁ ∈ G.multipathCircuitSets, ∀ C₂ ∈ G.multipathCircuitSets,
        C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
        ∃ C₃ ∈ G.multipathCircuitSets, C₃ ⊆ (C₁ ∪ C₂) \ {e} := by
      intro C₁ h₁ C₂ h₂ hne e ⟨he₁, he₂⟩
      have hno_cyc : ∀ {A B : Set E}, G.IsMultipathCircuitSet A → G.IsMultipathCircuitSet B →
          (G.edgeSpan A).IsCoherentCycleGraph → e ∈ A → e ∈ B → A ≠ B → False := by
        intro A B hA hB hAcyc heA heB hABne
        have hcomp : (G.edgeSpan A).IsConnectedComponentOf G :=
          hMP2 (G.edgeSpan A) (G.edgeSpan_isSubgraph A)
            ⟨fun a ha ↦ by
              rw [edgeSpan_src, edgeSpan_tgt]
              exact hloop a ((G.edgeSpan_isSubgraph A).2.1 ha), hAcyc⟩
        have hAE : (G.edgeSpan A).edgeSet = A := by
          rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hA.1]
        have hBsubA : B ⊆ A := by
          rcases hB.2 with hBs | hBs | hBcyc
          · obtain ⟨a₁, a₂, _, rfl, ht, _, _⟩ := (isLinearSink_edgeSpan_iff hB.1).mp hBs
            intro a ha
            have haG : a ∈ G.edgeSet := hB.1 ha
            have ht_eq : G.tgt a = G.tgt e := by
              rcases heB with rfl | rfl <;> rcases ha with rfl | rfl <;> simp [ht]
            have hmem := hcomp.2.2 a haG (Or.inr (ht_eq.symm ▸
              (edgeSpan_tgt G A e).symm ▸ (G.edgeSpan A).tgt_mem (hAE.symm ▸ heA)))
            rwa [hAE] at hmem
          · obtain ⟨a₁, a₂, _, rfl, hs, _, _⟩ := (isLinearSource_edgeSpan_iff hB.1).mp hBs
            intro a ha
            have haG : a ∈ G.edgeSet := hB.1 ha
            have hs_eq : G.src a = G.src e := by
              rcases heB with rfl | rfl <;> rcases ha with rfl | rfl <;> simp [hs]
            have hmem := hcomp.2.2 a haG (Or.inl (hs_eq.symm ▸
              (edgeSpan_src G A e).symm ▸ (G.edgeSpan A).src_mem (hAE.symm ▸ heA)))
            rwa [hAE] at hmem
          · have hBE : (G.edgeSpan B).edgeSet = B := by
              rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hB.1]
            have hBV : (G.edgeSpan B).vertexSet ⊆ (G.edgeSpan A).vertexSet := by
              intro v hv
              have hevA : G.src e ∈ (G.edgeSpan A).vertexSet :=
                (edgeSpan_src G A e).symm ▸ (G.edgeSpan A).src_mem (hAE.symm ▸ heA)
              have hevB : G.src e ∈ (G.edgeSpan B).vertexSet :=
                (edgeSpan_src G B e).symm ▸ (G.edgeSpan B).src_mem (hBE.symm ▸ heB)
              have hr : (G.edgeSpan B).toGraph.Reachable (G.src e) v :=
                hBcyc.2.1.reachable (by rw [toGraph_vertexSet]; exact hevB)
                  (by rw [toGraph_vertexSet]; exact hv)
              obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
              have hwalk : ∀ {a b}, (G.edgeSpan B).toGraph.Walk a b →
                  a ∈ (G.edgeSpan A).vertexSet → b ∈ (G.edgeSpan A).vertexSet := by
                intro a b w
                induction w with
                | nil => intro ha; exact ha
                | @cons a b c f hf w' ih =>
                  intro ha; apply ih
                  rw [toGraph_isLink] at hf
                  have hfG : f ∈ G.edgeSet := hB.1 (hBE ▸ hf.1)
                  rw [edgeSpan_src, edgeSpan_tgt] at hf
                  rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have hfA := hcomp.2.2 f hfG (Or.inl ha)
                    exact (edgeSpan_tgt G A f).symm ▸ (G.edgeSpan A).tgt_mem hfA
                  · have hfA := hcomp.2.2 f hfG (Or.inr ha)
                    exact (edgeSpan_src G A f).symm ▸ (G.edgeSpan A).src_mem hfA
              exact hwalk w hevA
            intro a ha
            have hmem := hcomp.2.2 a (hB.1 ha) (Or.inl (hBV
              ((edgeSpan_src G B a).symm ▸ (G.edgeSpan B).src_mem (hBE.symm ▸ ha))))
            rwa [hAE] at hmem
        exact hABne (hC2 B hB A hA hBsubA).symm
      have hno_sink_src : ∀ {A B : Set E}, G.IsMultipathCircuitSet A → G.IsMultipathCircuitSet B →
          (G.edgeSpan A).IsLinearSink → (G.edgeSpan B).IsLinearSource →
          e ∈ A → e ∈ B → False := by
        intro A B hA hB hAs hBo heA heB
        obtain ⟨a₁, a₂, ha12, rfl, hta, _, _⟩ := (isLinearSink_edgeSpan_iff hA.1).mp hAs
        obtain ⟨b₁, b₂, hb12, rfl, hsb, _, _⟩ := (isLinearSource_edgeSpan_iff hB.1).mp hBo
        have hex1 : ∃ f₁ ∈ ({a₁, a₂} : Set E), f₁ ≠ e ∧ G.tgt f₁ = G.tgt e := by
          rcases heA with rfl | rfl
          · exact ⟨a₂, Or.inr rfl, ha12.symm, hta.symm⟩
          · exact ⟨a₁, Or.inl rfl, ha12, hta⟩
        have hex2 : ∃ f₂ ∈ ({b₁, b₂} : Set E), f₂ ≠ e ∧ G.src f₂ = G.src e := by
          rcases heB with rfl | rfl
          · exact ⟨b₂, Or.inr rfl, hb12.symm, hsb.symm⟩
          · exact ⟨b₁, Or.inl rfl, hb12, hsb⟩
        obtain ⟨f₁, hf1, hf1e, htf1⟩ := hex1
        obtain ⟨f₂, hf2, hf2e, hsf2⟩ := hex2
        have heG : e ∈ G.edgeSet := hA.1 heA
        have hf1G : f₁ ∈ G.edgeSet := hA.1 hf1
        have hf2G : f₂ ∈ G.edgeSet := hB.1 hf2
        have hse_te : G.src e ≠ G.tgt e := hloop e heG
        have hsf1_te : G.src f₁ ≠ G.tgt e := htf1 ▸ hloop f₁ hf1G
        have hse_tf2 : G.src e ≠ G.tgt f₂ := hsf2 ▸ hloop f₂ hf2G
        have hsf1_se : G.src f₁ ≠ G.src e := fun h ↦
          hf1e (G.simple_nonloop hf1G heG h htf1 (hloop f₁ hf1G))
        have htf2_te : G.tgt f₂ ≠ G.tgt e := fun h ↦
          hf2e (G.simple_nonloop hf2G heG hsf2 h (hloop f₂ hf2G))
        by_cases hsf1_tf2 : G.src f₁ = G.tgt f₂
        · exact hMP1.1 ⟨G.src f₁, G.src e, G.tgt e, hsf1_se, hsf1_te, hse_te,
            ⟨hsf1_se.symm, f₂, hf2G, hsf2, hsf1_tf2.symm⟩,
            ⟨hsf1_te, f₁, hf1G, rfl, htf1⟩, ⟨hse_te, e, heG, rfl, rfl⟩⟩
        · exact hMP1.2.1 ⟨G.src f₁, G.tgt e, G.src e, G.tgt f₂,
            hsf1_te, hsf1_se, hsf1_tf2, hse_te.symm, htf2_te.symm, hse_tf2,
            ⟨hsf1_te, f₁, hf1G, rfl, htf1⟩, ⟨hse_te, e, heG, rfl, rfl⟩,
            ⟨hse_tf2, f₂, hf2G, hsf2, rfl⟩⟩
      rcases h₁.2 with h1s | h1o | h1c
      · rcases h₂.2 with h2s | h2o | h2c
        · obtain ⟨a₁, a₂, ha12, rfl, hta, _, _⟩ := (isLinearSink_edgeSpan_iff h₁.1).mp h1s
          obtain ⟨b₁, b₂, hb12, rfl, htb, _, _⟩ := (isLinearSink_edgeSpan_iff h₂.1).mp h2s
          have hex1 : ∃ f₁ ∈ ({a₁, a₂} : Set E), f₁ ≠ e ∧ G.tgt f₁ = G.tgt e := by
            rcases he₁ with rfl | rfl
            · exact ⟨a₂, Or.inr rfl, ha12.symm, hta.symm⟩
            · exact ⟨a₁, Or.inl rfl, ha12, hta⟩
          have hex2 : ∃ f₂ ∈ ({b₁, b₂} : Set E), f₂ ≠ e ∧ G.tgt f₂ = G.tgt e := by
            rcases he₂ with rfl | rfl
            · exact ⟨b₂, Or.inr rfl, hb12.symm, htb.symm⟩
            · exact ⟨b₁, Or.inl rfl, hb12, htb⟩
          obtain ⟨f₁, hf1, hf1e, htf1⟩ := hex1
          obtain ⟨f₂, hf2, hf2e, htf2⟩ := hex2
          have hf12 : f₁ ≠ f₂ := by
            rintro rfl; apply hne
            have h1eq : ({a₁, a₂} : Set E) = {e, f₁} := by
              rcases he₁ with rfl | rfl <;> rcases hf1 with rfl | rfl
              · exact absurd rfl hf1e
              · rfl
              · exact Set.pair_comm _ _
              · exact absurd rfl hf1e
            have h2eq : ({b₁, b₂} : Set E) = {e, f₁} := by
              rcases he₂ with rfl | rfl <;> rcases hf2 with rfl | rfl
              · exact absurd rfl hf2e
              · rfl
              · exact Set.pair_comm _ _
              · exact absurd rfl hf2e
            rw [h1eq, h2eq]
          have hsub3 : ({f₁, f₂} : Set E) ⊆ G.edgeSet := fun x hx ↦ by
            rcases hx with rfl | rfl
            · exact h₁.1 hf1
            · exact h₂.1 hf2
          refine ⟨{f₁, f₂}, ⟨hsub3, Or.inl ((isLinearSink_edgeSpan_iff hsub3).mpr
            ⟨f₁, f₂, hf12, rfl, htf1.trans htf2.symm,
              hloop f₁ (h₁.1 hf1), hloop f₂ (h₂.1 hf2)⟩)⟩, ?_⟩
          rintro x (rfl | rfl)
          · exact ⟨Or.inl hf1, hf1e⟩
          · exact ⟨Or.inr hf2, hf2e⟩
        · exact False.elim (hno_sink_src h₁ h₂ h1s h2o he₁ he₂)
        · exact False.elim (hno_cyc h₂ h₁ h2c he₂ he₁ hne.symm)
      · rcases h₂.2 with h2s | h2o | h2c
        · exact False.elim (hno_sink_src h₂ h₁ h2s h1o he₂ he₁)
        · obtain ⟨a₁, a₂, ha12, rfl, hsa, _, _⟩ := (isLinearSource_edgeSpan_iff h₁.1).mp h1o
          obtain ⟨b₁, b₂, hb12, rfl, hsb, _, _⟩ := (isLinearSource_edgeSpan_iff h₂.1).mp h2o
          have hex1 : ∃ f₁ ∈ ({a₁, a₂} : Set E), f₁ ≠ e ∧ G.src f₁ = G.src e := by
            rcases he₁ with rfl | rfl
            · exact ⟨a₂, Or.inr rfl, ha12.symm, hsa.symm⟩
            · exact ⟨a₁, Or.inl rfl, ha12, hsa⟩
          have hex2 : ∃ f₂ ∈ ({b₁, b₂} : Set E), f₂ ≠ e ∧ G.src f₂ = G.src e := by
            rcases he₂ with rfl | rfl
            · exact ⟨b₂, Or.inr rfl, hb12.symm, hsb.symm⟩
            · exact ⟨b₁, Or.inl rfl, hb12, hsb⟩
          obtain ⟨f₁, hf1, hf1e, hsf1⟩ := hex1
          obtain ⟨f₂, hf2, hf2e, hsf2⟩ := hex2
          have hf12 : f₁ ≠ f₂ := by
            rintro rfl; apply hne
            have h1eq : ({a₁, a₂} : Set E) = {e, f₁} := by
              rcases he₁ with rfl | rfl <;> rcases hf1 with rfl | rfl
              · exact absurd rfl hf1e
              · rfl
              · exact Set.pair_comm _ _
              · exact absurd rfl hf1e
            have h2eq : ({b₁, b₂} : Set E) = {e, f₁} := by
              rcases he₂ with rfl | rfl <;> rcases hf2 with rfl | rfl
              · exact absurd rfl hf2e
              · rfl
              · exact Set.pair_comm _ _
              · exact absurd rfl hf2e
            rw [h1eq, h2eq]
          have hsub3 : ({f₁, f₂} : Set E) ⊆ G.edgeSet := fun x hx ↦ by
            rcases hx with rfl | rfl
            · exact h₁.1 hf1
            · exact h₂.1 hf2
          refine ⟨{f₁, f₂}, ⟨hsub3, Or.inr (Or.inl ((isLinearSource_edgeSpan_iff hsub3).mpr
            ⟨f₁, f₂, hf12, rfl, hsf1.trans hsf2.symm,
              hloop f₁ (h₁.1 hf1), hloop f₂ (h₂.1 hf2)⟩))⟩, ?_⟩
          rintro x (rfl | rfl)
          · exact ⟨Or.inl hf1, hf1e⟩
          · exact ⟨Or.inr hf2, hf2e⟩
        · exact False.elim (hno_cyc h₂ h₁ h2c he₂ he₁ hne.symm)
      · exact False.elim (hno_cyc h₁ h₂ h1c he₁ he₂ hne)
    let M := Matroid.ofCircuitsOfFinite G.edgeSet G.multipathCircuitSets
      G.edgeSet_finite hsub hC1 hC2 hC3
    refine ⟨M, Matroid.ofCircuitsOfFinite_ground _ _ _ _ _ _ _, fun I ↦ ?_⟩
    rw [Matroid.ofCircuitsOfFinite_indep_iff]
    constructor
    · rintro ⟨hIG, hnoC⟩
      by_contra hnot
      classical
      have hex : ∃ n, ∃ C ⊆ I, ¬ G.IsMultipathSet C ∧ C.ncard = n :=
        ⟨I.ncard, I, Subset.rfl, hnot, rfl⟩
      obtain ⟨C, hCI, hCnot, hCcard⟩ := Nat.find_spec hex
      have hCmin : Minimal (fun T : Set E ↦ T ⊆ G.edgeSet ∧ ¬ G.IsMultipathSet T) C := by
        refine ⟨⟨hCI.trans hIG, hCnot⟩, fun T hT hTC ↦ ?_⟩
        by_contra hnot_sub
        have hlt : T.ncard < C.ncard :=
          Set.ncard_lt_ncard ⟨hTC, hnot_sub⟩ (G.edgeSet_finite.subset (hCI.trans hIG))
        rw [hCcard] at hlt
        exact Nat.find_min hex hlt ⟨T, hTC.trans hCI, hT.2, rfl⟩
      exact hnoC C ((G.prop_minimal C).mp hCmin) hCI
    · intro hI
      exact ⟨hI.1, fun C hC hCI ↦ not_isMultipathSet_of_circuit hC (hI.subset hCI)⟩

/-- `(MP1)` is invariant under deleting loops. -/
theorem delLoops_satisfiesMP1_iff (G : MPDigraph V E) :
    G.delLoops.SatisfiesMP1 ↔ G.SatisfiesMP1 := by
  have hArc : ∀ (H : MPDigraph V E) (v w : V), H.delLoops.HasArc v w ↔ H.HasArc v w := by
    intro H v w
    constructor
    · rintro ⟨hvw, e, he, hs, ht⟩
      rw [delLoops_edgeSet] at he; rw [delLoops_src] at hs; rw [delLoops_tgt] at ht
      exact ⟨hvw, e, he.1, hs, ht⟩
    · rintro ⟨hvw, e, he, hs, ht⟩
      exact ⟨hvw, e, by rw [delLoops_edgeSet]; exact ⟨he, hs.symm ▸ ht.symm ▸ hvw⟩,
        by rw [delLoops_src]; exact hs, by rw [delLoops_tgt]; exact ht⟩
  have hA : ∀ H : MPDigraph V E, H.delLoops.ContainsAvoidingA ↔ H.ContainsAvoidingA := fun H ↦ by
    constructor
    · rintro ⟨v₀, v₁, v₂, h01, h02, h12, a1, a2, a3⟩
      exact ⟨v₀, v₁, v₂, h01, h02, h12, (hArc H _ _).mp a1, (hArc H _ _).mp a2, (hArc H _ _).mp a3⟩
    · rintro ⟨v₀, v₁, v₂, h01, h02, h12, a1, a2, a3⟩
      exact ⟨v₀, v₁, v₂, h01, h02, h12, (hArc H _ _).mpr a1, (hArc H _ _).mpr a2,
        (hArc H _ _).mpr a3⟩
  have hB : ∀ H : MPDigraph V E, H.delLoops.ContainsAvoidingB ↔ H.ContainsAvoidingB := fun H ↦ by
    constructor
    · rintro ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, a1, a2, a3⟩
      exact ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, (hArc H _ _).mp a1,
        (hArc H _ _).mp a2, (hArc H _ _).mp a3⟩
    · rintro ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, a1, a2, a3⟩
      exact ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, (hArc H _ _).mpr a1,
        (hArc H _ _).mpr a2, (hArc H _ _).mpr a3⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [← reverse_delLoops] at h3 h4
    exact ⟨mt (hA G).mpr h1, mt (hB G).mpr h2, mt (hA G.reverse).mpr h3, mt (hB G.reverse).mpr h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨mt (hA G).mp h1, mt (hB G).mp h2, ?_, ?_⟩
    · rw [← reverse_delLoops]; exact mt (hA G.reverse).mp h3
    · rw [← reverse_delLoops]; exact mt (hB G.reverse).mp h4

/-- Theorem `thm:boom` / Theorem `thm:intro-multipath-matroid` (repaired for graphs with loops):
`(E(G), \Mult(G))` is a matroid iff `G` is an MP-digraph (i.e., `G` avoids Figure 5 (`fig:avoiding`)
up to edge reversal, and every non-loop coherently oriented cycle of `G` is a connected component
of the loopless reduction `\widetilde{G}`). -/
theorem thm_boom (G : MPDigraph V E) :
    G.IsMultipathMatroid ↔ G.IsMPDigraph := by
  rw [rmk_looped_iff, thm_boom_loopless G.delLoops_loopless, delLoops_satisfiesMP1_iff]
  rfl

/-- Canonical multipath matroid `M_G` attached to an MP-digraph `G`. -/
noncomputable def multipathMatroid (G : MPDigraph V E) (hG : G.IsMPDigraph) : Matroid E :=
  ((thm_boom G).mpr hG).choose

@[simp]
theorem multipathMatroid_ground (G : MPDigraph V E) (hG : G.IsMPDigraph) :
    (G.multipathMatroid hG).E = G.edgeSet :=
  ((thm_boom G).mpr hG).choose_spec.1

@[simp]
theorem multipathMatroid_indep_iff (G : MPDigraph V E) (hG : G.IsMPDigraph) (I : Set E) :
    (G.multipathMatroid hG).Indep I ↔ G.IsMultipathSet I :=
  ((thm_boom G).mpr hG).choose_spec.2 I

theorem multipathMatroid_isCircuit_iff (G : MPDigraph V E) (hG : G.IsMPDigraph) (C : Set E) :
    (G.multipathMatroid hG).IsCircuit C ↔ G.IsMultipathCircuitSet C :=
  cor_circ (G.multipathMatroid_ground hG) (G.multipathMatroid_indep_iff hG) C

theorem multipathMatroid_finite (G : MPDigraph V E) (hG : G.IsMPDigraph) :
    (G.multipathMatroid hG).Finite := by
  rw [Matroid.finite_iff, multipathMatroid_ground]
  exact G.edgeSet_finite

/-- `M_G` is uniquely determined among matroids realizing `(E(G), \Mult(G))`. -/
theorem multipathMatroid_eq {G : MPDigraph V E} (hG : G.IsMPDigraph) {M : Matroid E}
    (hME : M.E = G.edgeSet) (hMI : ∀ I, M.Indep I ↔ G.IsMultipathSet I) :
    M = G.multipathMatroid hG :=
  Matroid.ext_indep (hME.trans (G.multipathMatroid_ground hG).symm)
    fun I _ ↦ (hMI I).trans (G.multipathMatroid_indep_iff hG I).symm

/-- Reversing all edges leaves the multipath matroid unchanged on the same edge set `E(G)`. -/
theorem multipathMatroid_reverse (G : MPDigraph V E) (hG : G.IsMPDigraph) :
    G.reverse.multipathMatroid ((reverse_isMPDigraph_iff G).mpr hG) = G.multipathMatroid hG :=
  multipathMatroid_eq hG (by rw [multipathMatroid_ground, G.reverse_edgeSet])
    fun I ↦ by simp [reverse_isMultipathSet_iff]

end MPDigraph

end Papers.arxiv_2409_14528
