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

public import PaperLib.Combinatorics.Matroid.InfiniteUniform
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum
public import Papers.arxiv_2409_14528.BinaryAndModules

/-!
# Uniform-Sum Decomposition, Self-Duality, Graphicness, and Regularity

This module formalizes the second half of Section 4.2 of the paper:
- Theorem `thm:uniformprduct`: every multipath matroid `M_G` is a finite direct sum of uniform
  matroids of types `U_{0,1}`, `U_{1,n}`, and `U_{n-1,n}` (`thm_uniformproduct`);
- Self-duality of multipath matroids (L1177, `cor_selfDual`);
- Corollary (L1179) and explicit graphic realization (L1184–1185): every multipath matroid is
  graphic and regular (`cor_regular_and_graphic`). Note that while the informal proof at L1181
  casually writes "Every uniform matroid is regular and graphic" (false for `U_{2,4}`), every
  uniform summand `U_{0,1}`, `U_{1,n}`, and `U_{n-1,n}` occurring in `thm:uniformprduct` is
  indeed graphic and regular, as constructed explicitly in L1185.

All declarations live strictly inside `namespace Papers.«arxiv-2409.14528»`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid Function
open scoped Graph Matroid

namespace MPDigraph

variable {V E : Type*}

/-! ### 1. Direct Sum of Uniform Matroids (`thm:uniformprduct`) -/

private lemma nonloopCycle_isMultipathSet_iff {C : MPDigraph V E} (hC : C.IsNonloopCycleGraph)
    (I : Set E) :
    C.IsMultipathSet I ↔ I ⊆ C.edgeSet ∧ I.encard ≤ (C.edgeSet.ncard - 1 : ℕ) := by
  constructor
  · intro hI
    refine ⟨hI.1, ?_⟩
    have hne : I ≠ C.edgeSet := fun hEq ↦ by
      have hsub : C.IsSubgraph (C.restrictEdges I) :=
        ⟨by rw [restrictEdges_vertexSet],
         fun e he ↦ by rw [restrictEdges_edgeSet, hEq]; exact ⟨he, he⟩,
         fun e _ ↦ ⟨(restrictEdges_src _ _ _).symm, (restrictEdges_tgt _ _ _).symm⟩⟩
      exact hI.2.2.2 C hsub hC.2
    have hlt : I.ncard < C.edgeSet.ncard :=
      Set.ncard_lt_ncard ⟨hI.1, fun h ↦ hne (Subset.antisymm hI.1 h)⟩ C.edgeSet_finite
    have hfinI : I.Finite := C.edgeSet_finite.subset hI.1
    rw [hfinI.encard_eq_coe]
    have hle : I.ncard ≤ C.edgeSet.ncard - 1 := by omega
    exact Nat.cast_le.mpr hle
  · rintro ⟨hIC, hle⟩
    refine ⟨hIC, ?_, ?_, ?_⟩
    · intro e he; rw [restrictEdges_edgeSet] at he; rw [restrictEdges_src, restrictEdges_tgt]
      exact hC.1 e he.1
    · intro v hv
      rw [restrictEdges_vertexSet] at hv
      have hsub := (C.restrictEdges_isSpanningSubgraph I).1
      exact ⟨(hsub.outdeg_le v).trans (by rw [(hC.2.2.2 v hv).1]),
        (hsub.indeg_le v).trans (by rw [(hC.2.2.2 v hv).2])⟩
    · intro D hD hDcyc
      have hDsubC : D.IsSubgraph C := hD.trans (C.restrictEdges_isSpanningSubgraph I).1
      have hD_V : D.vertexSet = C.vertexSet := by
        refine Subset.antisymm hDsubC.1 fun v hv ↦ ?_
        obtain ⟨v₀, hv₀⟩ := hDcyc.1
        have hr : C.toGraph.Reachable v₀ v :=
          hC.2.2.1.reachable (by rw [toGraph_vertexSet]; exact hDsubC.1 hv₀)
            (by rw [toGraph_vertexSet]; exact hv)
        obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
        have hwalk : ∀ {a b}, C.toGraph.Walk a b → a ∈ D.vertexSet → b ∈ D.vertexSet := by
          intro a b w
          induction w with
          | nil => intro ha; exact ha
          | @cons a b c f hf w' ih =>
            intro ha; apply ih
            rw [toGraph_isLink] at hf
            rcases hf.2 with ⟨hsf, htf⟩ | ⟨hsf, htf⟩
            · have hout : 0 < D.outdeg a := by rw [(hDcyc.2.2 a ha).1]; exact Nat.zero_lt_one
              obtain ⟨g, hgD, hsg⟩ := (D.outdeg_pos_iff a).mp hout
              have hgf : g = f := (outdeg_le_one_iff _ _).mp
                (by rw [(hC.2.2.2 a (hDsubC.1 ha)).1]) g (hDsubC.2.1 hgD) f hf.1
                ((hDsubC.2.2 g hgD).1.symm.trans hsg) hsf
              subst hgf
              have htb : C.tgt g = b := htf
              rw [← htb, ← (hDsubC.2.2 g hgD).2]; exact D.tgt_mem hgD
            · have hin : 0 < D.indeg a := by rw [(hDcyc.2.2 a ha).2]; exact Nat.zero_lt_one
              obtain ⟨g, hgD, htg⟩ := (D.indeg_pos_iff a).mp hin
              have hgf : g = f := (indeg_le_one_iff _ _).mp
                (by rw [(hC.2.2.2 a (hDsubC.1 ha)).2]) g (hDsubC.2.1 hgD) f hf.1
                ((hDsubC.2.2 g hgD).2.symm.trans htg) htf
              subst hgf
              have hsb : C.src g = b := hsf
              rw [← hsb, ← (hDsubC.2.2 g hgD).1]; exact D.src_mem hgD
        exact hwalk w hv₀
      have hCE_sub : C.edgeSet ⊆ I := by
        intro e he
        have ha : C.src e ∈ D.vertexSet := hD_V.symm ▸ C.src_mem he
        have hout : 0 < D.outdeg (C.src e) := by rw [(hDcyc.2.2 _ ha).1]; exact Nat.zero_lt_one
        obtain ⟨g, hgD, hsg⟩ := (D.outdeg_pos_iff (C.src e)).mp hout
        have hge : g = e := (outdeg_le_one_iff _ _).mp
          (by rw [(hC.2.2.2 _ (C.src_mem he)).1]) g (hDsubC.2.1 hgD) e he
          ((hDsubC.2.2 g hgD).1.symm.trans hsg) rfl
        have heR := hD.2.1 (hge ▸ hgD); rw [restrictEdges_edgeSet] at heR; exact heR.2
      have hEq : I = C.edgeSet := Subset.antisymm hIC hCE_sub
      have hpos : 0 < C.edgeSet.ncard := Set.ncard_pos C.edgeSet_finite |>.mpr hC.2.edgeSet_nonempty
      rw [hEq, C.edgeSet_finite.encard_eq_coe] at hle
      have hlt : C.edgeSet.ncard ≤ C.edgeSet.ncard - 1 := Nat.cast_le.mp hle
      omega

/-- Multipath matroid of any non-loop coherent cycle `C` equals `unifOn C.edgeSet (|E(C)| - 1)`. -/
theorem nonloopCycle_multipathMatroid_eq_unifOn {C : MPDigraph V E} (hC : C.IsNonloopCycleGraph) :
    ∃ hCMP : C.IsMPDigraph,
      C.multipathMatroid hCMP = Matroid.unifOn C.edgeSet (C.edgeSet.ncard - 1) ∧
        2 ≤ C.edgeSet.ncard := by
  have h2 : 2 ≤ C.edgeSet.ncard := by
    obtain ⟨e₁, he₁⟩ := hC.2.edgeSet_nonempty
    have hout : 0 < C.outdeg (C.tgt e₁) := by
      rw [(hC.2.2.2 (C.tgt e₁) (C.tgt_mem he₁)).1]; exact Nat.zero_lt_one
    obtain ⟨e₂, he₂, hs₂⟩ := (C.outdeg_pos_iff (C.tgt e₁)).mp hout
    have hne : e₁ ≠ e₂ := fun h ↦ hC.1 e₁ he₁ (by rw [← hs₂, h])
    have hsub : ({e₁, e₂} : Set E) ⊆ C.edgeSet := pair_subset he₁ he₂
    have hle := Set.ncard_le_ncard hsub C.edgeSet_finite
    rwa [Set.ncard_pair hne] at hle
  have hMM : C.IsMultipathMatroid :=
    ⟨Matroid.unifOn C.edgeSet (C.edgeSet.ncard - 1), by simp,
     fun I ↦ by rw [Matroid.unifOn_indep_iff, nonloopCycle_isMultipathSet_iff hC]⟩
  have hCMP : C.IsMPDigraph := (thm_boom C).mp hMM
  refine ⟨hCMP, (multipathMatroid_eq hCMP (by simp) fun I ↦ by
    rw [Matroid.unifOn_indep_iff, nonloopCycle_isMultipathSet_iff hC]).symm, h2⟩

/-- Theorem `thm:uniformprduct`: for every MP-digraph `G`, its multipath matroid `M_G` is a finite
direct sum of uniform matroids `U_{r_i, |E_i|}`, each of type `U_{0,1}` (loop), `U_{1,n}`
(`n ≥ 1`, sink/source/single-edge module), or `U_{n-1,n}` (`n ≥ 2`, coherent cycle). -/
theorem thm_uniformproduct (G : MPDigraph V E) (hG : G.IsMPDigraph) :
    ∃ (n : ℕ) (S : Fin n → Set E) (r : Fin n → ℕ)
      (hdisj : Pairwise (Disjoint on fun i ↦ (Matroid.unifOn (S i) (r i)).E)),
      (∀ i, (S i).Finite ∧
        ((r i = 0 ∧ (S i).ncard = 1) ∨
         (r i = 1 ∧ 1 ≤ (S i).ncard) ∨
         (2 ≤ (S i).ncard ∧ r i = (S i).ncard - 1))) ∧
      G.multipathMatroid hG =
        Matroid.disjointSigma (fun i ↦ Matroid.unifOn (S i) (r i)) hdisj := by
  classical
  let G' := G.delLoops
  have hG'MP : G'.IsMPDigraph := (thm_boom G').mp ((rmk_looped_iff G).mp ((thm_boom G).mpr hG))
  have hmodOf : ∀ e ∈ G'.edgeSet, ∃ M : MPDigraph V E, G'.IsDynamicalModule M ∧ e ∈ M.edgeSet :=
    fun e he ↦ (G'.exists_unique_dynamicalModule he).1
  let modChoice : G'.edgeSet → MPDigraph V E := fun e ↦ (hmodOf e.1 e.2).choose
  have hmodChoice_mod : ∀ e : G'.edgeSet, G'.IsDynamicalModule (modChoice e) :=
    fun e ↦ (hmodOf e.1 e.2).choose_spec.1
  have hmodChoice_mem : ∀ e : G'.edgeSet, e.1 ∈ (modChoice e).edgeSet :=
    fun e ↦ (hmodOf e.1 e.2).choose_spec.2
  let modSets : Set (Set E) := Set.range (fun e : G'.edgeSet ↦ (modChoice e).edgeSet)
  have : Finite G'.edgeSet := G'.edgeSet_finite.to_subtype
  have hmodSets_fin : modSets.Finite := Set.finite_range _
  let loopSet : Set E := {e ∈ G.edgeSet | G.src e = G.tgt e}
  have hloop_fin : loopSet.Finite := G.edgeSet_finite.subset fun _ h ↦ h.1
  have hloop_disj : Disjoint G'.edgeSet loopSet := by
    rw [Set.disjoint_left]; intro e he1 he2
    rw [delLoops_edgeSet] at he1; exact he1.2 he2.2
  let ι := (modSets : Type _) ⊕ (loopSet : Type _)
  have : Finite ι := by
    have := hmodSets_fin.to_subtype; have := hloop_fin.to_subtype; infer_instance
  let eFin : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  have hrep : ∀ A : modSets, ∃ M : MPDigraph V E, G'.IsDynamicalModule M ∧ M.edgeSet = A.1 := by
    rintro ⟨A, e, rfl⟩; exact ⟨modChoice e, hmodChoice_mod e, rfl⟩
  let repM : modSets → MPDigraph V E := fun A ↦ (hrep A).choose
  have hrep_mod : ∀ A : modSets, G'.IsDynamicalModule (repM A) := fun A ↦ (hrep A).choose_spec.1
  have hrep_E : ∀ A : modSets, (repM A).edgeSet = A.1 := fun A ↦ (hrep A).choose_spec.2
  have hmod_disj : Pairwise (Disjoint on fun A : modSets ↦ (repM A).edgeSet) := by
    intro A B hAB
    change Disjoint (repM A).edgeSet (repM B).edgeSet
    rw [Set.disjoint_left]
    intro e heA heB
    have heG' : e ∈ G'.edgeSet := (hrep_mod A).1.1.2.1 heA
    have hEq := (G'.exists_unique_dynamicalModule heG').2 _ _ (hrep_mod A) (hrep_mod B) heA heB
    exact hAB (Subtype.ext ((hrep_E A).symm.trans (hEq.trans (hrep_E B))))
  have hmod_union : G'.edgeSet = ⋃ A : modSets, (repM A).edgeSet := by
    ext e; simp only [mem_iUnion]
    constructor
    · intro he
      refine ⟨⟨(modChoice ⟨e, he⟩).edgeSet, ⟨⟨e, he⟩, rfl⟩⟩, ?_⟩
      rw [hrep_E]; exact hmodChoice_mem ⟨e, he⟩
    · rintro ⟨A, heA⟩; exact (hrep_mod A).1.1.2.1 heA
  obtain ⟨hRM, hRdisj, hG'eq⟩ :=
    G'.thm_modulesmatroid hG'MP repM (fun A ↦ (hrep_mod A).1) hmod_disj hmod_union
  have hRM_unif : ∀ A : modSets,
      ∃ r : ℕ, (repM A).multipathMatroid (hRM A) = Matroid.unifOn (repM A).edgeSet r ∧
        ((r = 1 ∧ 1 ≤ (repM A).edgeSet.ncard) ∨
         (2 ≤ (repM A).edgeSet.ncard ∧ r = (repM A).edgeSet.ncard - 1)) := by
    intro A
    have hMloop : (repM A).Loopless := fun e he hst ↦ by
      have heG' := (hrep_mod A).1.1.2.1 he; rw [delLoops_edgeSet] at heG'
      have ⟨hs, ht⟩ := (hrep_mod A).1.1.2.2 e he; rw [delLoops_src] at hs; rw [delLoops_tgt] at ht
      exact heG'.2 (hs.symm.trans (hst.trans ht))
    by_cases hcyc : (repM A).IsCoherentCycleGraph
    · obtain ⟨hCMP, hU, h2⟩ := nonloopCycle_multipathMatroid_eq_unifOn ⟨hMloop, hcyc⟩
      exact ⟨(repM A).edgeSet.ncard - 1, by simpa using hU, Or.inr ⟨h2, rfl⟩⟩
    · have hU := cor_modules (hRM A) (hrep_mod A).1.2.1 hMloop hcyc (hrep_mod A).self
      have hpos : 1 ≤ (repM A).edgeSet.ncard :=
        Set.ncard_pos (repM A).edgeSet_finite |>.mpr (hrep_mod A).1.2.2.1
      exact ⟨1, hU, Or.inl ⟨rfl, hpos⟩⟩
  let Sι : ι → Set E := fun x ↦ match x with
    | Sum.inl A => (repM A).edgeSet
    | Sum.inr e => {e.1}
  let rι : ι → ℕ := fun x ↦ match x with
    | Sum.inl A => (hRM_unif A).choose
    | Sum.inr _ => 0
  have hSι_disj : Pairwise (Disjoint on fun x : ι ↦ (Matroid.unifOn (Sι x) (rι x)).E) := by
    intro x y hxy
    change Disjoint (Matroid.unifOn (Sι x) (rι x)).E (Matroid.unifOn (Sι y) (rι y)).E
    rw [Matroid.unifOn_ground, Matroid.unifOn_ground]
    rcases x with A | e <;> rcases y with B | f
    · exact hmod_disj (fun h ↦ hxy (congrArg Sum.inl h))
    · rw [Set.disjoint_singleton_right]
      exact fun h ↦ Set.disjoint_left.mp hloop_disj ((hrep_mod A).1.1.2.1 h) f.2
    · rw [Set.disjoint_singleton_left]
      exact fun h ↦ Set.disjoint_left.mp hloop_disj ((hrep_mod B).1.1.2.1 h) e.2
    · rw [Set.disjoint_singleton]
      exact fun h ↦ hxy (congrArg Sum.inr (Subtype.ext h))
  have hUnion : (⋃ i : ι, Sι i) = G.edgeSet := by
    ext e; simp only [mem_iUnion]
    constructor
    · rintro ⟨A | ⟨f, hfG, _⟩, he⟩
      · exact ((delLoops_edgeSet G) ▸ (hrep_mod A).1.1.2.1 he).1
      · rcases he with rfl; exact hfG
    · intro he
      by_cases hst : G.src e = G.tgt e
      · exact ⟨Sum.inr ⟨e, he, hst⟩, rfl⟩
      · have heG' : e ∈ G'.edgeSet := by rw [delLoops_edgeSet]; exact ⟨he, hst⟩
        obtain ⟨A, hA⟩ := Set.mem_iUnion.mp (hmod_union ▸ heG')
        exact ⟨Sum.inl A, hA⟩
  have hMG_eq : G.multipathMatroid hG =
      Matroid.disjointSigma (fun x : ι ↦ Matroid.unifOn (Sι x) (rι x)) hSι_disj := by
    refine Matroid.ext_indep (by
      rw [multipathMatroid_ground, Matroid.disjointSigma_ground_eq]
      simp only [Matroid.unifOn_ground]
      exact hUnion.symm) fun I _ ↦ ?_
    rw [multipathMatroid_indep_iff, ← delLoops_isMultipathSet_iff,
      ← multipathMatroid_indep_iff G' hG'MP, hG'eq, Matroid.disjointSigma_indep_iff,
      Matroid.disjointSigma_indep_iff]
    simp only [Matroid.unifOn_ground, multipathMatroid_ground]
    have hU_eq : ∀ A : modSets,
        (repM A).multipathMatroid (hRM A) = Matroid.unifOn (repM A).edgeSet (rι (Sum.inl A)) :=
      fun A ↦ (hRM_unif A).choose_spec.1
    constructor
    · rintro ⟨hall, hIG'⟩
      refine ⟨fun x ↦ ?_, hUnion.symm ▸ hIG'.trans
        (by rw [← hmod_union]; intro e he; exact ((delLoops_edgeSet G) ▸ he).1)⟩
      rcases x with A | ⟨f, hfG, hfst⟩
      · have hA := hall A; rw [hU_eq A] at hA; exact hA
      · rw [Matroid.unifOn_indep_iff]
        refine ⟨inter_subset_right, ?_⟩
        have hfnotI : f ∉ I := fun hfI ↦
          Set.disjoint_left.mp hloop_disj (hmod_union ▸ hIG' hfI) ⟨hfG, hfst⟩
        have hEmpty : I ∩ {f} = ∅ := by
          ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
          rintro ⟨hxI, rfl⟩; exact hfnotI hxI
        rw [hEmpty]; simp
    · rintro ⟨hall, hIG⟩
      rw [hUnion] at hIG
      refine ⟨fun A ↦ ?_, ?_⟩
      · have hA := hall (Sum.inl A); rw [hU_eq A]; exact hA
      · rw [← hmod_union]
        intro e heI
        have heG := hIG heI
        rw [delLoops_edgeSet]; refine ⟨heG, fun hst ↦ ?_⟩
        have hL := hall (Sum.inr ⟨e, heG, hst⟩)
        rw [Matroid.unifOn_indep_iff] at hL
        have hmem : e ∈ I ∩ {e} := ⟨heI, rfl⟩
        have hpos : (1 : ℕ∞) ≤ (I ∩ {e}).encard := by
          rw [← Set.encard_singleton e]; exact Set.encard_le_encard (singleton_subset_iff.mpr hmem)
        have h0 : (I ∩ {e}).encard ≤ 0 := by
          have hL2 := hL.2; dsimp only [Sι, rι] at hL2; exact_mod_cast hL2
        exact absurd (hpos.trans h0) (by decide)
  let S' : Fin (Nat.card ι) → Set E := fun i ↦ Sι (eFin i)
  let r' : Fin (Nat.card ι) → ℕ := fun i ↦ rι (eFin i)
  have hS'_disj : Pairwise (Disjoint on fun i ↦ (Matroid.unifOn (S' i) (r' i)).E) :=
    fun i j hij ↦ hSι_disj (eFin.injective.ne hij)
  refine ⟨Nat.card ι, S', r', hS'_disj, fun i ↦ ?_, ?_⟩
  · dsimp only [S', r']
    rcases h : eFin i with A | e
    · refine ⟨(repM A).edgeSet_finite, ?_⟩
      rcases (hRM_unif A).choose_spec.2 with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · exact ⟨Set.finite_singleton e.1, Or.inl ⟨rfl, Set.ncard_singleton e.1⟩⟩
  · rw [hMG_eq]
    refine Matroid.ext_indep ?_ fun I _ ↦ ?_
    · rw [Matroid.disjointSigma_ground_eq, Matroid.disjointSigma_ground_eq]
      ext e; simp only [mem_iUnion, Matroid.unifOn_ground]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨eFin.symm x, by simpa [S'] using hx⟩,
        fun ⟨i, hi⟩ ↦ ⟨eFin i, hi⟩⟩
    · rw [Matroid.disjointSigma_indep_iff, Matroid.disjointSigma_indep_iff]
      simp only [Matroid.unifOn_ground]
      constructor
      · rintro ⟨hall, hsub⟩
        refine ⟨fun i ↦ hall (eFin i), fun e he ↦ ?_⟩
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hsub he)
        exact Set.mem_iUnion.mpr ⟨eFin.symm x, by simpa [S'] using hx⟩
      · rintro ⟨hall, hsub⟩
        refine ⟨fun x ↦ by simpa [S', r'] using hall (eFin.symm x), fun e he ↦ ?_⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub he)
        exact Set.mem_iUnion.mpr ⟨eFin i, hi⟩

/-! ### 2. Self-Duality, Graphicness, and Regularity (Section 4.2, L1177–1185) -/

/-- `unifOn S 0` is graphic (cycle matroid of the 1-vertex bouquet `Graph.bouquet () S`). -/
theorem isGraphic_unifOn_zero (S : Set E) : (Matroid.unifOn S 0).IsGraphic := by
  let G : Graph Unit E := Graph.bouquet () S
  have hEq : Matroid.unifOn S 0 = G.cycleMatroid := by
    refine Matroid.ext_indep (by simp [G]) fun I _ ↦ ?_
    rw [Matroid.unifOn_indep_iff]
    constructor
    · rintro ⟨_, hle⟩
      have hI0 : I = ∅ := Set.encard_eq_zero.mp (le_antisymm (by simpa using hle) (bot_le))
      rw [hI0]; exact G.cycleMatroid.empty_indep
    · intro hI
      rw [Graph.cycleMatroid_indep_iff] at hI
      have hIS : I ⊆ S := by simpa [G] using hI.1
      refine ⟨hIS, ?_⟩
      have hI0 : I = ∅ := by
        ext e; simp only [mem_empty_iff_false, iff_false]; intro heI
        have hloop : (G.restrict I).IsLoopAt e () := by
          change (G.restrict I).IsLink e () ()
          rw [Graph.restrict_isLink]
          exact ⟨heI, by simp [G, hIS heI]⟩
        exact hI.2.simple.not_isLoopAt e () hloop
      rw [hI0]; simp
  rw [hEq]; exact Matroid.IsGraphic.of_cycleMatroid G

/-- `unifOn S 1` is graphic (cycle matroid of the 2-vertex dipole multigraph
`Graph.banana false true S`, matching L1185 of the paper). -/
theorem isGraphic_unifOn_one (S : Set E) : (Matroid.unifOn S 1).IsGraphic := by
  let G : Graph Bool E := Graph.banana false true S
  have hEq : Matroid.unifOn S 1 = G.cycleMatroid := by
    refine Matroid.ext_indep (by simp [G]) fun I _ ↦ ?_
    rw [Matroid.unifOn_indep_iff, Nat.cast_one]
    constructor
    · rintro ⟨hIS, hle⟩
      rcases Set.encard_le_one_iff_eq.mp hle with rfl | ⟨e, rfl⟩
      · exact G.cycleMatroid.empty_indep
      · rw [Graph.cycleMatroid_indep_iff]
        have heS : e ∈ S := hIS rfl
        have hres : G.restrict {e} = Graph.banana false true {e} := by
          refine Graph.ext (by simp [G]) fun f x y ↦ ?_
          rw [Graph.restrict_isLink]
          simp only [G, Graph.banana_isLink, mem_singleton_iff]
          constructor
          · rintro ⟨rfl, _, hxy⟩; exact ⟨rfl, hxy⟩
          · rintro ⟨rfl, hxy⟩; exact ⟨rfl, heS, hxy⟩
        refine ⟨by simpa [G] using hIS, ?_⟩
        rw [hres]
        exact (Graph.isTree_banana_singleton (by decide) e).isForest
    · intro hI
      rw [Graph.cycleMatroid_indep_iff] at hI
      have hIS : I ⊆ S := by simpa [G] using hI.1
      refine ⟨hIS, Set.encard_le_one_iff.mpr fun e₁ e₂ h1 h2 ↦ ?_⟩
      have hl1 : (G.restrict I).IsLink e₁ false true := by
        rw [Graph.restrict_isLink]; exact ⟨h1, by simp [G, hIS h1]⟩
      have hl2 : (G.restrict I).IsLink e₂ false true := by
        rw [Graph.restrict_isLink]; exact ⟨h2, by simp [G, hIS h2]⟩
      exact hI.2.simple.eq_of_isLink hl1 hl2
  rw [hEq]; exact Matroid.IsGraphic.of_cycleMatroid G

/-- `unifOn S (S.ncard - 1)` is graphic for any finite `S` with `2 ≤ S.ncard` (cycle matroid of the
undirected `n`-cycle `C_n`). -/
theorem isGraphic_unifOn_pred {S : Set E} (hS : S.Finite) (h2 : 2 ≤ S.ncard) :
    (Matroid.unifOn S (S.ncard - 1)).IsGraphic := by
  let n := S.ncard
  have : NeZero n := ⟨by omega⟩
  let Cn : Graph (ZMod n) (Fin n) :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun i u v ↦
        (u = (i.1 : ZMod n) ∧ v = ((i.1 : ZMod n) + 1)) ∨
        (u = ((i.1 : ZMod n) + 1) ∧ v = (i.1 : ZMod n))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩⟩
      eq_or_eq_of_isLink_of_isLink := by
        intro i a b c d h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      edge_mem_iff_exists_isLink := fun i ↦
        ⟨fun _ ↦ ⟨(i.1 : ZMod n), (i.1 : ZMod n) + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ mem_univ _⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ mem_univ _ }
  have hCn_conn : Cn.Connected := by
    have hstep : ∀ k : ℕ, Cn.Reachable (0 : ZMod n) (k : ZMod n) := by
      intro k
      induction k with
      | zero =>
        rw [Nat.cast_zero]
        exact Graph.Reachable.refl (show (0 : ZMod n) ∈ V(Cn) from mem_univ _)
      | succ k ih =>
        have hlink : Cn.IsLink ⟨k % n, Nat.mod_lt k (by omega)⟩
            (k : ZMod n) ((k + 1 : ℕ) : ZMod n) :=
          Or.inl ⟨by rw [ZMod.natCast_mod], by rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]⟩
        exact ih.trans hlink.reachable
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, mem_univ _⟩, fun u v _ _ ↦ ?_⟩
    have hu := hstep u.val; rw [ZMod.natCast_zmod_val] at hu
    have hv := hstep v.val; rw [ZMod.natCast_zmod_val] at hv
    exact hu.symm.trans hv
  have hdel_indep : ∀ k : Fin n, Cn.cycleMatroid.Indep (Set.univ \ {k}) := by
    intro k
    let H := Cn.restrict (Set.univ \ {k})
    have hH_conn : H.Connected := by
      have hstep : ∀ t : ℕ, t < n →
          H.Reachable ((k.1 + 1 : ℕ) : ZMod n) ((k.1 + 1 + t : ℕ) : ZMod n) := by
        intro t
        induction t with
        | zero => intro _; exact Graph.Reachable.refl (by simp [H, Cn])
        | succ t ih =>
          intro ht
          have hlink : H.IsLink ⟨(k.1 + 1 + t) % n, Nat.mod_lt _ (by omega)⟩
              ((k.1 + 1 + t : ℕ) : ZMod n) ((k.1 + 1 + (t + 1) : ℕ) : ZMod n) := by
            rw [Graph.restrict_isLink]
            refine ⟨⟨mem_univ _, fun heq ↦ ?_⟩,
              Or.inl ⟨by rw [ZMod.natCast_mod], by rw [ZMod.natCast_mod]; push_cast; ring⟩⟩
            have hval : (k.1 + 1 + t) % n = k.1 := congrArg Fin.val heq
            have hmod : (k.1 + (1 + t)) % n = k.1 % n := by
              rw [Nat.mod_eq_of_lt k.2, ← add_assoc]; exact hval
            have h1t : (1 + t) % n = 0 := by
              have := congrArg (fun x : ℕ ↦ (x : ZMod n)) hmod
              simp only [Nat.cast_add, ZMod.natCast_mod] at this
              have h0 : ((1 + t : ℕ) : ZMod n) = 0 := by
                push_cast
                exact add_left_cancel (a := (k.1 : ZMod n)) (by simpa using this)
              exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (1 + t) n).mp h0)
            rw [Nat.mod_eq_of_lt (by omega)] at h1t; omega
          exact (ih (by omega)).trans hlink.reachable
      rw [Graph.connected_iff_forall_reachable]
      refine ⟨⟨((k.1 + 1 : ℕ) : ZMod n), by simp [H, Cn]⟩, fun u v _ _ ↦ ?_⟩
      have hu : ∃ t < n, ((k.1 + 1 + t : ℕ) : ZMod n) = u := by
        refine ⟨(u - ((k.1 + 1 : ℕ) : ZMod n)).val, ZMod.val_lt _, ?_⟩
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      have hv : ∃ t < n, ((k.1 + 1 + t : ℕ) : ZMod n) = v := by
        refine ⟨(v - ((k.1 + 1 : ℕ) : ZMod n)).val, ZMod.val_lt _, ?_⟩
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      obtain ⟨tu, htu, rfl⟩ := hu
      obtain ⟨tv, htv, rfl⟩ := hv
      exact (hstep tu htu).symm.trans (hstep tv htv)
    have hH_tree : H.IsTree := by
      rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
      refine ⟨hH_conn, ?_⟩
      have hV : V(H) = Set.univ := by simp [H, Cn]
      have hE : E(H) = Set.univ \ {k} := by simp [H, Cn]
      rw [hV, hE, Set.ncard_sdiff (singleton_subset_iff.mpr (mem_univ k)), Set.ncard_univ,
        Set.ncard_univ, Set.ncard_singleton, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ZMod.card, Fintype.card_fin]
      omega
    rw [Graph.cycleMatroid_indep_iff]
    exact ⟨subset_univ _, hH_tree.isForest⟩
  have hCn_eq : Cn.cycleMatroid = Matroid.unifOn Set.univ (n - 1) := by
    refine Matroid.ext_indep (by simp [Cn]) fun I _ ↦ ?_
    rw [Matroid.unifOn_indep_iff]
    constructor
    · intro hI
      refine ⟨subset_univ _, ?_⟩
      have : Cn.cycleMatroid.Finite := Graph.instFiniteCycleMatroid Cn
      have hrk : Cn.cycleMatroid.rank = n - 1 := by
        rw [Graph.cycleMatroid_rank_eq, Graph.componentCount_eq_one_iff.mpr hCn_conn]
        change (Set.univ : Set (ZMod n)).ncard - 1 = n - 1
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
      calc I.encard ≤ Cn.cycleMatroid.eRank := hI.encard_le_eRank
        _ = (Cn.cycleMatroid.rank : ℕ∞) := by rw [Matroid.cast_rank_eq]
        _ = ((n - 1 : ℕ) : ℕ∞) := by rw [hrk]
    · rintro ⟨_, hle⟩
      have hne : I ≠ Set.univ := fun hEq ↦ by
        rw [hEq, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
        have : n ≤ n - 1 := Nat.cast_le.mp hle
        omega
      obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ I := by
        by_contra hall; push Not at hall
        exact hne (Set.eq_univ_of_forall hall)
      exact (hdel_indep k).subset fun x hx ↦ ⟨mem_univ _, fun hxk ↦ hk (hxk ▸ hx)⟩
  have hCn_graph : (Matroid.unifOn (Set.univ : Set (Fin n)) (n - 1)).IsGraphic :=
    hCn_eq ▸ Matroid.IsGraphic.of_cycleMatroid Cn
  have hIso :
      (Matroid.unifOn S (n - 1)).IsIso (Matroid.unifOn (Set.univ : Set (Fin n)) (n - 1)) := by
    have : Finite S := hS.to_subtype
    have hcard : Nat.card S = n := by rw [Nat.card_coe_set_eq]
    let eS : S ≃ Fin n := (Finite.equivFin S).trans (finCongr hcard)
    let eqS : (Matroid.unifOn S (n - 1)).E ≃ (Matroid.unifOn (Set.univ : Set (Fin n)) (n - 1)).E :=
      { toFun := fun x ↦ ⟨eS ⟨x.1, (Matroid.unifOn_ground S (n - 1)).subset x.2⟩,
          by rw [Matroid.unifOn_ground]; exact mem_univ _⟩
        invFun := fun y ↦ ⟨(eS.symm y.1).1, by rw [Matroid.unifOn_ground]; exact (eS.symm y.1).2⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by simp) }
    refine ⟨Matroid.Iso.mk eqS (Matroid.ext_indep (by
      rw [Matroid.mapEquiv_ground_eq, Matroid.restrictSubtype_ground,
        Matroid.restrictSubtype_ground, Set.image_univ]; exact eqS.range_eq_univ) fun I _ ↦ ?_)⟩
    rw [Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff,
      Matroid.restrictSubtype_indep_iff, Matroid.unifOn_indep_iff, Matroid.unifOn_indep_iff]
    have hsub1 : Subtype.val '' (eqS.symm '' I) ⊆ S := by
      rintro _ ⟨x, _, rfl⟩; exact (Matroid.unifOn_ground S (n - 1)).subset x.2
    have h1 : (Subtype.val '' (eqS.symm '' I)).encard = I.encard := by
      rw [Function.Injective.encard_image Subtype.val_injective,
        Function.Injective.encard_image eqS.symm.injective]
    have h2 : (Subtype.val '' I).encard = I.encard :=
      Function.Injective.encard_image Subtype.val_injective I
    simp only [hsub1, subset_univ, true_and, h1, h2]
  exact hIso.isGraphic_iff.mpr hCn_graph

private theorem isGraphic_disjointSigma_fin {n : ℕ} (M : Fin n → Matroid E)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E))
    (hG : ∀ i, (M i).IsGraphic) :
    (Matroid.disjointSigma M hdisj).IsGraphic := by
  induction n with
  | zero =>
    have hEmpty : Matroid.disjointSigma M hdisj = Matroid.freeOn ∅ := by
      refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
      rw [Matroid.disjointSigma_indep_iff, Matroid.freeOn_indep_iff]
      simp
    rw [hEmpty]; exact Matroid.isGraphic_freeOn ∅
  | succ n ih =>
    let M' : Fin n → Matroid E := fun i ↦ M i.castSucc
    have hdisj' : Pairwise (Disjoint on fun i ↦ (M' i).E) :=
      fun i j hij ↦ hdisj (Fin.castSucc_injective n |>.ne hij)
    have hlast_disj : Disjoint (Matroid.disjointSigma M' hdisj').E (M (Fin.last n)).E := by
      rw [Matroid.disjointSigma_ground_eq, Set.disjoint_iUnion_left]
      intro i; exact hdisj (Fin.castSucc_ne_last i)
    have hU : (⋃ i : Fin (n + 1), (M i).E) = (⋃ j : Fin n, (M' j).E) ∪ (M (Fin.last n)).E := by
      ext e; simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases
          (motive := fun k ↦ e ∈ (M k).E → (∃ j, e ∈ (M' j).E) ∨ e ∈ (M (Fin.last n)).E)
          Or.inr (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last n, h⟩
    have hEq : Matroid.disjointSigma M hdisj =
        (Matroid.disjointSigma M' hdisj').disjointSum (M (Fin.last n)) hlast_disj := by
      refine Matroid.ext_indep ?_ fun I _ ↦ ?_
      · simp only [Matroid.disjointSigma_ground_eq, Matroid.disjointSum_ground_eq]; exact hU
      · rw [Matroid.disjointSigma_indep_iff, Matroid.disjointSum_indep_iff,
          Matroid.disjointSigma_indep_iff]
        simp only [Matroid.disjointSigma_ground_eq, hU]
        have hInter : ∀ j : Fin n, I ∩ (⋃ k : Fin n, (M' k).E) ∩ (M' j).E = I ∩ (M' j).E := by
          intro j; ext x; simp only [mem_inter_iff, mem_iUnion]
          exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, j, h2⟩, h2⟩⟩
        constructor
        · rintro ⟨hall, hsub⟩
          refine ⟨⟨fun j ↦ by rw [hInter]; exact hall j.castSucc, inter_subset_right⟩,
            hall (Fin.last n), hsub⟩
        · rintro ⟨⟨hall', _⟩, hlast, hsub⟩
          refine ⟨fun i ↦ Fin.lastCases hlast (fun j ↦ by simpa [hInter] using hall' j) i, hsub⟩
    rw [hEq]
    exact (ih M' hdisj' (fun i ↦ hG i.castSucc)).disjointSum hlast_disj (hG (Fin.last n))

/-- Corollary (Section 4.2, L1179 & L1184–1185): every multipath matroid of an MP-digraph is
graphic and regular. -/
theorem cor_regular_and_graphic (G : MPDigraph V E) (hG : G.IsMPDigraph) :
    (G.multipathMatroid hG).IsGraphic ∧ (G.multipathMatroid hG).IsRegular := by
  have : (G.multipathMatroid hG).Finite := G.multipathMatroid_finite hG
  obtain ⟨n, S, r, hdisj, htypes, hEq⟩ := thm_uniformproduct G hG
  have hGraph : (G.multipathMatroid hG).IsGraphic := by
    rw [hEq]
    refine isGraphic_disjointSigma_fin _ hdisj fun i ↦ ?_
    rcases (htypes i).2 with ⟨hr0, _⟩ | ⟨hr1, _⟩ | ⟨h2, hrp⟩
    · rw [hr0]; exact isGraphic_unifOn_zero (S i)
    · rw [hr1]; exact isGraphic_unifOn_one (S i)
    · rw [hrp]; exact isGraphic_unifOn_pred (htypes i).1 h2
  exact ⟨hGraph, hGraph.isRegular⟩

/-- Self-duality of multipath matroids (Section 4.2, L1177): for every MP-digraph `G`, the dual
matroid `(M_G)✶` is itself a finite direct sum of uniform matroids of types `U_{0,1}`, `U_{1,n}`,
and `U_{n-1,n}` (hence is isomorphic to a multipath matroid). -/
theorem cor_selfDual (G : MPDigraph V E) (hG : G.IsMPDigraph) :
    ∃ (n : ℕ) (S : Fin n → Set E) (r : Fin n → ℕ)
      (hdisj : Pairwise (Disjoint on fun i ↦ (Matroid.unifOn (S i) (r i)).E)),
      (∀ i, (S i).Finite ∧
        ((r i = 0 ∧ (S i).ncard = 1) ∨
         (r i = 1 ∧ 1 ≤ (S i).ncard) ∨
         (2 ≤ (S i).ncard ∧ r i = (S i).ncard - 1))) ∧
      (G.multipathMatroid hG)✶ =
        Matroid.disjointSigma (fun i ↦ Matroid.unifOn (S i) (r i)) hdisj := by
  obtain ⟨n, S, r, hdisj, htypes, hEq⟩ := thm_uniformproduct G hG
  let r' : Fin n → ℕ := fun i ↦ (S i).ncard - r i
  have hdisj' : Pairwise (Disjoint on fun i ↦ (Matroid.unifOn (S i) (r' i)).E) := by
    intro i j hij
    change Disjoint (Matroid.unifOn (S i) (r' i)).E (Matroid.unifOn (S j) (r' j)).E
    have h := hdisj hij
    change Disjoint (Matroid.unifOn (S i) (r i)).E (Matroid.unifOn (S j) (r j)).E at h
    simpa [Matroid.unifOn_ground] using h
  refine ⟨n, S, r', hdisj', fun i ↦ ?_, ?_⟩
  · refine ⟨(htypes i).1, ?_⟩
    rcases (htypes i).2 with ⟨hr0, h1⟩ | ⟨hr1, h1⟩ | ⟨h2, hrp⟩
    · right; left; simp [r', hr0, h1]
    · by_cases heq1 : (S i).ncard = 1
      · left; exact ⟨by simp [r', hr1, heq1], heq1⟩
      · right; right; exact ⟨by omega, by simp [r', hr1]⟩
    · right; left; exact ⟨by dsimp only [r']; omega, by omega⟩
  · rw [hEq, Matroid.disjointSigma_dual]
    refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
    rw [Matroid.disjointSigma_indep_iff, Matroid.disjointSigma_indep_iff]
    have hdu : ∀ i, (Matroid.unifOn (S i) (r i))✶ = Matroid.unifOn (S i) (r' i) := fun i ↦ by
      apply Matroid.unifOn_dual_eq (htypes i).1
      rcases (htypes i).2 with ⟨hr0, _⟩ | ⟨hr1, h1⟩ | ⟨h2, hrp⟩ <;> omega
    simp only [hdu]

end MPDigraph

end Papers.arxiv_2409_14528
