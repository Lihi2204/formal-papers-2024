module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán L. Blázsik, Leila Vivien Nagy,
   "Characterization of graphs with orientable total domination number equal to $|V|-1$",
   arXiv:2411.04560 (v1), https://arxiv.org/abs/2411.04560v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04560.MainTheorem

/-!
# Lower Orientable Total Domination Basics, Small Graphs, and the $\mathcal{F}_1$ Case

This module establishes foundational properties of the lower orientable total domination number
$\dom_t(G)$, exact values for $K_4$, $K_4 - e$, $K_{2,3}$, and the family $\mathcal{F}$, and the
$\mathcal{F}_1$ dichotomy for Result `r:char` of Blázsik and Nagy (`arXiv:2411.04560v1`), under
standard Lean axioms:

1. **Lower-to-upper implication and transport**:
   - `InClassC.upperOrientableTotalDomNumber_eq_card_sub_one_of_lower`
   - `InClassC.of_iso`, `lowerOrientableTotalDomNumber_eq_of_iso`,
     `upperOrientableTotalDomNumber_eq_of_iso`
   - `lowerOrientableTotalDomNumber_le_of_le`
2. **Small graphs in $\mathcal{F}_2$ and exact $\dom_t$ values**:
   - `completeGraph_fin4_inFamilyF2`, `diamondGraph_inFamilyF2`,
     `completeBipartiteGraph_fin2_fin3_inFamilyF2`
   - `completeGraph_fin4_lowerOrientableTotalDomNumber`,
     `diamondGraph_lowerOrientableTotalDomNumber`,
     `completeBipartiteGraph_fin2_fin3_lowerOrientableTotalDomNumber`
3. **Family $\mathcal{F}$ and the $\mathcal{F}_1$ dichotomy**:
   - `InFamilyF.lowerOrientableTotalDomNumber_eq_card_sub_one`
   - `InFamilyF.of_isF1Spine_deg_two`
   - `lowerOrientableTotalDomNumber_le_card_sub_two_of_isF1Spine_deg_ge_three`

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`),
  Section 1 (Result `r:char`, small graphs $K_4$, $K_4 - e$, $K_{2,3}$, family $\mathcal{F}$,
  and the $\mathcal{F}_1$ case).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

/-! ### 1. Lower-to-Upper Implication, Isomorphism Transport, and Monotonicity -/

section Basics

/-- If `G ∈ InClassC` has `lowerOrientableTotalDomNumber G = |V| - 1`, then
`upperOrientableTotalDomNumber G = |V| - 1`. -/
theorem InClassC.upperOrientableTotalDomNumber_eq_card_sub_one_of_lower
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : InClassC G)
    (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1) :
    upperOrientableTotalDomNumber G = Fintype.card V - 1 := by
  by_cases hemp : IsEmpty V
  · have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hle := upperOrientableTotalDomNumber_le_card G
    omega
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hle_up := hG.lowerOrientableTotalDomNumber_le_upper
    have hle_card := upperOrientableTotalDomNumber_le_card G
    by_cases htop : upperOrientableTotalDomNumber G = Fintype.card V
    · have hcyc := (upperOrientableTotalDomNumber_eq_card_iff hG).mp htop
      have hlow_top := ((upper_and_lower_eq_card_iff hG).mpr hcyc).2
      omega
    · omega

private def mapDigraph {U V : Type*} (e : U ≃ V) (D : Digraph U) : Digraph V where
  Adj x y := D.Adj (e.symm x) (e.symm y)

private lemma mapDigraph_isValidOrientation {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : H ≃g G) {D : Digraph U}
    (hD : IsValidOrientation H D) :
    IsValidOrientation G (mapDigraph e.toEquiv D) := by
  obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hD
  refine isValidOrientation_iff.mpr ⟨⟨fun x y hxy hyx ↦ hDor.1 hxy hyx, ?_⟩, fun v ↦ ?_⟩
  · ext x y
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, mapDigraph]
    refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hxy ↦ ⟨hxy.ne, ?_⟩⟩
    · have hadj : H.Adj (e.symm x) (e.symm y) :=
        hor.elim hDor.adj_of_adj fun h ↦ (hDor.adj_of_adj h).symm
      exact (e.symm.map_adj_iff).mp hadj
    · exact hDor.adj_or_adj_of_adj ((e.symm.map_adj_iff).mpr hxy)
  · have hpos : 0 < D.inDegree (e.symm v) := by have := hDin (e.symm v); omega
    obtain ⟨u, huv⟩ := D.inDegree_pos_iff.mp hpos
    exact (mapDigraph e.toEquiv D).inDegree_pos_iff.mpr ⟨e u, by
      change D.Adj (e.toEquiv.symm (e.toEquiv u)) (e.toEquiv.symm v)
      rwa [e.toEquiv.symm_apply_apply]⟩

private lemma mapDigraph_totalDominationNumber {U V : Type*} (e : U ≃ V) (D : Digraph U) :
    totalDominationNumber (mapDigraph e D) = totalDominationNumber D := by
  rw [totalDominationNumber_def, totalDominationNumber_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.symm.toEmbedding, isTotalDominatingSet_iff.mpr fun u ↦ ?_,
      Finset.card_map _⟩
    obtain ⟨x, hxS, hxu⟩ := isTotalDominatingSet_iff.mp hS (e u)
    refine ⟨e.symm x, Finset.mem_map.mpr ⟨x, hxS, rfl⟩, ?_⟩
    simpa [mapDigraph] using hxu
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.toEmbedding, isTotalDominatingSet_iff.mpr fun v ↦ ?_,
      Finset.card_map _⟩
    obtain ⟨u, huS, huv⟩ := isTotalDominatingSet_iff.mp hS (e.symm v)
    refine ⟨e u, Finset.mem_map.mpr ⟨u, huS, rfl⟩, ?_⟩
    simpa [mapDigraph] using huv

/-- Membership in `InClassC` is invariant under graph isomorphism. -/
theorem InClassC.of_iso {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : H ≃g G) (hH : InClassC H) :
    InClassC G := by
  obtain ⟨D, hD⟩ := inClassC_iff.mp hH
  exact inClassC_iff.mpr ⟨mapDigraph e.toEquiv D, mapDigraph_isValidOrientation e hD⟩

private lemma validOrientation_domNumbers_eq_of_iso {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : H ≃g G) :
    {k : ℕ | ∃ D : Digraph U, IsValidOrientation H D ∧ totalDominationNumber D = k} =
    {k : ℕ | ∃ D : Digraph V, IsValidOrientation G D ∧ totalDominationNumber D = k} := by
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨mapDigraph e.toEquiv D, mapDigraph_isValidOrientation e hD,
      mapDigraph_totalDominationNumber e.toEquiv D⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨mapDigraph e.symm.toEquiv D, mapDigraph_isValidOrientation e.symm hD,
      mapDigraph_totalDominationNumber e.symm.toEquiv D⟩

/-- The lower orientable total domination number is invariant under graph isomorphism. -/
theorem lowerOrientableTotalDomNumber_eq_of_iso {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : H ≃g G) :
    lowerOrientableTotalDomNumber H = lowerOrientableTotalDomNumber G := by
  rw [lowerOrientableTotalDomNumber_def, lowerOrientableTotalDomNumber_def,
    validOrientation_domNumbers_eq_of_iso e]

/-- The upper orientable total domination number is invariant under graph isomorphism. -/
theorem upperOrientableTotalDomNumber_eq_of_iso {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : H ≃g G) :
    upperOrientableTotalDomNumber H = upperOrientableTotalDomNumber G := by
  rw [upperOrientableTotalDomNumber_def, upperOrientableTotalDomNumber_def,
    validOrientation_domNumbers_eq_of_iso e]

/-- Adding edges to a graph `G ∈ InClassC` cannot increase `lowerOrientableTotalDomNumber`. -/
theorem lowerOrientableTotalDomNumber_le_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hGH : G ≤ H) (hG : InClassC G) :
    lowerOrientableTotalDomNumber H ≤ lowerOrientableTotalDomNumber G := by
  classical
  obtain ⟨D, hDval, hDcard⟩ := hG.exists_isValidOrientation_eq_lower
  obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hDval
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let D' : Digraph V :=
    { Adj := fun u v ↦ D.Adj u v ∨ (H.Adj u v ∧ ¬ G.Adj u v ∧ e u < e v) }
  have hD'_val : IsValidOrientation H D' := by
    refine isValidOrientation_iff.mpr ⟨⟨?_, ?_⟩, fun v ↦ ?_⟩
    · intro u v huv hvu
      rcases huv with h1 | ⟨_, hng1, hlt1⟩ <;> rcases hvu with h2 | ⟨_, hng2, hlt2⟩
      · exact hDor.1 h1 h2
      · exact hng2 (hDor.adj_of_adj h1).symm
      · exact hng1 (hDor.adj_of_adj h2).symm
      · exact lt_asymm hlt1 hlt2
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D']
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun huv ↦ ⟨huv.ne, ?_⟩⟩
      · rcases hor with (h | ⟨h, _, _⟩) | (h | ⟨h, _, _⟩)
        · exact hGH (hDor.adj_of_adj h)
        · exact h
        · exact hGH (hDor.adj_of_adj h).symm
        · exact h.symm
      · by_cases hGuv : G.Adj u v
        · exact (hDor.adj_or_adj_of_adj hGuv).elim (fun h ↦ Or.inl (Or.inl h))
            (fun h ↦ Or.inr (Or.inl h))
        · have hne : e u ≠ e v := fun h ↦ huv.ne (e.injective h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl (Or.inr ⟨huv, hGuv, hlt⟩)
          · exact Or.inr (Or.inr ⟨huv.symm, fun h ↦ hGuv h.symm, hgt⟩)
    · have hpos : 0 < D.inDegree v := by have := hDin v; omega
      obtain ⟨u, huv⟩ := D.inDegree_pos_iff.mp hpos
      exact D'.inDegree_pos_iff.mpr ⟨u, Or.inl huv⟩
  obtain ⟨S, hS_tds, hS_card⟩ := hDval.exists_min_totalDominatingSet
  have hS_tds' : IsTotalDominatingSet D' S := isTotalDominatingSet_iff.mpr fun v ↦ by
    obtain ⟨u, huS, huv⟩ := isTotalDominatingSet_iff.mp hS_tds v
    exact ⟨u, huS, Or.inl huv⟩
  calc lowerOrientableTotalDomNumber H
      ≤ totalDominationNumber D' := lowerOrientableTotalDomNumber_le_totalDominationNumber hD'_val
    _ ≤ S.card := totalDominationNumber_le_of_isTotalDominatingSet hS_tds'
    _ = totalDominationNumber D := hS_card
    _ = lowerOrientableTotalDomNumber G := hDcard

end Basics

/-! ### 2. Small Graphs in $\mathcal{F}_2$ and Exact $\dom_t$ Values -/

section SmallGraphs

/-- The complete graph $K_4$ belongs to $\mathcal{F}_2$. -/
theorem completeGraph_fin4_inFamilyF2 : InFamilyF2 (completeGraph (Fin 4)) := by
  refine inFamilyF2_iff.mpr ⟨Connected.mk fun x y ↦ ?_, 0, ?_, ⟨⟨1, by decide⟩⟩, ?_⟩
  · by_cases h : x = y
    · exact h ▸ Reachable.refl x
    · exact (show (completeGraph (Fin 4)).Adj x y from h).reachable
  · have hsub : ({1, 2} : Set (Fin 4)) ⊆ (completeGraph (Fin 4)).neighborSet 0 := by
      rintro x (rfl | rfl) <;> decide
    rw [vertexDegree_def]
    exact (Set.ncard_pair (by decide : (1 : Fin 4) ≠ 2)).symm.le.trans
      (Set.ncard_le_ncard hsub (Set.toFinite _))
  · rw [isDisjointUnionOfCycles_iff]
    intro v
    rw [vertexDegree_def]
    rcases v with ⟨v, hv⟩
    fin_cases v
    · exact False.elim (hv rfl)
    · change (((completeGraph (Fin 4)).induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨1, hv⟩).ncard = 2
      have hset : ((completeGraph (Fin 4)).induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨1, hv⟩ =
          {⟨2, by decide⟩, ⟨3, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x
        · exact False.elim (hx rfl)
        all_goals simp
      rw [hset, Set.ncard_pair (by decide)]
    · change (((completeGraph (Fin 4)).induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨2, hv⟩).ncard = 2
      have hset : ((completeGraph (Fin 4)).induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨2, hv⟩ =
          {⟨1, by decide⟩, ⟨3, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x
        · exact False.elim (hx rfl)
        all_goals simp
      rw [hset, Set.ncard_pair (by decide)]
    · change (((completeGraph (Fin 4)).induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨3, hv⟩).ncard = 2
      have hset : ((completeGraph (Fin 4)).induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨3, hv⟩ =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x
        · exact False.elim (hx rfl)
        all_goals simp
      rw [hset, Set.ncard_pair (by decide)]

/-- The diamond graph $K_4 - e$ (`SimpleGraph.diamondGraph`) belongs to $\mathcal{F}_2$. -/
theorem diamondGraph_inFamilyF2 : InFamilyF2 SimpleGraph.diamondGraph := by
  refine inFamilyF2_iff.mpr ⟨Connected.mk fun x y ↦ ?_, 0, ?_, ⟨⟨1, by decide⟩⟩, ?_⟩
  · have hreach2 : ∀ z : Fin 4, SimpleGraph.diamondGraph.Reachable z 2 := fun z ↦ by
      fin_cases z
      · exact (SimpleGraph.diamondGraph_adj.mpr (by decide)).reachable
      · exact (SimpleGraph.diamondGraph_adj.mpr (by decide)).reachable
      · exact Reachable.refl 2
      · exact (SimpleGraph.diamondGraph_adj.mpr (by decide)).reachable
    exact (hreach2 x).trans (hreach2 y).symm
  · have hsub : ({1, 2} : Set (Fin 4)) ⊆ SimpleGraph.diamondGraph.neighborSet 0 := by
      rintro x (rfl | rfl) <;> exact SimpleGraph.diamondGraph_adj.mpr (by decide)
    rw [vertexDegree_def]
    exact (Set.ncard_pair (by decide : (1 : Fin 4) ≠ 2)).symm.le.trans
      (Set.ncard_le_ncard hsub (Set.toFinite _))
  · rw [isDisjointUnionOfCycles_iff]
    intro v
    rw [vertexDegree_def]
    rcases v with ⟨v, hv⟩
    fin_cases v
    · exact False.elim (hv rfl)
    · change ((SimpleGraph.diamondGraph.induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨1, hv⟩).ncard = 2
      have hset : (SimpleGraph.diamondGraph.induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨1, hv⟩ =
          {⟨2, by decide⟩, ⟨3, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x
        · exact False.elim (hx rfl)
        all_goals simp [SimpleGraph.diamondGraph_adj]
      rw [hset, Set.ncard_pair (by decide)]
    · change ((SimpleGraph.diamondGraph.induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨2, hv⟩).ncard = 2
      have hset : (SimpleGraph.diamondGraph.induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨2, hv⟩ =
          {⟨1, by decide⟩, ⟨3, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x
        · exact False.elim (hx rfl)
        all_goals simp [SimpleGraph.diamondGraph_adj]
      rw [hset, Set.ncard_pair (by decide)]
    · change ((SimpleGraph.diamondGraph.induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨3, hv⟩).ncard = 2
      have hset : (SimpleGraph.diamondGraph.induce {x : Fin 4 | x ≠ 0}).neighborSet ⟨3, hv⟩ =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x
        · exact False.elim (hx rfl)
        all_goals simp [SimpleGraph.diamondGraph_adj]
      rw [hset, Set.ncard_pair (by decide)]

/-- The complete bipartite graph $K_{2,3}$ belongs to $\mathcal{F}_2$. -/
theorem completeBipartiteGraph_fin2_fin3_inFamilyF2 :
    InFamilyF2 (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  refine inFamilyF2_iff.mpr
    ⟨Connected.mk fun x y ↦ ?_, Sum.inr 0, ?_, ⟨⟨Sum.inl 0, by decide⟩⟩, ?_⟩
  · have hreach : ∀ z : Fin 2 ⊕ Fin 3, G.Reachable z (Sum.inl 0) := by
      rintro (i | j)
      · exact (show G.Adj (Sum.inl i) (Sum.inr 0) by simp [G]).reachable.trans
          (show G.Adj (Sum.inr 0) (Sum.inl 0) by simp [G]).reachable
      · exact (show G.Adj (Sum.inr j) (Sum.inl 0) by simp [G]).reachable
    exact (hreach x).trans (hreach y).symm
  · have hsub : ({Sum.inl 0, Sum.inl 1} : Set (Fin 2 ⊕ Fin 3)) ⊆ G.neighborSet (Sum.inr 0) := by
      rintro x (rfl | rfl) <;> simp [G]
    rw [vertexDegree_def]
    exact (Set.ncard_pair (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1)).symm.le.trans
      (Set.ncard_le_ncard hsub (Set.toFinite _))
  · rw [isDisjointUnionOfCycles_iff]
    rintro ⟨v, hv⟩
    rw [vertexDegree_def]
    rcases v with i | j
    · have hset : (G.induce {x : Fin 2 ⊕ Fin 3 | x ≠ Sum.inr 0}).neighborSet ⟨Sum.inl i, hv⟩ =
          {⟨Sum.inr 1, by decide⟩, ⟨Sum.inr 2, by decide⟩} := by
        ext ⟨x, hx⟩
        rcases x with a | b
        · simp [G]
        · fin_cases b <;> simp [G] at hx ⊢
      rw [hset, Set.ncard_pair (by decide)]
    · fin_cases j
      · exact False.elim (hv rfl)
      · change ((G.induce {x : Fin 2 ⊕ Fin 3 | x ≠ Sum.inr 0}).neighborSet
            ⟨Sum.inr 1, hv⟩).ncard = 2
        have hset : (G.induce {x : Fin 2 ⊕ Fin 3 | x ≠ Sum.inr 0}).neighborSet ⟨Sum.inr 1, hv⟩ =
            {⟨Sum.inl 0, by decide⟩, ⟨Sum.inl 1, by decide⟩} := by
          ext ⟨x, hx⟩
          rcases x with a | b
          · fin_cases a <;> simp [G]
          · simp [G]
        rw [hset, Set.ncard_pair (by decide)]
      · change ((G.induce {x : Fin 2 ⊕ Fin 3 | x ≠ Sum.inr 0}).neighborSet
            ⟨Sum.inr 2, hv⟩).ncard = 2
        have hset : (G.induce {x : Fin 2 ⊕ Fin 3 | x ≠ Sum.inr 0}).neighborSet ⟨Sum.inr 2, hv⟩ =
            {⟨Sum.inl 0, by decide⟩, ⟨Sum.inl 1, by decide⟩} := by
          ext ⟨x, hx⟩
          rcases x with a | b
          · fin_cases a <;> simp [G]
          · simp [G]
        rw [hset, Set.ncard_pair (by decide)]

/-- $\dom_t(K_4) = 3$. -/
theorem completeGraph_fin4_lowerOrientableTotalDomNumber :
    lowerOrientableTotalDomNumber (completeGraph (Fin 4)) = 3 := by
  have hF2 := completeGraph_fin4_inFamilyF2
  apply le_antisymm
  · exact hF2.inClassC.lowerOrientableTotalDomNumber_le_upper.trans_eq
      hF2.upperOrientableTotalDomNumber_eq_card_sub_one
  · exact three_le_lowerOrientableTotalDomNumber hF2.inClassC

/-- $\dom_t(K_4 - e) = 3$. -/
theorem diamondGraph_lowerOrientableTotalDomNumber :
    lowerOrientableTotalDomNumber SimpleGraph.diamondGraph = 3 := by
  have hF2 := diamondGraph_inFamilyF2
  apply le_antisymm
  · exact hF2.inClassC.lowerOrientableTotalDomNumber_le_upper.trans_eq
      hF2.upperOrientableTotalDomNumber_eq_card_sub_one
  · exact three_le_lowerOrientableTotalDomNumber hF2.inClassC

/-- $\dom_t(K_{2,3}) = 4$. -/
theorem completeBipartiteGraph_fin2_fin3_lowerOrientableTotalDomNumber :
    lowerOrientableTotalDomNumber (completeBipartiteGraph (Fin 2) (Fin 3)) = 4 := by
  classical
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  have hF2 : InFamilyF2 G := completeBipartiteGraph_fin2_fin3_inFamilyF2
  apply le_antisymm
  · have hup := hF2.upperOrientableTotalDomNumber_eq_card_sub_one
    have hcard : Fintype.card (Fin 2 ⊕ Fin 3) - 1 = 4 := by decide
    exact hF2.inClassC.lowerOrientableTotalDomNumber_le_upper.trans_eq (hup.trans hcard)
  · rw [le_lowerOrientableTotalDomNumber_iff hF2.inClassC]
    intro D hD
    obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hD
    rw [le_totalDominationNumber_iff ⟨Finset.univ, hD.isTotalDominatingSet_univ⟩]
    intro S hS
    rw [isTotalDominatingSet_iff] at hS
    let SL : Finset (Fin 2 ⊕ Fin 3) := S.filter (fun x ↦ x.isLeft = true)
    let SR : Finset (Fin 2 ⊕ Fin 3) := S.filter (fun x ↦ x.isRight = true)
    have hsplit : S.card = SL.card + SR.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ x.isLeft = true)
      have hSR_eq : S.filter (fun x ↦ ¬ (x.isLeft = true)) = SR := by
        ext x; rcases x with _ | _ <;> simp [SR]
      rw [hSR_eq] at h
      exact h.symm
    have hSL_ge2 : 2 ≤ SL.card := by
      by_contra hlt
      have hne : SL.Nonempty := by
        obtain ⟨u, huS, hu0⟩ := hS (Sum.inr 0)
        have hadj := hDor.adj_of_adj hu0
        rcases u with i | j
        · exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨huS, rfl⟩⟩
        · simp [G] at hadj
      have hcard1 : SL.card = 1 := by
        have := Finset.Nonempty.card_pos hne; omega
      obtain ⟨u₀, hSL_eq⟩ := Finset.card_eq_one.mp hcard1
      have hu₀_mem : u₀ ∈ SL := hSL_eq ▸ Finset.mem_singleton_self u₀
      have hu₀_left : u₀.isLeft := (Finset.mem_filter.mp hu₀_mem).2
      rcases u₀ with i₀ | j₀
      · have hall_out : ∀ j : Fin 3, D.Adj (Sum.inl i₀) (Sum.inr j) := fun j ↦ by
          obtain ⟨u, huS, huj⟩ := hS (Sum.inr j)
          have hadj := hDor.adj_of_adj huj
          have huL : u ∈ SL := by
            rcases u with i | j'
            · exact Finset.mem_filter.mpr ⟨huS, rfl⟩
            · simp [G] at hadj
          rw [hSL_eq, Finset.mem_singleton] at huL
          exact huL ▸ huj
        have hout_ge3 : 3 ≤ D.outDegree (Sum.inl i₀) := by
          rw [D.outDegree_def]
          have hsub : ({Sum.inr 0, Sum.inr 1, Sum.inr 2} : Set (Fin 2 ⊕ Fin 3)) ⊆
              D.outNeighborSet (Sum.inl i₀) := by
            rintro x (rfl | rfl | rfl) <;> exact hall_out _
          have h3 : ({Sum.inr 0, Sum.inr 1, Sum.inr 2} : Set (Fin 2 ⊕ Fin 3)).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
          exact h3.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
        have hdeg3 : vertexDegree G (Sum.inl i₀) = 3 := by
          have hset : G.neighborSet (Sum.inl i₀) = {Sum.inr 0, Sum.inr 1, Sum.inr 2} := by
            ext x; rcases x with a | b
            · simp [G]
            · fin_cases b <;> simp [G]
          rw [vertexDegree_def, hset, Set.ncard_insert_of_notMem (by simp),
            Set.ncard_pair (by decide)]
        have hsum := isOrientationOf_outDegree_add_inDegree hDor (Sum.inl i₀)
        have hin := hDin (Sum.inl i₀)
        omega
      · simp at hu₀_left
    have hSR_ge2 : 2 ≤ SR.card := by
      by_contra hlt
      have hne : SR.Nonempty := by
        obtain ⟨u, huS, hu0⟩ := hS (Sum.inl 0)
        have hadj := hDor.adj_of_adj hu0
        rcases u with i | j
        · simp [G] at hadj
        · exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨huS, rfl⟩⟩
      have hcard1 : SR.card = 1 := by
        have := Finset.Nonempty.card_pos hne; omega
      obtain ⟨u₀, hSR_eq⟩ := Finset.card_eq_one.mp hcard1
      have hu₀_mem : u₀ ∈ SR := hSR_eq ▸ Finset.mem_singleton_self u₀
      have hu₀_right : u₀.isRight := (Finset.mem_filter.mp hu₀_mem).2
      rcases u₀ with i₀ | j₀
      · simp at hu₀_right
      · have hall_out : ∀ i : Fin 2, D.Adj (Sum.inr j₀) (Sum.inl i) := fun i ↦ by
          obtain ⟨u, huS, hui⟩ := hS (Sum.inl i)
          have hadj := hDor.adj_of_adj hui
          have huR : u ∈ SR := by
            rcases u with i' | j
            · simp [G] at hadj
            · exact Finset.mem_filter.mpr ⟨huS, rfl⟩
          rw [hSR_eq, Finset.mem_singleton] at huR
          exact huR ▸ hui
        have hout_ge2 : 2 ≤ D.outDegree (Sum.inr j₀) := by
          rw [D.outDegree_def]
          have hsub : ({Sum.inl 0, Sum.inl 1} : Set (Fin 2 ⊕ Fin 3)) ⊆
              D.outNeighborSet (Sum.inr j₀) := by
            rintro x (rfl | rfl) <;> exact hall_out _
          exact (Set.ncard_pair (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1)).symm.le.trans
            (Set.ncard_le_ncard hsub (Set.toFinite _))
        have hdeg2 : vertexDegree G (Sum.inr j₀) = 2 := by
          have hset : G.neighborSet (Sum.inr j₀) = {Sum.inl 0, Sum.inl 1} := by
            ext x; rcases x with a | b
            · fin_cases a <;> simp [G]
            · simp [G]
          rw [vertexDegree_def, hset, Set.ncard_pair (by decide)]
        have hsum := isOrientationOf_outDegree_add_inDegree hDor (Sum.inr j₀)
        have hin := hDin (Sum.inr j₀)
        omega
    omega

end SmallGraphs

/-! ### 3. Family $\mathcal{F}$ Exact Value and the $\mathcal{F}_1$ Dichotomy -/

section FamilyFAndF1

/-- Every graph `G ∈ InFamilyF` satisfies `lowerOrientableTotalDomNumber G = Fintype.card V - 1`. -/
theorem InFamilyF.lowerOrientableTotalDomNumber_eq_card_sub_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : InFamilyF G) :
    lowerOrientableTotalDomNumber G = Fintype.card V - 1 := by
  classical
  have hF1 : InFamilyF1 G := hG.inFamilyF1
  apply le_antisymm
  · exact hF1.inClassC.lowerOrientableTotalDomNumber_le_upper.trans_eq
      hF1.upperOrientableTotalDomNumber_eq_card_sub_one
  · obtain ⟨_, k, w, hsp, hdeg_last, hemp⟩ := inFamilyF_iff.mp hG
    obtain ⟨hk, hdeg0, _, hpath, hedges, _⟩ := isF1Spine_iff.mp hsp
    have hw_surj : Function.Surjective w := fun v ↦ by
      by_contra hv; exact hemp.false ⟨v, hv⟩
    have hadj_01 : G.Adj (w 0) (w ⟨1, by omega⟩) := spine_path_adj hpath (by simp)
    have hns0 : G.neighborSet (w 0) = {w ⟨1, by omega⟩} := by
      have hnc : (G.neighborSet (w 0)).ncard = 1 := by rw [← vertexDegree_def, hdeg0]
      obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hnc
      have hmem : w ⟨1, by omega⟩ ∈ G.neighborSet (w 0) := hadj_01
      rw [hy, Set.mem_singleton_iff] at hmem
      exact hmem ▸ hy
    have hadj_last_pred : G.Adj (w (Fin.last k)) (w ⟨k - 1, by omega⟩) :=
      (spine_path_adj hpath (by simp; omega)).symm
    have hex_j : ∃ j : Fin (k + 1), G.Adj (w (Fin.last k)) (w j) ∧ j ≠ ⟨k - 1, by omega⟩ := by
      have hdiff_ne : (G.neighborSet (w (Fin.last k)) \ {w ⟨k - 1, by omega⟩}).Nonempty := by
        apply Set.nonempty_of_ncard_ne_zero
        have hnc := Set.ncard_sdiff_singleton_of_mem
          (s := G.neighborSet (w (Fin.last k))) hadj_last_pred
        rw [← vertexDegree_def, hdeg_last] at hnc
        omega
      obtain ⟨u, hu⟩ := hdiff_ne
      obtain ⟨j, rfl⟩ := hw_surj u
      exact ⟨j, hu.1, fun h ↦ hu.2 (congrArg w h)⟩
    obtain ⟨j, hadj_last_j, hj_ne_pred⟩ := hex_j
    have hj_ne_last : j ≠ Fin.last k := fun h ↦ G.loopless.irrefl _ (h ▸ hadj_last_j)
    have hj_ne_zero : j ≠ 0 := fun h ↦ by
      have hmem : w (Fin.last k) ∈ G.neighborSet (w 0) := (h ▸ hadj_last_j).symm
      rw [hns0, Set.mem_singleton_iff] at hmem
      have hk1 : k = 1 := congrArg Fin.val (w.injective hmem)
      exact hj_ne_pred (Fin.ext (by simp [h, hk1]))
    have hj_pos : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h ↦ hj_ne_zero (Fin.ext h))
    have hj_le : j.1 + 2 ≤ k := by
      have h1 : j.1 ≠ k := fun h ↦ hj_ne_last (Fin.ext h)
      have h2 : j.1 ≠ k - 1 := fun h ↦ hj_ne_pred (Fin.ext h)
      have := j.2; omega
    have hns_last : G.neighborSet (w (Fin.last k)) = {w ⟨k - 1, by omega⟩, w j} := by
      have hne : w ⟨k - 1, by omega⟩ ≠ w j := fun h ↦ hj_ne_pred (w.injective h).symm
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
      · rintro x (rfl | rfl) <;> assumption
      · rw [Set.ncard_pair hne, ← vertexDegree_def, hdeg_last]
    rw [le_lowerOrientableTotalDomNumber_iff hF1.inClassC]
    intro D hD
    obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hD
    rw [le_totalDominationNumber_iff ⟨Finset.univ, hD.isTotalDominatingSet_univ⟩]
    intro S hS
    have hstem : ∀ m : ℕ, (hm : m < j.1) →
        D.Adj (w ⟨m + 1, by omega⟩) (w ⟨m, by omega⟩) ∧
        D.inNeighborSet (w ⟨m, by omega⟩) = {w ⟨m + 1, by omega⟩} := by
      intro m
      induction m with
      | zero =>
        intro _
        obtain ⟨z, hz⟩ :=
          D.inDegree_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hDin (w 0)))
        have hz_eq : ∀ u : V, D.Adj u (w 0) → u = w ⟨1, by omega⟩ := fun u hu ↦ by
          have hmem : u ∈ G.neighborSet (w 0) := (hDor.adj_of_adj hu).symm
          rwa [hns0, Set.mem_singleton_iff] at hmem
        have h1 : D.Adj (w ⟨1, by omega⟩) (w 0) := hz_eq z hz ▸ hz
        exact ⟨h1, Set.Subset.antisymm (fun u hu ↦ Set.mem_singleton_iff.mpr (hz_eq u hu))
          (Set.singleton_subset_iff.mpr h1)⟩
      | succ m ih =>
        intro hm
        have hprev := (ih (by omega)).1
        have hne_last : w ⟨m + 1, by omega⟩ ≠ w (Fin.last k) := fun h ↦ by
          have := congrArg Fin.val (w.injective h); simp at this; omega
        have hnot_adj_last : ¬ G.Adj (w (Fin.last k)) (w ⟨m + 1, by omega⟩) := fun hadj ↦ by
          have hmem : w ⟨m + 1, by omega⟩ ∈ G.neighborSet (w (Fin.last k)) := hadj
          rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h1 | h1 <;>
            · have := congrArg Fin.val (w.injective h1); simp at this; omega
        have hin_eq : ∀ u : V, D.Adj u (w ⟨m + 1, by omega⟩) → u = w ⟨m + 2, by omega⟩ := by
          intro u hu
          have hadj : G.Adj (w ⟨m + 1, by omega⟩) u := (hDor.adj_of_adj hu).symm
          rcases hedges (w ⟨m + 1, by omega⟩) ⟨⟨m + 1, by omega⟩, rfl⟩ u hadj with
            h1 | h2 | ⟨i, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
          · exact False.elim (hne_last h1)
          · exact False.elim (hnot_adj_last (h2 ▸ hadj.symm))
          · have hi : i.1 = m + 1 := by simpa using congrArg Fin.val (w.injective h1.symm)
            exact congrArg w (Fin.ext (by simp [hi]))
          · have hi : i.1 + 1 = m + 1 := by simpa using congrArg Fin.val (w.injective h1.symm)
            have hu_eq : w i.castSucc = w ⟨m, by omega⟩ :=
              congrArg w (Fin.ext (by simp; omega))
            exact False.elim (hDor.1 hprev (hu_eq ▸ hu))
        obtain ⟨z, hz⟩ := D.inDegree_pos_iff.mp
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (hDin (w ⟨m + 1, by omega⟩)))
        have hnext : D.Adj (w ⟨m + 2, by omega⟩) (w ⟨m + 1, by omega⟩) := hin_eq z hz ▸ hz
        exact ⟨hnext, Set.Subset.antisymm (fun u hu ↦ Set.mem_singleton_iff.mpr (hin_eq u hu))
          (Set.singleton_subset_iff.mpr hnext)⟩
    have hj_out_pred : D.Adj (w j) (w ⟨j.1 - 1, by omega⟩) := by
      have h := (hstem (j.1 - 1) (by omega)).1
      rwa [show (⟨j.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = j from Fin.ext (by simp; omega)] at h
    let C : Set V := {v : V | ∃ a : Fin (k + 1), j.1 ≤ a.1 ∧ v = w a}
    have hC_in_closed : ∀ x ∈ C, ∀ z : V, D.Adj z x → z ∈ C := by
      rintro _ ⟨a, ha, rfl⟩ z hzx
      have hadj : G.Adj (w a) z := (hDor.adj_of_adj hzx).symm
      rcases hedges (w a) ⟨a, rfl⟩ z hadj with h1 | h2 | ⟨i, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
      · have hmem : z ∈ G.neighborSet (w (Fin.last k)) := h1 ▸ hadj
        rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨⟨k - 1, by omega⟩, by simp; omega, rfl⟩
        · exact ⟨j, le_rfl, rfl⟩
      · exact ⟨Fin.last k, by simp; omega, h2⟩
      · exact ⟨i.succ, by
          have hi : i.1 = a.1 := by simpa using congrArg Fin.val (w.injective h1.symm)
          simp [hi]; omega, rfl⟩
      · have hi : i.1 + 1 = a.1 := by simpa using congrArg Fin.val (w.injective h1.symm)
        by_cases haj : a.1 = j.1
        · have hz_eq : w i.castSucc = w ⟨j.1 - 1, by omega⟩ :=
            congrArg w (Fin.ext (by simp; omega))
          have ha_eq : w a = w j := congrArg w (Fin.ext haj)
          rw [hz_eq, ha_eq] at hzx
          exact False.elim (hDor.1 hj_out_pred hzx)
        · exact ⟨i.castSucc, by simp; omega, rfl⟩
    have hC_cyc : IsDisjointUnionOfCycles (G.induce C) := by
      rw [isDisjointUnionOfCycles_iff]
      rintro ⟨v, ⟨a, ha, rfl⟩⟩
      let prevIdx : Fin (k + 1) :=
        if h : a.1 = j.1 then Fin.last k else ⟨a.1 - 1, by have := a.2; omega⟩
      let nextIdx : Fin (k + 1) :=
        if h : a.1 = k then j else ⟨a.1 + 1, by have := a.2; omega⟩
      have hprev_C : w prevIdx ∈ C :=
        ⟨prevIdx, by dsimp [prevIdx]; split_ifs <;> simp <;> omega, rfl⟩
      have hnext_C : w nextIdx ∈ C :=
        ⟨nextIdx, by dsimp [nextIdx]; split_ifs <;> simp; omega, rfl⟩
      have hne_pn : (⟨w prevIdx, hprev_C⟩ : C) ≠ ⟨w nextIdx, hnext_C⟩ := fun h ↦ by
        have hv := congrArg Fin.val (w.injective (congrArg Subtype.val h))
        dsimp [prevIdx, nextIdx] at hv
        split_ifs at hv <;> simp at hv <;> omega
      have hset : (G.induce C).neighborSet ⟨w a, ⟨a, ha, rfl⟩⟩ =
          {⟨w prevIdx, hprev_C⟩, ⟨w nextIdx, hnext_C⟩} := by
        ext ⟨y, ⟨b, hb, rfl⟩⟩
        simp only [SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj,
          Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
        refine ⟨fun hab ↦ ?_, fun hor ↦ ?_⟩
        · rcases hedges (w a) ⟨a, rfl⟩ (w b) hab with
            h1 | h2 | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hak : a.1 = k := congrArg Fin.val (w.injective h1)
            have hmem : w b ∈ G.neighborSet (w (Fin.last k)) := h1 ▸ hab
            rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with hb1 | hb2
            · left; dsimp [prevIdx]; split_ifs with h
              · omega
              · exact hb1.trans (congrArg w (Fin.ext (by simp [hak])))
            · right; dsimp [nextIdx]; split_ifs; exact hb2
          · have hmem : w a ∈ G.neighborSet (w (Fin.last k)) := h2 ▸ hab.symm
            rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with ha1 | ha2
            · have hap : a.1 = k - 1 := congrArg Fin.val (w.injective ha1)
              right; dsimp [nextIdx]; split_ifs with h
              · omega
              · exact h2.trans (congrArg w (Fin.ext (by simp [hap]; omega)))
            · have haj : a.1 = j.1 := congrArg Fin.val (w.injective ha2)
              left; dsimp [prevIdx]; split_ifs; exact h2
          · have hi : i.1 = a.1 := by simpa using congrArg Fin.val (w.injective h1.symm)
            have hak : a.1 ≠ k := fun h ↦ by have := i.2; omega
            right; dsimp [nextIdx]; split_ifs with h
            · exact False.elim (hak h)
            · exact h2.trans (congrArg w (Fin.ext (by simp [hi])))
          · have hi : i.1 + 1 = a.1 := by simpa using congrArg Fin.val (w.injective h1.symm)
            have hbi : b.1 = i.1 := by simpa using congrArg Fin.val (w.injective h2)
            have haj : a.1 ≠ j.1 := fun h ↦ by omega
            left; dsimp [prevIdx]; split_ifs with h
            · exact False.elim (haj h)
            · exact h2.trans (congrArg w (Fin.ext (by simp; omega)))
        · rcases hor with h1 | h2
          · rw [h1]; dsimp [prevIdx]; split_ifs with h
            · rw [show a = j from Fin.ext h]; exact hadj_last_j.symm
            · exact (spine_path_adj hpath (by simp; omega)).symm
          · rw [h2]; dsimp [nextIdx]; split_ifs with h
            · rw [show a = Fin.last k from Fin.ext h]; exact hadj_last_j
            · exact spine_path_adj hpath (by simp)
      rw [vertexDegree_def, hset, Set.ncard_pair hne_pn]
    let DC : Digraph C := D.induce C
    have hDC_val : IsValidOrientation (G.induce C) DC := by
      refine isValidOrientation_iff.mpr ⟨hDor.induce C, fun x ↦ ?_⟩
      obtain ⟨z, hzx⟩ :=
        D.inDegree_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hDin x.1))
      exact DC.inDegree_pos_iff.mpr ⟨⟨z, hC_in_closed x.1 x.2 z hzx⟩, Digraph.induce_adj.mpr hzx⟩
    have hDC_deg := hC_cyc.inDegree_and_outDegree_eq_one hDC_val
    have hsub : Finset.univ.erase (w 0) ⊆ S := by
      intro v hv
      have hv0 : v ≠ w 0 := (Finset.mem_erase.mp hv).1
      obtain ⟨i, rfl⟩ := hw_surj v
      have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hv0 (congrArg w (Fin.ext h))
      by_cases hij : i.1 ≤ j.1
      · have huniq := (hstem (i.1 - 1) (by omega)).2
        have hi_eq : w ⟨i.1 - 1 + 1, by omega⟩ = w i :=
          congrArg w (Fin.ext (by simp; omega))
        rw [hi_eq] at huniq
        exact hS.mem_of_inNeighborSet_eq_singleton huniq
      · have hiC : w i ∈ C := ⟨i, by omega, rfl⟩
        obtain ⟨y, hy⟩ := outDegree_eq_one_iff_exists_unique_outNeighbor.mp
          (hDC_deg ⟨w i, hiC⟩).2
        have hxy : DC.Adj ⟨w i, hiC⟩ y :=
          DC.mem_outNeighborSet_iff.mp (hy ▸ Set.mem_singleton y)
        have hDC_in := inNeighborSet_eq_singleton_of_inDegree_eq_one (hDC_deg y).1 hxy
        have hD_in : D.inNeighborSet y.1 = {w i} := by
          ext z
          simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
          refine ⟨fun hzy ↦ ?_, fun h ↦ h ▸ Digraph.induce_adj.mp hxy⟩
          have hzC : z ∈ C := hC_in_closed y.1 y.2 z hzy
          have hz_mem : (⟨z, hzC⟩ : C) ∈ DC.inNeighborSet y := Digraph.induce_adj.mpr hzy
          rw [hDC_in, Set.mem_singleton_iff] at hz_mem
          exact congrArg Subtype.val hz_mem
        exact hS.mem_of_inNeighborSet_eq_singleton hD_in
    have hcard_er : (Finset.univ.erase (w 0)).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    exact hcard_er ▸ Finset.card_le_card hsub

/-- Any connected graph with an $\mathcal{F}_1$-spine whose endpoint `w (Fin.last k)` has degree
`2` belongs to $\mathcal{F}$. -/
theorem InFamilyF.of_isF1Spine_deg_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} {w : Fin (k + 1) ↪ V} (hsp : IsF1Spine G k w)
    (hdeg2 : vertexDegree G (w (Fin.last k)) = 2) : InFamilyF G := by
  classical
  obtain ⟨hk, hdeg0, _, hpath, hedges, hcyc⟩ := isF1Spine_iff.mp hsp
  by_cases hemp : IsEmpty {x : V | x ∉ Set.range w}
  · exact inFamilyF_iff.mpr ⟨hconn, k, w, hsp, hdeg2, hemp⟩
  · obtain ⟨z₀, hz₀⟩ := not_isEmpty_iff.mp hemp
    let U : Set V := {x : V | x ∉ Set.range w}
    obtain ⟨a, ha, u₀, hu₀, hau₀⟩ :=
      exists_adj_across_cut hconn (⟨0, rfl⟩ : w 0 ∈ Set.range w) hz₀
    have ha_last : a = w (Fin.last k) := by
      rcases hedges a ha u₀ hau₀ with h1 | h2 | ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact h1
      · exact False.elim (hu₀ ⟨Fin.last k, h2.symm⟩)
      · exact False.elim (hu₀ ⟨i.succ, h2.symm⟩)
      · exact False.elim (hu₀ ⟨i.castSucc, h2.symm⟩)
    have hadj_last_u₀ : G.Adj (w (Fin.last k)) u₀ := ha_last ▸ hau₀
    have hadj_last_pred : G.Adj (w (Fin.last k)) (w ⟨k - 1, by omega⟩) :=
      (spine_path_adj hpath (by simp; omega)).symm
    have hns_last : G.neighborSet (w (Fin.last k)) = {w ⟨k - 1, by omega⟩, u₀} := by
      have hne : w ⟨k - 1, by omega⟩ ≠ u₀ := fun h ↦ hu₀ ⟨⟨k - 1, by omega⟩, h⟩
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
      · rintro x (rfl | rfl) <;> assumption
      · rw [Set.ncard_pair hne, ← vertexDegree_def, hdeg2]
    let C_graph := G.induce U
    let u₀' : U := ⟨u₀, hu₀⟩
    have hC_conn : C_graph.Connected := by
      let A : Set V :=
        {z : V | z ∈ Set.range w ∨ ∃ hz : z ∈ U, C_graph.Reachable u₀' ⟨z, hz⟩}
      have hall_A : ∀ z : V, z ∈ A := fun z ↦ by
        by_contra hz
        obtain ⟨x, hxA, y, hyA, hxy⟩ :=
          exists_adj_across_cut hconn (Or.inl ⟨0, rfl⟩ : w 0 ∈ A) hz
        have hy_not : y ∈ U := fun hyr ↦ hyA (Or.inl hyr)
        rcases hxA with hx | ⟨hx_not, hx_reach⟩
        · exact hyA (Or.inr ⟨hy_not,
            (adj_range_to_compl_eq_u0 hsp hns_last hx hy_not hxy).symm ▸ Reachable.refl _⟩)
        · exact hyA (Or.inr ⟨hy_not, hx_reach.trans
            (SimpleGraph.induce_adj.mpr hxy : C_graph.Adj ⟨x, hx_not⟩ ⟨y, hy_not⟩).reachable⟩)
      have : Nonempty U := ⟨u₀'⟩
      refine Connected.mk fun x y ↦ ?_
      have hr : ∀ z : U, C_graph.Reachable u₀' z := fun z ↦
        (hall_A z.1).elim (fun hz ↦ False.elim (z.2 hz)) (fun ⟨_, h⟩ ↦ h)
      exact (hr x).symm.trans (hr y)
    have hu₀'_nbr : (C_graph.neighborSet u₀').Nonempty := Set.nonempty_of_ncard_ne_zero
      (by rw [← vertexDegree_def, isDisjointUnionOfCycles_iff.mp hcyc u₀']; omega)
    let v₂' : U := hu₀'_nbr.some
    have hCu₀v₂ : C_graph.Adj u₀' v₂' := hu₀'_nbr.some_mem
    obtain ⟨q, c_cyc, hq2, hc0, hclast, hc_adj⟩ :=
      exists_cycle_equiv_of_connected_two_regular hC_conn hcyc hCu₀v₂
    let cEmb : Fin (q + 1) ↪ V :=
      ⟨fun b ↦ (c_cyc b).1, fun _ _ h ↦ c_cyc.injective (Subtype.ext h)⟩
    have hdisj : ∀ a b, w a ≠ cEmb b := fun a b h ↦ (c_cyc b).2 ⟨a, h⟩
    let k' : ℕ := k + 1 + q
    let t : Fin (k' + 1) ↪ V := concatFinEmb w cEmb hdisj
    have ht_w : ∀ (a : Fin (k + 1)) (ha : a.1 < k' + 1), t ⟨a.1, ha⟩ = w a :=
      concatFinEmb_left w cEmb hdisj
    have ht_c : ∀ (b : Fin (q + 1)) (hb : k + 1 + b.1 < k' + 1),
        t ⟨k + 1 + b.1, hb⟩ = (c_cyc b).1 := concatFinEmb_right w cEmb hdisj
    have ht0 : t 0 = w 0 := ht_w 0 (by dsimp [k']; omega)
    have ht_last : t (Fin.last k') = v₂'.1 := by
      rw [show Fin.last k' = ⟨k + 1 + (Fin.last q).1, by dsimp [k']; omega⟩ from
        Fin.ext (by simp [k']), ht_c, hclast]
    have ht_deg_last : vertexDegree G (t (Fin.last k')) = 2 := by
      rw [ht_last]
      have hbij : C_graph.neighborSet v₂' ≃ G.neighborSet v₂'.1 :=
        { toFun := fun y ↦ ⟨y.1.1, y.2⟩
          invFun := fun y ↦
            have hyU : y.1 ∈ U := fun hyr ↦ by
              have heq := adj_range_to_compl_eq_u0 hsp hns_last hyr v₂'.2 y.2.symm
              exact C_graph.loopless.irrefl u₀' ((Subtype.ext heq : v₂' = u₀') ▸ hCu₀v₂)
            ⟨⟨y.1, hyU⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← vertexDegree_eq_of_equiv hbij]
      exact isDisjointUnionOfCycles_iff.mp hcyc v₂'
    have ht_path : ∀ i : Fin k', G.Adj (t i.castSucc) (t i.succ) := fun i ↦ by
      have hi_lt := i.2; dsimp [k'] at hi_lt
      by_cases hi1 : i.1 < k
      · rw [concatFinEmb_eq_left w cEmb hdisj _ (by simp only [Fin.val_castSucc]; omega),
          concatFinEmb_eq_left w cEmb hdisj _ (by simp only [Fin.val_succ]; omega)]
        exact spine_path_adj hpath (by simp)
      · by_cases hi2 : i.1 = k
        · rw [concatFinEmb_eq_left w cEmb hdisj _ (by simp only [Fin.val_castSucc]; omega),
            concatFinEmb_eq_right w cEmb hdisj _ (by simp only [Fin.val_succ]; omega)]
          change G.Adj (w ⟨i.castSucc.1, _⟩) (c_cyc ⟨i.succ.1 - (k + 1), _⟩).1
          rw [show (⟨i.castSucc.1, _⟩ : Fin (k + 1)) = Fin.last k from
              Fin.ext (by simp [Fin.val_castSucc, hi2]),
            show (⟨i.succ.1 - (k + 1), _⟩ : Fin (q + 1)) = 0 from
              Fin.ext (by simp [Fin.val_succ, hi2]), hc0]
          exact hadj_last_u₀
        · rw [concatFinEmb_eq_right w cEmb hdisj _ (by simp only [Fin.val_castSucc]; omega),
            concatFinEmb_eq_right w cEmb hdisj _ (by simp only [Fin.val_succ]; omega)]
          exact SimpleGraph.induce_adj.mp ((hc_adj _ _).mpr (Or.inl (by
            simp [Nat.mod_eq_of_lt (by omega : i.1 - (k + 1) + 1 < q + 1)]; omega)))
    have ht_edges : ∀ u ∈ Set.range t, ∀ v : V, G.Adj u v →
        u = t (Fin.last k') ∨ v = t (Fin.last k') ∨ ∃ i : Fin k',
          (u = t i.castSucc ∧ v = t i.succ) ∨ (u = t i.succ ∧ v = t i.castSucc) := by
      rintro _ ⟨a, rfl⟩ v hav; have ha_lt := a.2; dsimp [k'] at ha_lt
      by_cases ha : a.1 ≤ k
      · let a' : Fin (k + 1) := ⟨a.1, by omega⟩
        have hat : t a = w a' := concatFinEmb_eq_left w cEmb hdisj a ha; rw [hat] at hav
        rcases hedges (w a') ⟨a', rfl⟩ v hav with
          hlast | hlast_v | ⟨i, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · have ha_eq : a.1 = k := congrArg Fin.val (w.injective hlast)
          have hv_mem : v ∈ G.neighborSet (w (Fin.last k)) := hlast ▸ hav
          rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_mem
          rcases hv_mem with rfl | rfl
          · exact f1Edges_of_adj_index t (t (Fin.last k')) (rfl : t a = t a)
              (ht_w ⟨k - 1, by omega⟩ (by dsimp [k']; omega)) (Or.inr (by simp [ha_eq]; omega))
          · exact f1Edges_of_adj_index t (t (Fin.last k')) (rfl : t a = t a)
              ((ht_c 0 (by dsimp [k']; omega)).trans (congrArg Subtype.val hc0))
              (Or.inl (by simp [ha_eq]))
        · have ha_mem : w a' ∈ G.neighborSet (w (Fin.last k)) := hlast_v ▸ hav.symm
          rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem
          rcases ha_mem with h1 | h2
          · exact f1Edges_of_adj_index t (t (Fin.last k')) (rfl : t a = t a)
              ((ht_w (Fin.last k) (by dsimp [k']; omega)).trans hlast_v.symm)
              (Or.inl (by
                have h := congrArg Fin.val (w.injective h1)
                dsimp [a'] at h; simp only [Fin.val_last]; omega))
          · exact False.elim (hu₀ ⟨a', h2⟩)
        · exact f1Edges_of_adj_index t (t (Fin.last k')) (rfl : t a = t a)
            (ht_w i.succ (by have := i.succ.2; dsimp [k']; omega))
            (Or.inl (by
              have h := congrArg Fin.val (w.injective h1)
              simp only [Fin.val_castSucc] at h; dsimp [a'] at h
              simp only [Fin.val_succ]; omega))
        · exact f1Edges_of_adj_index t (t (Fin.last k')) (rfl : t a = t a)
            (ht_w i.castSucc (by have := i.castSucc.2; dsimp [k']; omega))
            (Or.inr (by
              have h := congrArg Fin.val (w.injective h1)
              simp only [Fin.val_succ] at h; dsimp [a'] at h
              simp only [Fin.val_castSucc]; omega))
      · let a' : Fin (q + 1) := ⟨a.1 - (k + 1), by omega⟩
        have hat : t a = (c_cyc a').1 := concatFinEmb_eq_right w cEmb hdisj a (by omega)
        rw [hat] at hav
        by_cases hvr : v ∈ Set.range w
        · rcases hedges v hvr (c_cyc a').1 hav.symm with rfl | hlast_c | ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩
          · have hc_mem : (c_cyc a').1 ∈ G.neighborSet (w (Fin.last k)) := hav.symm
            rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
            rcases hc_mem with h1 | h2
            · exact False.elim ((c_cyc a').2 ⟨⟨k - 1, by omega⟩, h1.symm⟩)
            · have ha_eq : a.1 = k + 1 := by
                have := congrArg Fin.val
                  (c_cyc.injective (Subtype.ext (h2.trans (congrArg Subtype.val hc0.symm))))
                dsimp [a'] at this; omega
              exact f1Edges_of_adj_index t (t (Fin.last k')) (rfl : t a = t a)
                (ht_w (Fin.last k) (by dsimp [k']; omega)) (Or.inr (by simp [ha_eq]))
          exacts [False.elim ((c_cyc a').2 ⟨Fin.last k, hlast_c.symm⟩),
            False.elim ((c_cyc a').2 ⟨i.succ, h2.symm⟩),
            False.elim ((c_cyc a').2 ⟨i.castSucc, h2.symm⟩)]
        · obtain ⟨b', hb'⟩ := c_cyc.surjective ⟨v, hvr⟩
          have hb'_lt : k + 1 + b'.1 < k' + 1 := by have := b'.2; dsimp [k']; omega
          rcases (hc_adj a' b').mp (hb' ▸ hav) with hb1 | ha1
          · by_cases haq : a'.1 = q
            · left; rw [hat, ht_last, show a' = Fin.last q from Fin.ext haq, hclast]
            · rw [Nat.mod_eq_of_lt (by omega)] at hb1
              exact f1Edges_of_adj_index t (t (Fin.last k')) (rfl : t a = t a)
                ((ht_c b' hb'_lt).trans (congrArg Subtype.val hb'))
                (Or.inl (by dsimp [a'] at hb1 ⊢; omega))
          · by_cases hbq : b'.1 = q
            · right; left; rw [ht_last]
              exact congrArg Subtype.val
                (hb'.symm.trans ((Fin.ext hbq : b' = Fin.last q) ▸ hclast))
            · rw [Nat.mod_eq_of_lt (by omega)] at ha1
              exact f1Edges_of_adj_index t (t (Fin.last k')) (rfl : t a = t a)
                ((ht_c b' hb'_lt).trans (congrArg Subtype.val hb'))
                (Or.inr (by dsimp [a'] at ha1 ⊢; omega))
    have ht_empty : IsEmpty {x : V | x ∉ Set.range t} := ⟨fun z ↦ z.2 (by
      change z.1 ∈ Set.range (concatFinEmb w cEmb hdisj)
      rw [mem_range_concatFinEmb_iff]
      by_cases hzr : z.1 ∈ Set.range w
      · exact Or.inl hzr
      · obtain ⟨b', hb'⟩ := c_cyc.surjective ⟨z.1, hzr⟩
        exact Or.inr ⟨b', congrArg Subtype.val hb'⟩)⟩
    have ht_cyc : IsDisjointUnionOfCycles (G.induce {x : V | x ∉ Set.range t}) :=
      isDisjointUnionOfCycles_iff.mpr fun z ↦ ht_empty.false z |>.elim
    exact inFamilyF_iff.mpr ⟨hconn, k', t,
      isF1Spine_iff.mpr ⟨by omega, ht0 ▸ hdeg0, ht_deg_last.symm.le, ht_path, ht_edges, ht_cyc⟩,
      ht_deg_last, ht_empty⟩

/-- If `G` admits an $\mathcal{F}_1$-spine with $d_G(w_k) \ge 3$, then
`lowerOrientableTotalDomNumber G ≤ Fintype.card V - 2`. -/
theorem lowerOrientableTotalDomNumber_le_card_sub_two_of_isF1Spine_deg_ge_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} (_hconn : G.Connected)
    {k : ℕ} {w : Fin (k + 1) ↪ V} (hsp : IsF1Spine G k w)
    (hdeg3 : 3 ≤ vertexDegree G (w (Fin.last k))) :
    lowerOrientableTotalDomNumber G ≤ Fintype.card V - 2 := by
  classical
  obtain ⟨hk, hdeg0, _, hpath, hedges, hcyc⟩ := isF1Spine_iff.mp hsp
  let predW : V := w ⟨k - 1, by omega⟩
  have hadj_last_pred : G.Adj (w (Fin.last k)) predW :=
    (spine_path_adj hpath (by simp; omega)).symm
  let E' : Set V := G.neighborSet (w (Fin.last k)) \ {predW}
  have hE'_ge2 : 2 ≤ E'.ncard := by
    have hnc : E'.ncard = vertexDegree G (w (Fin.last k)) - 1 := by
      rw [vertexDegree_def]
      exact Set.ncard_sdiff_singleton_of_mem
        (s := G.neighborSet (w (Fin.last k))) hadj_last_pred
    omega
  have hE'_ne_zero : ∀ x ∈ E', x ≠ w 0 := fun x hx h0 ↦ by
    have hns0 : G.neighborSet (w 0) = {w ⟨1, by omega⟩} := by
      have hadj01 : G.Adj (w 0) (w ⟨1, by omega⟩) := spine_path_adj hpath (by simp)
      obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (by rw [← vertexDegree_def, hdeg0])
      have hmem : w ⟨1, by omega⟩ ∈ G.neighborSet (w 0) := hadj01
      rw [hy, Set.mem_singleton_iff] at hmem
      exact hmem ▸ hy
    have hmem : w (Fin.last k) ∈ G.neighborSet (w 0) := (h0 ▸ hx.1).symm
    rw [hns0, Set.mem_singleton_iff] at hmem
    have hk1 : k = 1 := congrArg Fin.val (w.injective hmem)
    exact hx.2 (h0.trans (congrArg w (Fin.ext (by simp [hk1]))))
  have hE'_ne_last : ∀ x ∈ E', x ≠ w (Fin.last k) :=
    fun x hx h ↦ G.loopless.irrefl _ (h ▸ hx.1)
  obtain ⟨oc, hoc_or, hoc_deg⟩ := hcyc.exists_cyclic_orientation
  choose ocIn hocIn using fun z : {x : V | x ∉ Set.range w} ↦
    inDegree_eq_one_iff_exists_unique_inNeighbor.mp (hoc_deg z).1
  have hocIn_adj : ∀ z : {x : V | x ∉ Set.range w}, oc.Adj (ocIn z) z := fun z ↦
    oc.mem_inNeighborSet_iff.mp (hocIn z ▸ Set.mem_singleton (ocIn z))
  let p : V → V := fun x ↦
    if hx : x ∈ Set.range w then
      let i := Classical.choose hx
      if hi : i.1 < k then w ⟨i.1 + 1, by omega⟩ else x
    else (ocIn ⟨x, hx⟩).1
  have hp_spine :
      ∀ (i : Fin (k + 1)) (hi : i.1 < k), p (w i) = w ⟨i.1 + 1, by omega⟩ := fun i hi ↦ by
    have hx : w i ∈ Set.range w := ⟨i, rfl⟩
    dsimp [p]
    split_ifs with h1
    · have hi_eq : Classical.choose hx = i := w.injective (Classical.choose_spec hx)
      exact congrArg w (Fin.ext (congrArg (fun x : Fin (k + 1) ↦ x.1 + 1) hi_eq))
    · have hi_eq : Classical.choose hx = i := w.injective (Classical.choose_spec hx)
      exact False.elim (h1 (hi_eq.symm ▸ hi))
  have hp_out : ∀ (x : V) (hx : x ∉ Set.range w), p x = (ocIn ⟨x, hx⟩).1 := fun x hx ↦ by
    dsimp [p]; split_ifs; rfl
  have hp_no_two_cycle : ∀ x y : V, x ≠ w (Fin.last k) → y ≠ w (Fin.last k) →
      p y = x → p x ≠ y := by
    intro x y hx_last hy_last hpy hpx
    by_cases hyr : y ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hyr
      have hi : i.1 < k :=
        lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hy_last (congrArg w (Fin.ext h))
      rw [hp_spine i hi] at hpy
      subst hpy
      have hi1 : i.1 + 1 < k :=
        lt_of_le_of_ne (by omega) fun h ↦ hx_last (congrArg w (Fin.ext h))
      rw [hp_spine ⟨i.1 + 1, by omega⟩ hi1] at hpx
      have := congrArg Fin.val (w.injective hpx); simp at this; omega
    · rw [hp_out y hyr] at hpy
      have hxr : x ∉ Set.range w := hpy ▸ (ocIn ⟨y, hyr⟩).2
      rw [hp_out x hxr] at hpx
      have h1 : oc.Adj ⟨x, hxr⟩ ⟨y, hyr⟩ :=
        (Subtype.ext hpy : ocIn ⟨y, hyr⟩ = ⟨x, hxr⟩) ▸ hocIn_adj ⟨y, hyr⟩
      have h2 : oc.Adj ⟨y, hyr⟩ ⟨x, hxr⟩ :=
        (Subtype.ext hpx : ocIn ⟨x, hxr⟩ = ⟨y, hyr⟩) ▸ hocIn_adj ⟨x, hxr⟩
      exact hoc_or.1 h1 h2
  have hp_inj : ∀ x y : V, x ≠ w (Fin.last k) → y ≠ w (Fin.last k) → p x = p y → x = y := by
    intro x y hx_last hy_last hpeq
    by_cases hxr : x ∈ Set.range w <;> by_cases hyr : y ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hxr; obtain ⟨j, rfl⟩ := hyr
      have hi : i.1 < k :=
        lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hx_last (congrArg w (Fin.ext h))
      have hj : j.1 < k :=
        lt_of_le_of_ne (Nat.le_of_lt_succ j.2) fun h ↦ hy_last (congrArg w (Fin.ext h))
      rw [hp_spine i hi, hp_spine j hj] at hpeq
      have hval := congrArg Fin.val (w.injective hpeq)
      exact congrArg w (Fin.ext (Nat.succ.inj hval))
    · obtain ⟨i, rfl⟩ := hxr
      have hi : i.1 < k :=
        lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hx_last (congrArg w (Fin.ext h))
      rw [hp_spine i hi, hp_out y hyr] at hpeq
      exact False.elim ((ocIn ⟨y, hyr⟩).2 ⟨⟨i.1 + 1, by omega⟩, hpeq⟩)
    · obtain ⟨j, rfl⟩ := hyr
      have hj : j.1 < k :=
        lt_of_le_of_ne (Nat.le_of_lt_succ j.2) fun h ↦ hy_last (congrArg w (Fin.ext h))
      rw [hp_out x hxr, hp_spine j hj] at hpeq
      exact False.elim ((ocIn ⟨x, hxr⟩).2 ⟨⟨j.1 + 1, by omega⟩, hpeq.symm⟩)
    · rw [hp_out x hxr, hp_out y hyr] at hpeq
      have h1 : oc.Adj (ocIn ⟨x, hxr⟩) ⟨x, hxr⟩ := hocIn_adj ⟨x, hxr⟩
      have h2 : oc.Adj (ocIn ⟨x, hxr⟩) ⟨y, hyr⟩ := Subtype.ext hpeq ▸ hocIn_adj ⟨y, hyr⟩
      have huniq := outNeighborSet_eq_singleton_of_outDegree_eq_one (hoc_deg (ocIn ⟨x, hxr⟩)).2 h1
      have hmem : (⟨y, hyr⟩ : {z : V | z ∉ Set.range w}) ∈ oc.outNeighborSet (ocIn ⟨x, hxr⟩) := h2
      rw [huniq, Set.mem_singleton_iff] at hmem
      exact (congrArg Subtype.val hmem).symm
  have hex_ab : ∃ a ∈ E', ∃ b ∈ E', a ≠ b ∧ p b ≠ a := by
    have hnot1 : ¬ E'.ncard ≤ 1 := by omega
    rw [Set.ncard_le_one (Set.toFinite _)] at hnot1
    push Not at hnot1
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot1
    by_cases hpy : p y = x
    · exact ⟨y, hy, x, hx, hxy.symm,
        hp_no_two_cycle x y (hE'_ne_last x hx) (hE'_ne_last y hy) hpy⟩
    · exact ⟨x, hx, y, hy, hxy, hpy⟩
  obtain ⟨a, haE', b, hbE', hab, hpb_ne_a⟩ := hex_ab
  let D : Digraph V :=
    { Adj := fun u v ↦
        (∃ i : Fin k, u = w i.succ ∧ v = w i.castSucc) ∨
        (∃ (hu : u ∉ Set.range w) (hv : v ∉ Set.range w), oc.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (u = a ∧ v = w (Fin.last k)) ∨
        (u = w (Fin.last k) ∧ v ∈ E' ∧ v ≠ a) }
  have hD_val : IsValidOrientation G D := by
    refine isValidOrientation_iff.mpr ⟨⟨?_, ?_⟩, fun v ↦ ?_⟩
    · intro u v huv hvu
      rcases huv with ⟨i, rfl, rfl⟩ | ⟨hu, hv, hoc1⟩ | ⟨hua, rfl⟩ | ⟨rfl, hvE', hva⟩ <;>
        rcases hvu with ⟨j, h1, h2⟩ | ⟨hu', hv', hoc2⟩ | ⟨h1, h2⟩ | ⟨h1, huE', hua'⟩
      · have hi := congrArg Fin.val (w.injective h1)
        have hj := congrArg Fin.val (w.injective h2)
        simp at hi hj; omega
      · exact hu' ⟨i.castSucc, rfl⟩
      · have hi : i.1 + 1 = k := by simpa using congrArg Fin.val (w.injective h2)
        exact haE'.2 (h1.symm.trans (congrArg w (Fin.ext (by simp; omega))))
      · have hi : i.1 = k := by simpa using congrArg Fin.val (w.injective h1)
        have := i.2; omega
      · exact hu ⟨j.castSucc, h2.symm⟩
      · exact hoc_or.1 hoc1 hoc2
      · exact hu ⟨Fin.last k, h2.symm⟩
      · exact hv ⟨Fin.last k, h1.symm⟩
      · have hj : j.1 + 1 = k := by simpa using congrArg Fin.val (w.injective h1.symm)
        exact haE'.2 (hua.symm.trans (h2.trans (congrArg w (Fin.ext (by simp; omega)))))
      · exact hu' ⟨Fin.last k, rfl⟩
      · exact hE'_ne_last a haE' h1.symm
      · exact hua' hua
      · have hj : j.1 = k := by simpa using congrArg Fin.val (w.injective h2.symm)
        have := j.2; omega
      · exact hv' ⟨Fin.last k, rfl⟩
      · exact hva h1
      · exact hE'_ne_last v hvE' h1
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D]
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun huv ↦ ⟨huv.ne, ?_⟩⟩
      · rcases hor with
          (⟨i, rfl, rfl⟩ | ⟨_, _, hoc⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hvE', _⟩) |
          (⟨i, rfl, rfl⟩ | ⟨_, _, hoc⟩ | ⟨rfl, rfl⟩ | ⟨rfl, huE', _⟩)
        · exact (hpath i).symm
        · exact SimpleGraph.induce_adj.mp (hoc_or.adj_of_adj hoc)
        · exact haE'.1.symm
        · exact hvE'.1
        · exact hpath i
        · exact (SimpleGraph.induce_adj.mp (hoc_or.adj_of_adj hoc)).symm
        · exact haE'.1
        · exact huE'.1.symm
      · have hlast_case : ∀ x : V, G.Adj (w (Fin.last k)) x →
            D.Adj (w (Fin.last k)) x ∨ D.Adj x (w (Fin.last k)) := fun x hx ↦ by
          by_cases hxp : x = predW
          · left; left
            exact ⟨⟨k - 1, by omega⟩, congrArg w (Fin.ext (by simp; omega)), hxp⟩
          · have hxE' : x ∈ E' := ⟨hx, hxp⟩
            by_cases hxa : x = a
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxa, rfl⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, hxE', hxa⟩)))
        by_cases hur : u ∈ Set.range w
        · rcases hedges u hur v huv with rfl | rfl | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hlast_case v huv
          · exact (hlast_case u huv.symm).symm
          · exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
          · exact Or.inl (Or.inl ⟨i, rfl, rfl⟩)
        · by_cases hvr : v ∈ Set.range w
          · rcases hedges v hvr u huv.symm with rfl | rfl | ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩
            · exact (hlast_case u huv.symm).symm
            · exact False.elim (hur ⟨Fin.last k, rfl⟩)
            · exact False.elim (hur ⟨i.succ, h2.symm⟩)
            · exact False.elim (hur ⟨i.castSucc, h2.symm⟩)
          · rcases hoc_or.adj_or_adj_of_adj
              (SimpleGraph.induce_adj.mpr huv :
                (G.induce {x : V | x ∉ Set.range w}).Adj ⟨u, hur⟩ ⟨v, hvr⟩) with h1 | h2
            · exact Or.inl (Or.inr (Or.inl ⟨hur, hvr, h1⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨hvr, hur, h2⟩))
    · by_cases hvr : v ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hvr
        by_cases hik : i.1 < k
        · exact D.inDegree_pos_iff.mpr ⟨w ⟨i.1 + 1, by omega⟩,
            Or.inl ⟨⟨i.1, hik⟩, congrArg w (Fin.ext (by simp)), congrArg w (Fin.ext rfl)⟩⟩
        · have hi_eq : i = Fin.last k := Fin.ext (by have := i.2; simp; omega)
          exact D.inDegree_pos_iff.mpr ⟨a, Or.inr (Or.inr (Or.inl ⟨rfl, congrArg w hi_eq⟩))⟩
      · exact D.inDegree_pos_iff.mpr ⟨(ocIn ⟨v, hvr⟩).1,
          Or.inr (Or.inl ⟨(ocIn ⟨v, hvr⟩).2, hvr, hocIn_adj ⟨v, hvr⟩⟩)⟩
  have hpb_ne_zero : p b ≠ w 0 := by
    by_cases hbr : b ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hbr
      have hi : i.1 < k :=
        lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hE'_ne_last _ hbE' (congrArg w (Fin.ext h))
      rw [hp_spine i hi]
      intro h; have := congrArg Fin.val (w.injective h); simp at this
    · rw [hp_out b hbr]
      intro h; exact (ocIn ⟨b, hbr⟩).2 ⟨0, h.symm⟩
  have hpb_ne_last : p b ≠ w (Fin.last k) := by
    by_cases hbr : b ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hbr
      have hi_ne_last : i.1 ≠ k := fun h ↦ hE'_ne_last _ hbE' (congrArg w (Fin.ext h))
      have hi_ne_pred : i.1 ≠ k - 1 := fun h ↦ hbE'.2 (congrArg w (Fin.ext h))
      have hi : i.1 < k := by have := i.2; omega
      rw [hp_spine i hi]
      intro h; have := congrArg Fin.val (w.injective h); simp at this; omega
    · rw [hp_out b hbr]
      intro h; exact (ocIn ⟨b, hbr⟩).2 ⟨Fin.last k, h.symm⟩
  let S : Finset V := (Finset.univ.erase (w 0)).erase (p b)
  have hS_tds : IsTotalDominatingSet D S := isTotalDominatingSet_iff.mpr fun v ↦ by
    by_cases hv_last : v = w (Fin.last k)
    · refine ⟨a, Finset.mem_erase.mpr ⟨hpb_ne_a.symm,
        Finset.mem_erase.mpr ⟨hE'_ne_zero a haE', Finset.mem_univ a⟩⟩,
        Or.inr (Or.inr (Or.inl ⟨rfl, hv_last⟩))⟩
    · by_cases hvb : v = b
      · have hlast_ne0 : w (Fin.last k) ≠ w 0 := fun h ↦ by
          have := congrArg Fin.val (w.injective h); simp at this; omega
        refine ⟨w (Fin.last k), Finset.mem_erase.mpr ⟨hpb_ne_last.symm,
          Finset.mem_erase.mpr ⟨hlast_ne0, Finset.mem_univ _⟩⟩,
          Or.inr (Or.inr (Or.inr ⟨rfl, hvb ▸ hbE', hvb ▸ hab.symm⟩))⟩
      · have hpv_ne_pb : p v ≠ p b := fun h ↦
          hvb (hp_inj v b hv_last (hE'_ne_last b hbE') h)
        by_cases hvr : v ∈ Set.range w
        · obtain ⟨i, rfl⟩ := hvr
          have hi : i.1 < k :=
            lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hv_last (congrArg w (Fin.ext h))
          have hpv_eq : p (w i) = w ⟨i.1 + 1, by omega⟩ := hp_spine i hi
          have hpv_ne0 : p (w i) ≠ w 0 := by
            rw [hpv_eq]; intro h; have := congrArg Fin.val (w.injective h); simp at this
          refine ⟨p (w i), Finset.mem_erase.mpr ⟨hpv_ne_pb,
            Finset.mem_erase.mpr ⟨hpv_ne0, Finset.mem_univ _⟩⟩, ?_⟩
          rw [hpv_eq]
          exact Or.inl ⟨⟨i.1, hi⟩, congrArg w (Fin.ext (by simp)), congrArg w (Fin.ext rfl)⟩
        · have hpv_eq : p v = (ocIn ⟨v, hvr⟩).1 := hp_out v hvr
          have hpv_ne0 : p v ≠ w 0 := by
            rw [hpv_eq]; intro h; exact (ocIn ⟨v, hvr⟩).2 ⟨0, h.symm⟩
          refine ⟨p v, Finset.mem_erase.mpr ⟨hpv_ne_pb,
            Finset.mem_erase.mpr ⟨hpv_ne0, Finset.mem_univ _⟩⟩, ?_⟩
          rw [hpv_eq]
          exact Or.inr (Or.inl ⟨(ocIn ⟨v, hvr⟩).2, hvr, hocIn_adj ⟨v, hvr⟩⟩)
  have hS_card : S.card = Fintype.card V - 2 := by
    have hpb_mem : p b ∈ Finset.univ.erase (w 0) :=
      Finset.mem_erase.mpr ⟨hpb_ne_zero, Finset.mem_univ _⟩
    dsimp [S]
    rw [Finset.card_erase_of_mem hpb_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    omega
  calc lowerOrientableTotalDomNumber G
      ≤ totalDominationNumber D := lowerOrientableTotalDomNumber_le_totalDominationNumber hD_val
    _ ≤ S.card := totalDominationNumber_le_of_isTotalDominatingSet hS_tds
    _ = Fintype.card V - 2 := hS_card

end FamilyFAndF1

end Papers.arxiv_2411_04560
