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

public import Papers.arxiv_2411_04560.CycleUnions

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Preliminaries: Cycle Characterization, Component Additivity, and Extremal Orientations

This module formalizes all preliminary results from Section 2 (and the cycle characterization remark
from Section 1) of Blázsik and Nagy (`arXiv:2411.04560v1`):

1. **Characterization of $\DOM_t(G) = |V(G)|$ (`upperOrientableTotalDomNumber_eq_card_iff`)**:
   for $G \in \mathcal{C}$, $\DOM_t(G) = |V(G)|$ if and only if $G$ is a disjoint union of cycles,
   together with the orientation-level rigidity lemma
   `inDegree_and_outDegree_eq_one_of_totalDominationNumber_eq_card`.
2. **Connected component additivity (`upperOrientableTotalDomNumber_eq_sum_components`)**:
   $\DOM_t(G) = \sum_c \DOM_t(G_c)$ and reduction of $\DOM_t(G) = |V(G)| - 1$ to a single
   non-cycle component (`upperOrientableTotalDomNumber_eq_card_sub_one_iff_components`).
3. **Extremal orientation properties**:
   equivalence with $\DOM_t(G) = |V(G)| - 1$ (`exists_isExtremalOrientation_iff`), indegree lower
   bound $d^o_-(v) \ge 1$, neighborhood expansion bound $|N^o_+(S)| \le |S| + 1$, outdegree upper
   bound $d^o_+(v) \le 2$, common out-neighbor property for outdegree-$2$ vertices, and uniqueness
   of any vertex with $d^o_+(v) = 0$.

## Main declarations

- `Papers.arxiv_2411_04560.inDegree_and_outDegree_eq_one_of_totalDominationNumber_eq_card`,
  `Papers.arxiv_2411_04560.upperOrientableTotalDomNumber_eq_card_iff`,
  `Papers.arxiv_2411_04560.upperOrientableTotalDomNumber_le_card_sub_one`,
  `Papers.arxiv_2411_04560.exists_isExtremalOrientation_iff`
- `Papers.arxiv_2411_04560.upperOrientableTotalDomNumber_eq_sum_components`,
  `Papers.arxiv_2411_04560.upperOrientableTotalDomNumber_eq_card_sub_one_iff_components`
- `Papers.arxiv_2411_04560.IsExtremalOrientation.one_le_inDegree`,
  `Papers.arxiv_2411_04560.IsExtremalOrientation.card_biUnion_outNeighborSet_le`,
  `Papers.arxiv_2411_04560.IsExtremalOrientation.outDegree_le_two`,
  `Papers.arxiv_2411_04560.IsExtremalOrientation.ncard_union_outNeighborSet_le_three`,
  `Papers.arxiv_2411_04560.IsExtremalOrientation.outNeighborSet_inter_nonempty`,
  `Papers.arxiv_2411_04560.IsExtremalOrientation.subsingleton_outDegree_zero`

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`):
  - Section 1 (p. 2): $\DOM_t(G) = |V(G)| = \dom_t(G)$ iff $G$ is a cycle (when connected).
  - Section 2 (pp. 3–4): Result `r:equality`, Proposition `p:concomp`, extremal orientation
    equivalence, Observation `o:1`, Observation `o:gen`, Corollary `c:2`, Corollary `c:3`, and
    Observation `o:4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

section SectionTwoResults

variable {V : Type*} [Fintype V]

/-- If a valid orientation `D` of a finite simple graph `G` achieves
`totalDominationNumber D = Fintype.card V`, then every vertex has `D.inDegree v = 1` and
`D.outDegree v = 1`, and `G` is a disjoint union of cycles. -/
theorem inDegree_and_outDegree_eq_one_of_totalDominationNumber_eq_card {G : SimpleGraph V}
    {D : Digraph V} (hDval : IsValidOrientation G D)
    (hDcard : totalDominationNumber D = Fintype.card V) :
    (∀ v : V, D.inDegree v = 1 ∧ D.outDegree v = 1) ∧ IsDisjointUnionOfCycles G := by
  classical
  by_cases hemp : IsEmpty V
  · exact ⟨fun v ↦ isEmptyElim v, isDisjointUnionOfCycles_iff.mpr fun v ↦ isEmptyElim v⟩
  have hne : Nonempty V := not_isEmpty_iff.mp hemp
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hDval' := isValidOrientation_iff.mp hDval
  have hex_uniq : ∀ u : V, ∃ w : V, D.inNeighborSet w = {u} := by
    intro u
    by_contra hno
    have htds : IsTotalDominatingSet D (Finset.univ.erase u) := by
      rw [isTotalDominatingSet_iff]
      intro w
      have hw_pos : 0 < D.inDegree w := by have := hDval'.2 w; omega
      obtain ⟨z, hz⟩ := D.inDegree_pos_iff.mp hw_pos
      by_cases hzu : z = u
      · subst hzu
        have hne_sing : D.inNeighborSet w ≠ {z} := fun h ↦ hno ⟨w, h⟩
        have hsub : ({z} : Set V) ⊆ D.inNeighborSet w := Set.singleton_subset_iff.mpr hz
        have hdiff_ne : (D.inNeighborSet w \ {z}).Nonempty := by
          by_contra hemp'
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp'
          exact hne_sing (Set.Subset.antisymm hemp' hsub)
        refine ⟨hdiff_ne.some, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hdiff_ne.some_mem.1⟩
        simpa using hdiff_ne.some_mem.2
      · exact ⟨z, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ _⟩, hz⟩
    have hle := totalDominationNumber_le_of_isTotalDominatingSet htds
    rw [hDcard, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
    omega
  choose f hf using hex_uniq
  have hfinj : Function.Injective f := by
    intro u₁ u₂ heq_f
    have h1 := hf u₁
    have h2 := hf u₂
    rw [heq_f, h2, Set.singleton_eq_singleton_iff] at h1
    exact h1.symm
  have hfsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩).2
  have hin_one : ∀ v : V, D.inDegree v = 1 := by
    intro v
    obtain ⟨u, rfl⟩ := hfsurj v
    rw [D.inDegree_def, hf u, Set.ncard_singleton]
  have hout_pos : ∀ u : V, 1 ≤ D.outDegree u := by
    intro u
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, D.outDegree_pos_iff]
    refine ⟨f u, ?_⟩
    have : u ∈ D.inNeighborSet (f u) := by rw [hf u]; exact Set.mem_singleton u
    exact this
  have hsum_out : ∑ u : V, D.outDegree u = ∑ u : V, 1 := by
    rw [D.sum_outDegree_eq_sum_inDegree]
    simp [hin_one]
  have hout_one : ∀ u : V, D.outDegree u = 1 := by
    have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun u _ ↦ hout_pos u)).mp hsum_out.symm
    exact fun u ↦ (hall u (Finset.mem_univ u)).symm
  refine ⟨fun v ↦ ⟨hin_one v, hout_one v⟩, isDisjointUnionOfCycles_iff.mpr fun v ↦ ?_⟩
  have hdeg := isOrientationOf_outDegree_add_inDegree hDval'.1 v
  rw [hout_one v, hin_one v] at hdeg
  omega

/-- For $G \in \mathcal{C}$, $\DOM_t(G) = |V(G)|$ if and only if $G$ is a disjoint union of cycles
(Section 2, p. 3). -/
theorem upperOrientableTotalDomNumber_eq_card_iff {G : SimpleGraph V} (hG : InClassC G) :
    upperOrientableTotalDomNumber G = Fintype.card V ↔ IsDisjointUnionOfCycles G := by
  refine ⟨fun heq ↦ ?_, fun hcyc ↦ hcyc.upperOrientableTotalDomNumber_eq_card⟩
  obtain ⟨D, hDval, hDcard⟩ := hG.exists_isValidOrientation_eq_upper
  rw [heq] at hDcard
  exact (inDegree_and_outDegree_eq_one_of_totalDominationNumber_eq_card hDval hDcard).2

/-- For $G \in \mathcal{C}$, $\DOM_t(G) = |V(G)| \wedge \dom_t(G) = |V(G)|$ iff $G$ is a disjoint
union of cycles (and hence a single cycle when $G$ is connected; Section 1, p. 2). -/
theorem upper_and_lower_eq_card_iff {G : SimpleGraph V} (hG : InClassC G) :
    (upperOrientableTotalDomNumber G = Fintype.card V ∧
      lowerOrientableTotalDomNumber G = Fintype.card V) ↔ IsDisjointUnionOfCycles G := by
  refine ⟨fun h ↦ (upperOrientableTotalDomNumber_eq_card_iff hG).mp h.1, fun hcyc ↦
    ⟨hcyc.upperOrientableTotalDomNumber_eq_card, hcyc.lowerOrientableTotalDomNumber_eq_card⟩⟩

/-- If $G \in \mathcal{C}$ is not a disjoint union of cycles, then
$\DOM_t(G) \le |V(G)| - 1$. -/
theorem upperOrientableTotalDomNumber_le_card_sub_one {G : SimpleGraph V} (hG : InClassC G)
    (hnot : ¬ IsDisjointUnionOfCycles G) :
    upperOrientableTotalDomNumber G ≤ Fintype.card V - 1 := by
  have hle := upperOrientableTotalDomNumber_le_card G
  have hne : upperOrientableTotalDomNumber G ≠ Fintype.card V :=
    fun heq ↦ hnot ((upperOrientableTotalDomNumber_eq_card_iff hG).mp heq)
  omega

/-- Every finite simple graph admitting an extremal orientation on a nonempty vertex set is not a
disjoint union of cycles. -/
theorem IsExtremalOrientation.not_isDisjointUnionOfCycles {G : SimpleGraph V} {D : Digraph V}
    [Nonempty V] (hD : IsExtremalOrientation G D) : ¬ IsDisjointUnionOfCycles G := by
  intro hcyc
  obtain ⟨hDval, hDcard⟩ := isExtremalOrientation_iff.mp hD
  have hdeg := hcyc.inDegree_and_outDegree_eq_one hDval
  have hfull := totalDominationNumber_eq_card_of_inDegree_outDegree_eq_one
    (fun v ↦ (hdeg v).1) (fun v ↦ (hdeg v).2)
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- On a nonempty vertex set, a graph $G \in \mathcal{C}$ satisfies $\DOM_t(G) = |V(G)| - 1$ iff
$G$ is not a disjoint union of cycles and $G$ admits an extremal orientation (Section 2, p. 3). -/
theorem upperOrientableTotalDomNumber_eq_card_sub_one_iff_exists_extremal {G : SimpleGraph V}
    [Nonempty V] (hG : InClassC G) :
    upperOrientableTotalDomNumber G = Fintype.card V - 1 ↔
      ∃ D : Digraph V, IsExtremalOrientation G D := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  refine ⟨fun heq ↦ ?_, fun ⟨D, hD⟩ ↦ ?_⟩
  · obtain ⟨D, hDval, hDcard⟩ := hG.exists_isValidOrientation_eq_upper
    exact ⟨D, isExtremalOrientation_iff.mpr ⟨hDval, hDcard.trans heq⟩⟩
  · have hnot : ¬ IsDisjointUnionOfCycles G := hD.not_isDisjointUnionOfCycles
    obtain ⟨hDval, hDcard⟩ := isExtremalOrientation_iff.mp hD
    apply le_antisymm (upperOrientableTotalDomNumber_le_card_sub_one hG hnot)
    exact hDcard ▸ totalDominationNumber_le_upperOrientableTotalDomNumber hDval

/-- In an extremal orientation `D`, every vertex has `1 ≤ D.inDegree v` (Section 2, p. 3). -/
theorem IsExtremalOrientation.one_le_inDegree {G : SimpleGraph V} {D : Digraph V}
    (hD : IsExtremalOrientation G D) (v : V) : 1 ≤ D.inDegree v :=
  (isValidOrientation_iff.mp (isExtremalOrientation_iff.mp hD).1).2 v

/-- In an extremal orientation `D` on a nonempty vertex set, no subset `S : Finset V` dominates at
least `S.card + 2` vertices (`(⋃ v ∈ S, D.outNeighborSet v).ncard ≤ S.card + 1`; Section 2, p. 3).
-/
theorem IsExtremalOrientation.card_biUnion_outNeighborSet_le {G : SimpleGraph V}
    {D : Digraph V} [Nonempty V] (hD : IsExtremalOrientation G D) (S : Finset V) :
    (⋃ v ∈ S, D.outNeighborSet v).ncard ≤ S.card + 1 := by
  classical
  obtain ⟨hDval, hDcard⟩ := isExtremalOrientation_iff.mp hD
  have hDin := (isValidOrientation_iff.mp hDval).2
  by_contra hgt
  push Not at hgt
  let N_out : Finset V := S.biUnion fun v ↦ (D.outNeighborSet v).toFinset
  have hN_coe : (N_out : Set V) = ⋃ v ∈ S, D.outNeighborSet v := by
    ext x
    simp [N_out]
  have hN_card : N_out.card = (⋃ v ∈ S, D.outNeighborSet v).ncard := by
    rw [← hN_coe, Set.ncard_coe_finset]
  let rest := Finset.univ \ N_out
  have hchoose : ∀ x ∈ rest, ∃ u : V, D.Adj u x := by
    intro x _
    have hx_pos : 0 < D.inDegree x := by have := hDin x; omega
    exact D.inDegree_pos_iff.mp hx_pos
  let T : Finset V := S ∪ rest.image fun x ↦ if hx : x ∈ rest then (hchoose x hx).choose else x
  have hT_tds : IsTotalDominatingSet D T := by
    rw [isTotalDominatingSet_iff]
    intro x
    by_cases hxN : x ∈ N_out
    · obtain ⟨v, hvS, hvx⟩ := Finset.mem_biUnion.mp hxN
      rw [Set.mem_toFinset] at hvx
      exact ⟨v, Finset.mem_union_left _ hvS, hvx⟩
    · have hxR : x ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxN⟩
      refine ⟨if hx : x ∈ rest then (hchoose x hx).choose else x,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxR), ?_⟩
      have hite :
          (if hx : x ∈ rest then (hchoose x hx).choose else x) = (hchoose x hxR).choose := by
        simp [hxR]
      rw [hite]
      exact (hchoose x hxR).choose_spec
  have hrest_card : rest.card = Fintype.card V - N_out.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ N_out), Finset.card_univ]
  have hT_card : T.card ≤ S.card + rest.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hN_le : N_out.card ≤ Fintype.card V := N_out.card_le_univ
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hle := totalDominationNumber_le_of_isTotalDominatingSet hT_tds
  rw [hDcard] at hle
  rw [← hN_card] at hgt
  omega

/-- In an extremal orientation `D`, every vertex has `D.outDegree v ≤ 2` (Section 2, p. 4). -/
theorem IsExtremalOrientation.outDegree_le_two {G : SimpleGraph V} {D : Digraph V}
    (hD : IsExtremalOrientation G D) (v : V) : D.outDegree v ≤ 2 := by
  have : Nonempty V := ⟨v⟩
  have h := hD.card_biUnion_outNeighborSet_le {v}
  have hunion : (⋃ w ∈ ({v} : Finset V), D.outNeighborSet w) = D.outNeighborSet v := by
    ext x; simp
  rw [hunion, Finset.card_singleton, ← D.outDegree_def] at h
  omega

/-- In an extremal orientation `D`, any two distinct vertices `u ≠ v` satisfy
`(D.outNeighborSet u ∪ D.outNeighborSet v).ncard ≤ 3` (Section 2, p. 4). -/
theorem IsExtremalOrientation.ncard_union_outNeighborSet_le_three {G : SimpleGraph V}
    {D : Digraph V} {u v : V} (hD : IsExtremalOrientation G D) (huv : u ≠ v) :
    (D.outNeighborSet u ∪ D.outNeighborSet v).ncard ≤ 3 := by
  classical
  have : Nonempty V := ⟨u⟩
  have h := hD.card_biUnion_outNeighborSet_le {u, v}
  have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hunion : (⋃ w ∈ ({u, v} : Finset V), D.outNeighborSet w) =
      D.outNeighborSet u ∪ D.outNeighborSet v := by
    ext w; simp
  rw [hpair, hunion] at h
  exact h

/-- In an extremal orientation `D`, any two distinct vertices `u ≠ v` with `D.outDegree u = 2` and
`D.outDegree v = 2` share a common out-neighbor (Section 2, p. 4). -/
theorem IsExtremalOrientation.outNeighborSet_inter_nonempty {G : SimpleGraph V} {D : Digraph V}
    {u v : V} (hD : IsExtremalOrientation G D) (huv : u ≠ v)
    (hu : D.outDegree u = 2) (hv : D.outDegree v = 2) :
    (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty := by
  have h := hD.ncard_union_outNeighborSet_le_three huv
  have hcap := Set.ncard_union_add_ncard_inter (D.outNeighborSet u) (D.outNeighborSet v)
    (Set.toFinite _) (Set.toFinite _)
  rw [← D.outDegree_def, ← D.outDegree_def, hu, hv] at hcap
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- In an extremal orientation `D`, at most one vertex has `D.outDegree v = 0` (Section 2, p. 4). -/
theorem IsExtremalOrientation.subsingleton_outDegree_zero {G : SimpleGraph V} {D : Digraph V}
    (hD : IsExtremalOrientation G D) :
    {v : V | D.outDegree v = 0}.Subsingleton := by
  classical
  obtain ⟨hDval, hDcard⟩ := isExtremalOrientation_iff.mp hD
  have hDin := (isValidOrientation_iff.mp hDval).2
  intro u hu v hv
  by_contra huv
  have htds : IsTotalDominatingSet D ((Finset.univ.erase u).erase v) := by
    rw [isTotalDominatingSet_iff]
    intro w
    have hw_pos : 0 < D.inDegree w := by have := hDin w; omega
    obtain ⟨z, hzw⟩ := D.inDegree_pos_iff.mp hw_pos
    refine ⟨z, ?_, hzw⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, ?_⟩
    · rintro rfl
      have h0 : 0 < D.outDegree z := D.outDegree_pos_iff.mpr ⟨w, hzw⟩
      have hv0 : D.outDegree z = 0 := hv
      omega
    · rintro rfl
      have h0 : 0 < D.outDegree z := D.outDegree_pos_iff.mpr ⟨w, hzw⟩
      have hu0 : D.outDegree z = 0 := hu
      omega
  have hcard : ((Finset.univ.erase u).erase v).card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  have hle := totalDominationNumber_le_of_isTotalDominatingSet htds
  rw [hDcard, hcard] at hle
  have htwo : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  omega

private lemma restrict_validOrientation_component {G : SimpleGraph V} {D : Digraph V}
    (hD : IsValidOrientation G D) (c : G.ConnectedComponent) [Fintype c] :
    IsValidOrientation c.toSimpleGraph { Adj := fun x y : c ↦ D.Adj x.1 y.1 } := by
  obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hD
  refine isValidOrientation_iff.mpr ⟨⟨fun x y hxy hyx ↦ hDor.1 hxy hyx, ?_⟩, fun x ↦ ?_⟩
  · ext x y
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
    refine ⟨fun ⟨_, hor⟩ ↦ (c.toSimpleGraph_adj x.2 y.2).mpr
        (hor.elim hDor.adj_of_adj fun h ↦ (hDor.adj_of_adj h).symm),
      fun hxy ↦ ⟨hxy.ne, hDor.adj_or_adj_of_adj ((c.toSimpleGraph_adj x.2 y.2).mp hxy)⟩⟩
  · have hx_pos : 0 < D.inDegree x.1 := by have := hDin x.1; omega
    obtain ⟨u, hux⟩ := D.inDegree_pos_iff.mp hx_pos
    have huc : u ∈ c := (ConnectedComponent.sound (hDor.adj_of_adj hux).reachable).trans x.2
    exact Digraph.inDegree_pos_iff
      (D := { Adj := fun a b : c ↦ D.Adj a.1 b.1 }).mpr ⟨⟨u, huc⟩, hux⟩

/-- For $G \in \mathcal{C}$, $\DOM_t(G) = \sum_{c} \DOM_t(G_c)$ where the sum runs over the
connected components of $G$ (Section 2, p. 3). -/
theorem upperOrientableTotalDomNumber_eq_sum_components {G : SimpleGraph V}
    (hG : InClassC G) [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c] :
    upperOrientableTotalDomNumber G =
      ∑ c : G.ConnectedComponent, upperOrientableTotalDomNumber c.toSimpleGraph := by
  classical
  have hcomp_inC : ∀ c : G.ConnectedComponent, InClassC c.toSimpleGraph := by
    intro c
    obtain ⟨D₀, hD₀⟩ := inClassC_iff.mp hG
    exact inClassC_iff.mpr ⟨_, restrict_validOrientation_component hD₀ c⟩
  apply le_antisymm
  · obtain ⟨D, hDval, hDcard⟩ := hG.exists_isValidOrientation_eq_upper
    rw [← hDcard]
    let Dc : ∀ c : G.ConnectedComponent, Digraph c :=
      fun c ↦ { Adj := fun x y ↦ D.Adj x.1 y.1 }
    have hD_comp_val : ∀ c : G.ConnectedComponent, IsValidOrientation c.toSimpleGraph (Dc c) :=
      fun c ↦ restrict_validOrientation_component hDval c
    choose Sc hSc_tds hSc_card using fun c : G.ConnectedComponent ↦
      (hD_comp_val c).exists_min_totalDominatingSet
    let S : Finset V := Finset.univ.biUnion fun c : G.ConnectedComponent ↦ (Sc c).image Subtype.val
    have hS_tds : IsTotalDominatingSet D S := by
      rw [isTotalDominatingSet_iff]
      intro v
      let c := G.connectedComponentMk v
      have hv : v ∈ c := rfl
      obtain ⟨u, huSc, huv⟩ := isTotalDominatingSet_iff.mp (hSc_tds c) ⟨v, hv⟩
      exact ⟨u.1, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ huSc⟩,
        huv⟩
    have hdisj :
        (↑(Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
          fun c ↦ (Sc c).image Subtype.val := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨u₂, _, hu_eq⟩ := Finset.mem_image.mp hv₂
      have hu₁c : G.connectedComponentMk u₁.1 = c₁ := u₁.2
      have hu₂c : G.connectedComponentMk u₂.1 = c₂ := u₂.2
      exact hne (hu₁c.symm.trans (congrArg G.connectedComponentMk hu_eq.symm |>.trans hu₂c))
    calc
      totalDominationNumber D ≤ S.card := totalDominationNumber_le_of_isTotalDominatingSet hS_tds
      _ = ∑ c : G.ConnectedComponent, ((Sc c).image Subtype.val).card :=
        Finset.card_biUnion hdisj
      _ = ∑ c : G.ConnectedComponent, (Sc c).card :=
        Finset.sum_congr rfl fun c _ ↦ Finset.card_image_of_injective _ Subtype.val_injective
      _ = ∑ c : G.ConnectedComponent, totalDominationNumber (Dc c) :=
        Finset.sum_congr rfl fun c _ ↦ hSc_card c
      _ ≤ ∑ c : G.ConnectedComponent, upperOrientableTotalDomNumber c.toSimpleGraph :=
        Finset.sum_le_sum fun c _ ↦
          totalDominationNumber_le_upperOrientableTotalDomNumber (hD_comp_val c)
  · choose Dc hDc_val hDc_card using fun c : G.ConnectedComponent ↦
      (hcomp_inC c).exists_isValidOrientation_eq_upper
    have hDc' : ∀ c, (Dc c).IsOrientationOf c.toSimpleGraph ∧ ∀ x : c, 1 ≤ (Dc c).inDegree x :=
      fun c ↦ isValidOrientation_iff.mp (hDc_val c)
    let D : Digraph V :=
      { Adj := fun u v ↦ ∃ (c : G.ConnectedComponent) (hu : u ∈ c) (hv : v ∈ c),
          (Dc c).Adj ⟨u, hu⟩ ⟨v, hv⟩ }
    have hDval : IsValidOrientation G D := by
      refine isValidOrientation_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩
      · intro u v ⟨c₁, hu₁, hv₁, huv⟩ ⟨c₂, hv₂, hu₂, hvu⟩
        have hc_eq : c₁ = c₂ := hu₁.symm.trans hu₂
        subst hc_eq
        exact (hDc' c₁).1.1 huv hvu
      · ext u v
        simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D]
        refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun huv ↦ ⟨huv.ne, ?_⟩⟩
        · rcases hor with ⟨c, hu, hv, huv⟩ | ⟨c, hv, hu, hvu⟩
          · exact (c.toSimpleGraph_adj hu hv).mp ((hDc' c).1.adj_of_adj huv)
          · exact ((c.toSimpleGraph_adj hv hu).mp ((hDc' c).1.adj_of_adj hvu)).symm
        · let c := G.connectedComponentMk u
          have hu : u ∈ c := rfl
          have hv : v ∈ c := (ConnectedComponent.sound huv.reachable).symm
          rcases (hDc' c).1.adj_or_adj_of_adj ((c.toSimpleGraph_adj hu hv).mpr huv) with h1 | h2
          · exact Or.inl ⟨c, hu, hv, h1⟩
          · exact Or.inr ⟨c, hv, hu, h2⟩
      · intro v
        rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, D.inDegree_pos_iff]
        let c := G.connectedComponentMk v
        have hv : v ∈ c := rfl
        have hv_pos : 0 < (Dc c).inDegree ⟨v, hv⟩ := by have := (hDc' c).2 ⟨v, hv⟩; omega
        obtain ⟨u, huv⟩ := (Dc c).inDegree_pos_iff.mp hv_pos
        exact ⟨u.1, c, u.2, hv, huv⟩
    obtain ⟨S, hS_tds, hS_card⟩ := hDval.exists_min_totalDominatingSet
    have hS_comp_tds : ∀ c : G.ConnectedComponent,
        IsTotalDominatingSet (Dc c) (Finset.univ.filter fun x : c ↦ x.1 ∈ S) := by
      intro c
      rw [isTotalDominatingSet_iff]
      intro x
      obtain ⟨u, huS, hux⟩ := isTotalDominatingSet_iff.mp hS_tds x.1
      obtain ⟨c', hu_c', hx_c', hux'⟩ := hux
      have hc_eq : c' = c := hx_c'.symm.trans x.2
      subst hc_eq
      exact ⟨⟨u, hu_c'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩, hux'⟩
    have hpart_card : S.card =
        ∑ c : G.ConnectedComponent, (Finset.univ.filter fun x : c ↦ x.1 ∈ S).card := by
      have hbij : (Σ c : G.ConnectedComponent, {x : c // x.1 ∈ S}) ≃ {v : V // v ∈ S} :=
        { toFun := fun p ↦ ⟨p.2.1.1, p.2.2⟩
          invFun := fun v ↦ ⟨G.connectedComponentMk v.1, ⟨⟨v.1, rfl⟩, v.2⟩⟩
          left_inv := fun ⟨c, ⟨⟨u, hu⟩, huS⟩⟩ ↦ by
            have hc : G.connectedComponentMk u = c := hu
            subst hc; rfl
          right_inv := fun _ ↦ rfl }
      have h1 := Fintype.card_congr hbij
      rw [Fintype.card_sigma, Fintype.card_coe] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fintype.card_subtype]
    calc
      ∑ c : G.ConnectedComponent, upperOrientableTotalDomNumber c.toSimpleGraph
        = ∑ c : G.ConnectedComponent, totalDominationNumber (Dc c) :=
          Finset.sum_congr rfl fun c _ ↦ (hDc_card c).symm
      _ ≤ ∑ c : G.ConnectedComponent, (Finset.univ.filter fun x : c ↦ x.1 ∈ S).card :=
          Finset.sum_le_sum fun c _ ↦
            totalDominationNumber_le_of_isTotalDominatingSet (hS_comp_tds c)
      _ = S.card := hpart_card.symm
      _ = totalDominationNumber D := hS_card
      _ ≤ upperOrientableTotalDomNumber G :=
          totalDominationNumber_le_upperOrientableTotalDomNumber hDval

/-- Reduction of $\DOM_t(G) = |V(G)| - 1$ to connected components (Section 2, p. 3):
on a nonempty vertex set, for $G \in \mathcal{C}$, $\DOM_t(G) = |V(G)| - 1$ iff $G$ has a unique
connected component $c_0$ with $\DOM_t(G_{c_0}) = |c_0| - 1$ and every other component $c \neq c_0$
is a cycle. -/
theorem upperOrientableTotalDomNumber_eq_card_sub_one_iff_components {G : SimpleGraph V}
    [Nonempty V] (hG : InClassC G) [∀ c : G.ConnectedComponent, Fintype c] :
    upperOrientableTotalDomNumber G = Fintype.card V - 1 ↔
      ∃! c₀ : G.ConnectedComponent,
        upperOrientableTotalDomNumber c₀.toSimpleGraph = Fintype.card c₀ - 1 ∧
        ∀ c : G.ConnectedComponent, c ≠ c₀ → IsDisjointUnionOfCycles c.toSimpleGraph := by
  classical
  let _inst1 : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hcomp_inC : ∀ c : G.ConnectedComponent, InClassC c.toSimpleGraph := by
    intro c
    obtain ⟨D₀, hD₀⟩ := inClassC_iff.mp hG
    exact inClassC_iff.mpr ⟨_, restrict_validOrientation_component hD₀ c⟩
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcard_sum : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c := by
    have hbij : (Σ c : G.ConnectedComponent, c) ≃ V :=
      { toFun := fun p ↦ p.2.1
        invFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨c, ⟨u, hu⟩⟩ ↦ by
          have hc : G.connectedComponentMk u = c := hu
          subst hc; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_congr hbij, Fintype.card_sigma]
  rw [upperOrientableTotalDomNumber_eq_sum_components hG]
  refine ⟨fun hsum ↦ ?_, ?_⟩
  · have hle_all : ∀ c : G.ConnectedComponent,
        upperOrientableTotalDomNumber c.toSimpleGraph ≤ Fintype.card c :=
      fun c ↦ upperOrientableTotalDomNumber_le_card c.toSimpleGraph
    have hex_ne : ∃ c₀ : G.ConnectedComponent,
        upperOrientableTotalDomNumber c₀.toSimpleGraph ≠ Fintype.card c₀ := by
      by_contra hall
      push Not at hall
      have hfull : ∑ c : G.ConnectedComponent, upperOrientableTotalDomNumber c.toSimpleGraph =
          Fintype.card V := by
        rw [hcard_sum]
        exact Finset.sum_congr rfl fun c _ ↦ hall c
      omega
    obtain ⟨c₀, hc₀_ne⟩ := hex_ne
    have hother_eq : ∀ c : G.ConnectedComponent, c ≠ c₀ →
        upperOrientableTotalDomNumber c.toSimpleGraph = Fintype.card c := by
      intro c hc_ne
      by_contra hne_c
      have hle_c : upperOrientableTotalDomNumber c.toSimpleGraph + 1 ≤ Fintype.card c := by
        have := hle_all c; omega
      have hle_c0 : upperOrientableTotalDomNumber c₀.toSimpleGraph + 1 ≤ Fintype.card c₀ := by
        have := hle_all c₀; omega
      have hsum_pair :
          (∑ x ∈ ({c₀, c} : Finset G.ConnectedComponent),
            upperOrientableTotalDomNumber x.toSimpleGraph) + 2 ≤
          ∑ x ∈ ({c₀, c} : Finset G.ConnectedComponent), Fintype.card x := by
        rw [Finset.sum_pair hc_ne.symm, Finset.sum_pair hc_ne.symm]
        omega
      have hrest :
          ∑ x ∈ Finset.univ \ ({c₀, c} : Finset G.ConnectedComponent),
            upperOrientableTotalDomNumber x.toSimpleGraph ≤
          ∑ x ∈ Finset.univ \ ({c₀, c} : Finset G.ConnectedComponent), Fintype.card x :=
        Finset.sum_le_sum fun x _ ↦ hle_all x
      have hs1 := Finset.sum_sdiff (s₁ := ({c₀, c} : Finset G.ConnectedComponent))
        (s₂ := Finset.univ) (Finset.subset_univ _)
        (f := fun x : G.ConnectedComponent ↦ upperOrientableTotalDomNumber x.toSimpleGraph)
      have hs2 := Finset.sum_sdiff (s₁ := ({c₀, c} : Finset G.ConnectedComponent))
        (s₂ := Finset.univ) (Finset.subset_univ _)
        (f := fun x : G.ConnectedComponent ↦ Fintype.card x)
      omega
    have hrest_sum :
        ∑ c ∈ Finset.univ.erase c₀, upperOrientableTotalDomNumber c.toSimpleGraph =
        ∑ c ∈ Finset.univ.erase c₀, Fintype.card c :=
      Finset.sum_congr rfl fun c hc ↦ hother_eq c (Finset.mem_erase.mp hc).1
    have hs1 := Finset.add_sum_erase Finset.univ
      (fun c : G.ConnectedComponent ↦ upperOrientableTotalDomNumber c.toSimpleGraph)
      (Finset.mem_univ c₀)
    have hs2 := Finset.add_sum_erase Finset.univ
      (fun c : G.ConnectedComponent ↦ Fintype.card c)
      (Finset.mem_univ c₀)
    have hc₀_pos : 1 ≤ Fintype.card c₀ := by
      have : Nonempty c₀ := c₀.nonempty_supp.to_subtype
      exact Fintype.card_pos
    have hc₀_val : upperOrientableTotalDomNumber c₀.toSimpleGraph = Fintype.card c₀ - 1 := by
      omega
    refine ⟨c₀, ⟨hc₀_val, fun c hc ↦
      (upperOrientableTotalDomNumber_eq_card_iff (hcomp_inC c)).mp (hother_eq c hc)⟩, ?_⟩
    rintro c₁ ⟨hc₁_val, _⟩
    by_contra hc₁_ne
    have h1 := hother_eq c₁ hc₁_ne
    have hc₁_pos : 1 ≤ Fintype.card c₁ := by
      have : Nonempty c₁ := c₁.nonempty_supp.to_subtype
      exact Fintype.card_pos
    omega
  · rintro ⟨c₀, ⟨hc₀_val, hother⟩, _⟩
    have hother_eq : ∀ c ∈ Finset.univ.erase c₀,
        upperOrientableTotalDomNumber c.toSimpleGraph = Fintype.card c := by
      intro c hc
      exact (hother c (Finset.mem_erase.mp hc).1).upperOrientableTotalDomNumber_eq_card
    have hs1 := Finset.add_sum_erase Finset.univ
      (fun c : G.ConnectedComponent ↦ upperOrientableTotalDomNumber c.toSimpleGraph)
      (Finset.mem_univ c₀)
    have hs2 := Finset.add_sum_erase Finset.univ
      (fun c : G.ConnectedComponent ↦ Fintype.card c)
      (Finset.mem_univ c₀)
    have hrest_sum := Finset.sum_congr rfl hother_eq
    have hc₀_pos : 1 ≤ Fintype.card c₀ := by
      have : Nonempty c₀ := c₀.nonempty_supp.to_subtype
      exact Fintype.card_pos
    omega

end SectionTwoResults

end Papers.arxiv_2411_04560
