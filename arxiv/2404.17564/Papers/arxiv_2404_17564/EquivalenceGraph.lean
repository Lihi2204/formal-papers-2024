module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v3),
   https://arxiv.org/abs/2404.17564v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17564.FrontierClique

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

/-!
# Equivalence Relation, Conflict Quotient Graph, and Linked Separability Characterization

This module formalizes the second half of Section 3.3 of Mohammed Elaroussi, Lhouari Nourine, and
Simon Vilmin, *"Half-space separation in monophonic convexity"* (`arXiv:2404.17564v3`), on
canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Components outside $N[A \cup B]$ (`lem_connected_components`)**:
   - `outsideSet`, `CompOutside`, `compVerts`: vertices outside `G.setClosedNeighborSet (A ∪ B)`
     and connected components of `G.induce (outsideSet G A B)`.
   - `lem_connected_components`: for every component `c` and vertex `v ∈ compVerts G A B c`,
     `G.externalNeighborSet (compVerts G A B c)` lies in `G.monophonicHull (insert v A) ∩
     G.monophonicHull (insert v B) ∩ G.externalNeighborSet (A ∪ B)`.
2. **Equivalence relation $\equiv_{AB}$ (`prop_equivalence_relation`)**:
   - `compAdj`, `equivAB`, and `equivAB_iff_intersecting_sequence` relating `equivAB` to finite
     intersecting lists of components of `G - N[A ∪ B]`.
   - `equivABSetoid` (`prop_equivalence_relation`) and `equivABClass`, including the singleton
     class property for vertices in `N(A ∪ B)` whose closed neighborhood lies in `N[A ∪ B]`.
3. **Half-space consistency and self-conflicting classes**:
   - `lem_equivalence_relation`: every bipartition `(X, Y)` of `(A ∪ B)ᶜ` avoiding hull bleed
     respects every `equivABClass`.
   - `prop_self_conflict`: if `{u, v} ∈ mfs G A B` and `equivAB G A B u v`, then `A` and `B` are
     not monophonic half-space separable.
4. **Quotient conflict graph $G_{AB}$ and characterization (`thm_linked_separability`)**:
   - `EquivABQuot`, `equivGraph`, and `equivGraphIsoComplInduceOfComplEq` identifying `equivGraph`
     with `(G.induce (G.externalNeighborSet (A ∪ B)))ᶜ` when `(A ∪ B)ᶜ = N(A ∪ B)`.
   - `lem_convex_clique_two` (via
     `SimpleGraph.IsClique.isMonophonicConvex_union_of_isAntiCompleteBetween` and
     `cor_central_clique`) and `thm_linked_separability`.
5. **Concrete witnesses**:
   - Negative witness on `k2JoinIndepThree` (`A = {0}`, `B = {1}`), where `equivGraph ≃g K_3` is
     non-bipartite and separation fails.
   - Positive witness on `SimpleGraph.diamondGraph` (`A = {1}`, `B = {2}`), where `N(A ∪ B)` is
     not a clique, `equivGraph ≃g K_2` is bipartite and conflict-free, and separation holds.

## Main declarations

- `Papers.arxiv_2404_17564.outsideSet`, `Papers.arxiv_2404_17564.CompOutside`,
  `Papers.arxiv_2404_17564.compVerts`, `Papers.arxiv_2404_17564.lem_connected_components`
- `Papers.arxiv_2404_17564.compAdj`, `Papers.arxiv_2404_17564.equivAB`,
  `Papers.arxiv_2404_17564.equivAB_iff_intersecting_sequence`,
  `Papers.arxiv_2404_17564.prop_equivalence_relation`,
  `Papers.arxiv_2404_17564.equivABSetoid`, `Papers.arxiv_2404_17564.equivABClass`
- `Papers.arxiv_2404_17564.lem_equivalence_relation`,
  `Papers.arxiv_2404_17564.prop_self_conflict`
- `Papers.arxiv_2404_17564.EquivABQuot`, `Papers.arxiv_2404_17564.equivGraph`,
  `Papers.arxiv_2404_17564.equivGraphIsoComplInduceOfComplEq`
- `Papers.arxiv_2404_17564.lem_convex_clique_two`,
  `Papers.arxiv_2404_17564.thm_linked_separability`
- `Papers.arxiv_2404_17564.k2JoinIndepThree_linked_separability_witness`,
  `Papers.arxiv_2404_17564.diamondGraph_one_two_separable_witness`

## Source correspondence

Corresponds to `content.tex` (§3.3 lines 664–878):
- `\label{lem:connected-components}`: `outsideSet`, `CompOutside`, `compVerts`,
  `lem_connected_components`.
- `\label{prop:equivalence-relation}` and intersecting-sequence characterization: `compAdj`,
  `equivAB`, `equivAB_iff_intersecting_sequence`, `prop_equivalence_relation`, `equivABSetoid`,
  `equivABClass`, `equivABClass_eq_singleton_of_closedNeighborSet_subset`.
- `\label{lem:equivalence-relation}`: `lem_equivalence_relation`.
- `\label{prop:self-conflict}`: `prop_self_conflict`.
- Quotient conflict graph $G_{AB}$ & singleton remark: `EquivABQuot`, `equivGraph`,
  `equivGraphIsoComplInduceOfComplEq`.
- `\label{lem:convex-clique-2}`: `lem_convex_clique_two`.
- `\label{thm:linked-separability}`: `thm_linked_separability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

/-! ### 1. Connected Components Outside `N[A ∪ B]` (`lem:connected-components`) -/

section OutsideComponents

/-- The set of vertices outside the closed neighborhood `G.setClosedNeighborSet (A ∪ B)`. -/
def outsideSet {V : Type*} (G : SimpleGraph V) (A B : Set V) : Set V :=
  (G.setClosedNeighborSet (A ∪ B))ᶜ

/-- Definitional equality for `outsideSet`. -/
lemma outsideSet_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    outsideSet G A B = (G.setClosedNeighborSet (A ∪ B))ᶜ := by
  rfl

/-- Membership characterization for `outsideSet`. -/
@[simp]
theorem mem_outsideSet_iff {V : Type*} {G : SimpleGraph V} {A B : Set V} {v : V} :
    v ∈ outsideSet G A B ↔ v ∉ G.setClosedNeighborSet (A ∪ B) := by
  rfl

/-- Symmetry of `outsideSet` in `A` and `B`. -/
theorem outsideSet_comm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    outsideSet G A B = outsideSet G B A := by
  simp only [outsideSet_def, Set.union_comm]

/-- Every vertex in `outsideSet G A B` lies in `(A ∪ B)ᶜ`. -/
theorem outsideSet_subset_compl {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    outsideSet G A B ⊆ (A ∪ B)ᶜ := by
  intro v hv hAB
  exact hv ((SimpleGraph.mem_setClosedNeighborSet G (A ∪ B) v).mpr (Or.inl hAB))

/-- `G.externalNeighborSet (A ∪ B)` and `outsideSet G A B` are disjoint. -/
theorem disjoint_externalNeighborSet_outsideSet {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    Disjoint (G.externalNeighborSet (A ∪ B)) (outsideSet G A B) := by
  refine Set.disjoint_left.mpr fun v hvN hvO ↦ hvO ?_
  rw [SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet]
  exact Or.inr hvN

/-- Partition of `(A ∪ B)ᶜ` into `G.externalNeighborSet (A ∪ B)` and `outsideSet G A B`. -/
theorem compl_union_eq_externalNeighborSet_union_outsideSet {V : Type*} (G : SimpleGraph V)
    (A B : Set V) :
    (A ∪ B)ᶜ = G.externalNeighborSet (A ∪ B) ∪ outsideSet G A B := by
  ext v
  simp only [Set.mem_compl_iff, Set.mem_union, mem_outsideSet_iff,
    SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet, not_or]
  constructor
  · intro hv
    by_cases hvN : v ∈ G.externalNeighborSet (A ∪ B)
    · exact Or.inl hvN
    · exact Or.inr ⟨hv, hvN⟩
  · rintro (hvN | ⟨hv, -⟩)
    · exact not_or.mp ((SimpleGraph.mem_externalNeighborSet_iff G).mp hvN).1
    · exact hv

/-- Connected components of the subgraph induced by `outsideSet G A B`. -/
abbrev CompOutside {V : Type*} (G : SimpleGraph V) (A B : Set V) :=
  (G.induce (outsideSet G A B)).ConnectedComponent

/-- The vertex set of a connected component `c : CompOutside G A B`. -/
def compVerts {V : Type*} (G : SimpleGraph V) (A B : Set V) (c : CompOutside G A B) :
    Set V :=
  {v | ∃ hv : v ∈ outsideSet G A B,
    (G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩ = c}

/-- Definitional equality for `compVerts`. -/
lemma compVerts_def {V : Type*} (G : SimpleGraph V) (A B : Set V) (c : CompOutside G A B) :
    compVerts G A B c =
      {v | ∃ hv : v ∈ outsideSet G A B,
        (G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩ = c} := by
  rfl

/-- Membership characterization for `compVerts`. -/
@[simp]
theorem mem_compVerts_iff {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {c : CompOutside G A B} {v : V} :
    v ∈ compVerts G A B c ↔
      ∃ hv : v ∈ outsideSet G A B,
        (G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩ = c := by
  rfl

/-- `compVerts G A B c` is contained in `outsideSet G A B`. -/
theorem compVerts_subset_outsideSet {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (c : CompOutside G A B) : compVerts G A B c ⊆ outsideSet G A B :=
  fun _ ⟨hv, _⟩ ↦ hv

/-- `compVerts G A B c` is contained in `(A ∪ B)ᶜ`. -/
theorem compVerts_subset_compl {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (c : CompOutside G A B) : compVerts G A B c ⊆ (A ∪ B)ᶜ :=
  (compVerts_subset_outsideSet G A B c).trans (outsideSet_subset_compl G A B)

/-- Every connected component `c : CompOutside G A B` has nonempty vertex set. -/
theorem compVerts_nonempty {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (c : CompOutside G A B) : (compVerts G A B c).Nonempty := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep c
  exact ⟨v, hv, rfl⟩

/-- The induced subgraph on `compVerts G A B c` is connected. -/
theorem connected_induce_compVerts {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (c : CompOutside G A B) : (G.induce (compVerts G A B c)).Connected := by
  rw [SimpleGraph.connected_iff]
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep c
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v, hv, rfl⟩⟩⟩
  have hreach : (G.induce (outsideSet G A B)).Reachable ⟨a, ha.1⟩ ⟨b, hb.1⟩ :=
    SimpleGraph.ConnectedComponent.eq.mp (ha.2.trans hb.2.symm)
  obtain ⟨q⟩ := hreach
  have hwalk : ∀ {x y : ↑(outsideSet G A B)}
      (r : (G.induce (outsideSet G A B)).Walk x y),
      (G.induce (outsideSet G A B)).connectedComponentMk x =
        (G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩ →
      ∃ hx : x.1 ∈ compVerts G A B
        ((G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩),
      ∃ hy : y.1 ∈ compVerts G A B
        ((G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩),
      (G.induce (compVerts G A B
        ((G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩))).Reachable
        ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y r
    induction r with
    | @nil x =>
      intro hx
      have hx' : x.1 ∈ compVerts G A B
          ((G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩) := ⟨x.2, hx⟩
      exact ⟨hx', hx', SimpleGraph.Reachable.refl _⟩
    | @cons x y z hxy r ih =>
      intro hx
      have hy : (G.induce (outsideSet G A B)).connectedComponentMk y =
          (G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩ :=
        (SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans hx
      obtain ⟨hyS, hzS, hrz⟩ := ih hy
      have hx' : x.1 ∈ compVerts G A B
          ((G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩) := ⟨x.2, hx⟩
      have hxyS : (G.induce (compVerts G A B
          ((G.induce (outsideSet G A B)).connectedComponentMk ⟨v, hv⟩))).Adj
          ⟨x.1, hx'⟩ ⟨y.1, hyS⟩ := hxy
      exact ⟨hx', hzS, hxyS.reachable.trans hrz⟩
  obtain ⟨_, _, hqS⟩ := hwalk q ha.2
  exact hqS

/-- The external neighborhood of any component `compVerts G A B c` is contained in
`G.externalNeighborSet (A ∪ B)`. -/
theorem externalNeighborSet_compVerts_subset {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (c : CompOutside G A B) :
    G.externalNeighborSet (compVerts G A B c) ⊆ G.externalNeighborSet (A ∪ B) := by
  intro u hu
  obtain ⟨huC, w, hwC, hwu⟩ := (SimpleGraph.mem_externalNeighborSet_iff G).mp hu
  have hwO : w ∈ outsideSet G A B := hwC.1
  have huAB : u ∉ A ∪ B := fun h ↦
    hwO ((SimpleGraph.mem_setClosedNeighborSet G (A ∪ B) w).mpr (Or.inr ⟨u, h, hwu.symm⟩))
  have huNout : u ∉ outsideSet G A B := by
    intro huO
    have hadj : (G.induce (outsideSet G A B)).Adj ⟨w, hwO⟩ ⟨u, huO⟩ := hwu
    have heq : (G.induce (outsideSet G A B)).connectedComponentMk ⟨u, huO⟩ = c :=
      (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hwC.2
    exact huC ⟨huO, heq⟩
  rw [mem_outsideSet_iff, SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet] at huNout
  push Not at huNout
  rcases huNout with h | h
  · exact (huAB h).elim
  · exact h

/-- The closed neighborhood of `compVerts G A B c` lies in `(A ∪ B)ᶜ`. -/
theorem setClosedNeighborSet_compVerts_subset_compl {V : Type*} (G : SimpleGraph V)
    (A B : Set V) (c : CompOutside G A B) :
    G.setClosedNeighborSet (compVerts G A B c) ⊆ (A ∪ B)ᶜ := by
  rw [SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet]
  refine Set.union_subset (compVerts_subset_compl G A B c) fun v hv ↦ ?_
  exact ((SimpleGraph.mem_externalNeighborSet_iff G).mp
    (externalNeighborSet_compVerts_subset G A B c hv)).1

/-- If a vertex belongs to `compVerts G A B c₁` and `compVerts G A B c₂`, then `c₁ = c₂`. -/
theorem compVerts_eq_of_mem_both {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {c₁ c₂ : CompOutside G A B} {v : V} (hv₁ : v ∈ compVerts G A B c₁)
    (hv₂ : v ∈ compVerts G A B c₂) : c₁ = c₂ :=
  hv₁.2.symm.trans hv₂.2

private lemma externalNeighborSet_compVerts_subset_monophonicHull_aux {V : Type*}
    {G : SimpleGraph V} {A B C D : Set V} (hAB : A ∪ B = C ∪ D)
    (hfront : ∀ u ∈ G.externalNeighborSet (A ∪ B), G.innerFrontier C D ⊆ G.neighborSet u)
    (hCDlink : IsLinked G C D) (c : CompOutside G A B) {v : V}
    (hv : v ∈ compVerts G A B c) :
    G.externalNeighborSet (compVerts G A B c) ⊆ G.monophonicHull (insert v C) := by
  intro u huN
  have huNAB : u ∈ G.externalNeighborSet (A ∪ B) :=
    externalNeighborSet_compVerts_subset G A B c huN
  obtain ⟨huC, s₀, hs₀C, hs₀u⟩ := (SimpleGraph.mem_externalNeighborSet_iff G).mp huN
  have hconn := connected_induce_compVerts G A B c
  let S : Set V := insert u (compVerts G A B c)
  let fCS : G.induce (compVerts G A B c) →g G.induce S :=
    ⟨fun w ↦ ⟨w.1, Or.inr w.2⟩, fun h ↦ h⟩
  have hreach_sv :
      (G.induce S).Reachable ⟨s₀, Or.inr hs₀C⟩ ⟨v, Or.inr hv⟩ := by
    obtain ⟨q⟩ := hconn.preconnected ⟨s₀, hs₀C⟩ ⟨v, hv⟩
    exact ⟨q.map fCS⟩
  have hadj_us : (G.induce S).Adj ⟨u, Or.inl rfl⟩ ⟨s₀, Or.inr hs₀C⟩ := hs₀u.symm
  have hreach_uv : (G.induce S).Reachable ⟨u, Or.inl rfl⟩ ⟨v, Or.inr hv⟩ :=
    hadj_us.reachable.trans hreach_sv
  obtain ⟨pS, hpS, -⟩ := hreach_uv.exists_isInducedPath_length_eq_dist
  let p : G.Walk u v := pS.map (SimpleGraph.Embedding.induce S).toHom
  have hp : p.IsInducedPath := hpS.map_embedding (SimpleGraph.Embedding.induce S)
  have hp_supp : ∀ w ∈ p.support, w = u ∨ w ∈ compVerts G A B c := by
    intro w hw
    have hm : w ∈ (pS.map (SimpleGraph.Embedding.induce S).toHom).support := hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
    obtain ⟨z, -, rfl⟩ := hm
    exact z.2
  obtain ⟨a, haC, d, hdD, had⟩ := (isLinked_iff).mp hCDlink
  have haF : a ∈ G.innerFrontier C D :=
    (SimpleGraph.mem_innerFrontier_iff).mpr ⟨haC, Or.inr ⟨d, hdD, had.symm⟩⟩
  have hua : G.Adj u a := hfront u huNAB haF
  have ha_out : a ∉ S := by
    rintro (rfl | haV)
    · exact huNAB.1 (hAB ▸ Or.inl haC)
    · exact compVerts_subset_compl G A B c haV (hAB ▸ Or.inl haC)
  have ha_nadj_comp : ∀ w ∈ compVerts G A B c, ¬ G.Adj a w := fun w hw haw ↦ by
    have hwO : w ∈ outsideSet G A B := hw.1
    exact hwO ((SimpleGraph.mem_setClosedNeighborSet G (A ∪ B) w).mpr
      (Or.inr ⟨a, hAB ▸ Or.inl haC, haw⟩))
  let q : G.Walk a v := SimpleGraph.Walk.cons hua.symm p
  have hq_path : q.IsPath := (SimpleGraph.Walk.cons_isPath_iff hua.symm p).mpr
    ⟨hp.isPath, fun hm ↦ ha_out (hp_supp a hm)⟩
  have hq : q.IsInducedPath := by
    rw [SimpleGraph.Walk.isInducedPath_iff]
    refine ⟨hq_path, fun x hx y hy hxy ↦ ?_⟩
    simp only [q, SimpleGraph.Walk.support_cons, List.mem_cons] at hx hy
    simp only [q, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rcases hx with rfl | hxp <;> rcases hy with rfl | hyp
    · exact (hxy.ne rfl).elim
    · rcases hp_supp y hyp with rfl | hyC
      · exact Or.inl rfl
      · exact (ha_nadj_comp y hyC hxy).elim
    · rcases hp_supp x hxp with rfl | hxC
      · exact Or.inl Sym2.eq_swap
      · exact (ha_nadj_comp x hxC hxy.symm).elim
    · exact Or.inr (hp.mem_edges_of_adj hxp hyp hxy)
  exact G.monophonicStep_subset_monophonicHull _ (SimpleGraph.mem_monophonicStep_iff.mpr
    ⟨a, Set.mem_insert_of_mem v haC, v, Set.mem_insert v C,
      SimpleGraph.mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩⟩)

/-- For connected `G`, disjoint, linked, saturated `(A, B)`, component `c : CompOutside G A B`,
and `v ∈ compVerts G A B c`, the external neighborhood `G.externalNeighborSet (compVerts G A B c)`
is contained in `G.monophonicHull (insert v A) ∩ G.monophonicHull (insert v B) ∩
G.externalNeighborSet (A ∪ B)`. -/
theorem lem_connected_components {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (c : CompOutside G A B) {v : V} (hv : v ∈ compVerts G A B c) :
    G.externalNeighborSet (compVerts G A B c) ⊆
      G.monophonicHull (insert v A) ∩ G.monophonicHull (insert v B) ∩
        G.externalNeighborSet (A ∪ B) := by
  have hA : G.externalNeighborSet (compVerts G A B c) ⊆ G.monophonicHull (insert v A) :=
    externalNeighborSet_compVerts_subset_monophonicHull_aux rfl
      (fun _ hu ↦ Set.subset_union_left.trans
        (lem_neighbors_equal_frontier hG hdisj hlink hsat hu))
      hlink c hv
  have hB : G.externalNeighborSet (compVerts G A B c) ⊆ G.monophonicHull (insert v B) :=
    externalNeighborSet_compVerts_subset_monophonicHull_aux (Set.union_comm A B)
      (fun _ hu ↦ Set.subset_union_right.trans
        (lem_neighbors_equal_frontier hG hdisj hlink hsat hu))
      hlink.symm c hv
  exact Set.subset_inter (Set.subset_inter hA hB) (externalNeighborSet_compVerts_subset G A B c)

end OutsideComponents

/-! ### 2. Equivalence Relation on `(A ∪ B)ᶜ` (`prop:equivalence-relation`) -/

section EquivalenceRelation

/-- Two components `c₁, c₂ : CompOutside G A B` are adjacent in the component-intersection graph
if their external neighborhoods intersect. -/
def compAdj {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (c₁ c₂ : CompOutside G A B) : Prop :=
  (G.externalNeighborSet (compVerts G A B c₁) ∩
    G.externalNeighborSet (compVerts G A B c₂)).Nonempty

/-- Definitional equality for `compAdj`. -/
lemma compAdj_def {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (c₁ c₂ : CompOutside G A B) :
    compAdj G A B c₁ c₂ =
      (G.externalNeighborSet (compVerts G A B c₁) ∩
        G.externalNeighborSet (compVerts G A B c₂)).Nonempty := by
  rfl

/-- Characterization of `compAdj`. -/
@[simp]
theorem compAdj_iff {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {c₁ c₂ : CompOutside G A B} :
    compAdj G A B c₁ c₂ ↔
      (G.externalNeighborSet (compVerts G A B c₁) ∩
        G.externalNeighborSet (compVerts G A B c₂)).Nonempty := by
  rfl

/-- Symmetry of `compAdj`. -/
theorem compAdj_symm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    Std.Symm (compAdj G A B) where
  symm c₁ c₂ h := by
    rw [compAdj_iff, Set.inter_comm] at h
    exact h

private lemma reflTransGen_compAdj_symm {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {c₁ c₂ : CompOutside G A B} (h : Relation.ReflTransGen (compAdj G A B) c₁ c₂) :
    Relation.ReflTransGen (compAdj G A B) c₂ c₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact (Relation.ReflTransGen.single ((compAdj_symm G A B).symm _ _ hbc)).trans ih

/-- Equivalence relation `equivAB` on `(A ∪ B)ᶜ`: `u` and `v` belong to `(A ∪ B)ᶜ`, and either
`u = v` or they belong to closed neighborhoods of components linked by a `compAdj`-chain. -/
def equivAB {V : Type*} (G : SimpleGraph V) (A B : Set V) (u v : V) : Prop :=
  u ∈ (A ∪ B)ᶜ ∧ v ∈ (A ∪ B)ᶜ ∧
    (u = v ∨ ∃ c₁ c₂ : CompOutside G A B,
      u ∈ G.setClosedNeighborSet (compVerts G A B c₁) ∧
      v ∈ G.setClosedNeighborSet (compVerts G A B c₂) ∧
      Relation.ReflTransGen (compAdj G A B) c₁ c₂)

/-- Definitional equality for `equivAB`. -/
lemma equivAB_def {V : Type*} (G : SimpleGraph V) (A B : Set V) (u v : V) :
    equivAB G A B u v =
      (u ∈ (A ∪ B)ᶜ ∧ v ∈ (A ∪ B)ᶜ ∧
        (u = v ∨ ∃ c₁ c₂ : CompOutside G A B,
          u ∈ G.setClosedNeighborSet (compVerts G A B c₁) ∧
          v ∈ G.setClosedNeighborSet (compVerts G A B c₂) ∧
          Relation.ReflTransGen (compAdj G A B) c₁ c₂)) := by
  rfl

/-- Characterization of `equivAB`. -/
theorem equivAB_iff {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : V} :
    equivAB G A B u v ↔
      u ∈ (A ∪ B)ᶜ ∧ v ∈ (A ∪ B)ᶜ ∧
        (u = v ∨ ∃ c₁ c₂ : CompOutside G A B,
          u ∈ G.setClosedNeighborSet (compVerts G A B c₁) ∧
          v ∈ G.setClosedNeighborSet (compVerts G A B c₂) ∧
          Relation.ReflTransGen (compAdj G A B) c₁ c₂) := by
  rfl

private lemma exists_chain_of_reflTransGen_compAdj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {c₁ c₂ : CompOutside G A B} (h : Relation.ReflTransGen (compAdj G A B) c₁ c₂) :
    ∃ L : List (CompOutside G A B),
      L.IsChain (compAdj G A B) ∧ L.head? = some c₁ ∧ L.getLast? = some c₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[c₂], List.isChain_singleton _, rfl, rfl⟩
  | @head a d had _ ih =>
    obtain ⟨L, hLchain, hLhead, hLlast⟩ := ih
    refine ⟨a :: L, hLchain.cons (fun y hy ↦ ?_), rfl, ?_⟩
    · rw [hLhead, Option.mem_some_iff] at hy
      subst hy
      exact had
    · cases L with
      | nil => simp at hLhead
      | cons b t => simpa using hLlast

private lemma reflTransGen_of_mem_isChain_compAdj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {L : List (CompOutside G A B)} (hL : L.IsChain (compAdj G A B))
    {c₁ c₂ : CompOutside G A B} (hc₁ : c₁ ∈ L) (hc₂ : c₂ ∈ L) :
    Relation.ReflTransGen (compAdj G A B) c₁ c₂ := by
  have hhead : ∀ (hne : L ≠ []) {x : CompOutside G A B}, x ∈ L →
      Relation.ReflTransGen (compAdj G A B) (L.head hne) x := by
    intro hne x hx
    exact List.IsChain.induction (fun y ↦ Relation.ReflTransGen (compAdj G A B) (L.head hne) y)
      L hL (fun _ _ had hpx ↦ hpx.tail had) (fun _ ↦ Relation.ReflTransGen.refl) x hx
  have hne : L ≠ [] := List.ne_nil_of_mem hc₁
  exact (reflTransGen_compAdj_symm (hhead hne hc₁)).trans (hhead hne hc₂)

/-- Intersecting-sequence characterization of `equivAB`: `u` and `v` are `≡_{AB}`-equivalent iff
`u, v ∈ (A ∪ B)ᶜ` and either `u = v` or `u` and `v` belong to the closed neighborhoods of some
components in a finite intersecting sequence `L` (`L.IsChain (compAdj G A B)`). -/
theorem equivAB_iff_intersecting_sequence {V : Type*} (G : SimpleGraph V)
    (A B : Set V) (u v : V) :
    equivAB G A B u v ↔
      u ∈ (A ∪ B)ᶜ ∧ v ∈ (A ∪ B)ᶜ ∧
        (u = v ∨ ∃ L : List (CompOutside G A B),
          L.IsChain (compAdj G A B) ∧
          (∃ c₁ ∈ L, u ∈ G.setClosedNeighborSet (compVerts G A B c₁)) ∧
          (∃ c₂ ∈ L, v ∈ G.setClosedNeighborSet (compVerts G A B c₂))) := by
  rw [equivAB_iff]
  constructor
  · rintro ⟨hu, hv, rfl | ⟨c₁, c₂, hu₁, hv₂, hrt⟩⟩
    · exact ⟨hu, hv, Or.inl rfl⟩
    · obtain ⟨L, hLchain, hLhead, hLlast⟩ := exists_chain_of_reflTransGen_compAdj hrt
      refine ⟨hu, hv, Or.inr ⟨L, hLchain, ?_, ?_⟩⟩
      · exact ⟨c₁, List.mem_of_head? hLhead, hu₁⟩
      · exact ⟨c₂, List.mem_of_getLast? hLlast, hv₂⟩
  · rintro ⟨hu, hv, rfl | ⟨L, hLchain, ⟨c₁, hc₁, hu₁⟩, ⟨c₂, hc₂, hv₂⟩⟩⟩
    · exact ⟨hu, hv, Or.inl rfl⟩
    · exact ⟨hu, hv, Or.inr ⟨c₁, c₂, hu₁, hv₂,
        reflTransGen_of_mem_isChain_compAdj hLchain hc₁ hc₂⟩⟩

/-- Reflexivity of `equivAB` on `(A ∪ B)ᶜ`. -/
theorem equivAB_refl {V : Type*} {G : SimpleGraph V} {A B : Set V} {u : V}
    (hu : u ∈ (A ∪ B)ᶜ) : equivAB G A B u u :=
  ⟨hu, hu, Or.inl rfl⟩

/-- Symmetry of `equivAB`. -/
theorem equivAB_symm {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : V}
    (h : equivAB G A B u v) : equivAB G A B v u := by
  rcases h with ⟨hu, hv, rfl | ⟨c₁, c₂, hu₁, hv₂, hrt⟩⟩
  · exact ⟨hv, hu, Or.inl rfl⟩
  · exact ⟨hv, hu, Or.inr ⟨c₂, c₁, hv₂, hu₁, reflTransGen_compAdj_symm hrt⟩⟩

/-- Transitivity of `equivAB`. -/
theorem equivAB_trans {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v w : V}
    (huv : equivAB G A B u v) (hvw : equivAB G A B v w) : equivAB G A B u w := by
  rcases huv with ⟨hu, hv, rfl | ⟨c₁, c₂, hu₁, hv₂, hrt₁⟩⟩
  · exact hvw
  · rcases hvw with ⟨-, hw, rfl | ⟨c₃, c₄, hv₃, hw₄, hrt₂⟩⟩
    · exact ⟨hu, hw, Or.inr ⟨c₁, c₂, hu₁, hv₂, hrt₁⟩⟩
    · refine ⟨hu, hw, Or.inr ⟨c₁, c₄, hu₁, hw₄, ?_⟩⟩
      rw [SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet] at hv₂ hv₃
      by_cases hvO : v ∈ outsideSet G A B
      · have hv_notN : ∀ c, v ∉ G.externalNeighborSet (compVerts G A B c) := fun c hc ↦
          Set.disjoint_left.mp (disjoint_externalNeighborSet_outsideSet G A B)
            (externalNeighborSet_compVerts_subset G A B c hc) hvO
        have hvC₂ : v ∈ compVerts G A B c₂ := hv₂.elim id fun h ↦ (hv_notN c₂ h).elim
        have hvC₃ : v ∈ compVerts G A B c₃ := hv₃.elim id fun h ↦ (hv_notN c₃ h).elim
        have hc_eq : c₂ = c₃ := compVerts_eq_of_mem_both hvC₂ hvC₃
        exact hrt₁.trans (hc_eq ▸ hrt₂)
      · have hv_notC : ∀ c, v ∉ compVerts G A B c := fun c hc ↦ hvO hc.1
        have hvN₂ : v ∈ G.externalNeighborSet (compVerts G A B c₂) :=
          hv₂.elim (fun h ↦ (hv_notC c₂ h).elim) id
        have hvN₃ : v ∈ G.externalNeighborSet (compVerts G A B c₃) :=
          hv₃.elim (fun h ↦ (hv_notC c₃ h).elim) id
        have hadj : compAdj G A B c₂ c₃ := ⟨v, hvN₂, hvN₃⟩
        exact hrt₁.trans ((Relation.ReflTransGen.single hadj).trans hrt₂)

/-- `equivAB` is an equivalence relation on `↑((A ∪ B)ᶜ)`. -/
theorem prop_equivalence_relation {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    Equivalence (fun u v : ↑((A ∪ B)ᶜ) ↦ equivAB G A B u.1 v.1) where
  refl u := equivAB_refl u.2
  symm h := equivAB_symm h
  trans h₁ h₂ := equivAB_trans h₁ h₂

/-- The `Setoid` on `↑((A ∪ B)ᶜ)` induced by `equivAB G A B`. -/
def equivABSetoid {V : Type*} (G : SimpleGraph V) (A B : Set V) : Setoid ↑((A ∪ B)ᶜ) where
  r u v := equivAB G A B u.1 v.1
  iseqv := prop_equivalence_relation G A B

/-- Setoid relation characterization for `equivABSetoid`. -/
@[simp]
theorem equivABSetoid_r {V : Type*} (G : SimpleGraph V) (A B : Set V) (u v : ↑((A ∪ B)ᶜ)) :
    (equivABSetoid G A B).r u v ↔ equivAB G A B u.1 v.1 :=
  Iff.rfl

/-- Quotient equality characterization for `equivABSetoid`. -/
theorem equivABQuot_mk_eq_iff {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (u v : ↑((A ∪ B)ᶜ)) :
    Quotient.mk (equivABSetoid G A B) u = Quotient.mk (equivABSetoid G A B) v ↔
      equivAB G A B u.1 v.1 :=
  Quotient.eq (r := equivABSetoid G A B)

/-- The `equivAB`-equivalence class of `u` inside `(A ∪ B)ᶜ`. -/
def equivABClass {V : Type*} (G : SimpleGraph V) (A B : Set V) (u : V) : Set V :=
  {v | equivAB G A B u v}

/-- Definitional equality for `equivABClass`. -/
lemma equivABClass_def {V : Type*} (G : SimpleGraph V) (A B : Set V) (u : V) :
    equivABClass G A B u = {v | equivAB G A B u v} := by
  rfl

/-- Membership characterization for `equivABClass`. -/
@[simp]
theorem mem_equivABClass_iff {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : V} :
    v ∈ equivABClass G A B u ↔ equivAB G A B u v := by
  rfl

/-- Every equivalence class `equivABClass G A B u` is contained in `(A ∪ B)ᶜ`. -/
theorem equivABClass_subset_compl {V : Type*} (G : SimpleGraph V) (A B : Set V) (u : V) :
    equivABClass G A B u ⊆ (A ∪ B)ᶜ :=
  fun _ h ↦ h.2.1

/-- Every vertex `u ∈ (A ∪ B)ᶜ` belongs to its own equivalence class. -/
theorem self_mem_equivABClass {V : Type*} {G : SimpleGraph V} {A B : Set V} {u : V}
    (hu : u ∈ (A ∪ B)ᶜ) : u ∈ equivABClass G A B u :=
  equivAB_refl hu

/-- Equivalent vertices have identical equivalence classes. -/
theorem equivABClass_eq_of_equivAB {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : V}
    (h : equivAB G A B u v) : equivABClass G A B u = equivABClass G A B v := by
  ext w
  exact ⟨fun huw ↦ equivAB_trans (equivAB_symm h) huw, fun hvw ↦ equivAB_trans h hvw⟩

/-- Vertices in `(A ∪ B)ᶜ` whose closed neighborhood lies in `G.setClosedNeighborSet (A ∪ B)`
have singleton equivalence class `{v}`. -/
theorem equivABClass_eq_singleton_of_closedNeighborSet_subset {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {v : V} (hv : v ∈ (A ∪ B)ᶜ)
    (hsub : G.closedNeighborSet v ⊆ G.setClosedNeighborSet (A ∪ B)) :
    equivABClass G A B v = {v} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (self_mem_equivABClass hv))
  intro w hw
  rcases hw with ⟨-, -, rfl | ⟨c₁, -, hv₁, -, -⟩⟩
  · rfl
  · rw [SimpleGraph.mem_setClosedNeighborSet] at hv₁
    rcases hv₁ with hvO | ⟨u, huO, huv⟩
    · exact (hvO.1 (hsub (G.self_mem_closedNeighborSet v))).elim
    · have hu_cn : u ∈ G.closedNeighborSet v :=
        (G.mem_closedNeighborSet v u).mpr (Or.inr huv.symm)
      exact (huO.1 (hsub hu_cn)).elim

/-- When `(A ∪ B)ᶜ = G.externalNeighborSet (A ∪ B)`, every vertex `v ∈ (A ∪ B)ᶜ` has singleton
equivalence class `{v}`. -/
theorem equivABClass_eq_singleton_of_compl_eq_externalNeighborSet {V : Type*}
    {G : SimpleGraph V} {A B : Set V} (hcov : (A ∪ B)ᶜ = G.externalNeighborSet (A ∪ B))
    {v : V} (hv : v ∈ (A ∪ B)ᶜ) :
    equivABClass G A B v = {v} := by
  refine equivABClass_eq_singleton_of_closedNeighborSet_subset hv fun w hw ↦ ?_
  by_cases hwAB : w ∈ A ∪ B
  · exact (SimpleGraph.mem_setClosedNeighborSet G (A ∪ B) w).mpr (Or.inl hwAB)
  · rw [SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet]
    exact Or.inr (hcov ▸ hwAB)

end EquivalenceRelation

/-! ### 3. Half-Space Consistency and Self-Conflict (`lem:equivalence-relation`,
`prop:self-conflict`) -/

section SelfConflict

private lemma externalNeighborSet_nonempty_of_walk {V : Type*} {G : SimpleGraph V}
    {S : Set V} {x y : V} (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    (G.externalNeighborSet S).Nonempty := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x u y hxu p ih =>
    by_cases hu : u ∈ S
    · exact ih hu hy
    · exact ⟨u, (SimpleGraph.mem_externalNeighborSet_iff G).mpr ⟨hu, x, hx, hxu⟩⟩

private lemma externalNeighborSet_compVerts_nonempty {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hlink : IsLinked G A B) (c : CompOutside G A B) :
    (G.externalNeighborSet (compVerts G A B c)).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := compVerts_nonempty G A B c
  obtain ⟨a₀, ha₀A, -, -, -⟩ := (isLinked_iff).mp hlink
  have ha₀_not : a₀ ∉ compVerts G A B c := fun h ↦
    compVerts_subset_compl G A B c h (Or.inl ha₀A)
  obtain ⟨p⟩ := hG.preconnected v₀ a₀
  exact externalNeighborSet_nonempty_of_walk p hv₀ ha₀_not

/-- If `(X, Y)` bipartitions `(A ∪ B)ᶜ` without `G.monophonicHull (A ∪ X)` meeting `Y` or
`G.monophonicHull (B ∪ Y)` meeting `X`, then every `equivABClass` lies entirely in `X` or
entirely in `Y`. -/
theorem lem_equivalence_relation {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    {X Y : Set V} (hXYdisj : Disjoint X Y) (hXY : X ∪ Y = (A ∪ B)ᶜ)
    (hHX : Disjoint (G.monophonicHull (A ∪ X)) Y)
    (hHY : Disjoint (G.monophonicHull (B ∪ Y)) X)
    {v : V} (hv : v ∈ (A ∪ B)ᶜ) :
    equivABClass G A B v ⊆ X ∨ equivABClass G A B v ⊆ Y := by
  have hcomp : ∀ c : CompOutside G A B,
      G.setClosedNeighborSet (compVerts G A B c) ⊆ X ∨
        G.setClosedNeighborSet (compVerts G A B c) ⊆ Y := by
    intro c
    obtain ⟨v₀, hv₀⟩ := compVerts_nonempty G A B c
    obtain ⟨u, huN⟩ := externalNeighborSet_compVerts_nonempty hG hlink c
    have huAB := lem_connected_components hG hdisj hlink hsat c hv₀ huN
    have huXY : u ∈ X ∪ Y := hXY ▸ huAB.2.1
    have hv₀XY : v₀ ∈ X ∪ Y := hXY ▸ compVerts_subset_compl G A B c hv₀
    rcases hv₀XY with hv₀X | hv₀Y
    · have hu_hull : u ∈ G.monophonicHull (A ∪ X) :=
        G.monophonicHull_mono (Set.insert_subset_iff.mpr ⟨Or.inr hv₀X, Set.subset_union_left⟩)
          huAB.1.1
      have huX : u ∈ X := huXY.elim id fun huY ↦
        (Set.disjoint_left.mp hHX hu_hull huY).elim
      left
      rw [SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet]
      refine Set.union_subset (fun w hw ↦ ?_) (fun z hz ↦ ?_)
      · have hwXY : w ∈ X ∪ Y := hXY ▸ compVerts_subset_compl G A B c hw
        refine hwXY.elim id fun hwY ↦ ?_
        have hu_w := lem_connected_components hG hdisj hlink hsat c hw huN
        have hu_hullB : u ∈ G.monophonicHull (B ∪ Y) :=
          G.monophonicHull_mono (Set.insert_subset_iff.mpr ⟨Or.inr hwY, Set.subset_union_left⟩)
            hu_w.1.2
        exact (Set.disjoint_left.mp hHY hu_hullB huX).elim
      · have hzAB := lem_connected_components hG hdisj hlink hsat c hv₀ hz
        have hzXY : z ∈ X ∪ Y := hXY ▸ hzAB.2.1
        have hz_hull : z ∈ G.monophonicHull (A ∪ X) :=
          G.monophonicHull_mono (Set.insert_subset_iff.mpr ⟨Or.inr hv₀X, Set.subset_union_left⟩)
            hzAB.1.1
        exact hzXY.elim id fun hzY ↦ (Set.disjoint_left.mp hHX hz_hull hzY).elim
    · have hu_hull : u ∈ G.monophonicHull (B ∪ Y) :=
        G.monophonicHull_mono (Set.insert_subset_iff.mpr ⟨Or.inr hv₀Y, Set.subset_union_left⟩)
          huAB.1.2
      have huY : u ∈ Y := huXY.elim (fun huX ↦ (Set.disjoint_left.mp hHY hu_hull huX).elim) id
      right
      rw [SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet]
      refine Set.union_subset (fun w hw ↦ ?_) (fun z hz ↦ ?_)
      · have hwXY : w ∈ X ∪ Y := hXY ▸ compVerts_subset_compl G A B c hw
        refine hwXY.elim (fun hwX ↦ ?_) id
        have hu_w := lem_connected_components hG hdisj hlink hsat c hw huN
        have hu_hullA : u ∈ G.monophonicHull (A ∪ X) :=
          G.monophonicHull_mono (Set.insert_subset_iff.mpr ⟨Or.inr hwX, Set.subset_union_left⟩)
            hu_w.1.1
        exact (Set.disjoint_left.mp hHX hu_hullA huY).elim
      · have hzAB := lem_connected_components hG hdisj hlink hsat c hv₀ hz
        have hzXY : z ∈ X ∪ Y := hXY ▸ hzAB.2.1
        have hz_hull : z ∈ G.monophonicHull (B ∪ Y) :=
          G.monophonicHull_mono (Set.insert_subset_iff.mpr ⟨Or.inr hv₀Y, Set.subset_union_left⟩)
            hzAB.1.2
        exact hzXY.elim (fun hzX ↦ (Set.disjoint_left.mp hHY hz_hull hzX).elim) id
  have hchain : ∀ {c₁ c₂ : CompOutside G A B},
      Relation.ReflTransGen (compAdj G A B) c₁ c₂ →
      (G.setClosedNeighborSet (compVerts G A B c₁) ⊆ X →
        G.setClosedNeighborSet (compVerts G A B c₂) ⊆ X) ∧
      (G.setClosedNeighborSet (compVerts G A B c₁) ⊆ Y →
        G.setClosedNeighborSet (compVerts G A B c₂) ⊆ Y) := by
    intro c₁ c₂ hrt
    induction hrt with
    | refl => exact ⟨id, id⟩
    | @tail b d _ hbd ih =>
      obtain ⟨w, hw₁, hw₂⟩ := hbd
      have hw₁' : w ∈ G.setClosedNeighborSet (compVerts G A B b) := by
        rw [SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet]
        exact Or.inr hw₁
      have hw₂' : w ∈ G.setClosedNeighborSet (compVerts G A B d) := by
        rw [SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet]
        exact Or.inr hw₂
      refine ⟨fun hc₁ ↦ ?_, fun hc₁ ↦ ?_⟩
      · have hwX : w ∈ X := ih.1 hc₁ hw₁'
        exact (hcomp d).elim id fun hdY ↦ (Set.disjoint_left.mp hXYdisj hwX (hdY hw₂')).elim
      · have hwY : w ∈ Y := ih.2 hc₁ hw₁'
        exact (hcomp d).elim (fun hdX ↦ (Set.disjoint_left.mp hXYdisj (hdX hw₂') hwY).elim) id
  have hvXY : v ∈ X ∪ Y := hXY ▸ hv
  rcases hvXY with hvX | hvY
  · left
    intro w hw
    rcases hw with ⟨-, -, rfl | ⟨c₁, c₂, hv₁, hw₂, hrt⟩⟩
    · exact hvX
    · have hc₁X : G.setClosedNeighborSet (compVerts G A B c₁) ⊆ X :=
        (hcomp c₁).elim id fun hc₁Y ↦
          (Set.disjoint_left.mp hXYdisj hvX (hc₁Y hv₁)).elim
      exact (hchain hrt).1 hc₁X hw₂
  · right
    intro w hw
    rcases hw with ⟨-, -, rfl | ⟨c₁, c₂, hv₁, hw₂, hrt⟩⟩
    · exact hvY
    · have hc₁Y : G.setClosedNeighborSet (compVerts G A B c₁) ⊆ Y :=
        (hcomp c₁).elim (fun hc₁X ↦ (Set.disjoint_left.mp hXYdisj (hc₁X hv₁) hvY).elim) id
      exact (hchain hrt).2 hc₁Y hw₂

private lemma halfSpace_bipartition_data {V : Type*} {G : SimpleGraph V} {A B H : Set V}
    (hH1 : G.IsMonophonicConvex H) (hH2 : G.IsMonophonicConvex Hᶜ)
    (hAH : A ⊆ H) (hBH : B ⊆ Hᶜ) :
    Disjoint (H \ A) (Hᶜ \ B) ∧
      (H \ A) ∪ (Hᶜ \ B) = (A ∪ B)ᶜ ∧
      Disjoint (G.monophonicHull (A ∪ (H \ A))) (Hᶜ \ B) ∧
      Disjoint (G.monophonicHull (B ∪ (Hᶜ \ B))) (H \ A) := by
  have hdisjXY : Disjoint (H \ A) (Hᶜ \ B) :=
    disjoint_compl_right.mono Set.sdiff_subset Set.sdiff_subset
  have hXY : (H \ A) ∪ (Hᶜ \ B) = (A ∪ B)ᶜ := by
    ext w
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, not_or]
    constructor
    · rintro (⟨hwH, hwA⟩ | ⟨hwHc, hwB⟩)
      · exact ⟨hwA, fun hwB ↦ hBH hwB hwH⟩
      · exact ⟨fun hwA ↦ hwHc (hAH hwA), hwB⟩
    · rintro ⟨hwA, hwB⟩
      by_cases hwH : w ∈ H
      · exact Or.inl ⟨hwH, hwA⟩
      · exact Or.inr ⟨hwH, hwB⟩
  have hAX : A ∪ (H \ A) = H := Set.union_sdiff_cancel hAH
  have hBY : B ∪ (Hᶜ \ B) = Hᶜ := Set.union_sdiff_cancel hBH
  refine ⟨hdisjXY, hXY, ?_, ?_⟩
  · rw [hAX, G.monophonicHull_eq_self hH1]
    exact disjoint_compl_right.mono_right Set.sdiff_subset
  · rw [hBY, G.monophonicHull_eq_self hH2]
    exact disjoint_compl_left.mono_right Set.sdiff_subset

/-- If a minimal forbidden pair `{u, v} ∈ mfs G A B` lies in a single `equivAB`-equivalence class,
then `A` and `B` are not monophonic half-space separable in `G`. -/
theorem prop_self_conflict {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    {u v : V} (hu : u ∈ (A ∪ B)ᶜ) (_hv : v ∈ (A ∪ B)ᶜ)
    (hmfs : ({u, v} : Set V) ∈ mfs G A B) (heq : equivAB G A B u v) :
    ¬ G.AreMonophonicHalfSpaceSeparable A B := by
  intro hsep
  rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff] at hsep
  obtain ⟨H, hH1, hH2, hAH, hBH⟩ := hsep
  have hH : G.IsMonophonicHalfSpace H := (SimpleGraph.isMonophonicHalfSpace_iff G).mpr ⟨hH1, hH2⟩
  obtain ⟨hXYdisj, hXY, hHX, hHY⟩ := halfSpace_bipartition_data hH1 hH2 hAH hBH
  have hsplit := mfs_not_subset_halfSpace hH hAH hBH hmfs
  rcases lem_equivalence_relation hG hdisj hlink hsat hXYdisj hXY hHX hHY hu with hX | hY
  · refine hsplit.1 fun w hw ↦ ?_
    rcases hw with rfl | rfl
    · exact (hX (self_mem_equivABClass hu)).1
    · exact (hX heq).1
  · refine hsplit.2 fun w hw ↦ ?_
    rcases hw with rfl | rfl
    · exact (hY (self_mem_equivABClass hu)).1
    · exact (hY heq).1

end SelfConflict

/-! ### 4. Quotient Conflict Graph `G_{AB}` and Singleton Remark -/

section QuotientConflictGraph

/-- Vertex type of the equivalence-class quotient conflict graph `G_{AB}`. -/
abbrev EquivABQuot {V : Type*} (G : SimpleGraph V) (A B : Set V) :=
  Quotient (equivABSetoid G A B)

/-- The quotient conflict graph `equivGraph G A B` (`G_{AB}`) on `EquivABQuot G A B`: two distinct
equivalence classes are adjacent iff they contain representatives `u, v ∈ (A ∪ B)ᶜ` with
`{u, v} ∈ mfs G A B`. -/
def equivGraph {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    SimpleGraph (EquivABQuot G A B) where
  Adj x y := x ≠ y ∧
    ∃ u v : ↑((A ∪ B)ᶜ),
      Quotient.mk (equivABSetoid G A B) u = x ∧
      Quotient.mk (equivABSetoid G A B) v = y ∧
      ({u.1, v.1} : Set V) ∈ mfs G A B
  symm := ⟨fun _ _ ↦ by
    rintro ⟨hne, u, v, rfl, rfl, hmfs⟩
    refine ⟨hne.symm, v, u, rfl, rfl, ?_⟩
    rwa [Set.pair_comm]⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional equality for `equivGraph`. -/
lemma equivGraph_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    (equivGraph G A B).Adj = fun x y ↦ x ≠ y ∧
      ∃ u v : ↑((A ∪ B)ᶜ),
        Quotient.mk (equivABSetoid G A B) u = x ∧
        Quotient.mk (equivABSetoid G A B) v = y ∧
        ({u.1, v.1} : Set V) ∈ mfs G A B := by
  rfl

/-- Adjacency characterization for `equivGraph`. -/
@[simp]
theorem equivGraph_adj {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (x y : EquivABQuot G A B) :
    (equivGraph G A B).Adj x y ↔
      x ≠ y ∧ ∃ u v : ↑((A ∪ B)ᶜ),
        Quotient.mk (equivABSetoid G A B) u = x ∧
        Quotient.mk (equivABSetoid G A B) v = y ∧
        ({u.1, v.1} : Set V) ∈ mfs G A B :=
  Iff.rfl

/-- Adjacency characterization on quotient representatives in `equivGraph`. -/
theorem equivGraph_adj_mk_iff {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (u v : ↑((A ∪ B)ᶜ)) :
    (equivGraph G A B).Adj (Quotient.mk (equivABSetoid G A B) u)
        (Quotient.mk (equivABSetoid G A B) v) ↔
      ¬ equivAB G A B u.1 v.1 ∧
        ∃ u' v' : ↑((A ∪ B)ᶜ),
          equivAB G A B u.1 u'.1 ∧ equivAB G A B v.1 v'.1 ∧
          ({u'.1, v'.1} : Set V) ∈ mfs G A B := by
  rw [equivGraph_adj, ne_eq, equivABQuot_mk_eq_iff]
  constructor
  · rintro ⟨hne, u', v', hu', hv', hmfs⟩
    refine ⟨hne, u', v', ?_, ?_, hmfs⟩
    · exact equivAB_symm ((equivABQuot_mk_eq_iff G A B u' u).mp hu')
    · exact equivAB_symm ((equivABQuot_mk_eq_iff G A B v' v).mp hv')
  · rintro ⟨hne, u', v', hu', hv', hmfs⟩
    refine ⟨hne, u', v', ?_, ?_, hmfs⟩
    · exact (equivABQuot_mk_eq_iff G A B u' u).mpr (equivAB_symm hu')
    · exact (equivABQuot_mk_eq_iff G A B v' v).mpr (equivAB_symm hv')

private lemma eq_of_equivAB_of_compl_eq {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hcov : (A ∪ B)ᶜ = G.externalNeighborSet (A ∪ B)) {u v : V}
    (huv : equivAB G A B u v) : u = v := by
  have hv := equivABClass_eq_singleton_of_compl_eq_externalNeighborSet hcov huv.1
  have hw : v ∈ ({u} : Set V) := hv ▸ huv
  exact (Set.mem_singleton_iff.mp hw).symm

/-- When `(A ∪ B)ᶜ = G.externalNeighborSet (A ∪ B)`, `equivGraph G A B` is canonically
isomorphic to `(G.induce (G.externalNeighborSet (A ∪ B)))ᶜ`. -/
def equivGraphIsoComplInduceOfComplEq {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hcov : (A ∪ B)ᶜ = G.externalNeighborSet (A ∪ B)) :
    equivGraph G A B ≃g (G.induce (G.externalNeighborSet (A ∪ B)))ᶜ where
  toFun := Quotient.lift
    (fun u : ↑((A ∪ B)ᶜ) ↦ (⟨u.1, hcov ▸ u.2⟩ : ↑(G.externalNeighborSet (A ∪ B))))
    (fun u v huv ↦ Subtype.ext (eq_of_equivAB_of_compl_eq hcov
      ((equivABSetoid_r G A B u v).mp huv)))
  invFun u := Quotient.mk (equivABSetoid G A B) ⟨u.1, hcov.symm ▸ u.2⟩
  left_inv x := by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    rfl
  right_inv u := by
    ext
    rfl
  map_rel_iff' {x y} := by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    rw [equivGraph_adj_mk_iff, SimpleGraph.compl_adj]
    have huN : u.1 ∈ G.externalNeighborSet (A ∪ B) := hcov ▸ u.2
    have hvN : v.1 ∈ G.externalNeighborSet (A ∪ B) := hcov ▸ v.2
    constructor
    · rintro ⟨hne, hnadj⟩
      have huv : u.1 ≠ v.1 := fun heq ↦ hne (Subtype.ext heq)
      have hncli : ¬ G.IsClique (G.monophonicHull {u.1, v.1} ∩ G.externalNeighborSet (A ∪ B)) :=
        fun hcli ↦ hnadj (hcli ⟨G.subset_monophonicHull _ (Set.mem_insert u.1 {v.1}), huN⟩
          ⟨G.subset_monophonicHull _ (Set.mem_insert_of_mem u.1 rfl), hvN⟩ huv)
      refine ⟨fun heq ↦ huv (eq_of_equivAB_of_compl_eq hcov heq),
        u, v, equivAB_refl u.2, equivAB_refl v.2, ?_⟩
      exact (pair_mem_mfs_iff hG hdisj hlink hsat u.2 v.2).mpr ⟨huv, hncli⟩
    · rintro ⟨hne, u', v', hu', hv', hmfs⟩
      have hu_eq : u.1 = u'.1 := eq_of_equivAB_of_compl_eq hcov hu'
      have hv_eq : v.1 = v'.1 := eq_of_equivAB_of_compl_eq hcov hv'
      rw [← hu_eq, ← hv_eq] at hmfs
      obtain ⟨huv, hncli⟩ := (pair_mem_mfs_iff hG hdisj hlink hsat u.2 v.2).mp hmfs
      refine ⟨fun heq ↦ hne (Subtype.ext_iff.mp heq ▸ equivAB_refl u.2), fun hadj ↦ hncli ?_⟩
      have hcli : G.IsClique ({u.1, v.1} : Set V) := fun a ha b hb hab ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hab rfl).elim
      rw [G.monophonicHull_eq_self hcli.isMonophonicConvex]
      exact hcli.subset Set.inter_subset_left

end QuotientConflictGraph

/-! ### 5. Equivalence-Class Union Convexity and Linked Separability (`lem:convex-clique-2`,
`thm:linked-separability`) -/

section LinkedSeparability

private lemma mem_outsideSet_of_compl_not_external {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {x : V} (hxC : x ∈ (A ∪ B)ᶜ) (hxN : x ∉ G.externalNeighborSet (A ∪ B)) :
    x ∈ outsideSet G A B := by
  rw [compl_union_eq_externalNeighborSet_union_outsideSet] at hxC
  exact hxC.elim (fun h ↦ (hxN h).elim) id

private lemma isMonophonicConvex_union_classUnion_aux {V : Type*} {G : SimpleGraph V}
    {A B C U : Set V} (hCsub : C ⊆ A ∪ B)
    (hUsub : U ⊆ (A ∪ B)ᶜ) (hUclosed : ∀ u ∈ U, equivABClass G A B u ⊆ U)
    (hKcli : G.IsClique (G.innerFrontier C Cᶜ ∪ (U ∩ G.externalNeighborSet (A ∪ B)))) :
    G.IsMonophonicConvex (C ∪ U) := by
  let S : Set V := C ∪ U
  let K : Set V := G.innerFrontier C Cᶜ ∪ (G.externalNeighborSet (A ∪ B) ∩ S)
  have hN_inter : G.externalNeighborSet (A ∪ B) ∩ S = U ∩ G.externalNeighborSet (A ∪ B) := by
    ext w
    simp only [S, Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hwN, hwC | hwU⟩
      · exact (hwN.1 (hCsub hwC)).elim
      · exact ⟨hwU, hwN⟩
    · rintro ⟨hwU, hwN⟩
      exact ⟨hwN, Or.inr hwU⟩
  have hKcli' : G.IsClique K := by
    simpa only [K, hN_inter] using hKcli
  have hKC : K ⊆ S := Set.union_subset
    ((G.innerFrontier_subset_left C Cᶜ).trans Set.subset_union_left) Set.inter_subset_right
  have hSK : (S \ K) ∪ K = S := Set.sdiff_union_of_subset hKC
  change G.IsMonophonicConvex S
  rw [← hSK]
  refine hKcli'.isMonophonicConvex_union_of_isAntiCompleteBetween ?_
  intro x hx y hy hxy
  have hyS : y ∉ S := fun hyS ↦ hy.2 ⟨hyS, hy.1⟩
  rcases hx with ⟨hxC | hxU, hxK⟩
  · have hyC : y ∈ Cᶜ := fun hyC ↦ hyS (Or.inl hyC)
    have hxF : x ∈ G.innerFrontier C Cᶜ :=
      (SimpleGraph.mem_innerFrontier_iff).mpr ⟨hxC, Or.inr ⟨y, hyC, hxy.symm⟩⟩
    exact hxK (Or.inl hxF)
  · have hxN : x ∉ G.externalNeighborSet (A ∪ B) := fun hxN ↦
      hxK (Or.inr ⟨hxN, Or.inr hxU⟩)
    have hxO : x ∈ outsideSet G A B := mem_outsideSet_of_compl_not_external (hUsub hxU) hxN
    let c : CompOutside G A B := (G.induce (outsideSet G A B)).connectedComponentMk ⟨x, hxO⟩
    have hxc : x ∈ compVerts G A B c := ⟨hxO, rfl⟩
    have hyAB : y ∉ A ∪ B := fun hyAB ↦
      hxO ((SimpleGraph.mem_setClosedNeighborSet G (A ∪ B) x).mpr (Or.inr ⟨y, hyAB, hxy.symm⟩))
    have hyClosed : y ∈ G.setClosedNeighborSet (compVerts G A B c) :=
      (SimpleGraph.mem_setClosedNeighborSet G (compVerts G A B c) y).mpr (Or.inr ⟨x, hxc, hxy⟩)
    have hxClosed : x ∈ G.setClosedNeighborSet (compVerts G A B c) :=
      (SimpleGraph.mem_setClosedNeighborSet G (compVerts G A B c) x).mpr (Or.inl hxc)
    have heqv : equivAB G A B x y :=
      ⟨hUsub hxU, hyAB, Or.inr ⟨c, c, hxClosed, hyClosed, Relation.ReflTransGen.refl⟩⟩
    exact hyS (Or.inr (hUclosed x hxU heqv))

/-- When `G.externalNeighborSet (A ∪ B)` is not a clique, for every union `U ⊆ (A ∪ B)ᶜ` of
`equivAB`-classes such that `U ∩ G.externalNeighborSet (A ∪ B)` is a clique, both `A ∪ U` and
`B ∪ U` are monophonically convex in `G`. -/
theorem lem_convex_clique_two {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B)
    (hncli : ¬ G.IsClique (G.externalNeighborSet (A ∪ B)))
    {U : Set V} (hUsub : U ⊆ (A ∪ B)ᶜ)
    (hUclosed : ∀ u ∈ U, equivABClass G A B u ⊆ U)
    (hUcli : G.IsClique (U ∩ G.externalNeighborSet (A ∪ B))) :
    G.IsMonophonicConvex (A ∪ U) ∧ G.IsMonophonicConvex (B ∪ U) := by
  have hcor := cor_central_clique hG hdisj hlink hsat hncli
    (K := U ∩ G.externalNeighborSet (A ∪ B)) Set.inter_subset_right hUcli
  refine ⟨isMonophonicConvex_union_classUnion_aux Set.subset_union_left hUsub hUclosed hcor.1,
    isMonophonicConvex_union_classUnion_aux Set.subset_union_right hUsub hUclosed hcor.2⟩

/-- For connected `G` and disjoint, linked, saturated `(A, B)`, `A` and `B` are monophonic
half-space separable in `G` if and only if no `equivAB`-equivalence class contains a minimal
forbidden pair and `equivGraph G A B` is bipartite. -/
theorem thm_linked_separability {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hlink : IsLinked G A B) (hsat : IsSaturated G A B) :
    G.AreMonophonicHalfSpaceSeparable A B ↔
      (∀ u v : V, u ∈ (A ∪ B)ᶜ → v ∈ (A ∪ B)ᶜ → equivAB G A B u v →
        ({u, v} : Set V) ∉ mfs G A B) ∧
      (equivGraph G A B).IsBipartite := by
  constructor
  · intro hsep
    refine ⟨fun u v hu hv heq hmfs ↦ prop_self_conflict hG hdisj hlink hsat hu hv hmfs heq hsep,
      ?_⟩
    rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff] at hsep
    obtain ⟨H, hH1, hH2, hAH, hBH⟩ := hsep
    have hH : G.IsMonophonicHalfSpace H :=
      (SimpleGraph.isMonophonicHalfSpace_iff G).mpr ⟨hH1, hH2⟩
    obtain ⟨hXYdisj, hXY, hHX, hHY⟩ := halfSpace_bipartition_data hH1 hH2 hAH hBH
    let X : Set V := H \ A
    let Y : Set V := Hᶜ \ B
    let s : Set (EquivABQuot G A B) :=
      {q | ∃ u : ↑((A ∪ B)ᶜ), Quotient.mk (equivABSetoid G A B) u = q ∧ u.1 ∈ X}
    let t : Set (EquivABQuot G A B) :=
      {q | ∃ u : ↑((A ∪ B)ᶜ), Quotient.mk (equivABSetoid G A B) u = q ∧ u.1 ∈ Y}
    have hclass_in : ∀ {w : V} (hw : w ∈ (A ∪ B)ᶜ),
        (w ∈ X → equivABClass G A B w ⊆ X) ∧ (w ∈ Y → equivABClass G A B w ⊆ Y) := by
      intro w hw
      have hsub := lem_equivalence_relation hG hdisj hlink hsat hXYdisj hXY hHX hHY hw
      refine ⟨fun hwX ↦ hsub.elim id fun hY ↦ ?_, fun hwY ↦ hsub.elim (fun hX ↦ ?_) id⟩
      · exact (Set.disjoint_left.mp hXYdisj hwX (hY (self_mem_equivABClass hw))).elim
      · exact (Set.disjoint_left.mp hXYdisj (hX (self_mem_equivABClass hw)) hwY).elim
    refine SimpleGraph.IsBipartiteWith.isBipartite (s := s) (t := t) ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun q ⟨u, huq, huX⟩ ⟨v, hvq, hvY⟩ ↦ ?_
      have heq : equivAB G A B u.1 v.1 :=
        (equivABQuot_mk_eq_iff G A B u v).mp (huq.trans hvq.symm)
      have hvX := (hclass_in u.2).1 huX heq
      exact Set.disjoint_left.mp hXYdisj hvX hvY
    · intro x y hadj
      rw [equivGraph_adj] at hadj
      obtain ⟨-, u, v, rfl, rfl, hmfs⟩ := hadj
      have hsplit := mfs_not_subset_halfSpace hH hAH hBH hmfs
      rcases (hXY.symm ▸ u.2 : u.1 ∈ X ∪ Y) with huX | huY <;>
        rcases (hXY.symm ▸ v.2 : v.1 ∈ X ∪ Y) with hvX | hvY
      · exact (hsplit.1 fun w hw ↦ by
          rcases hw with rfl | rfl <;> [exact huX.1; exact hvX.1]).elim
      · exact Or.inl ⟨⟨u, rfl, huX⟩, ⟨v, rfl, hvY⟩⟩
      · exact Or.inr ⟨⟨u, rfl, huY⟩, ⟨v, rfl, hvX⟩⟩
      · exact (hsplit.2 fun w hw ↦ by
          rcases hw with rfl | rfl <;> [exact huY.1; exact hvY.1]).elim
  · rintro ⟨hnoself, hbip⟩
    by_cases hcli : G.IsClique (G.externalNeighborSet (A ∪ B))
    · exact areMonophonicHalfSpaceSeparable_of_isClique_externalNeighborSet
        hG hdisj hlink hsat hcli
    · obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
      let X : Set V :=
        {v | ∃ hv : v ∈ (A ∪ B)ᶜ, Quotient.mk (equivABSetoid G A B) ⟨v, hv⟩ ∉ t}
      let Y : Set V :=
        {v | ∃ hv : v ∈ (A ∪ B)ᶜ, Quotient.mk (equivABSetoid G A B) ⟨v, hv⟩ ∈ t}
      have hXsub : X ⊆ (A ∪ B)ᶜ := fun _ ⟨hv, _⟩ ↦ hv
      have hYsub : Y ⊆ (A ∪ B)ᶜ := fun _ ⟨hv, _⟩ ↦ hv
      have hXclosed : ∀ u ∈ X, equivABClass G A B u ⊆ X := by
        intro u ⟨hu, hut⟩ w heq
        have hw : w ∈ (A ∪ B)ᶜ := heq.2.1
        refine ⟨hw, fun hwt ↦ hut ?_⟩
        rw [(equivABQuot_mk_eq_iff G A B ⟨u, hu⟩ ⟨w, hw⟩).mpr heq]
        exact hwt
      have hYclosed : ∀ u ∈ Y, equivABClass G A B u ⊆ Y := by
        intro u ⟨hu, hut⟩ w heq
        have hw : w ∈ (A ∪ B)ᶜ := heq.2.1
        refine ⟨hw, ?_⟩
        rw [← (equivABQuot_mk_eq_iff G A B ⟨u, hu⟩ ⟨w, hw⟩).mpr heq]
        exact hut
      have hXcli : G.IsClique (X ∩ G.externalNeighborSet (A ∪ B)) := by
        intro u ⟨⟨hu, hut⟩, huN⟩ v ⟨⟨hv, hvt⟩, hvN⟩ huv
        by_contra hnadj
        have hncli' : ¬ G.IsClique (G.monophonicHull {u, v} ∩ G.externalNeighborSet (A ∪ B)) :=
          fun hc ↦ hnadj (hc ⟨G.subset_monophonicHull _ (Set.mem_insert u {v}), huN⟩
            ⟨G.subset_monophonicHull _ (Set.mem_insert_of_mem u rfl), hvN⟩ huv)
        have hmfs : ({u, v} : Set V) ∈ mfs G A B :=
          (pair_mem_mfs_iff hG hdisj hlink hsat hu hv).mpr ⟨huv, hncli'⟩
        have hneq : Quotient.mk (equivABSetoid G A B) ⟨u, hu⟩ ≠
            Quotient.mk (equivABSetoid G A B) ⟨v, hv⟩ := fun heq ↦
          hnoself u v hu hv ((equivABQuot_mk_eq_iff G A B ⟨u, hu⟩ ⟨v, hv⟩).mp heq) hmfs
        have hadj : (equivGraph G A B).Adj
            (Quotient.mk (equivABSetoid G A B) ⟨u, hu⟩)
            (Quotient.mk (equivABSetoid G A B) ⟨v, hv⟩) :=
          ⟨hneq, ⟨u, hu⟩, ⟨v, hv⟩, rfl, rfl, hmfs⟩
        rcases hst.mem_of_adj hadj with ⟨-, hvt'⟩ | ⟨hut', -⟩
        · exact hvt hvt'
        · exact hut hut'
      have hYcli : G.IsClique (Y ∩ G.externalNeighborSet (A ∪ B)) := by
        intro u ⟨⟨hu, hut⟩, huN⟩ v ⟨⟨hv, hvt⟩, hvN⟩ huv
        by_contra hnadj
        have hncli' : ¬ G.IsClique (G.monophonicHull {u, v} ∩ G.externalNeighborSet (A ∪ B)) :=
          fun hc ↦ hnadj (hc ⟨G.subset_monophonicHull _ (Set.mem_insert u {v}), huN⟩
            ⟨G.subset_monophonicHull _ (Set.mem_insert_of_mem u rfl), hvN⟩ huv)
        have hmfs : ({u, v} : Set V) ∈ mfs G A B :=
          (pair_mem_mfs_iff hG hdisj hlink hsat hu hv).mpr ⟨huv, hncli'⟩
        have hneq : Quotient.mk (equivABSetoid G A B) ⟨u, hu⟩ ≠
            Quotient.mk (equivABSetoid G A B) ⟨v, hv⟩ := fun heq ↦
          hnoself u v hu hv ((equivABQuot_mk_eq_iff G A B ⟨u, hu⟩ ⟨v, hv⟩).mp heq) hmfs
        have hadj : (equivGraph G A B).Adj
            (Quotient.mk (equivABSetoid G A B) ⟨u, hu⟩)
            (Quotient.mk (equivABSetoid G A B) ⟨v, hv⟩) :=
          ⟨hneq, ⟨u, hu⟩, ⟨v, hv⟩, rfl, rfl, hmfs⟩
        rcases hst.mem_of_adj hadj with ⟨hus, -⟩ | ⟨-, hvs⟩
        · exact Set.disjoint_left.mp hst.disjoint hus hut
        · exact Set.disjoint_left.mp hst.disjoint hvs hvt
      have hconvX := (lem_convex_clique_two hG hdisj hlink hsat hcli hXsub hXclosed hXcli).1
      have hconvY := (lem_convex_clique_two hG hdisj hlink hsat hcli hYsub hYclosed hYcli).2
      have hcompl : (A ∪ X)ᶜ = B ∪ Y := by
        ext w
        simp only [Set.mem_compl_iff, Set.mem_union]
        constructor
        · intro hwAX
          by_cases hwB : w ∈ B
          · exact Or.inl hwB
          · have hwAB : w ∈ (A ∪ B)ᶜ := fun h ↦ h.elim (fun hA ↦ hwAX (Or.inl hA)) hwB
            refine Or.inr ⟨hwAB, ?_⟩
            by_contra hnt
            exact hwAX (Or.inr ⟨hwAB, hnt⟩)
        · rintro (hwB | ⟨hwAB, hwt⟩) (hwA | ⟨hw', hnt⟩)
          · exact Set.disjoint_left.mp hdisj hwA hwB
          · exact hw' (Or.inr hwB)
          · exact hwAB (Or.inl hwA)
          · exact hnt hwt
      refine (SimpleGraph.areMonophonicHalfSpaceSeparable_iff G).mpr
        ⟨A ∪ X, hconvX, hcompl ▸ hconvY, Set.subset_union_left, ?_⟩
      rw [hcompl]
      exact Set.subset_union_left

end LinkedSeparability

/-! ### 6. Concrete Witnesses (`k2JoinIndepThree` and `diamondGraph`) -/

section ConcreteWitnesses

private lemma isBipartite_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.IsBipartite) : G.IsBipartite := by
  obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hH
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := e ⁻¹' s) (t := e ⁻¹' t) ⟨?_, ?_⟩
  · exact hst.disjoint.preimage e
  · intro u v hadj
    exact hst.mem_of_adj (e.map_adj_iff.mpr hadj)

private lemma not_isBipartite_completeGraph_finThree :
    ¬ (SimpleGraph.completeGraph (Fin 3)).IsBipartite := by
  intro hbip
  obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
  have h01 : (SimpleGraph.completeGraph (Fin 3)).Adj 0 1 := by decide
  have h02 : (SimpleGraph.completeGraph (Fin 3)).Adj 0 2 := by decide
  have h12 : (SimpleGraph.completeGraph (Fin 3)).Adj 1 2 := by decide
  rcases hst.mem_of_adj h01 with ⟨h0s, h1t⟩ | ⟨h0t, h1s⟩
  · exact Set.disjoint_left.mp hst.disjoint (hst.mem_of_mem_adj' h1t h12.symm)
      (hst.mem_of_mem_adj h0s h02)
  · exact Set.disjoint_left.mp hst.disjoint (hst.mem_of_mem_adj' h0t h02.symm)
      (hst.mem_of_mem_adj h1s h12)

/-- `k2JoinIndepThree` is connected. -/
theorem k2JoinIndepThree_connected : k2JoinIndepThree.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨0⟩⟩
  have h0 : ∀ z : Fin 5, k2JoinIndepThree.Reachable 0 z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; exact SimpleGraph.Reachable.refl 0
    · refine SimpleGraph.Adj.reachable ((k2JoinIndepThree_adj_iff 0 z).mpr ⟨Ne.symm hz, ?_⟩)
      exact Or.inl (by decide)
  exact (h0 x).symm.trans (h0 y)

/-- In `k2JoinIndepThree` with `A = {0}` and `B = {1}`, `(A ∪ B)ᶜ` equals
`externalNeighborSet (A ∪ B)`. -/
theorem k2JoinIndepThree_compl_eq_externalNeighborSet :
    (({0} : Set (Fin 5)) ∪ {1})ᶜ =
      k2JoinIndepThree.externalNeighborSet (({0} : Set (Fin 5)) ∪ {1}) := by
  ext v
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
    SimpleGraph.mem_externalNeighborSet_iff, not_or]
  constructor
  · rintro ⟨hv0, hv1⟩
    refine ⟨⟨hv0, hv1⟩, 0, Or.inl rfl, ?_⟩
    exact (k2JoinIndepThree_adj_iff 0 v).mpr ⟨Ne.symm hv0, Or.inl (by decide)⟩
  · rintro ⟨hv, -⟩
    exact hv

/-- In `k2JoinIndepThree` with `A = {0}` and `B = {1}`, every vertex in `({0} ∪ {1})ᶜ` has
singleton `equivABClass`. -/
theorem k2JoinIndepThree_equivABClass_eq_singleton (v : Fin 5)
    (hv : v ∈ (({0} : Set (Fin 5)) ∪ {1})ᶜ) :
    equivABClass k2JoinIndepThree ({0} : Set (Fin 5)) {1} v = {v} :=
  equivABClass_eq_singleton_of_compl_eq_externalNeighborSet
    k2JoinIndepThree_compl_eq_externalNeighborSet hv

/-- On `k2JoinIndepThree` with `A = {0}` and `B = {1}`, the quotient conflict graph
`equivGraph k2JoinIndepThree {0} {1}` is isomorphic to `K₃` (`completeGraph (Fin 3)`). -/
def k2JoinIndepThreeEquivGraphIso :
    equivGraph k2JoinIndepThree ({0} : Set (Fin 5)) {1} ≃g SimpleGraph.completeGraph (Fin 3) := by
  have hst := k2JoinIndepThree_saturated_not_separable
  have hcov := k2JoinIndepThree_compl_eq_externalNeighborSet
  have e₁ := equivGraphIsoComplInduceOfComplEq k2JoinIndepThree_connected
    hst.1 hst.2.1 hst.2.2.2.2.1 hcov
  have hmem : ∀ i : Fin 3, (⟨i.1 + 2, by omega⟩ : Fin 5) ∈
      k2JoinIndepThree.externalNeighborSet (({0} : Set (Fin 5)) ∪ {1}) := fun i ↦ by
    rw [← hcov]
    fin_cases i <;> decide
  let e₂ : (k2JoinIndepThree.induce
      (k2JoinIndepThree.externalNeighborSet (({0} : Set (Fin 5)) ∪ {1})))ᶜ ≃g
      SimpleGraph.completeGraph (Fin 3) :=
    { toFun := fun x ↦ ⟨x.1.1 - 2, by
        have hx : x.1 ∈ (({0} : Set (Fin 5)) ∪ {1})ᶜ := hcov.symm ▸ x.2
        have h0 : x.1.1 ≠ 0 := fun h ↦ hx (Or.inl (Set.mem_singleton_iff.mpr (Fin.ext h)))
        have h1 : x.1.1 ≠ 1 := fun h ↦ hx (Or.inr (Set.mem_singleton_iff.mpr (Fin.ext h)))
        omega⟩
      invFun := fun i ↦ ⟨⟨i.1 + 2, by omega⟩, hmem i⟩
      left_inv := fun x ↦ by
        ext
        have hx : x.1 ∈ (({0} : Set (Fin 5)) ∪ {1})ᶜ := hcov.symm ▸ x.2
        have h0 : x.1.1 ≠ 0 := fun h ↦ hx (Or.inl (Set.mem_singleton_iff.mpr (Fin.ext h)))
        have h1 : x.1.1 ≠ 1 := fun h ↦ hx (Or.inr (Set.mem_singleton_iff.mpr (Fin.ext h)))
        change x.1.1 - 2 + 2 = x.1.1
        omega
      right_inv := fun i ↦ by
        ext
        change (i.1 + 2) - 2 = i.1
        omega
      map_rel_iff' := by
        intro x y
        rw [SimpleGraph.compl_adj, SimpleGraph.top_adj]
        have hx : x.1 ∈ (({0} : Set (Fin 5)) ∪ {1})ᶜ := hcov.symm ▸ x.2
        have hy : y.1 ∈ (({0} : Set (Fin 5)) ∪ {1})ᶜ := hcov.symm ▸ y.2
        have hx0 : x.1.1 ≠ 0 := fun h ↦ hx (Or.inl (Set.mem_singleton_iff.mpr (Fin.ext h)))
        have hx1 : x.1.1 ≠ 1 := fun h ↦ hx (Or.inr (Set.mem_singleton_iff.mpr (Fin.ext h)))
        have hy0 : y.1.1 ≠ 0 := fun h ↦ hy (Or.inl (Set.mem_singleton_iff.mpr (Fin.ext h)))
        have hy1 : y.1.1 ≠ 1 := fun h ↦ hy (Or.inr (Set.mem_singleton_iff.mpr (Fin.ext h)))
        have hnadj : ¬ k2JoinIndepThree.Adj x.1 y.1 := by
          rw [k2JoinIndepThree_adj_iff]
          rintro ⟨-, hlt | hlt⟩ <;> omega
        constructor
        · intro hne
          refine ⟨fun heq ↦ hne (Fin.ext ?_), hnadj⟩
          have hval := congrArg (fun z : ↑(k2JoinIndepThree.externalNeighborSet _) ↦ z.1.1) heq
          change x.1.1 = y.1.1 at hval
          change x.1.1 - 2 = y.1.1 - 2
          omega
        · intro ⟨hne, _⟩ heq
          apply hne
          ext
          have hval := congrArg Fin.val heq
          change x.1.1 - 2 = y.1.1 - 2 at hval
          omega }
  exact e₁.trans e₂

/-- Negative witness on `k2JoinIndepThree` (`A = {0}`, `B = {1}`): `equivGraph` is isomorphic to
`K₃`, hence not bipartite, and `{0}`, `{1}` are not monophonic half-space separable (matching
`thm_linked_separability`). -/
theorem k2JoinIndepThree_linked_separability_witness :
    k2JoinIndepThree.Connected ∧
      Disjoint ({0} : Set (Fin 5)) {1} ∧
      IsLinked k2JoinIndepThree ({0} : Set (Fin 5)) {1} ∧
      IsSaturated k2JoinIndepThree ({0} : Set (Fin 5)) {1} ∧
      Nonempty (equivGraph k2JoinIndepThree ({0} : Set (Fin 5)) {1} ≃g
        SimpleGraph.completeGraph (Fin 3)) ∧
      ¬ (equivGraph k2JoinIndepThree ({0} : Set (Fin 5)) {1}).IsBipartite ∧
      ¬ k2JoinIndepThree.AreMonophonicHalfSpaceSeparable ({0} : Set (Fin 5)) {1} := by
  have hst := k2JoinIndepThree_saturated_not_separable
  have hnbip : ¬ (equivGraph k2JoinIndepThree ({0} : Set (Fin 5)) {1}).IsBipartite :=
    fun h ↦ not_isBipartite_completeGraph_finThree
      (isBipartite_of_iso k2JoinIndepThreeEquivGraphIso.symm h)
  exact ⟨k2JoinIndepThree_connected, hst.1, hst.2.1, hst.2.2.2.2.1,
    ⟨k2JoinIndepThreeEquivGraphIso⟩, hnbip, hst.2.2.2.2.2⟩

/-- `SimpleGraph.diamondGraph` is connected. -/
theorem diamondGraph_connected : SimpleGraph.diamondGraph.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨1⟩⟩
  have h1 : ∀ z : Fin 4, SimpleGraph.diamondGraph.Reachable 1 z := fun z ↦ by
    by_cases hz : z = 1
    · subst hz; exact SimpleGraph.Reachable.refl 1
    · refine SimpleGraph.Adj.reachable (SimpleGraph.diamondGraph_adj.mpr ⟨Ne.symm hz, ?_⟩)
      rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
  exact (h1 x).symm.trans (h1 y)

private lemma diamondGraph_isClique_insert_singleton {u a : Fin 4} (ha : a = 1 ∨ a = 2)
    (hua : u ≠ a) : SimpleGraph.diamondGraph.IsClique (insert u ({a} : Set (Fin 4))) := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · refine SimpleGraph.diamondGraph_adj.mpr ⟨hua, ?_⟩
    rcases ha with rfl | rfl <;> rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact absurd h (by decide)
  · refine SimpleGraph.diamondGraph_adj.mpr ⟨hua.symm, ?_⟩
    rcases ha with rfl | rfl <;> rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
  · exact (hxy rfl).elim

private lemma diamondGraph_preSaturation_singleton {a b : Fin 4} (ha : a = 1 ∨ a = 2)
    (hb : b = 1 ∨ b = 2) (hab : a ≠ b) :
    preSaturation SimpleGraph.diamondGraph ({a} : Set (Fin 4)) {b} = {a} := by
  refine Set.Subset.antisymm ?_ (subset_preSaturation SimpleGraph.diamondGraph {a} {b})
  rw [preSaturation_def]
  refine SimpleGraph.diamondGraph.monophonicHull_min (Set.union_subset ?_ ?_)
    (SimpleGraph.diamondGraph.isMonophonicConvex_singleton a)
  · intro v hv
    rw [SimpleGraph.mem_monophonicShadow_iff] at hv
    obtain ⟨w, hw, hwa⟩ := hv
    rw [Set.mem_singleton_iff] at hwa
    rw [hwa] at hw
    by_cases hvb : v = b
    · rw [hvb] at hw
      have hins : insert b ({b} : Set (Fin 4)) = {b} := by simp
      rw [hins, SimpleGraph.diamondGraph.monophonicHull_eq_self
        (SimpleGraph.diamondGraph.isMonophonicConvex_singleton b), Set.mem_singleton_iff] at hw
      exact False.elim (hab hw)
    · have hcli := diamondGraph_isClique_insert_singleton hb hvb
      rw [SimpleGraph.diamondGraph.monophonicHull_eq_self hcli.isMonophonicConvex] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | hab'
      · exact Set.mem_singleton a
      · exact False.elim (hab hab')
  · refine Set.iUnion₂_subset fun X hX ↦ ?_
    have hXF := IsForbidden.of_mem_mfs hX
    have hXsub := ((isForbidden_iff).mp hXF).1
    obtain ⟨u, huX, v, hvX, huv⟩ := hXF.exists_pair_subset
    have hua : u ≠ a := fun h ↦ hXsub huX (Or.inl (h ▸ Set.mem_singleton a))
    have hva : v ≠ a := fun h ↦ hXsub hvX (Or.inl (h ▸ Set.mem_singleton a))
    have hcli_u := diamondGraph_isClique_insert_singleton ha hua
    have hcli_v := diamondGraph_isClique_insert_singleton ha hva
    intro z hz
    simp only [Set.mem_iInter] at hz
    have hzu := hz u huX
    have hzv := hz v hvX
    rw [SimpleGraph.diamondGraph.monophonicHull_eq_self hcli_u.isMonophonicConvex] at hzu
    rw [SimpleGraph.diamondGraph.monophonicHull_eq_self hcli_v.isMonophonicConvex] at hzv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzu hzv
    rcases hzu with hzu | hza
    · rcases hzv with hzv | hza
      · exact False.elim (huv (hzu.symm.trans hzv))
      · exact hza
    · exact hza

private lemma diamondGraph_preSaturation_one_two :
    preSaturation SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} = {1} :=
  diamondGraph_preSaturation_singleton (Or.inl rfl) (Or.inr rfl) (by decide)

private lemma diamondGraph_preSaturation_two_one :
    preSaturation SimpleGraph.diamondGraph ({2} : Set (Fin 4)) {1} = {2} :=
  diamondGraph_preSaturation_singleton (Or.inr rfl) (Or.inl rfl) (by decide)

/-- In `SimpleGraph.diamondGraph`, `{1}` and `{2}` are disjoint, linked, and saturated. -/
theorem diamondGraph_one_two_standing :
    Disjoint ({1} : Set (Fin 4)) {2} ∧
      IsLinked SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} ∧
      IsSaturated SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} := by
  refine ⟨by simp, ?_, ?_⟩
  · exact isLinked_iff.mpr
      ⟨1, rfl, 2, rfl, SimpleGraph.diamondGraph_adj.mpr ⟨by decide, by decide⟩⟩
  · exact isSaturated_iff_preSaturation_eq.mpr
      ⟨diamondGraph_preSaturation_one_two, diamondGraph_preSaturation_two_one⟩

/-- In `SimpleGraph.diamondGraph` with `A = {1}` and `B = {2}`, `(A ∪ B)ᶜ = N(A ∪ B)` and
`N(A ∪ B)` is not a clique. -/
theorem diamondGraph_one_two_compl_and_not_clique :
    (({1} : Set (Fin 4)) ∪ {2})ᶜ =
      SimpleGraph.diamondGraph.externalNeighborSet (({1} : Set (Fin 4)) ∪ {2}) ∧
      ¬ SimpleGraph.diamondGraph.IsClique
        (SimpleGraph.diamondGraph.externalNeighborSet (({1} : Set (Fin 4)) ∪ {2})) := by
  have hcov : (({1} : Set (Fin 4)) ∪ {2})ᶜ =
      SimpleGraph.diamondGraph.externalNeighborSet (({1} : Set (Fin 4)) ∪ {2}) := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
      SimpleGraph.mem_externalNeighborSet_iff, not_or]
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨⟨hv1, hv2⟩, 1, Or.inl rfl, SimpleGraph.diamondGraph_adj.mpr ⟨Ne.symm hv1, ?_⟩⟩
      rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
    · rintro ⟨hv, -⟩
      exact hv
  refine ⟨hcov, fun hcli ↦ ?_⟩
  have h0N : (0 : Fin 4) ∈ SimpleGraph.diamondGraph.externalNeighborSet ({1} ∪ {2}) := by
    rw [← hcov]; decide
  have h3N : (3 : Fin 4) ∈ SimpleGraph.diamondGraph.externalNeighborSet ({1} ∪ {2}) := by
    rw [← hcov]; decide
  have hadj := hcli h0N h3N (by decide)
  rw [SimpleGraph.diamondGraph_adj] at hadj
  exact hadj.2 (Or.inl ⟨rfl, rfl⟩)

/-- On `SimpleGraph.diamondGraph` with `A = {1}` and `B = {2}`, the quotient conflict graph
`equivGraph SimpleGraph.diamondGraph {1} {2}` is isomorphic to `K₂` (`completeGraph (Fin 2)`). -/
def diamondGraphEquivGraphIso :
    equivGraph SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} ≃g
      SimpleGraph.completeGraph (Fin 2) := by
  have hst := diamondGraph_one_two_standing
  have hcov := diamondGraph_one_two_compl_and_not_clique.1
  have e₁ := equivGraphIsoComplInduceOfComplEq diamondGraph_connected
    hst.1 hst.2.1 hst.2.2 hcov
  have h0N : (0 : Fin 4) ∈
      SimpleGraph.diamondGraph.externalNeighborSet (({1} : Set (Fin 4)) ∪ {2}) := by
    rw [← hcov]; decide
  have h3N : (3 : Fin 4) ∈
      SimpleGraph.diamondGraph.externalNeighborSet (({1} : Set (Fin 4)) ∪ {2}) := by
    rw [← hcov]; decide
  let e₂ : (SimpleGraph.diamondGraph.induce
      (SimpleGraph.diamondGraph.externalNeighborSet (({1} : Set (Fin 4)) ∪ {2})))ᶜ ≃g
      SimpleGraph.completeGraph (Fin 2) :=
    { toFun := fun x ↦ if x.1 = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨0, h0N⟩ else ⟨3, h3N⟩
      left_inv := fun x ↦ by
        have hx : x.1 ∈ (({1} : Set (Fin 4)) ∪ {2})ᶜ := hcov.symm ▸ x.2
        obtain ⟨x, hx'⟩ := x
        fin_cases x <;> simp at hx ⊢
      right_inv := fun i ↦ by
        fin_cases i <;> simp
      map_rel_iff' := by
        intro x y
        rw [SimpleGraph.compl_adj, SimpleGraph.top_adj]
        have hx : x.1 ∈ (({1} : Set (Fin 4)) ∪ {2})ᶜ := hcov.symm ▸ x.2
        have hy : y.1 ∈ (({1} : Set (Fin 4)) ∪ {2})ᶜ := hcov.symm ▸ y.2
        obtain ⟨x, hx'⟩ := x
        obtain ⟨y, hy'⟩ := y
        change (if x = 0 then (0 : Fin 2) else 1) ≠ (if y = 0 then 0 else 1) ↔
          (⟨x, hx'⟩ : ↑(SimpleGraph.diamondGraph.externalNeighborSet ({1} ∪ {2}))) ≠
            ⟨y, hy'⟩ ∧ ¬ SimpleGraph.diamondGraph.Adj x y
        fin_cases x <;> fin_cases y <;>
          simp [SimpleGraph.diamondGraph_adj] at hx hy ⊢ }
  exact e₁.trans e₂

/-- Positive separable non-clique witness on `SimpleGraph.diamondGraph` (`A = {1}`, `B = {2}`):
`N(A ∪ B)` is not a clique, no `equivAB`-class contains a minimal forbidden pair,
`equivGraph` is isomorphic to `K₂` (hence bipartite), and `{1}`, `{2}` are monophonic half-space
separable (via `{0, 1}`). -/
theorem diamondGraph_one_two_separable_witness :
    SimpleGraph.diamondGraph.Connected ∧
      Disjoint ({1} : Set (Fin 4)) {2} ∧
      IsLinked SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} ∧
      IsSaturated SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} ∧
      ¬ SimpleGraph.diamondGraph.IsClique
        (SimpleGraph.diamondGraph.externalNeighborSet (({1} : Set (Fin 4)) ∪ {2})) ∧
      (∀ u v : Fin 4, u ∈ (({1} : Set (Fin 4)) ∪ {2})ᶜ →
        v ∈ (({1} : Set (Fin 4)) ∪ {2})ᶜ →
        equivAB SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} u v →
        ({u, v} : Set (Fin 4)) ∉ mfs SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2}) ∧
      Nonempty (equivGraph SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} ≃g
        SimpleGraph.completeGraph (Fin 2)) ∧
      (equivGraph SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2}).IsBipartite ∧
      SimpleGraph.diamondGraph.AreMonophonicHalfSpaceSeparable ({1} : Set (Fin 4)) {2} := by
  have hst := diamondGraph_one_two_standing
  have hcov := diamondGraph_one_two_compl_and_not_clique.1
  have hncli := diamondGraph_one_two_compl_and_not_clique.2
  have hnoself : ∀ u v : Fin 4, u ∈ (({1} : Set (Fin 4)) ∪ {2})ᶜ →
      v ∈ (({1} : Set (Fin 4)) ∪ {2})ᶜ →
      equivAB SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} u v →
      ({u, v} : Set (Fin 4)) ∉ mfs SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2} := by
    intro u v hu hv heq hmfs
    have huv : u = v := eq_of_equivAB_of_compl_eq hcov heq
    have hne := ((pair_mem_mfs_iff diamondGraph_connected hst.1 hst.2.1 hst.2.2 hu hv).mp hmfs).1
    exact hne huv
  have hbip : (equivGraph SimpleGraph.diamondGraph ({1} : Set (Fin 4)) {2}).IsBipartite := by
    have hK2 : (SimpleGraph.completeGraph (Fin 2)).IsBipartite :=
      SimpleGraph.IsBipartiteWith.isBipartite (s := {0}) (t := {1})
        ⟨by simp, fun u v hadj ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
    exact isBipartite_of_iso diamondGraphEquivGraphIso hK2
  have hsep : SimpleGraph.diamondGraph.AreMonophonicHalfSpaceSeparable
      ({1} : Set (Fin 4)) {2} :=
    (thm_linked_separability diamondGraph_connected hst.1 hst.2.1 hst.2.2).mpr ⟨hnoself, hbip⟩
  exact ⟨diamondGraph_connected, hst.1, hst.2.1, hst.2.2, hncli, hnoself,
    ⟨diamondGraphEquivGraphIso⟩, hbip, hsep⟩

end ConcreteWitnesses

end Papers.arxiv_2404_17564
