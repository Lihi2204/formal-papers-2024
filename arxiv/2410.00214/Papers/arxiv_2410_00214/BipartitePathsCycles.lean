module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2410_00214.BipartiteEdgeGraph

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Spanning Path and Cycle Classification of Bipartite Degree-{1,2} Components

Genuine `SimpleGraph.Walk.IsPath` and `SimpleGraph.Walk.IsCycle` characterizations of connected
components `C : G.ConnectedComponent` of finite bipartite simple graphs `G : SimpleGraph (L ⊕ R)`
whose vertex degrees lie in `{1, 2}`:

1. Spanning-path predicate `IsComponentPath G C` and spanning-cycle predicate
   `IsComponentCycle G C` on arbitrary simple graphs, requiring that the path or cycle visits
   precisely the vertices of `C` and contains precisely the edges of `G` incident to `C`.
2. Under `IsBipartiteSum G` and `HasDegOneOrTwo G`, every component `C` with `¬ isAllDegTwo G C`
   is spanned by a simple path between two distinct degree-`1` endpoints
   (`exists_isPath_degOne_endpoints_of_not_isAllDegTwo`, `isComponentPath_of_not_isAllDegTwo`),
   and every component `C` with `isAllDegTwo G C` is spanned by a simple cycle
   (`isComponentCycle_of_isAllDegTwo`), proved via edge deletion and bipartite degree-sum parity.
3. Component-size corollaries `isComponentPath_of_count_diff_one` and
   `isComponentPath_or_cycle_of_leftCount_eq_rightCount`, together with mutual exclusivity
   `not_isComponentPath_and_isComponentCycle` and exact equivalences
   `isComponentPath_iff_not_isAllDegTwo` and `isComponentCycle_iff_isAllDegTwo`.

## Main declarations

- `IsComponentPath`, `isComponentPath_def`, `isComponentPath_iff`.
- `IsComponentCycle`, `isComponentCycle_def`, `isComponentCycle_iff`.
- `exists_isPath_degOne_endpoints_of_not_isAllDegTwo`, `isComponentPath_of_not_isAllDegTwo`,
  `isComponentCycle_of_isAllDegTwo`.
- `not_isComponentPath_and_isComponentCycle`, `isComponentPath_iff_not_isAllDegTwo`,
  `isComponentCycle_iff_isAllDegTwo`.
- `isComponentPath_of_count_diff_one`, `isComponentPath_or_cycle_of_leftCount_eq_rightCount`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{ccut}` (ii)–(iii) (L1849–1897):
  `isComponentPath_of_not_isAllDegTwo`, `isComponentCycle_of_isAllDegTwo`,
  `isComponentPath_of_count_diff_one`, `isComponentPath_or_cycle_of_leftCount_eq_rightCount`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00214

open SimpleGraph
open scoped Finset

/-! ### 1. Spanning path and cycle predicates on connected components -/

section Predicates

/-- Connected component `C` of `G` is spanned in both vertices and edges by a simple path
between two distinct endpoints. -/
def IsComponentPath {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) : Prop :=
  ∃ u v : V, u ≠ v ∧ ∃ p : G.Walk u v, p.IsPath ∧
    (∀ w : V, w ∈ p.support ↔ G.connectedComponentMk w = C) ∧
    (∀ x y : V, G.connectedComponentMk x = C → (G.Adj x y ↔ s(x, y) ∈ p.edges))

/-- Unfolding lemma for `IsComponentPath`. -/
theorem isComponentPath_def {V : Type*} (G : SimpleGraph V) :
    IsComponentPath G = fun C ↦
      ∃ u v : V, u ≠ v ∧ ∃ p : G.Walk u v, p.IsPath ∧
        (∀ w : V, w ∈ p.support ↔ G.connectedComponentMk w = C) ∧
        (∀ x y : V, G.connectedComponentMk x = C → (G.Adj x y ↔ s(x, y) ∈ p.edges)) := by
  ext C; rw [IsComponentPath]

/-- Characterization of `IsComponentPath`. -/
@[simp]
theorem isComponentPath_iff {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    IsComponentPath G C ↔
      ∃ u v : V, u ≠ v ∧ ∃ p : G.Walk u v, p.IsPath ∧
        (∀ w : V, w ∈ p.support ↔ G.connectedComponentMk w = C) ∧
        (∀ x y : V, G.connectedComponentMk x = C → (G.Adj x y ↔ s(x, y) ∈ p.edges)) :=
  Iff.rfl

/-- Connected component `C` of `G` is spanned in both vertices and edges by a simple cycle. -/
def IsComponentCycle {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
    (∀ w : V, w ∈ c.support ↔ G.connectedComponentMk w = C) ∧
    (∀ x y : V, G.connectedComponentMk x = C → (G.Adj x y ↔ s(x, y) ∈ c.edges))

/-- Unfolding lemma for `IsComponentCycle`. -/
theorem isComponentCycle_def {V : Type*} (G : SimpleGraph V) :
    IsComponentCycle G = fun C ↦
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
        (∀ w : V, w ∈ c.support ↔ G.connectedComponentMk w = C) ∧
        (∀ x y : V, G.connectedComponentMk x = C → (G.Adj x y ↔ s(x, y) ∈ c.edges)) := by
  ext C; rw [IsComponentCycle]

/-- Characterization of `IsComponentCycle`. -/
@[simp]
theorem isComponentCycle_iff {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    IsComponentCycle G C ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
        (∀ w : V, w ∈ c.support ↔ G.connectedComponentMk w = C) ∧
        (∀ x y : V, G.connectedComponentMk x = C → (G.Adj x y ↔ s(x, y) ∈ c.edges)) :=
  Iff.rfl

/-- No connected component can be simultaneously a spanning path and a spanning cycle. -/
theorem not_isComponentPath_and_isComponentCycle {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    ¬ (IsComponentPath G C ∧ IsComponentCycle G C) := by
  classical
  rintro ⟨hpC, hcC⟩
  rw [isComponentPath_iff] at hpC
  rw [isComponentCycle_iff] at hcC
  rcases hpC with ⟨u, v, _, p, hp, hp_supp, hp_edges⟩
  rcases hcC with ⟨u₀, c, hc, hc_supp, _⟩
  have huC : G.connectedComponentMk u = C := (hp_supp u).mp p.start_mem_support
  have huc : u ∈ c.support := (hc_supp u).mpr huC
  let c' : G.Walk u u := c.rotate u huc
  have hc' : c'.IsCycle := hc.rotate huc
  have hnil' : ¬ c'.Nil := hc'.not_nil
  have hadj₁ : G.Adj u c'.snd := c'.adj_snd hnil'
  have hadj₂ : G.Adj u c'.penultimate := (c'.adj_penultimate hnil').symm
  have he₁ : s(u, c'.snd) ∈ p.edges := (hp_edges u c'.snd huC).mp hadj₁
  have he₂ : s(u, c'.penultimate) ∈ p.edges := (hp_edges u c'.penultimate huC).mp hadj₂
  have hsnd₁ : c'.snd = p.snd := hp.eq_snd_of_mem_edges he₁
  have hsnd₂ : c'.penultimate = p.snd := hp.eq_snd_of_mem_edges he₂
  exact hc'.snd_ne_penultimate (hsnd₁.trans hsnd₂.symm)

end Predicates

/-! ### 2. Walk spanning helpers under degree bounds -/

section Helpers

private lemma reachable_of_mem_walk_support {V : Type*} {G : SimpleGraph V}
    {u v w : V} (p : G.Walk u v) (hw : w ∈ p.support) : G.Reachable u w := by
  induction p with
  | nil =>
    rw [Walk.mem_support_nil_iff] at hw
    subst hw
    exact Reachable.rfl
  | cons hadj _ ih =>
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact Reachable.rfl
    · exact hadj.reachable.trans (ih hw')

private lemma spanning_of_adj_mem_edges {V : Type*} {G : SimpleGraph V}
    {C : G.ConnectedComponent} {u v : V} (p : G.Walk u v)
    (huC : G.connectedComponentMk u = C)
    (hcl : ∀ {w z : V}, w ∈ p.support → G.Adj w z → z ∈ p.support ∧ s(w, z) ∈ p.edges) :
    (∀ w : V, w ∈ p.support ↔ G.connectedComponentMk w = C) ∧
      (∀ x y : V, G.connectedComponentMk x = C → (G.Adj x y ↔ s(x, y) ∈ p.edges)) := by
  have hsupp : ∀ w : V, w ∈ p.support ↔ G.connectedComponentMk w = C := by
    intro w
    constructor
    · intro hw
      rw [← huC]
      exact (ConnectedComponent.sound (reachable_of_mem_walk_support p hw)).symm
    · intro hwC
      have hreach : G.Reachable u w := ConnectedComponent.exact (huC.trans hwC.symm)
      refine hreach.elim fun q ↦ ?_
      have hwalk : ∀ {a b : V} (r : G.Walk a b), a ∈ p.support → b ∈ p.support := by
        intro a b r ha
        induction r with
        | nil => exact ha
        | cons hadj _ ih => exact ih (hcl ha hadj).1
      exact hwalk q p.start_mem_support
  refine ⟨hsupp, fun x y hxC ↦ ⟨fun hadj ↦ ?_, fun hmem ↦ p.adj_of_mem_edges hmem⟩⟩
  exact (hcl ((hsupp x).mpr hxC) hadj).2

private lemma eq_of_degree_eq_one_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w a z : V}
    (hdeg : G.degree w = 1) (hwa : G.Adj w a) (hwz : G.Adj w z) : z = a := by
  classical
  by_contra hne
  have hsub : ({z, a} : Finset V) ⊆ G.neighborFinset w := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (G.mem_neighborFinset w _).mpr hwz
    · rw [Finset.mem_singleton.mp hx']
      exact (G.mem_neighborFinset w _).mpr hwa
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hdeg] at hcard
  omega

private lemma eq_or_eq_of_degree_le_two_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w a b z : V}
    (hdeg : G.degree w ≤ 2) (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwz : G.Adj w z) : z = a ∨ z = b := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hza, hzb⟩ := hnot
  have hnot_mem : z ∉ ({a, b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hza, hzb⟩
  have hsub : insert z ({a, b} : Finset V) ⊆ G.neighborFinset w := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (G.mem_neighborFinset w _).mpr hwz
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact (G.mem_neighborFinset w _).mpr hwa
      · rw [Finset.mem_singleton.mp hx'']
        exact (G.mem_neighborFinset w _).mpr hwb
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_pair hab,
    G.card_neighborFinset_eq_degree] at hcard
  omega

private lemma adj_mem_edges_of_isPath_degOne {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : u ≠ v)
    (hdu : G.degree u = 1) (hdv : G.degree v = 1) (hdle : ∀ x : V, G.degree x ≤ 2)
    {p : G.Walk u v} (hp : p.IsPath) {w z : V} (hw : w ∈ p.support) (hwz : G.Adj w z) :
    z ∈ p.support ∧ s(w, z) ∈ p.edges := by
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne huv
  by_cases hwu : w = u
  · subst hwu
    have hzeq : z = p.snd := eq_of_degree_eq_one_of_adj hdu (p.adj_snd hnil) hwz
    subst hzeq
    exact ⟨p.getVert_mem_support 1, p.mk_start_snd_mem_edges hnil⟩
  · by_cases hwv : w = v
    · subst hwv
      have hzeq : z = p.penultimate :=
        eq_of_degree_eq_one_of_adj hdv (p.adj_penultimate hnil).symm hwz
      subst hzeq
      refine ⟨p.getVert_mem_support _, ?_⟩
      rw [Sym2.eq_swap]
      exact p.mk_penultimate_end_mem_edges hnil
    · rcases hp.mem_support_iff_exists_append.mp hw with ⟨p₁, p₂, hp₁, hp₂, rfl⟩
      have hnil₁ : ¬ p₁.Nil := hp₁.nil_iff_eq.not.mpr (Ne.symm hwu)
      have hnil₂ : ¬ p₂.Nil := hp₂.nil_iff_eq.not.mpr hwv
      have ha₁ : p₁.penultimate ∈ p₁.support :=
        List.dropLast_subset _ (p₁.penultimate_mem_dropLast_support hnil₁)
      have hb₂ : p₂.snd ∈ p₂.support.tail := p₂.snd_mem_tail_support hnil₂
      have hdisj : p₁.support.Disjoint p₂.support.tail := ((Walk.isPath_append p₁ p₂).mp hp).2.2
      have hab : p₁.penultimate ≠ p₂.snd :=
        fun heq ↦ List.disjoint_left.mp hdisj ha₁ (heq ▸ hb₂)
      rcases eq_or_eq_of_degree_le_two_of_adj (hdle w) hab
          (p₁.adj_penultimate hnil₁).symm (p₂.adj_snd hnil₂) hwz with rfl | rfl
      · refine ⟨Walk.support_subset_support_append_left p₁ p₂ ha₁, ?_⟩
        rw [Walk.edges_append, List.mem_append, Sym2.eq_swap]
        exact Or.inl (p₁.mk_penultimate_end_mem_edges hnil₁)
      · refine ⟨Walk.support_subset_support_append_right p₁ p₂ (List.mem_of_mem_tail hb₂), ?_⟩
        rw [Walk.edges_append, List.mem_append]
        exact Or.inr (p₂.mk_start_snd_mem_edges hnil₂)

private lemma adj_mem_edges_of_isCycle_degLeTwo {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hdle : ∀ x : V, G.degree x ≤ 2) {w z : V}
    (hw : w ∈ c.support) (hwz : G.Adj w z) :
    z ∈ c.support ∧ s(w, z) ∈ c.edges := by
  classical
  let c' : G.Walk w w := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hnil' : ¬ c'.Nil := hc'.not_nil
  have hab : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  rcases eq_or_eq_of_degree_le_two_of_adj (hdle w) hab
      (c'.adj_snd hnil') (c'.adj_penultimate hnil').symm hwz with rfl | rfl
  · refine ⟨(c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support 1), ?_⟩
    exact (c.rotate_edges w hw).perm.mem_iff.mp (c'.mk_start_snd_mem_edges hnil')
  · refine ⟨(c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support _), ?_⟩
    refine (c.rotate_edges w hw).perm.mem_iff.mp ?_
    rw [Sym2.eq_swap]
    exact c'.mk_penultimate_end_mem_edges hnil'

end Helpers

/-! ### 3. Spanning path and cycle classification for bipartite degree-{1,2} graphs -/

section Classification

/-- Every connected component `C` of a bipartite degree-`{1,2}` graph with `¬ isAllDegTwo G C`
is spanned by a simple path whose two endpoints are distinct degree-`1` vertices of `C`. -/
theorem exists_isPath_degOne_endpoints_of_not_isAllDegTwo {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) {C : G.ConnectedComponent} (hnot : ¬ isAllDegTwo G C) :
    ∃ u v : L ⊕ R, u ≠ v ∧ G.degree u = 1 ∧ G.degree v = 1 ∧
      ∃ p : G.Walk u v, p.IsPath ∧
        (∀ w : L ⊕ R, w ∈ p.support ↔ G.connectedComponentMk w = C) ∧
        (∀ x y : L ⊕ R, G.connectedComponentMk x = C → (G.Adj x y ↔ s(x, y) ∈ p.edges)) := by
  classical
  have hsum2 : leftDegOneCount G C + rightDegOneCount G C = 2 := by
    rcases component_degOne_and_counts_cases hBip hDeg C with
      ⟨_, _, _, _, hall⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · exact absurd hall hnot
    · omega
    · omega
    · omega
  let sL : Finset (L ⊕ R) :=
    ((leftVerts G C).filter fun a ↦ G.degree (.inl a) = 1).map ⟨.inl, Sum.inl_injective⟩
  let sR : Finset (L ⊕ R) :=
    ((rightVerts G C).filter fun b ↦ G.degree (.inr b) = 1).map ⟨.inr, Sum.inr_injective⟩
  let S : Finset (L ⊕ R) := sL ∪ sR
  have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun w hwL hwR ↦ by
    rcases Finset.mem_map.mp hwL with ⟨a, _, ha⟩
    rcases Finset.mem_map.mp hwR with ⟨b, _, hb⟩
    cases ha.trans hb.symm
  have hcard : S.card = 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      ← leftDegOneCount_def, ← rightDegOneCount_def, hsum2]
  have hmem : ∀ w ∈ S, G.connectedComponentMk w = C ∧ G.degree w = 1 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwR
    · rcases Finset.mem_map.mp hwL with ⟨a, ha, rfl⟩
      simpa [Finset.mem_filter, mem_leftVerts_iff] using ha
    · rcases Finset.mem_map.mp hwR with ⟨b, hb, rfl⟩
      simpa [Finset.mem_filter, mem_rightVerts_iff] using hb
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨huC, hdu⟩ := hmem u hu
  obtain ⟨hvC, hdv⟩ := hmem v hv
  rcases (ConnectedComponent.exact (huC.trans hvC.symm)).exists_isPath with ⟨p, hp⟩
  have hspan := spanning_of_adj_mem_edges p huC
    (adj_mem_edges_of_isPath_degOne huv hdu hdv hDeg.degree_le_two hp)
  exact ⟨u, v, huv, hdu, hdv, p, hp, hspan.1, hspan.2⟩

/-- If `¬ isAllDegTwo G C`, then component `C` is a spanning path (`IsComponentPath G C`). -/
theorem isComponentPath_of_not_isAllDegTwo {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) {C : G.ConnectedComponent} (hnot : ¬ isAllDegTwo G C) :
    IsComponentPath G C := by
  rcases exists_isPath_degOne_endpoints_of_not_isAllDegTwo hBip hDeg hnot with
    ⟨u, v, huv, _, _, p, hp, hsupp, hedges⟩
  exact ⟨u, v, huv, p, hp, hsupp, hedges⟩

/-- If `isAllDegTwo G C`, then component `C` is a spanning cycle (`IsComponentCycle G C`). -/
theorem isComponentCycle_of_isAllDegTwo {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) {C : G.ConnectedComponent} (hall : isAllDegTwo G C) :
    IsComponentCycle G C := by
  classical
  have hLpos : 0 < (leftVerts G C).card := by
    have := (leftCount_pos_and_rightCount_pos hBip hDeg C).1
    rwa [leftCount_def] at this
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hLpos
  let u : L ⊕ R := .inl a
  have huC : G.connectedComponentMk u = C := (mem_leftVerts_iff G C a).mp ha
  have hdu : G.degree u = 2 := (isAllDegTwo_iff G C).mp hall u huC
  obtain ⟨v, hadj⟩ := (G.degree_pos_iff_exists_adj u).mp (by omega : 0 < G.degree u)
  obtain ⟨b, rfl⟩ := hBip.exists_inr_of_adj_inl hadj
  have hvC : G.connectedComponentMk (.inr b) = C := by
    rw [← huC]
    exact (ConnectedComponent.sound hadj.reachable).symm
  let G' : SimpleGraph (L ⊕ R) := G.deleteEdges {s(u, .inr b)}
  have hle : G' ≤ G := G.deleteEdges_le {s(u, .inr b)}
  have hBip' : IsBipartiteSum G' :=
    (isBipartiteSum_iff G').mpr fun x y hxy ↦ (isBipartiteSum_iff G).mp hBip x y (hle hxy)
  have hdeg_u' : G'.degree u = 1 := by
    have hn : G'.neighborFinset u = (G.neighborFinset u).erase (.inr b) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, G',
        SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, true_and]
      refine ⟨fun ⟨hz, hne⟩ ↦ ⟨fun hzb ↦ hne (Or.inl hzb), hz⟩,
        fun ⟨hzb, hz⟩ ↦ ⟨hz, ?_⟩⟩
      rintro (rfl | ⟨hub, _⟩)
      · exact hzb rfl
      · exact nomatch hub
    rw [← G'.card_neighborFinset_eq_degree, hn,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u (.inr b)).mpr hadj),
      G.card_neighborFinset_eq_degree, hdu]
  have hdeg_other : ∀ w : L ⊕ R, G.connectedComponentMk w = C → w ≠ u → w ≠ .inr b →
      G'.degree w = 2 := by
    intro w hwC hwu hwb
    have hn : G'.neighborFinset w = G.neighborFinset w := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff]
      exact ⟨fun h ↦ h.1, fun hwz ↦ ⟨hwz, by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction⟩⟩
    rw [← G'.card_neighborFinset_eq_degree, hn, G.card_neighborFinset_eq_degree]
    exact (isAllDegTwo_iff G C).mp hall w hwC
  have hreach' : G'.Reachable (.inr b) u := by
    by_contra hnr
    let C' : G'.ConnectedComponent := G'.connectedComponentMk u
    have hsubC : ∀ w : L ⊕ R, G'.connectedComponentMk w = C' → G.connectedComponentMk w = C := by
      intro w hw'
      have hr : G'.Reachable u w := ConnectedComponent.exact hw'.symm
      refine hr.elim fun q ↦ ?_
      rw [← huC]
      exact (ConnectedComponent.sound ⟨q.mapLe hle⟩).symm
    have hvb_not : G'.connectedComponentMk (.inr b) ≠ C' :=
      fun heq ↦ hnr (ConnectedComponent.exact heq)
    have haC' : a ∈ leftVerts G' C' := (mem_leftVerts_iff G' C' a).mpr rfl
    have hsumL : ∑ a' ∈ leftVerts G' C', G'.degree (.inl a') =
        1 + 2 * ((leftVerts G' C').erase a).card := by
      rw [← Finset.add_sum_erase _ _ haC', hdeg_u']
      congr 1
      have h2 : ∀ a' ∈ (leftVerts G' C').erase a, G'.degree (.inl a') = 2 := by
        intro a' ha'
        obtain ⟨hne, ha'm⟩ := Finset.mem_erase.mp ha'
        exact hdeg_other (.inl a') (hsubC (.inl a') ((mem_leftVerts_iff G' C' a').mp ha'm))
          (fun h ↦ hne (Sum.inl.inj h)) nofun
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumR : ∑ b' ∈ rightVerts G' C', G'.degree (.inr b') =
        2 * (rightVerts G' C').card := by
      have h2 : ∀ b' ∈ rightVerts G' C', G'.degree (.inr b') = 2 := by
        intro b' hb'
        have hb'C' : G'.connectedComponentMk (.inr b') = C' :=
          (mem_rightVerts_iff G' C' b').mp hb'
        exact hdeg_other (.inr b') (hsubC (.inr b') hb'C')
          nofun (fun h ↦ hvb_not (h ▸ hb'C'))
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hbal := sum_degree_leftVerts_eq_sum_degree_rightVerts hBip' C'
    rw [hsumL, hsumR] at hbal
    omega
  rcases hreach'.exists_isPath with ⟨p', hp'⟩
  let p : G.Walk (.inr b) u := p'.mapLe hle
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simpa [p, Walk.support_mapLe_eq_support] using hp'.support_nodup
  have hnot_mem : s(u, .inr b) ∉ p.edges := by
    rw [show p.edges = p'.edges from p'.edges_mapLe_eq_edges hle]
    intro hmem
    have hedge : s(u, .inr b) ∈ G'.edgeSet := p'.edges_subset_edgeSet hmem
    rw [SimpleGraph.mem_edgeSet] at hedge
    exact (G.deleteEdges_adj.mp hedge).2 rfl
  let c : G.Walk u u := Walk.cons hadj p
  have hc : c.IsCycle := (Walk.cons_isCycle_iff p hadj).mpr ⟨hp, hnot_mem⟩
  have hspan := spanning_of_adj_mem_edges c huC
    (adj_mem_edges_of_isCycle_degLeTwo hc hDeg.degree_le_two)
  exact ⟨u, c, hc, hspan.1, hspan.2⟩

/-- Exact characterization: `IsComponentPath G C` holds if and only if `¬ isAllDegTwo G C`. -/
theorem isComponentPath_iff_not_isAllDegTwo {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) (C : G.ConnectedComponent) :
    IsComponentPath G C ↔ ¬ isAllDegTwo G C :=
  ⟨fun hp hall ↦ not_isComponentPath_and_isComponentCycle G C
    ⟨hp, isComponentCycle_of_isAllDegTwo hBip hDeg hall⟩,
   isComponentPath_of_not_isAllDegTwo hBip hDeg⟩

/-- Exact characterization: `IsComponentCycle G C` holds if and only if `isAllDegTwo G C`. -/
theorem isComponentCycle_iff_isAllDegTwo {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) (C : G.ConnectedComponent) :
    IsComponentCycle G C ↔ isAllDegTwo G C :=
  ⟨fun hc ↦ by_contra fun hnot ↦ not_isComponentPath_and_isComponentCycle G C
    ⟨isComponentPath_of_not_isAllDegTwo hBip hDeg hnot, hc⟩,
   isComponentCycle_of_isAllDegTwo hBip hDeg⟩

/-- If the left and right vertex counts of `C` differ by `1`, then `C` is a spanning path. -/
theorem isComponentPath_of_count_diff_one {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) {C : G.ConnectedComponent}
    (hdiff : leftCount G C = rightCount G C + 1 ∨ rightCount G C = leftCount G C + 1) :
    IsComponentPath G C := by
  refine isComponentPath_of_not_isAllDegTwo hBip hDeg fun hall ↦ ?_
  rcases component_degOne_and_counts_cases hBip hDeg C with
    ⟨_, _, hlr, _, _⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩
  · omega
  · exact hnot hall
  · exact hnot hall
  · exact hnot hall

/-- Every connected component `C` of a bipartite degree-`{1,2}` graph is either a spanning path
(when `¬ isAllDegTwo G C`) or a spanning cycle (when `isAllDegTwo G C`). -/
theorem isComponentPath_or_isComponentCycle {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) (C : G.ConnectedComponent) :
    (¬ isAllDegTwo G C ∧ IsComponentPath G C) ∨ (isAllDegTwo G C ∧ IsComponentCycle G C) := by
  by_cases hall : isAllDegTwo G C
  · exact Or.inr ⟨hall, isComponentCycle_of_isAllDegTwo hBip hDeg hall⟩
  · exact Or.inl ⟨hall, isComponentPath_of_not_isAllDegTwo hBip hDeg hall⟩

/-- If `leftCount G C = rightCount G C`, then `C` is either a spanning path (when
`¬ isAllDegTwo G C`) or a spanning cycle (when `isAllDegTwo G C`). -/
theorem isComponentPath_or_cycle_of_leftCount_eq_rightCount {L R : Type*} [Fintype L]
    [Fintype R] {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) {C : G.ConnectedComponent}
    (heq : leftCount G C = rightCount G C) :
    (¬ isAllDegTwo G C ∧ IsComponentPath G C) ∨ (isAllDegTwo G C ∧ IsComponentCycle G C) := by
  rcases component_degOne_and_counts_cases hBip hDeg C with
    ⟨_, _, _, _, hall⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hrl, _⟩
  · exact Or.inr ⟨hall, isComponentCycle_of_isAllDegTwo hBip hDeg hall⟩
  · exact Or.inl ⟨hnot, isComponentPath_of_not_isAllDegTwo hBip hDeg hnot⟩
  · omega
  · omega

end Classification

end Papers.arxiv_2410_00214
