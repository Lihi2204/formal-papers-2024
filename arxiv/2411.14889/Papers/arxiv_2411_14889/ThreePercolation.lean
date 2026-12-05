module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boštjan Brešar, Jaka Hedžet, Michael A.
   Henning, "Spreading in claw-free cubic graphs", arXiv:2411.14889,
   https://arxiv.org/abs/2411.14889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Brooks
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2411_14889.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# 3-Percolation and Independence Bounds in Claw-Free Cubic Graphs

Formalization of Section 3 of `arXiv:2411.14889` (*Spreading in claw-free cubic graphs*):
the subgraph obstruction to `r`-percolation (`lem:subgraph condition`), the equivalence between
`r`-percolating sets and vertex covers in `r`-regular graphs (`prop:relate`) with Gallai's
identity `m(G, r) = β(G) = n - α(G)`, Brooks' coloring theorem (`thm:brooks`), independence
number bounds for connected / claw-free graphs (`thm:lower-bound-alpha`, `thm:upper-bound-alpha`,
`thm:bounds-alpha`), and the cubic claw-free bounds (`thm:bounds-alpha-cubic`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- **Subgraph obstruction**: `Papers.arxiv_2411_14889.lem_subgraph_condition_set`,
  `Papers.arxiv_2411_14889.lem_subgraph_condition`,
  `Papers.arxiv_2411_14889.isNeighborPercolating_inter_nonempty_of_lt`.
- **Regular `r`-percolation and vertex covers**:
  `Papers.arxiv_2411_14889.isPercolatingSet_iff_isVertexCover`,
  `Papers.arxiv_2411_14889.isNeighborPercolating_iff_isVertexCover`,
  `Papers.arxiv_2411_14889.percolationNumber_eq_vertexCoverNum`,
  `Papers.arxiv_2411_14889.neighborPercolationNum_eq_vertexCoverNum`,
  `Papers.arxiv_2411_14889.percolationNumber_eq_card_sub_indepNum`,
  `Papers.arxiv_2411_14889.neighborPercolationNum_eq_card_sub_indepNum`.
- **Brooks' theorem and odd cycles**:
  `Papers.arxiv_2411_14889.connected_isRegularOfDegree_two_iff_exists_iso_cycleGraph`,
  `Papers.arxiv_2411_14889.connected_isRegularOfDegree_two_odd_iff_exists_iso_odd_cycleGraph`,
  `Papers.arxiv_2411_14889.thm_brooks_colorable`, `Papers.arxiv_2411_14889.thm_brooks`,
  `Papers.arxiv_2411_14889.thm_brooks_colorable_of_not_odd_cycle`,
  `Papers.arxiv_2411_14889.thm_brooks_of_not_odd_cycle`.
- **Independence and `3`-percolation bounds**:
  `Papers.arxiv_2411_14889.thm_lower_bound_alpha_nat`,
  `Papers.arxiv_2411_14889.thm_lower_bound_alpha`,
  `Papers.arxiv_2411_14889.thm_upper_bound_alpha_nat`,
  `Papers.arxiv_2411_14889.thm_upper_bound_alpha`,
  `Papers.arxiv_2411_14889.thm_bounds_alpha_nat`, `Papers.arxiv_2411_14889.thm_bounds_alpha`,
  `Papers.arxiv_2411_14889.thm_bounds_alpha_cubic_nat`,
  `Papers.arxiv_2411_14889.thm_bounds_alpha_cubic`,
  `Papers.arxiv_2411_14889.thm_bounds_percolationNumber_cubic_nat`,
  `Papers.arxiv_2411_14889.thm_bounds_percolationNumber_cubic`.

## Source correspondence

- `revised.tex`, Section 3 (`\label{sec:3-percolation}`,
  lines 662–733): `\label{lem:subgraph condition}`,
  `\label{thm:bounds-alpha-cubic}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14889

open SimpleGraph

/-! ### 1. Subgraph Condition and Regular Percolation–Vertex Cover Duality -/

section SubgraphAndVertexCover

/-- If every vertex in a nonempty subset `H` has strictly fewer than `r` neighbors outside `H`,
then every `r`-percolating set in `G` intersects `H`. -/
theorem lem_subgraph_condition_set {V : Type*} {G : SimpleGraph V} {r : ℕ} (_hr : 2 ≤ r)
    {H : Set V} (hne : H.Nonempty) (hdeg : ∀ v ∈ H, (G.neighborSet v \ H).encard < (r : ℕ∞))
    {S : Set V} (hS : IsPercolatingSet G r S) : (S ∩ H).Nonempty := by
  by_contra hempty
  have hdisj : Disjoint S H :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hempty)
  have hstep : ∀ n : ℕ, Disjoint ((percolationStep G r)^[n] S) H := fun n ↦ by
    induction n with
    | zero => exact hdisj
    | succ n ih =>
      rw [Function.iterate_succ_apply', Set.disjoint_left]
      intro v hv hvH
      rcases (mem_percolationStep G r _ v).mp hv with hv_prev | hcard
      · exact Set.disjoint_left.mp ih hv_prev hvH
      · have hsub : G.neighborSet v ∩ (percolationStep G r)^[n] S ⊆ G.neighborSet v \ H :=
          fun w ⟨hwN, hw_prev⟩ ↦ ⟨hwN, Set.disjoint_left.mp ih hw_prev⟩
        exact lt_irrefl _ ((hcard.trans (Set.encard_le_encard hsub)).trans_lt (hdeg v hvH))
  have hcl : Disjoint (percolationClosure G r S) H := by
    rw [percolationClosure_def, Set.disjoint_iUnion_left]; exact hstep
  rw [(isPercolatingSet_iff G r S).mp hS] at hcl
  exact hne.elim fun v hv ↦ Set.disjoint_left.mp hcl (Set.mem_univ v) hv

/-- Subgraph form of the obstruction to `r`-percolation: if every vertex of a nonempty subgraph `H`
has strictly fewer than `r` neighbors in `V(G) \ V(H)`, then every `r`-percolating set meets `H`.
-/
theorem lem_subgraph_condition {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r)
    {H : G.Subgraph} (hne : H.verts.Nonempty)
    (hdeg : ∀ v ∈ H.verts, (G.neighborSet v \ H.verts).encard < (r : ℕ∞))
    {S : Set V} (hS : IsPercolatingSet G r S) : (S ∩ H.verts).Nonempty :=
  lem_subgraph_condition_set hr hne hdeg hS

/-- Finite `Finset` corollary of the subgraph obstruction for `SimpleGraph.IsNeighborPercolating`.
-/
theorem isNeighborPercolating_inter_nonempty_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) {H : Finset V}
    (hne : H.Nonempty) (hdeg : ∀ v ∈ H, (G.neighborFinset v \ H).card < r)
    {S : Finset V} (hS : G.IsNeighborPercolating r S) : (S ∩ H).Nonempty := by
  have hdeg' : ∀ v ∈ (H : Set V), (G.neighborSet v \ (H : Set V)).encard < (r : ℕ∞) := fun v hv ↦ by
    rw [← G.coe_neighborFinset v, ← Finset.coe_sdiff, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]
    exact hdeg v hv
  simpa [← Finset.coe_inter] using lem_subgraph_condition_set hr hne hdeg'
    ((isPercolatingSet_coe_iff_isNeighborPercolating G r S).mpr hS)

/-- In an `r`-regular finite graph with `r ≥ 2`, a vertex set is `r`-percolating iff it is a
vertex cover. -/
theorem isPercolatingSet_iff_isVertexCover {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (hreg : G.IsRegularOfDegree r) (S : Set V) :
    IsPercolatingSet G r S ↔ G.IsVertexCover S := by
  constructor
  · intro hS u v hadj
    by_contra hnot
    rw [not_or] at hnot
    let H : G.Subgraph := (⊤ : G.Subgraph).induce {u, v}
    have hne : H.verts.Nonempty := ⟨u, by simp [H]⟩
    have hdeg : ∀ w ∈ H.verts, (G.neighborSet w \ H.verts).encard < (r : ℕ∞) := by
      intro w hw
      have hss : G.neighborSet w \ H.verts ⊂ G.neighborSet w := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ ?_⟩
        rcases hw with rfl | rfl
        · exact (heq.symm ▸ hadj : v ∈ G.neighborSet w \ H.verts).2 (by simp [H])
        · exact (heq.symm ▸ hadj.symm : u ∈ G.neighborSet w \ H.verts).2 (by simp [H])
      calc (G.neighborSet w \ H.verts).encard
          = ((G.neighborSet w \ H.verts).ncard : ℕ∞) :=
            (Set.toFinite _).cast_ncard_eq.symm
        _ < ((G.neighborSet w).ncard : ℕ∞) :=
            Nat.cast_lt.mpr (Set.ncard_lt_ncard hss (Set.toFinite _))
        _ = (r : ℕ∞) := by
            rw [← G.coe_neighborFinset w, Set.ncard_coe_finset,
              G.card_neighborFinset_eq_degree, hreg w]
    obtain ⟨x, hxS, hxH⟩ := lem_subgraph_condition hr hne hdeg hS
    rcases hxH with rfl | rfl
    · exact hnot.1 hxS
    · exact hnot.2 hxS
  · intro hvc
    rw [isPercolatingSet_iff, percolationClosure_def]
    refine Set.eq_univ_of_univ_subset ?_
    have hstep : percolationStep G r S = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun u ↦ (mem_percolationStep G r S u).mpr ?_
      by_cases hu : u ∈ S
      · exact Or.inl hu
      · refine Or.inr ?_
        have hsub : G.neighborSet u ⊆ S := fun v hv ↦ (hvc hv).elim (absurd · hu) id
        rw [Set.inter_eq_left.mpr hsub, ← G.coe_neighborFinset u,
          Set.encard_coe_eq_coe_finsetCard, G.card_neighborFinset_eq_degree, hreg u]
    exact hstep ▸ Set.subset_iUnion (fun n ↦ (percolationStep G r)^[n] S) 1

/-- Finset form of `isPercolatingSet_iff_isVertexCover` for `SimpleGraph.IsNeighborPercolating`.
-/
theorem isNeighborPercolating_iff_isVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hreg : G.IsRegularOfDegree r) (S : Finset V) :
    G.IsNeighborPercolating r S ↔ G.IsVertexCover (S : Set V) :=
  (isPercolatingSet_coe_iff_isNeighborPercolating G r S).symm.trans
    (isPercolatingSet_iff_isVertexCover hr hreg (S : Set V))

/-- In an `r`-regular finite graph with `r ≥ 2`, the `r`-percolation number equals the vertex
covering number (in `ℕ∞`). -/
theorem percolationNumber_eq_vertexCoverNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (hreg : G.IsRegularOfDegree r) :
    (percolationNumber G r : ℕ∞) = G.vertexCoverNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs_enc, hs_vc⟩ := G.vertexCoverNum_exists
    have hle : (percolationNumber G r : ℕ∞) ≤ (s.ncard : ℕ∞) :=
      Nat.cast_le.mpr (percolationNumber_le_of_isPercolatingSet
        ((isPercolatingSet_iff_isVertexCover hr hreg s).mpr hs_vc))
    simpa [(Set.toFinite s).cast_ncard_eq, hs_enc] using hle
  · obtain ⟨B, hB, hcard⟩ := exists_isPercolatingSet_ncard_eq G r
    have hle := ((isPercolatingSet_iff_isVertexCover hr hreg B).mp hB).vertexCoverNum_le
    rw [← (Set.toFinite B).cast_ncard_eq, hcard] at hle
    exact hle

/-- Finset percolation number form of `percolationNumber_eq_vertexCoverNum`. -/
theorem neighborPercolationNum_eq_vertexCoverNum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hreg : G.IsRegularOfDegree r) :
    (G.neighborPercolationNum r : ℕ∞) = G.vertexCoverNum := by
  rw [← percolationNumber_eq_neighborPercolationNum G r]
  exact percolationNumber_eq_vertexCoverNum hr hreg

/-- By Gallai's identity, in an `r`-regular finite graph with `r ≥ 2`,
`m(G, r) = |V(G)| - α(G)`. -/
theorem percolationNumber_eq_card_sub_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (hreg : G.IsRegularOfDegree r) :
    percolationNumber G r = Fintype.card V - G.indepNum := by
  have hcov : percolationNumber G r = G.vertexCoverNum.toNat := by
    simpa using congrArg ENat.toNat (percolationNumber_eq_vertexCoverNum hr hreg)
  have hgallai := G.indepNum_add_vertexCoverNum
  omega

/-- Finset percolation number form of Gallai's identity `m(G, r) = |V(G)| - α(G)`. -/
theorem neighborPercolationNum_eq_card_sub_indepNum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hreg : G.IsRegularOfDegree r) :
    G.neighborPercolationNum r = Fintype.card V - G.indepNum :=
  (percolationNumber_eq_neighborPercolationNum G r).symm.trans
    (percolationNumber_eq_card_sub_indepNum hr hreg)

end SubgraphAndVertexCover

/-! ### 2. Brooks' Coloring Theorem -/

section BrooksSection

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma cliqueFree_maxDegree_add_one_of_connected_of_ne_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hnotTop : G ≠ ⊤) :
    G.CliqueFree (G.maxDegree + 1) := by
  classical
  intro t ht
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [ht.card_eq]; omega : 0 < t.card)
  have hclosed : ∀ u ∈ t, ∀ w : V, G.Adj u w → w ∈ t := fun u hu w hadj ↦ by
    have hsub : t.erase u ⊆ G.neighborFinset u := fun z hz ↦
      (G.mem_neighborFinset u z).mpr (ht.isClique hu (Finset.mem_erase.mp hz).2
        (Finset.mem_erase.mp hz).1.symm)
    have hcard : (G.neighborFinset u).card ≤ (t.erase u).card := by
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu, ht.card_eq]
      simpa using G.degree_le_maxDegree u
    exact Finset.mem_of_mem_erase
      ((Finset.eq_of_subset_of_card_le hsub hcard) ▸ (G.mem_neighborFinset u w).mpr hadj)
  have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ t → b ∈ t := fun {a b} p ha ↦ by
    induction p with
    | nil => exact ha
    | @cons x y _ hxy _ ih => exact ih (hclosed x ha y hxy)
  have huniv : (t : Set V) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ (hconn x₀ y).elim fun p ↦ hwalk p hx₀
  exact hnotTop (SimpleGraph.isClique_univ.mp (huniv ▸ ht.isClique))

private lemma cycleGraph_adj_of_two_le {n : ℕ} (hn : 2 ≤ n) [NeZero n] (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i - j = 1 ∨ j - i = 1 := by
  rw [cycleGraph_adj', Fin.ext_iff, Fin.ext_iff, Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]

private lemma cycleGraph_degree_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).degree i = 2 :=
  match n, hn with
  | _ + 3, _ => cycleGraph_degree_three_le

/-- A finite connected graph is `2`-regular iff it is isomorphic to a cycle graph of length at
least `3`. -/
theorem connected_isRegularOfDegree_two_iff_exists_iso_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.IsRegularOfDegree 2 ↔ ∃ m, 3 ≤ m ∧ Nonempty (G ≃g cycleGraph m) := by
  classical
  constructor
  · intro hreg
    have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
      obtain ⟨v, _, hcard⟩ :=
        hacyc.isSubgraphDegenerate_one Set.univ Set.finite_univ ⟨hconn.nonempty.some, trivial⟩
      have hle : G.degree v ≤ 1 := by simpa [← G.ncard_neighborSet v, neighborSet] using hcard
      have := hreg v; omega
    rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc
    push Not at hnot_acyc
    obtain ⟨v₀, c, hc⟩ := hnot_acyc
    set m := c.length
    have hm3 : 3 ≤ m := hc.three_le_length
    have : NeZero m := ⟨by omega⟩
    let f : Fin m → V := fun i ↦ c.getVert (i.val + 1)
    have hf_inj : Function.Injective f := fun i j heq ↦ by
      have hget : ∀ k : Fin m, c.support.tail[k.val]'(by
          rw [List.length_tail, Walk.length_support]; omega) = f k := fun k ↦ by
        rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hc.support_nodup).mp
        ((hget i).trans (heq.trans (hget j).symm)))
    have hval_add : ∀ i : Fin m, (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 :=
      fun i ↦ by
        rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
    have hf_adj : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := fun i ↦ by
      by_cases hlast : i.val + 1 = m
      · have h0 : f i = c.getVert 0 := by simp [f, hlast, m]
        have h1 : f (i + 1) = c.getVert 1 := by simp [f, hval_add i, hlast]
        rw [h0, h1]; exact c.adj_getVert_succ (by omega)
      · have h1 : (i + 1).val = i.val + 1 := by simp [hval_add i, hlast]
        simpa only [f, h1] using c.adj_getVert_succ (show i.val + 1 < c.length by omega)
    have hf_adj_prev : ∀ i : Fin m, G.Adj (f i) (f (i - 1)) := fun i ↦ by
      simpa only [sub_add_cancel] using (hf_adj (i - 1)).symm
    have hnbr : ∀ (i : Fin m) (w : V), G.Adj (f i) w ↔ w = f (i + 1) ∨ w = f (i - 1) := by
      intro i w
      refine ⟨fun hadj ↦ ?_, fun hw ↦ hw.elim (fun h ↦ h ▸ hf_adj i) (fun h ↦ h ▸ hf_adj_prev i)⟩
      have hab : f (i + 1) ≠ f (i - 1) := fun h ↦ by
        have hstep : i + 1 + 1 = i := by rw [hf_inj h, sub_add_cancel]
        have hv := congrArg Fin.val hstep
        rw [hval_add (i + 1), hval_add i] at hv
        split_ifs at hv <;> omega
      have hsub : ({f (i + 1), f (i - 1)} : Finset V) ⊆ G.neighborFinset (f i) := by
        intro x hx; rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hf_adj i
        · exact Finset.mem_singleton.mp hx' ▸ hf_adj_prev i
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [card_neighborFinset_eq_degree, hreg (f i), Finset.card_pair hab])
      exact (Finset.mem_insert.mp (heq.symm ▸ (mem_neighborFinset G _ _).mpr hadj :
        w ∈ ({f (i + 1), f (i - 1)} : Finset V))).imp id Finset.mem_singleton.mp
    have hf_surj : Function.Surjective f := fun u ↦ by
      by_contra hu
      obtain ⟨p⟩ := hconn (f 0) u
      obtain ⟨_, ⟨i, rfl⟩, y, hy, hxy⟩ :=
        exists_adj_mem_notMem_of_walk (S := Set.range f) p ⟨0, rfl⟩ hu
      exact ((hnbr i y).mp hxy).elim (fun h ↦ hy ⟨i + 1, h.symm⟩) (fun h ↦ hy ⟨i - 1, h.symm⟩)
    refine ⟨m, hm3, ⟨SimpleGraph.Iso.symm
      { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
        map_rel_iff' := fun {i j} ↦ ?_ }⟩⟩
    change G.Adj (f i) (f j) ↔ (cycleGraph m).Adj i j
    rw [hnbr i (f j), cycleGraph_adj_of_two_le (by omega) i j, hf_inj.eq_iff, hf_inj.eq_iff]
    simp only [sub_eq_iff_eq_add, eq_sub_iff_add_eq]
    rw [add_comm 1 i, add_comm 1 j, eq_comm (a := i)]
    exact or_comm
  · rintro ⟨m, hm3, ⟨e⟩⟩ v
    have hcard : (G.neighborFinset v).card = ((cycleGraph m).neighborFinset (e v)).card :=
      Finset.card_bij (fun w _ ↦ e w)
        (fun _ hw ↦ ((cycleGraph m).mem_neighborFinset _ _).mpr
          (e.map_adj_iff.mpr ((G.mem_neighborFinset _ _).mp hw)))
        (fun _ _ _ _ h ↦ e.injective h)
        (fun x hx ↦ ⟨e.symm x, (G.mem_neighborFinset _ _).mpr
          (e.map_adj_iff.mp (by simpa using ((cycleGraph m).mem_neighborFinset _ _).mp hx)),
          e.apply_symm_apply x⟩)
    rw [← G.card_neighborFinset_eq_degree, hcard, card_neighborFinset_eq_degree,
      cycleGraph_degree_of_three_le hm3]

/-- A finite connected graph is `2`-regular of odd order iff it is isomorphic to an odd cycle.
-/
theorem connected_isRegularOfDegree_two_odd_iff_exists_iso_odd_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V)) ↔
      ∃ m, Odd m ∧ 3 ≤ m ∧ Nonempty (G ≃g cycleGraph m) := by
  constructor
  · rintro ⟨hreg, hodd⟩
    obtain ⟨m, hm3, ⟨e⟩⟩ :=
      (connected_isRegularOfDegree_two_iff_exists_iso_cycleGraph hconn).mp hreg
    have hm_eq : Fintype.card V = m := by
      simpa [Fintype.card_fin] using Fintype.card_congr e.toEquiv
    exact ⟨m, hm_eq ▸ hodd, hm3, ⟨e⟩⟩
  · rintro ⟨m, hodd, hm3, ⟨e⟩⟩
    have hm_eq : Fintype.card V = m := by
      simpa [Fintype.card_fin] using Fintype.card_congr e.toEquiv
    exact ⟨(connected_isRegularOfDegree_two_iff_exists_iso_cycleGraph hconn).mpr ⟨m, hm3, ⟨e⟩⟩,
      hm_eq ▸ hodd⟩

/-- Brooks' Coloring Theorem: every finite connected graph that is neither a complete graph nor
an odd cycle (`2`-regular of odd order) is `G.maxDegree`-colorable. -/
theorem thm_brooks_colorable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotTop : G ≠ ⊤)
    (hnotOdd : ¬ (G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V))) :
    G.Colorable G.maxDegree := by
  classical
  have : Nonempty V := hconn.nonempty
  have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp fun _ ↦
    hnotTop (Subsingleton.elim G ⊤)
  obtain ⟨u₀⟩ := hconn.nonempty
  have hmax_pos : 0 < G.maxDegree :=
    (hconn.preconnected.degree_pos_of_nontrivial u₀).trans_le (G.degree_le_maxDegree u₀)
  rcases Nat.lt_trichotomy G.maxDegree 2 with hlt2 | heq2 | hgt2
  · have hmax1 : G.maxDegree = 1 := by omega
    exfalso
    have hdeg1 : ∀ v : V, G.degree v = 1 := fun v ↦
      le_antisymm ((G.degree_le_maxDegree v).trans_eq hmax1)
        (hconn.preconnected.degree_pos_of_nontrivial v)
    obtain ⟨v₀, hv₀⟩ :=
      Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hdeg1 u₀]; omega)
    have hadj0 : G.Adj u₀ v₀ := (G.mem_neighborFinset u₀ v₀).mp hv₀
    by_cases hsub : ∀ w : V, w ∈ ({u₀, v₀} : Set V)
    · refine hnotTop ?_
      ext a b
      simp only [top_adj]
      refine ⟨fun h ↦ h.ne, fun hab ↦ ?_⟩
      rcases hsub a with rfl | rfl <;> rcases hsub b with rfl | rfl
      · exact (hab rfl).elim
      · exact hadj0
      · exact hadj0.symm
      · exact (hab rfl).elim
    · push Not at hsub
      obtain ⟨w, hw⟩ := hsub
      obtain ⟨p⟩ := hconn u₀ w
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        exists_adj_mem_notMem_of_walk (S := ({u₀, v₀} : Set V)) p (by simp) hw
      have hcard2 : 2 ≤ (G.neighborFinset x).card := by
        obtain ⟨z, hz, hxz⟩ : ∃ z ∈ ({u₀, v₀} : Set V), G.Adj x z := by
          rcases hx with rfl | rfl
          · exact ⟨v₀, by simp, hadj0⟩
          · exact ⟨u₀, by simp, hadj0.symm⟩
        have hne : z ≠ y := fun h ↦ hy (h ▸ hz)
        refine (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun z' hz' ↦ ?_)
        rw [G.mem_neighborFinset]
        rcases Finset.mem_insert.mp hz' with rfl | hmem
        · exact hxz
        · rw [Finset.mem_singleton.mp hmem]; exact hxy
      rw [G.card_neighborFinset_eq_degree, hdeg1 x] at hcard2
      omega
  · rw [heq2]
    refine colorable_two_of_forall_degree_le_two_of_even_twoRegular
      (fun v ↦ (G.degree_le_maxDegree v).trans_eq heq2) fun C hregC ↦ ?_
    have hsupp : ∀ v : V, v ∈ C.supp := fun v ↦ by
      obtain ⟨a, ha⟩ := C.nonempty_supp
      rw [C.mem_supp_iff] at ha ⊢
      exact (ConnectedComponent.eq.mpr (hconn v a)).trans ha
    let e : C.supp ≃ V := ⟨Subtype.val, fun v ↦ ⟨v, hsupp v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard : Fintype.card C.supp = Fintype.card V := Fintype.card_congr e
    have hreg : G.IsRegularOfDegree 2 := fun v ↦ by
      have hdegC := hregC ⟨v, hsupp v⟩
      have hcardN : (G.neighborFinset v).card =
          ((G.induce C.supp).neighborFinset ⟨v, hsupp v⟩).card :=
        Finset.card_bij (fun w _ ↦ ⟨w, hsupp w⟩)
          (fun _ hw ↦ ((G.induce C.supp).mem_neighborFinset _ _).mpr
            ((G.mem_neighborFinset _ _).mp hw))
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨w, _⟩ hx ↦ ⟨w, (G.mem_neighborFinset _ _).mpr
            (((G.induce C.supp).mem_neighborFinset _ _).mp hx), rfl⟩)
      rw [← G.card_neighborFinset_eq_degree, hcardN, card_neighborFinset_eq_degree, hdegC]
    have hnot_odd : ¬ Odd (Fintype.card V) := fun hodd ↦ hnotOdd ⟨hreg, hodd⟩
    rw [hcard]
    exact Nat.not_odd_iff_even.mp hnot_odd
  · exact colorable_of_maxDegree_le_of_cliqueFree hgt2 le_rfl
      (cliqueFree_maxDegree_add_one_of_connected_of_ne_top hconn hnotTop)

/-- Brooks' Coloring Theorem (`chromaticNumber` form): `G.chromaticNumber ≤ G.maxDegree` for
every finite connected graph neither complete nor an odd cycle (`2`-regular of odd order). -/
theorem thm_brooks {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotTop : G ≠ ⊤)
    (hnotOdd : ¬ (G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V))) :
    G.chromaticNumber ≤ G.maxDegree :=
  (thm_brooks_colorable hconn hnotTop hnotOdd).chromaticNumber_le

/-- Brooks' Coloring Theorem (`cycleGraph` exclusion form, `Colorable`). -/
theorem thm_brooks_colorable_of_not_odd_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnotTop : G ≠ ⊤)
    (hnotOdd : ¬ ∃ m, Odd m ∧ 3 ≤ m ∧ Nonempty (G ≃g cycleGraph m)) :
    G.Colorable G.maxDegree :=
  thm_brooks_colorable hconn hnotTop fun h ↦
    hnotOdd ((connected_isRegularOfDegree_two_odd_iff_exists_iso_odd_cycleGraph hconn).mp h)

/-- Brooks' Coloring Theorem (`cycleGraph` exclusion form, `chromaticNumber`). -/
theorem thm_brooks_of_not_odd_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnotTop : G ≠ ⊤)
    (hnotOdd : ¬ ∃ m, Odd m ∧ 3 ≤ m ∧ Nonempty (G ≃g cycleGraph m)) :
    G.chromaticNumber ≤ G.maxDegree :=
  (thm_brooks_colorable_of_not_odd_cycle hconn hnotTop hnotOdd).chromaticNumber_le

end BrooksSection

/-! ### 3. Independence Number and 3-Percolation Bounds -/

section BoundsSection

/-- Natural-number lower bound on the independence number from Brooks' theorem:
`|V(G)| ≤ Δ(G) * α(G)` for connected `G ≠ K_n` with `Δ(G) ≥ 3`. -/
theorem thm_lower_bound_alpha_nat {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnotTop : G ≠ ⊤) (hDelta : 3 ≤ G.maxDegree) :
    Fintype.card V ≤ G.maxDegree * G.indepNum := by
  have : Nonempty V := hconn.nonempty
  have hnotOdd : ¬ (G.IsRegularOfDegree 2 ∧ Odd (Fintype.card V)) := fun ⟨hreg, _⟩ ↦ by
    have := hreg.maxDegree_eq; omega
  have hcol : G.Colorable G.maxDegree := thm_brooks_colorable hconn hnotTop hnotOdd
  by_contra! hlt
  have hlt' : G.maxDegree * ((G.indepNum + 1) - 1) < Fintype.card V := by simpa using hlt
  obtain ⟨S, hS⟩ := exists_isNIndepSet_of_colorable hcol hlt'
  have hle := hS.isIndepSet.card_le_indepNum
  rw [hS.card_eq] at hle; omega

/-- Real-valued lower bound on the independence number: `|V(G)| / Δ(G) ≤ α(G)` for connected
`G ≠ K_n` with `Δ(G) ≥ 3`. -/
theorem thm_lower_bound_alpha {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnotTop : G ≠ ⊤) (hDelta : 3 ≤ G.maxDegree) :
    (Fintype.card V : ℝ) / G.maxDegree ≤ G.indepNum := by
  have hpos : (0 : ℝ) < G.maxDegree := by exact_mod_cast (by omega : 0 < G.maxDegree)
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast thm_lower_bound_alpha_nat hconn hnotTop hDelta

/-- Natural-number upper bound on the independence number of a claw-free graph:
`(δ(G) + 2) * α(G) ≤ 2 * |V(G)|`. -/
theorem thm_upper_bound_alpha_nat {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.IsClawFree) :
    (G.minDegree + 2) * G.indepNum ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hcomm :
      ∑ u ∈ I, ∑ v ∈ Iᶜ, (if G.Adj u v then 1 else 0) =
        ∑ v ∈ Iᶜ, ∑ u ∈ I, (if G.Adj u v then 1 else 0) :=
    Finset.sum_comm
  have hlhs : I.card * G.minDegree ≤ ∑ u ∈ I, ∑ v ∈ Iᶜ, (if G.Adj u v then 1 else 0) := by
    calc I.card * G.minDegree = ∑ _u ∈ I, G.minDegree := by simp
      _ ≤ ∑ u ∈ I, ∑ v ∈ Iᶜ, (if G.Adj u v then 1 else 0) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hfilt : Iᶜ.filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_compl, G.mem_neighborFinset]
          exact ⟨And.right, fun h ↦ ⟨fun hvI ↦ hI.isIndepSet hu hvI h.ne h, h⟩⟩
        rw [← Finset.card_filter, hfilt, G.card_neighborFinset_eq_degree]
        exact G.minDegree_le_degree u
  have hrhs : ∑ v ∈ Iᶜ, ∑ u ∈ I, (if G.Adj u v then 1 else 0) ≤ Iᶜ.card * 2 := by
    calc ∑ v ∈ Iᶜ, ∑ u ∈ I, (if G.Adj u v then 1 else 0) ≤ ∑ _v ∈ Iᶜ, 2 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [← Finset.card_filter]
          by_contra! hgt
          obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
          have htN : (t : Set V) ⊆ G.neighborSet v := fun u hu ↦
            (Finset.mem_filter.mp (htsub hu)).2.symm
          have htI : G.IsIndepSet (t : Set V) :=
            hI.isIndepSet.mono fun u hu ↦ (Finset.mem_filter.mp (htsub hu)).1
          exact (SimpleGraph.isClawFree_iff G).mp hcf v t htN ⟨htI, htcard⟩
      _ = Iᶜ.card * 2 := by simp
  have hcomb : I.card * G.minDegree ≤ (Fintype.card V - I.card) * 2 := by
    rw [Finset.card_compl] at hrhs
    exact hlhs.trans (hcomm ▸ hrhs)
  have hle_univ := I.card_le_univ
  rw [hI.card_eq] at hcomb hle_univ
  calc (G.minDegree + 2) * G.indepNum = G.indepNum * G.minDegree + G.indepNum * 2 := by ring
    _ ≤ (Fintype.card V - G.indepNum) * 2 + G.indepNum * 2 := Nat.add_le_add_right hcomb _
    _ = 2 * Fintype.card V := by rw [← Nat.add_mul, Nat.sub_add_cancel hle_univ, mul_comm]

/-- Real-valued upper bound on the independence number of a claw-free graph:
`α(G) ≤ (2 / (δ(G) + 2)) * |V(G)|`. -/
theorem thm_upper_bound_alpha {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.IsClawFree) :
    (G.indepNum : ℝ) ≤ (2 / ((G.minDegree : ℝ) + 2)) * Fintype.card V := by
  have hpos : (0 : ℝ) < (G.minDegree : ℝ) + 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact_mod_cast thm_upper_bound_alpha_nat hcf

/-- Combined natural-number bounds on `α(G)` for connected claw-free graphs `G ≠ K_n` with
`Δ(G) ≥ 3`. -/
theorem thm_bounds_alpha_nat {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree) (hnotTop : G ≠ ⊤)
    (hDelta : 3 ≤ G.maxDegree) :
    Fintype.card V ≤ G.maxDegree * G.indepNum ∧
      (G.minDegree + 2) * G.indepNum ≤ 2 * Fintype.card V :=
  ⟨thm_lower_bound_alpha_nat hconn hnotTop hDelta, thm_upper_bound_alpha_nat hcf⟩

/-- Combined real-valued bounds on `α(G)` for connected claw-free graphs `G ≠ K_n` with
`Δ(G) ≥ 3`. -/
theorem thm_bounds_alpha {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree) (hnotTop : G ≠ ⊤)
    (hDelta : 3 ≤ G.maxDegree) :
    (Fintype.card V : ℝ) / G.maxDegree ≤ G.indepNum ∧
      (G.indepNum : ℝ) ≤ (2 / ((G.minDegree : ℝ) + 2)) * Fintype.card V :=
  ⟨thm_lower_bound_alpha hconn hnotTop hDelta, thm_upper_bound_alpha hcf⟩

/-- Natural-number bounds on `α(G)` and the `3`-percolation number `b_3(G)` for connected
claw-free cubic graphs `G ≇ K₄`. -/
theorem thm_bounds_alpha_cubic_nat {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    (Fintype.card V ≤ 3 * G.indepNum ∧ 5 * G.indepNum ≤ 2 * Fintype.card V) ∧
      (3 * Fintype.card V ≤ 5 * G.neighborPercolationNum 3 ∧
        3 * G.neighborPercolationNum 3 ≤ 2 * Fintype.card V) := by
  have : Nonempty V := hconn.nonempty
  have hnotTop : G ≠ ⊤ := by
    rintro rfl
    obtain ⟨v⟩ := hconn.nonempty
    have hdeg := hreg v
    have hN : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext x; simp [ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hdeg
    exact hne.false ⟨Fintype.equivFinOfCardEq (by omega), by simp⟩
  have hbounds := thm_bounds_alpha_nat hconn hcf hnotTop (hreg.maxDegree_eq ▸ le_rfl)
  rw [hreg.maxDegree_eq, hreg.minDegree_eq] at hbounds
  have halpha_le : G.indepNum ≤ Fintype.card V := by
    obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    simpa [hS.card_eq] using S.card_le_univ
  have hm3 : G.neighborPercolationNum 3 = Fintype.card V - G.indepNum :=
    neighborPercolationNum_eq_card_sub_indepNum (by omega : 2 ≤ 3) hreg
  refine ⟨hbounds, ?_⟩
  omega

/-- Real-valued bounds on `α(G)` and the `3`-percolation number `b_3(G)` for connected
claw-free cubic graphs `G ≇ K₄`. -/
theorem thm_bounds_alpha_cubic {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    ((1 : ℝ) / 3 * Fintype.card V ≤ G.indepNum ∧
        (G.indepNum : ℝ) ≤ (2 : ℝ) / 5 * Fintype.card V) ∧
      ((3 : ℝ) / 5 * Fintype.card V ≤ G.neighborPercolationNum 3 ∧
        (G.neighborPercolationNum 3 : ℝ) ≤ (2 : ℝ) / 3 * Fintype.card V) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := thm_bounds_alpha_cubic_nat hconn hcf hreg hne
  have : (Fintype.card V : ℝ) ≤ 3 * G.indepNum := by exact_mod_cast h1
  have : 5 * (G.indepNum : ℝ) ≤ 2 * Fintype.card V := by exact_mod_cast h2
  have : 3 * (Fintype.card V : ℝ) ≤ 5 * G.neighborPercolationNum 3 := by exact_mod_cast h3
  have : 3 * (G.neighborPercolationNum 3 : ℝ) ≤ 2 * Fintype.card V := by exact_mod_cast h4
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Natural-number `percolationNumber G 3` form of `thm_bounds_alpha_cubic_nat`. -/
theorem thm_bounds_percolationNumber_cubic_nat {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    (Fintype.card V ≤ 3 * G.indepNum ∧ 5 * G.indepNum ≤ 2 * Fintype.card V) ∧
      (3 * Fintype.card V ≤ 5 * percolationNumber G 3 ∧
        3 * percolationNumber G 3 ≤ 2 * Fintype.card V) := by
  classical
  simpa only [percolationNumber_eq_neighborPercolationNum] using
    thm_bounds_alpha_cubic_nat hconn hcf hreg hne

/-- Real-valued `percolationNumber G 3` form of `thm_bounds_alpha_cubic`. -/
theorem thm_bounds_percolationNumber_cubic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    ((1 : ℝ) / 3 * Fintype.card V ≤ G.indepNum ∧
        (G.indepNum : ℝ) ≤ (2 : ℝ) / 5 * Fintype.card V) ∧
      ((3 : ℝ) / 5 * Fintype.card V ≤ percolationNumber G 3 ∧
        (percolationNumber G 3 : ℝ) ≤ (2 : ℝ) / 3 * Fintype.card V) := by
  classical
  simpa only [percolationNumber_eq_neighborPercolationNum] using
    thm_bounds_alpha_cubic hconn hcf hreg hne

end BoundsSection

end Papers.arxiv_2411_14889

end
