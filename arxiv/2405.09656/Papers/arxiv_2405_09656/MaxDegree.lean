module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Gabrielle Tauscheck,
   "Distance Critical Graphs", arXiv:2405.09656, https://arxiv.org/abs/2405.09656, DOI:
   https://doi.org/10.1007/s00373-025-02943-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_09656.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Edge Minimum and Maximum Degree Bounds for Distance Critical Graphs

This module formalizes the first part of Section 5 (`\label{sec:extremal}`, lines 296–418) of
Joshua Cooper and Gabrielle Tauscheck, *Distance Critical Graphs* (`arXiv:2405.09656`), under
standard Lean axioms.

## Main declarations

* `maxCycleEightGraph`, `cycleGraph_eight_lt_maxCycleEightGraph`,
  `isEdgeMaximalDistanceCritical_maxCycleEightGraph`: Figure `\label{fig:maxC8}`, an
  edge-maximal distance critical graph on $8$ vertices containing $C_8$ as a proper subgraph.
* `IsDistanceCritical.card_le_card_edgeFinset`, `card_edgeFinset_cycleGraph_of_five_le`:
  Lemma `\label{lem:minedges}`, every finite distance critical graph on $n$ vertices has at least
  $n$ edges, attained by $C_n$ for $n \ge 5$.
* `IsDistanceCritical.degree_le_card_sub_four`, `IsDistanceCritical.maxDegree_le_card_sub_four`,
  `exists_isDistanceCritical_maxDegree_eq_sub_four`,
  `IsDistanceCritical.maxDegree_eq_two_of_card_eq_five`: Lemma `\label{lem:maxdegree}` and Figure
  `\label{fig:maxdegree}`, maximum degree at most $n - 4$ for $n \ge 6$ and tightness for every
  $n \ge 6$ (with `IsDistanceCritical.maxDegree_eq_two_of_card_eq_five` showing every $5$-vertex
  distance critical graph has maximum degree $2 = n - 3$).

## Source correspondence

* `main.tex` (`\label{sec:extremal}`, lines 296–418):
  - Figure `\label{fig:maxC8}` (lines 298–328): `maxCycleEightGraph`,
    `cycleGraph_eight_lt_maxCycleEightGraph`, `isEdgeMaximalDistanceCritical_maxCycleEightGraph`.
  - Lemma `\label{lem:minedges}` (lines 333–339): `IsDistanceCritical.card_le_card_edgeFinset`,
    `card_edgeFinset_cycleGraph_of_five_le`.
  - Lemma `\label{lem:maxdegree}` & Figure `\label{fig:maxdegree}` (lines 341–418):
    `IsDistanceCritical.degree_le_card_sub_four`, `IsDistanceCritical.maxDegree_le_card_sub_four`,
    `maxDegreeSevenGraph`, `maxDegEvenGraph`, `maxDegOddGraph`,
    `exists_isDistanceCritical_maxDegree_eq_sub_four`, `maxDegree_cycleGraph_five`,
    `IsDistanceCritical.maxDegree_eq_two_of_card_eq_five`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2405_09656

/-! ### Figure `\label{fig:maxC8}`: Edge-Maximal Supergraph of $C_8$ -/

section MaxCycleEight

/-- The $3$-regular Möbius ladder graph on $8$ vertices, obtained from
`cycleGraph 8` by adjoining the four antipodal chords $\{i, i + 4\}$. -/
def maxCycleEightGraph : SimpleGraph (Fin 8) where
  Adj u v := (cycleGraph 8).Adj u v ∨ u - v = 4
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of adjacency in `maxCycleEightGraph`. -/
theorem maxCycleEightGraph_def :
    maxCycleEightGraph.Adj = fun u v : Fin 8 ↦ (cycleGraph 8).Adj u v ∨ u - v = 4 := by
  rfl

/-- Adjacency characterization in `maxCycleEightGraph`. -/
@[simp]
theorem maxCycleEightGraph_adj (u v : Fin 8) :
    maxCycleEightGraph.Adj u v ↔ (cycleGraph 8).Adj u v ∨ u - v = 4 := by
  rfl

/-- Computable adjacency relation on `maxCycleEightGraph`. -/
instance instDecidableRelMaxCycleEightGraph : DecidableRel maxCycleEightGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (maxCycleEightGraph_adj u v).symm

/-- **Figure**: `cycleGraph 8` is a strict spanning subgraph of
`maxCycleEightGraph`. -/
theorem cycleGraph_eight_lt_maxCycleEightGraph : cycleGraph 8 < maxCycleEightGraph := by
  refine lt_of_le_of_ne (fun u v h ↦ (maxCycleEightGraph_adj u v).mpr (Or.inl h)) fun heq ↦ ?_
  have h04 : maxCycleEightGraph.Adj 0 4 := by decide
  have hn04 : ¬(cycleGraph 8).Adj 0 4 := by decide
  exact hn04 (heq ▸ h04)

/-- **Figure**: `maxCycleEightGraph` is distance critical. -/
theorem isDistanceCritical_maxCycleEightGraph : IsDistanceCritical maxCycleEightGraph := by
  rw [isDistanceCritical_iff_forall_hasDeterminingPair]
  simp only [hasDeterminingPair_def, isDeterminingPair_def]
  decide

private def maxCycleEightAddEdgeBool (x y a b : Fin 8) : Bool :=
  decide (maxCycleEightGraph.Adj a b) || ((a == x && b == y) || (a == y && b == x))

private lemma maxCycleEight_sup_edge_adj_iff {x y a b : Fin 8} :
    (maxCycleEightGraph ⊔ SimpleGraph.edge x y).Adj a b ↔
      a ≠ b ∧ maxCycleEightAddEdgeBool x y a b = true := by
  rw [sup_adj, edge_adj]
  simp only [maxCycleEightAddEdgeBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hne, h⟩ ↦ ?_⟩
  · rcases h with h | ⟨h, hne⟩
    · exact ⟨maxCycleEightGraph.ne_of_adj h, Or.inl h⟩
    · exact ⟨hne, Or.inr h⟩
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hne⟩

/-- **Figure**: `maxCycleEightGraph` is an edge-maximal distance critical
graph on $8$ vertices. -/
theorem isEdgeMaximalDistanceCritical_maxCycleEightGraph :
    IsEdgeMaximalDistanceCritical maxCycleEightGraph := by
  rw [isEdgeMaximalDistanceCritical_def]
  refine ⟨isDistanceCritical_maxCycleEightGraph, ?_⟩
  have hcheck : ∀ x y : Fin 8, x ≠ y → ¬maxCycleEightGraph.Adj x y →
      ¬∀ v : Fin 8, ∃ a b : Fin 8,
        a ≠ b ∧
          ¬(a ≠ b ∧ maxCycleEightAddEdgeBool x y a b = true) ∧
          (v ≠ a ∧ maxCycleEightAddEdgeBool x y v a = true) ∧
          (v ≠ b ∧ maxCycleEightAddEdgeBool x y v b = true) ∧
          ∀ w : Fin 8,
            (w ≠ a ∧ maxCycleEightAddEdgeBool x y w a = true) →
              (w ≠ b ∧ maxCycleEightAddEdgeBool x y w b = true) → w = v := by
    decide
  intro x y hxy hnadj hdc
  rw [isDistanceCritical_iff_forall_hasDeterminingPair] at hdc
  simp only [hasDeterminingPair_def, isDeterminingPair_def,
    maxCycleEight_sup_edge_adj_iff] at hdc
  exact hcheck x y hxy hnadj hdc

end MaxCycleEight

/-! ### Lemma `\label{lem:minedges}`: Minimum Number of Edges -/

section MinEdges

variable {V : Type*}

/-- **Lemma**: Every finite distance critical graph on $n$ vertices has
at least $n$ edges. -/
theorem IsDistanceCritical.card_le_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdc : IsDistanceCritical G) :
    Fintype.card V ≤ G.edgeFinset.card := by
  have hsum : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    simpa [Finset.sum_const, Finset.card_univ, mul_comm] using
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hdc.two_le_degree v
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  omega

private lemma card_edgeFinset_cycleGraph_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- **Lemma (`\label{lem:minedges}`, tightness)**: For every $n \ge 5$, the cycle graph $C_n$ is
distance critical and has exactly $n$ edges. -/
theorem card_edgeFinset_cycleGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    IsDistanceCritical (cycleGraph n) ∧ (cycleGraph n).edgeFinset.card = n :=
  ⟨isDistanceCritical_cycleGraph hn, card_edgeFinset_cycleGraph_three_le (by omega)⟩

end MinEdges

/-! ### Lemma `\label{lem:maxdegree}` & Tightness Constructions -/

section MaxDegreeBound

variable {V : Type*}

private lemma maxDegree_case_two_classification {G : SimpleGraph V} {v u₁ u₂ w a b : V}
    (hu_adj : G.Adj u₁ u₂) (hw : G.Adj v w)
    (hpart : ∀ z : V, z = v ∨ G.Adj v z ∨ z = u₁ ∨ z = u₂)
    (hab : IsDeterminingPair G w a b) :
    ∃ x : V, (x = v ∨ G.Adj v x) ∧ (IsDeterminingPair G w x u₁ ∨ IsDeterminingPair G w x u₂) := by
  have hw_ne : v ≠ w := G.ne_of_adj hw
  have hnot_both_S : ¬(G.Adj v a ∧ G.Adj v b) := fun ⟨ha, hb⟩ ↦
    hw_ne (hab.eq_of_adj ha hb)
  have hb_or_a : ¬G.Adj v b ∨ ¬G.Adj v a := by tauto
  have aux : ∀ {p q : V}, IsDeterminingPair G w p q → ¬G.Adj v q →
      ∃ x : V, (x = v ∨ G.Adj v x) ∧
        (IsDeterminingPair G w x u₁ ∨ IsDeterminingPair G w x u₂) := by
    intro p q hpq hqS
    rcases hpart q with hqv_eq | hqv | hqu1 | hqu2
    · subst hqv_eq
      have hp_not_S : ¬G.Adj q p := fun hpv ↦ hpq.not_adj hpv.symm
      rcases hpart p with hpq_eq | hpv | hpu1 | hpu2
      · exact absurd hpq_eq hpq.ne
      · exact absurd hpv hp_not_S
      · subst hpu1
        exact ⟨q, Or.inl rfl, Or.inl hpq.symm⟩
      · subst hpu2
        exact ⟨q, Or.inl rfl, Or.inr hpq.symm⟩
    · exact absurd hqv hqS
    · subst hqu1
      rcases hpart p with hpv_eq | hpv | hpu1 | hpu2
      · exact ⟨p, Or.inl hpv_eq, Or.inl hpq⟩
      · exact ⟨p, Or.inr hpv, Or.inl hpq⟩
      · exact absurd hpu1 hpq.ne
      · subst hpu2
        exact absurd hu_adj.symm hpq.not_adj
    · subst hqu2
      rcases hpart p with hpv_eq | hpv | hpu1 | hpu2
      · exact ⟨p, Or.inl hpv_eq, Or.inr hpq⟩
      · exact ⟨p, Or.inr hpv, Or.inr hpq⟩
      · subst hpu1
        exact absurd hu_adj hpq.not_adj
      · exact absurd hpu2 hpq.ne
  rcases hb_or_a with hb | ha
  · exact aux hab hb
  · exact aux hab.symm ha

/-- **Lemma (`\label{lem:maxdegree}`, vertex form)**: In any finite distance critical graph $G$ on
$n \ge 6$ vertices, every vertex $v \in V(G)$ has degree at most $n - 4$. -/
theorem IsDistanceCritical.degree_le_card_sub_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V) (hdc : IsDistanceCritical G) (v : V) :
    G.degree v ≤ Fintype.card V - 4 := by
  classical
  by_contra! hgt
  have hdeg : Fintype.card V - 3 ≤ G.degree v := by omega
  let S : Finset V := G.neighborFinset v
  have hvS : v ∉ S := G.notMem_neighborFinset_self v
  have hScard : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  let R : Finset V := Finset.univ \ insert v S
  have hmemR : ∀ z : V, z ∈ R ↔ z ≠ v ∧ ¬G.Adj v z := fun z ↦ by simp [R, S, mem_neighborFinset]
  have hRcard_eq : R.card + (1 + G.degree v) = Fintype.card V := by
    have hins : (insert v S).card = 1 + G.degree v := by
      rw [Finset.card_insert_of_notMem hvS, hScard]; omega
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v S))
    rwa [Finset.card_univ, hins] at this
  have hRle : R.card ≤ 2 := by omega
  have hdp : ∀ u : V, ∃ a b : V, IsDeterminingPair G u a b := fun u ↦
    (hasDeterminingPair_def G u).mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc u)
  have hcases : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hcases with hR0 | hR1 | hR2
  · have hRempty : R = ∅ := Finset.card_eq_zero.mp hR0
    have huniv : ∀ z : V, z ≠ v → G.Adj v z := fun z hzv ↦ by
      by_contra hnad
      have hzR : z ∈ R := (hmemR z).mpr ⟨hzv, hnad⟩
      simp [hRempty] at hzR
    obtain ⟨w, hwS⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hw : G.Adj v w := (mem_neighborFinset G v w).mp hwS
    obtain ⟨a, b, hab⟩ := hdp w
    have hav : a ≠ v := fun h ↦ hab.not_adj (h ▸ huniv b (h ▸ hab.ne).symm)
    have hbv : b ≠ v := fun h ↦ hab.not_adj (h ▸ huniv a (h ▸ hab.ne)).symm
    exact G.loopless.irrefl v (hab.eq_of_adj (huniv a hav) (huniv b hbv) ▸ hw)
  · obtain ⟨u, hRu⟩ := Finset.card_eq_one.mp hR1
    obtain ⟨huv, hnu⟩ := (hmemR u).mp (by simp [hRu])
    obtain ⟨a, b, hab⟩ := hdp u
    have hadj_of : ∀ {x y : V}, IsDeterminingPair G u x y → G.Adj v x := fun {x _} hxy ↦ by
      by_contra hnx
      have hxv : x ≠ v := fun h ↦ hnu (h ▸ hxy.adj_left).symm
      have hxR : x ∈ R := (hmemR x).mpr ⟨hxv, hnx⟩
      rw [hRu, Finset.mem_singleton] at hxR
      exact hxy.ne_left hxR
    exact huv.symm (hab.eq_of_adj (hadj_of hab) (hadj_of hab.symm))
  · obtain ⟨u₁, u₂, hu_ne, hRpair⟩ := Finset.card_eq_two.mp hR2
    obtain ⟨hu₁v, hnu₁⟩ := (hmemR u₁).mp (by simp [hRpair])
    obtain ⟨_, hnu₂⟩ := (hmemR u₂).mp (by simp [hRpair])
    have hpart : ∀ z : V, z = v ∨ G.Adj v z ∨ z = u₁ ∨ z = u₂ := fun z ↦ by
      by_cases hzv : z = v
      · exact Or.inl hzv
      · by_cases hzad : G.Adj v z
        · exact Or.inr (Or.inl hzad)
        · have hzR : z ∈ R := (hmemR z).mpr ⟨hzv, hzad⟩
          rw [hRpair, Finset.mem_insert, Finset.mem_singleton] at hzR
          exact Or.inr (Or.inr hzR)
    have hu_adj : G.Adj u₁ u₂ := by
      obtain ⟨p, q, hpq⟩ := hdp u₁
      have hpv : p ≠ v := fun h ↦ hnu₁ (h ▸ hpq.adj_left).symm
      have hqv : q ≠ v := fun h ↦ hnu₁ (h ▸ hpq.adj_right).symm
      rcases hpart p with hpv_eq | hpS | hpu1 | hpu2
      · exact absurd hpv_eq hpv
      · rcases hpart q with hqv_eq | hqS | hqu1 | hqu2
        · exact absurd hqv_eq hqv
        · exact absurd (hpq.eq_of_adj hpS hqS) hu₁v.symm
        · exact absurd hqu1 hpq.ne_right
        · exact hqu2 ▸ hpq.adj_right
      · exact absurd hpu1 hpq.ne_left
      · exact hpu2 ▸ hpq.adj_left
    have hclass : ∀ w : V, G.Adj v w →
        ∃ x : V, (x = v ∨ G.Adj v x) ∧
          (IsDeterminingPair G w x u₁ ∨ IsDeterminingPair G w x u₂) := fun w hw ↦
      let ⟨a, b, hab⟩ := hdp w; maxDegree_case_two_classification hu_adj hw hpart hab
    have hno_x_S : ∀ {w x u u' : V}, G.Adj u u' → ¬G.Adj v u' → G.Adj v w → G.Adj v x →
        (∀ y : V, G.Adj v y → ∃ z : V, IsDeterminingPair G y z u ∨ IsDeterminingPair G y z u') →
        ¬IsDeterminingPair G w x u := fun {_ x _ _} huu' hnu' hw hx hcl hwxu ↦ by
      obtain ⟨z, hzu | hzu'⟩ := hcl x hx
      · exact hwxu.not_adj hzu.adj_right
      · exact hnu' (hwxu.eq_of_adj hzu'.adj_right.symm huu'.symm ▸ hw)
    have hall_vu : ∀ w ∈ S, IsDeterminingPair G w v u₁ ∨ IsDeterminingPair G w v u₂ := by
      intro w hwS
      have hw : G.Adj v w := (mem_neighborFinset G v w).mp hwS
      obtain ⟨x, rfl | hxS, hwu₁ | hwu₂⟩ := hclass w hw
      · exact Or.inl hwu₁
      · exact Or.inr hwu₂
      · exact absurd hwu₁ (hno_x_S hu_adj hnu₂ hw hxS fun y hy ↦
          let ⟨z, _, hz⟩ := hclass y hy; ⟨z, hz⟩)
      · exact absurd hwu₂ (hno_x_S hu_adj.symm hnu₁ hw hxS fun y hy ↦
          let ⟨z, _, hz⟩ := hclass y hy; ⟨z, hz.symm⟩)
    have hcard_le_one : ∀ u : V, (S.filter fun w ↦ IsDeterminingPair G w v u).card ≤ 1 :=
      fun u ↦ Finset.card_le_one.mpr fun x hx y hy ↦
        ((Finset.mem_filter.mp hx).2.eq_of_adj
          (Finset.mem_filter.mp hy).2.adj_left (Finset.mem_filter.mp hy).2.adj_right).symm
    let S₁ := S.filter fun w ↦ IsDeterminingPair G w v u₁
    let S₂ := S.filter fun w ↦ IsDeterminingPair G w v u₂
    have hSsub : S ⊆ S₁ ∪ S₂ := fun w hw ↦ by
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      exact (hall_vu w hw).imp (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩)
    have hS₁ : S₁.card ≤ 1 := hcard_le_one u₁
    have hS₂ : S₂.card ≤ 1 := hcard_le_one u₂
    have hScard_le : S.card ≤ 2 :=
      (Finset.card_le_card hSsub).trans ((Finset.card_union_le S₁ S₂).trans (by omega))
    omega

/-- **Lemma**: The maximum degree of any finite distance critical graph
$G$ on $n \ge 6$ vertices is at most $n - 4$. -/
theorem IsDistanceCritical.maxDegree_le_card_sub_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V) (hdc : IsDistanceCritical G) :
    G.maxDegree ≤ Fintype.card V - 4 :=
  G.maxDegree_le_of_forall_degree_le _ (hdc.degree_le_card_sub_four hn)

end MaxDegreeBound

section MaxDegreeConstructions

/-- The $5$-cycle `cycleGraph 5` has maximum degree $2$. -/
theorem maxDegree_cycleGraph_five : (cycleGraph 5).maxDegree = 2 := by decide

/-- On $n = 5$ vertices, every distance critical graph $G$ has maximum degree $2 = n - 3$
(showing sharpness of the $n \ge 6$ hypothesis in Lemma `\label{lem:maxdegree}`). -/
theorem IsDistanceCritical.maxDegree_eq_two_of_card_eq_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 5)
    (hdc : IsDistanceCritical G) : G.maxDegree = 2 := by
  obtain ⟨e⟩ := hdc.nonempty_iso_cycleGraph_five hcard
  exact e.maxDegree_eq.trans maxDegree_cycleGraph_five

private lemma maxDegree_cycleGraph_six : (cycleGraph 6).maxDegree = 2 := by decide

/-- Seven-vertex distance critical graph achieving maximum degree $3 = 7 - 4$, obtained from the
$6$-cycle $(0, 1, 2, 3, 4, 5)$ by adding vertex $6$ adjacent to the antipodal pair $\{0, 3\}$. -/
def maxDegreeSevenGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 6 ∧ v.val < 6 ∧ ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)) ∨
      (u = 6 ∧ (v = 0 ∨ v = 3)) ∨ (v = 6 ∧ (u = 0 ∨ u = 3))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of adjacency in `maxDegreeSevenGraph`. -/
theorem maxDegreeSevenGraph_def :
    maxDegreeSevenGraph.Adj = fun u v : Fin 7 ↦
      (u.val < 6 ∧ v.val < 6 ∧ ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)) ∨
        (u = 6 ∧ (v = 0 ∨ v = 3)) ∨ (v = 6 ∧ (u = 0 ∨ u = 3)) := by
  rfl

/-- Adjacency characterization in `maxDegreeSevenGraph`. -/
@[simp]
theorem maxDegreeSevenGraph_adj (u v : Fin 7) :
    maxDegreeSevenGraph.Adj u v ↔
      (u.val < 6 ∧ v.val < 6 ∧ ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)) ∨
        (u = 6 ∧ (v = 0 ∨ v = 3)) ∨ (v = 6 ∧ (u = 0 ∨ u = 3)) := by
  rfl

/-- Computable adjacency relation on `maxDegreeSevenGraph`. -/
instance instDecidableRelMaxDegreeSevenGraph : DecidableRel maxDegreeSevenGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (maxDegreeSevenGraph_adj u v).symm

/-- `maxDegreeSevenGraph` is distance critical. -/
theorem isDistanceCritical_maxDegreeSevenGraph : IsDistanceCritical maxDegreeSevenGraph := by
  rw [isDistanceCritical_iff_forall_hasDeterminingPair]
  simp only [hasDeterminingPair_def, isDeterminingPair_def]
  decide

/-- `maxDegreeSevenGraph` has maximum degree $3 = 7 - 4$. -/
theorem maxDegree_maxDegreeSevenGraph : maxDegreeSevenGraph.maxDegree = 3 := by decide

/-- Directed generating relation on vertex indices for the even-order maximum-degree
construction. -/
def maxDegBaseRel (k a b : ℕ) : Prop :=
  (a < k ∧ b = k + a) ∨
    (a = 2 * k + 1 ∧ b < k) ∨
    (a = 2 * k + 2 ∧ k ≤ b ∧ b < 2 * k) ∨
    (a = 2 * k ∧ b < 2 * k) ∨
    ((a = 2 * k + 1 ∨ a = 2 * k + 2) ∧ b = 2 * k + 3)

/-- Definitional equivalence for `maxDegBaseRel`. -/
theorem maxDegBaseRel_iff (k a b : ℕ) :
    maxDegBaseRel k a b ↔
      (a < k ∧ b = k + a) ∨
        (a = 2 * k + 1 ∧ b < k) ∨
        (a = 2 * k + 2 ∧ k ≤ b ∧ b < 2 * k) ∨
        (a = 2 * k ∧ b < 2 * k) ∨
        ((a = 2 * k + 1 ∨ a = 2 * k + 2) ∧ b = 2 * k + 3) := by
  rfl

/-- Computable decidability of `maxDegBaseRel`. -/
instance instDecidableMaxDegBaseRel (k a b : ℕ) : Decidable (maxDegBaseRel k a b) :=
  decidable_of_iff _ (maxDegBaseRel_iff k a b).symm

private lemma maxDegBaseRel_ne {k a b : ℕ} (h : maxDegBaseRel k a b) : a ≠ b := by
  rw [maxDegBaseRel_iff] at h
  omega

/-- Even-order tightness graph on $2k + 4$ vertices: indices
$0, \dots, k - 1$ represent $U$, $k, \dots, 2k - 1$ represent $U'$, and
$2k, 2k + 1, 2k + 2, 2k + 3$ represent $v, w_1, w_2, w_3$. -/
def maxDegEvenGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 4)) :=
  SimpleGraph.fromRel fun a b ↦ maxDegBaseRel k a.val b.val

/-- Adjacency characterization in `maxDegEvenGraph k`. -/
@[simp]
theorem maxDegEvenGraph_adj {k : ℕ} (a b : Fin (2 * k + 4)) :
    (maxDegEvenGraph k).Adj a b ↔ maxDegBaseRel k a.val b.val ∨ maxDegBaseRel k b.val a.val := by
  rw [maxDegEvenGraph, fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hab ↦ ?_, h⟩⟩
  subst hab
  rcases h with h | h <;> exact maxDegBaseRel_ne h rfl

/-- Computable adjacency relation on `maxDegEvenGraph k`. -/
instance instDecidableRelMaxDegEvenGraph (k : ℕ) : DecidableRel (maxDegEvenGraph k).Adj :=
  fun a b ↦ decidable_of_iff _ (maxDegEvenGraph_adj a b).symm

/-- **Figure (`\label{fig:maxdegree}`, distance criticality)**: For every $k \ge 2$, the even-order
construction `maxDegEvenGraph k` on $2k + 4$ vertices is distance critical. -/
theorem isDistanceCritical_maxDegEvenGraph {k : ℕ} (hk : 2 ≤ k) :
    IsDistanceCritical (maxDegEvenGraph k) := by
  refine isDistanceCritical_of_forall_hasDeterminingPair fun x ↦ ?_
  rw [hasDeterminingPair_def]
  have hx := x.isLt
  have mk_dp : ∀ (av bv : ℕ) (ha : av < 2 * k + 4) (hb : bv < 2 * k + 4),
      av ≠ bv →
      ¬(maxDegBaseRel k av bv ∨ maxDegBaseRel k bv av) →
      (maxDegBaseRel k x.val av ∨ maxDegBaseRel k av x.val) →
      (maxDegBaseRel k x.val bv ∨ maxDegBaseRel k bv x.val) →
      (∀ w : Fin (2 * k + 4),
        (maxDegBaseRel k w.val av ∨ maxDegBaseRel k av w.val) →
        (maxDegBaseRel k w.val bv ∨ maxDegBaseRel k bv w.val) → w.val = x.val) →
      ∃ a b : Fin (2 * k + 4), IsDeterminingPair (maxDegEvenGraph k) x a b := by
    intro av bv ha hb hne hnab hxa hxb huniq
    refine ⟨⟨av, ha⟩, ⟨bv, hb⟩, ?_⟩
    rw [isDeterminingPair_def, maxDegEvenGraph_adj, maxDegEvenGraph_adj, maxDegEvenGraph_adj]
    refine ⟨fun h ↦ hne (congrArg Fin.val h), hnab, hxa, hxb, fun w hwa hwb ↦ Fin.ext ?_⟩
    exact huniq w ((maxDegEvenGraph_adj w ⟨av, ha⟩).mp hwa)
      ((maxDegEvenGraph_adj w ⟨bv, hb⟩).mp hwb)
  by_cases h1 : x.val < k
  · refine mk_dp (k + x.val) (2 * k + 1) (by omega) (by omega) (by omega)
      (by simp only [maxDegBaseRel_iff]; omega)
      (Or.inl ((maxDegBaseRel_iff _ _ _).mpr (Or.inl ⟨h1, rfl⟩)))
      (Or.inr ((maxDegBaseRel_iff _ _ _).mpr (Or.inr (Or.inl ⟨rfl, h1⟩)))) fun w hwa hwb ↦ ?_
    have := w.isLt; simp only [maxDegBaseRel_iff] at hwa hwb; omega
  · by_cases h2 : x.val < 2 * k
    · refine mk_dp (x.val - k) (2 * k + 2) (by omega) (by omega) (by omega)
        (by simp only [maxDegBaseRel_iff]; omega)
        (Or.inr ((maxDegBaseRel_iff _ _ _).mpr (Or.inl ⟨by omega, by omega⟩)))
        (Or.inr ((maxDegBaseRel_iff _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, h2⟩)))))
        fun w hwa hwb ↦ ?_
      have := w.isLt; simp only [maxDegBaseRel_iff] at hwa hwb; omega
    · by_cases h3 : x.val = 2 * k
      · refine mk_dp 0 (k + 1) (by omega) (by omega) (by omega)
          (by simp only [maxDegBaseRel_iff]; omega)
          (Or.inl ((maxDegBaseRel_iff _ _ _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by omega⟩))))))
          (Or.inl ((maxDegBaseRel_iff _ _ _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by omega⟩)))))) fun w hwa hwb ↦ ?_
        have := w.isLt; simp only [maxDegBaseRel_iff] at hwa hwb; omega
      · by_cases h4 : x.val = 2 * k + 1
        · refine mk_dp 0 (2 * k + 3) (by omega) (by omega) (by omega)
            (by simp only [maxDegBaseRel_iff]; omega)
            (Or.inl ((maxDegBaseRel_iff _ _ _).mpr (Or.inr (Or.inl ⟨h4, by omega⟩))))
            (Or.inl ((maxDegBaseRel_iff _ _ _).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl h4, rfl⟩)))))) fun w hwa hwb ↦ ?_
          have := w.isLt; simp only [maxDegBaseRel_iff] at hwa hwb; omega
        · by_cases h5 : x.val = 2 * k + 2
          · refine mk_dp k (2 * k + 3) (by omega) (by omega) (by omega)
              (by simp only [maxDegBaseRel_iff]; omega)
              (Or.inl ((maxDegBaseRel_iff _ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨h5, le_rfl, by omega⟩)))))
              (Or.inl ((maxDegBaseRel_iff _ _ _).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr h5, rfl⟩)))))) fun w hwa hwb ↦ ?_
            have := w.isLt; simp only [maxDegBaseRel_iff] at hwa hwb; omega
          · have h6 : x.val = 2 * k + 3 := by omega
            refine mk_dp (2 * k + 1) (2 * k + 2) (by omega) (by omega) (by omega)
              (by simp only [maxDegBaseRel_iff]; omega)
              (Or.inr ((maxDegBaseRel_iff _ _ _).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, h6⟩))))))
              (Or.inr ((maxDegBaseRel_iff _ _ _).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, h6⟩)))))) fun w hwa hwb ↦ ?_
            have := w.isLt; simp only [maxDegBaseRel_iff] at hwa hwb; omega

/-- **Figure (`\label{fig:maxdegree}`, maximum degree)**: For every $k \ge 2$, `maxDegEvenGraph k`
has maximum degree $2k = (2k + 4) - 4$. -/
theorem maxDegree_maxDegEvenGraph {k : ℕ} (hk : 2 ≤ k) :
    (maxDegEvenGraph k).maxDegree = 2 * k := by
  have hle : (maxDegEvenGraph k).maxDegree ≤ 2 * k := by
    simpa [Fintype.card_fin] using
      (isDistanceCritical_maxDegEvenGraph hk).maxDegree_le_card_sub_four (by simp; omega)
  let v : Fin (2 * k + 4) := ⟨2 * k, by omega⟩
  have hv_val : v.val = 2 * k := rfl
  let S : Finset (Fin (2 * k + 4)) :=
    (Finset.univ : Finset (Fin (2 * k))).image (Fin.castLE (by omega))
  have hsub : S ⊆ (maxDegEvenGraph k).neighborFinset v := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    rw [mem_neighborFinset, maxDegEvenGraph_adj, hv_val, Fin.val_castLE]
    exact Or.inl ((maxDegBaseRel_iff k (2 * k) j.val).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j.isLt⟩)))))
  have hdeg : 2 * k ≤ (maxDegEvenGraph k).degree v := by
    calc
      2 * k = S.card := by
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
      _ ≤ ((maxDegEvenGraph k).neighborFinset v).card := Finset.card_le_card hsub
      _ = (maxDegEvenGraph k).degree v := (maxDegEvenGraph k).card_neighborFinset_eq_degree v
  exact le_antisymm hle (hdeg.trans ((maxDegEvenGraph k).degree_le_maxDegree v))

/-- Directed generating relation on vertex indices for the odd-order maximum-degree
construction. -/
def maxDegOddRel (k a b : ℕ) : Prop :=
  maxDegBaseRel k a b ∨ ((a = 2 * k ∨ a = 2 * k + 3) ∧ b = 2 * k + 4)

/-- Definitional equivalence for `maxDegOddRel`. -/
theorem maxDegOddRel_iff (k a b : ℕ) :
    maxDegOddRel k a b ↔
      maxDegBaseRel k a b ∨ ((a = 2 * k ∨ a = 2 * k + 3) ∧ b = 2 * k + 4) := by
  rfl

/-- Computable decidability of `maxDegOddRel`. -/
instance instDecidableMaxDegOddRel (k a b : ℕ) : Decidable (maxDegOddRel k a b) :=
  decidable_of_iff _ (maxDegOddRel_iff k a b).symm

/-- Odd-order tightness graph on $2k + 5$ vertices extending `maxDegEvenGraph k` by vertex $w_4$
(`2 * k + 4`) adjacent to $v$ (`2 * k`) and $w_3$ (`2 * k + 3`). -/
def maxDegOddGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 5)) :=
  SimpleGraph.fromRel fun a b ↦ maxDegOddRel k a.val b.val

/-- Adjacency characterization in `maxDegOddGraph k`. -/
@[simp]
theorem maxDegOddGraph_adj {k : ℕ} (a b : Fin (2 * k + 5)) :
    (maxDegOddGraph k).Adj a b ↔ maxDegOddRel k a.val b.val ∨ maxDegOddRel k b.val a.val := by
  rw [maxDegOddGraph, fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hab ↦ ?_, h⟩⟩
  subst hab
  rw [maxDegOddRel_iff] at h
  rcases h with (h | h) | h
  · exact maxDegBaseRel_ne h rfl
  · omega
  · rcases (maxDegOddRel_iff k a.val a.val).mp h with h' | h'
    · exact maxDegBaseRel_ne h' rfl
    · omega

/-- Computable adjacency relation on `maxDegOddGraph k`. -/
instance instDecidableRelMaxDegOddGraph (k : ℕ) : DecidableRel (maxDegOddGraph k).Adj :=
  fun a b ↦ decidable_of_iff _ (maxDegOddGraph_adj a b).symm

/-- For every $k \ge 2$, the odd-order construction `maxDegOddGraph k` on $2k + 5$ vertices is
distance critical. -/
theorem isDistanceCritical_maxDegOddGraph {k : ℕ} (hk : 2 ≤ k) :
    IsDistanceCritical (maxDegOddGraph k) := by
  refine isDistanceCritical_of_forall_hasDeterminingPair fun x ↦ ?_
  rw [hasDeterminingPair_def]
  have hx := x.isLt
  have liftL : ∀ {a b : ℕ}, maxDegBaseRel k a b → maxDegOddRel k a b ∨ maxDegOddRel k b a :=
    fun h ↦ Or.inl ((maxDegOddRel_iff _ _ _).mpr (Or.inl h))
  have liftR : ∀ {a b : ℕ}, maxDegBaseRel k b a → maxDegOddRel k a b ∨ maxDegOddRel k b a :=
    fun h ↦ Or.inr ((maxDegOddRel_iff _ _ _).mpr (Or.inl h))
  have mk_dp : ∀ (av bv : ℕ) (ha : av < 2 * k + 5) (hb : bv < 2 * k + 5),
      av ≠ bv →
      ¬(maxDegOddRel k av bv ∨ maxDegOddRel k bv av) →
      (maxDegOddRel k x.val av ∨ maxDegOddRel k av x.val) →
      (maxDegOddRel k x.val bv ∨ maxDegOddRel k bv x.val) →
      (∀ w : Fin (2 * k + 5),
        (maxDegOddRel k w.val av ∨ maxDegOddRel k av w.val) →
        (maxDegOddRel k w.val bv ∨ maxDegOddRel k bv w.val) → w.val = x.val) →
      ∃ a b : Fin (2 * k + 5), IsDeterminingPair (maxDegOddGraph k) x a b := by
    intro av bv ha hb hne hnab hxa hxb huniq
    refine ⟨⟨av, ha⟩, ⟨bv, hb⟩, ?_⟩
    rw [isDeterminingPair_def, maxDegOddGraph_adj, maxDegOddGraph_adj, maxDegOddGraph_adj]
    refine ⟨fun h ↦ hne (congrArg Fin.val h), hnab, hxa, hxb, fun w hwa hwb ↦ Fin.ext ?_⟩
    exact huniq w ((maxDegOddGraph_adj w ⟨av, ha⟩).mp hwa)
      ((maxDegOddGraph_adj w ⟨bv, hb⟩).mp hwb)
  by_cases h1 : x.val < k
  · refine mk_dp (k + x.val) (2 * k + 1) (by omega) (by omega) (by omega)
      (by simp only [maxDegOddRel_iff, maxDegBaseRel_iff]; omega)
      (liftL ((maxDegBaseRel_iff _ _ _).mpr (Or.inl ⟨h1, rfl⟩)))
      (liftR ((maxDegBaseRel_iff _ _ _).mpr (Or.inr (Or.inl ⟨rfl, h1⟩)))) fun w hwa hwb ↦ ?_
    have := w.isLt; simp only [maxDegOddRel_iff, maxDegBaseRel_iff] at hwa hwb
    rcases hwa with hwa | hwa <;> rcases hwb with hwb | hwb <;> omega
  · by_cases h2 : x.val < 2 * k
    · refine mk_dp (x.val - k) (2 * k + 2) (by omega) (by omega) (by omega)
        (by simp only [maxDegOddRel_iff, maxDegBaseRel_iff]; omega)
        (liftR ((maxDegBaseRel_iff _ _ _).mpr (Or.inl ⟨by omega, by omega⟩)))
        (liftR ((maxDegBaseRel_iff _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, h2⟩)))))
        fun w hwa hwb ↦ ?_
      have := w.isLt; simp only [maxDegOddRel_iff, maxDegBaseRel_iff] at hwa hwb
      rcases hwa with hwa | hwa <;> rcases hwb with hwb | hwb <;> omega
    · by_cases h3 : x.val = 2 * k
      · refine mk_dp 0 (k + 1) (by omega) (by omega) (by omega)
          (by simp only [maxDegOddRel_iff, maxDegBaseRel_iff]; omega)
          (liftL ((maxDegBaseRel_iff _ _ _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by omega⟩))))))
          (liftL ((maxDegBaseRel_iff _ _ _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by omega⟩)))))) fun w hwa hwb ↦ ?_
        have := w.isLt; simp only [maxDegOddRel_iff, maxDegBaseRel_iff] at hwa hwb
        rcases hwa with hwa | hwa <;> rcases hwb with hwb | hwb <;> omega
      · by_cases h4 : x.val = 2 * k + 1
        · refine mk_dp 0 (2 * k + 3) (by omega) (by omega) (by omega)
            (by simp only [maxDegOddRel_iff, maxDegBaseRel_iff]; omega)
            (liftL ((maxDegBaseRel_iff _ _ _).mpr (Or.inr (Or.inl ⟨h4, by omega⟩))))
            (liftL ((maxDegBaseRel_iff _ _ _).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl h4, rfl⟩)))))) fun w hwa hwb ↦ ?_
          have := w.isLt; simp only [maxDegOddRel_iff, maxDegBaseRel_iff] at hwa hwb
          rcases hwa with hwa | hwa <;> rcases hwb with hwb | hwb <;> omega
        · by_cases h5 : x.val = 2 * k + 2
          · refine mk_dp k (2 * k + 3) (by omega) (by omega) (by omega)
              (by simp only [maxDegOddRel_iff, maxDegBaseRel_iff]; omega)
              (liftL ((maxDegBaseRel_iff _ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨h5, le_rfl, by omega⟩)))))
              (liftL ((maxDegBaseRel_iff _ _ _).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr h5, rfl⟩)))))) fun w hwa hwb ↦ ?_
            have := w.isLt; simp only [maxDegOddRel_iff, maxDegBaseRel_iff] at hwa hwb
            rcases hwa with hwa | hwa <;> rcases hwb with hwb | hwb <;> omega
          · by_cases h6 : x.val = 2 * k + 3
            · refine mk_dp (2 * k + 1) (2 * k + 2) (by omega) (by omega) (by omega)
                (by simp only [maxDegOddRel_iff, maxDegBaseRel_iff]; omega)
                (liftR ((maxDegBaseRel_iff _ _ _).mpr
                  (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, h6⟩))))))
                (liftR ((maxDegBaseRel_iff _ _ _).mpr
                  (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, h6⟩)))))) fun w hwa hwb ↦ ?_
              have := w.isLt; simp only [maxDegOddRel_iff, maxDegBaseRel_iff] at hwa hwb
              rcases hwa with hwa | hwa <;> rcases hwb with hwb | hwb <;> omega
            · have h7 : x.val = 2 * k + 4 := by omega
              refine mk_dp (2 * k) (2 * k + 3) (by omega) (by omega) (by omega)
                (by simp only [maxDegOddRel_iff, maxDegBaseRel_iff]; omega)
                (Or.inr ((maxDegOddRel_iff _ _ _).mpr (Or.inr ⟨Or.inl rfl, h7⟩)))
                (Or.inr ((maxDegOddRel_iff _ _ _).mpr (Or.inr ⟨Or.inr rfl, h7⟩)))
                fun w hwa hwb ↦ ?_
              have := w.isLt; simp only [maxDegOddRel_iff, maxDegBaseRel_iff] at hwa hwb
              rcases hwa with hwa | hwa <;> rcases hwb with hwb | hwb <;> omega

/-- For every $k \ge 2$, `maxDegOddGraph k` has maximum degree $2k + 1 = (2k + 5) - 4$. -/
theorem maxDegree_maxDegOddGraph {k : ℕ} (hk : 2 ≤ k) :
    (maxDegOddGraph k).maxDegree = 2 * k + 1 := by
  have hle : (maxDegOddGraph k).maxDegree ≤ 2 * k + 1 := by
    simpa [Fintype.card_fin] using
      (isDistanceCritical_maxDegOddGraph hk).maxDegree_le_card_sub_four (by simp; omega)
  let v : Fin (2 * k + 5) := ⟨2 * k, by omega⟩
  have hv_val : v.val = 2 * k := rfl
  let w₄ : Fin (2 * k + 5) := ⟨2 * k + 4, by omega⟩
  have hw₄_val : w₄.val = 2 * k + 4 := rfl
  let S : Finset (Fin (2 * k + 5)) :=
    (Finset.univ : Finset (Fin (2 * k))).image (Fin.castLE (by omega))
  have hw₄_not : w₄ ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, heq⟩
    have hv := congrArg Fin.val heq
    have := j.isLt
    rw [Fin.val_castLE, hw₄_val] at hv
    omega
  have hsub : insert w₄ S ⊆ (maxDegOddGraph k).neighborFinset v := by
    intro u hu
    rw [mem_neighborFinset, maxDegOddGraph_adj, hv_val]
    rcases Finset.mem_insert.mp hu with rfl | huS
    · rw [hw₄_val]
      exact Or.inl ((maxDegOddRel_iff k (2 * k) (2 * k + 4)).mpr (Or.inr ⟨Or.inl rfl, rfl⟩))
    · rcases Finset.mem_image.mp huS with ⟨j, _, rfl⟩
      rw [Fin.val_castLE]
      exact Or.inl ((maxDegOddRel_iff k (2 * k) j.val).mpr (Or.inl
        ((maxDegBaseRel_iff k (2 * k) j.val).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j.isLt⟩)))))))
  have hdeg : 2 * k + 1 ≤ (maxDegOddGraph k).degree v := by
    calc
      2 * k + 1 = (insert w₄ S).card := by
        rw [Finset.card_insert_of_notMem hw₄_not,
          Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
      _ ≤ ((maxDegOddGraph k).neighborFinset v).card := Finset.card_le_card hsub
      _ = (maxDegOddGraph k).degree v := (maxDegOddGraph k).card_neighborFinset_eq_degree v
  exact le_antisymm hle (hdeg.trans ((maxDegOddGraph k).degree_le_maxDegree v))

end MaxDegreeConstructions

section MaxDegreeTightness

attribute [local instance] Classical.propDecidable

private lemma maxDegree_congr_decidable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.maxDegree V G _ d₁ = @SimpleGraph.maxDegree V G _ d₂ := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rw [hd]

/-- **Figure & Lemma (`\label{lem:maxdegree}`, tightness)**: For every
$n \ge 6$, there exists a distance critical graph on $n$ vertices whose maximum degree equals
$n - 4$. -/
theorem exists_isDistanceCritical_maxDegree_eq_sub_four {n : ℕ} (hn : 6 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsDistanceCritical G ∧ G.maxDegree = n - 4 := by
  by_cases hn6 : n = 6
  · subst hn6
    refine ⟨cycleGraph 6, isDistanceCritical_cycleGraph (by decide), ?_⟩
    rw [maxDegree_congr_decidable (cycleGraph 6) _ inferInstance]
    exact maxDegree_cycleGraph_six
  · by_cases hn7 : n = 7
    · subst hn7
      refine ⟨maxDegreeSevenGraph, isDistanceCritical_maxDegreeSevenGraph, ?_⟩
      rw [maxDegree_congr_decidable maxDegreeSevenGraph _ inferInstance]
      exact maxDegree_maxDegreeSevenGraph
    · by_cases heven : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k + 4 := ⟨(n - 4) / 2, by omega⟩
        have hk : 2 ≤ k := by omega
        refine ⟨maxDegEvenGraph k, isDistanceCritical_maxDegEvenGraph hk, ?_⟩
        rw [maxDegree_congr_decidable (maxDegEvenGraph k) _ inferInstance]
        simpa using maxDegree_maxDegEvenGraph hk
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k + 5 := ⟨(n - 5) / 2, by omega⟩
        have hk : 2 ≤ k := by omega
        refine ⟨maxDegOddGraph k, isDistanceCritical_maxDegOddGraph hk, ?_⟩
        rw [maxDegree_congr_decidable (maxDegOddGraph k) _ inferInstance]
        simpa using maxDegree_maxDegOddGraph hk


end MaxDegreeTightness

end Papers.arxiv_2405_09656
