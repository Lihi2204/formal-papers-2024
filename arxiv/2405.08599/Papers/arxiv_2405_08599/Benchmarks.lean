module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2405_08599.ParentLayers

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Benchmark Graphs: Figure 1 (2-Node Oscillation) and Figure 2 (9-Node Graph)

This module formalizes the two concrete benchmark graph examples from Section II
and Section IV of Yuanqiu Mo and He Wang, *"The distributed biased
min-consensus protocol revisited: pre-specified finite time control strategies and small-gain based
analysis"* (`arXiv:2405.08599v1`).

## Main declarations

- `Papers.arxiv_2405_08599.fig1Init`,
  `Papers.arxiv_2405_08599.minConsensusStep_completeGraph_fin2`,
  `Papers.arxiv_2405_08599.minConsensusIter_fig1_even`,
  `Papers.arxiv_2405_08599.minConsensusIter_fig1_odd`,
  `Papers.arxiv_2405_08599.minConsensusIter_fig1_ne`: Figure 1 (`\label{fig:example2}`,
  `example2.png`) 2-node persistent oscillation under discrete-time min-consensus Eq. (2).
- `Papers.arxiv_2405_08599.fig2Adj`, `Papers.arxiv_2405_08599.fig2Graph`,
  `Papers.arxiv_2405_08599.fig2Weight`, `Papers.arxiv_2405_08599.fig2Sources`,
  `Papers.arxiv_2405_08599.isDBMCGraph_fig2`,
  `Papers.arxiv_2405_08599.sourceDist_fig2`,
  `Papers.arxiv_2405_08599.trueParents_fig2_node4`,
  `Papers.arxiv_2405_08599.trueParents_fig2_node6`,
  `Papers.arxiv_2405_08599.mem_longestShortestPathLayer_fig2_node6`,
  `Papers.arxiv_2405_08599.notMem_longestShortestPathLayer_fig2_node6`,
  `Papers.arxiv_2405_08599.effectiveDiameter_fig2`: Figure 2 (`\label{fig:example1}`,
  `example1.pdf`) 9-node verification of shortest path distances, true parent sets, layers, and
  effective diameter $\mathcal{D}(G) = 3$.
- `Papers.arxiv_2405_08599.trueParents_fig2_node8`,
  `Papers.arxiv_2405_08599.fig2_node8_nonParent_ratios`,
  `Papers.arxiv_2405_08599.isNonParentGainRatio_fig2`: Section IV (line 785) verification of
  $\mathcal{P}(8) = \{9\}$, $x_8 / (x_6 + w_{68}) = x_8 / (x_7 + w_{78}) = 1/3$, and Eq. (44) on
  Figure 2 with $\zeta = 2/3$.

## Source correspondence

Corresponds to `manuscript.tex`:
- Figure 1 (`\label{fig:example2}`, `example2.png`): lines 365–370, 384–389.
- Figure 2 (`\label{fig:example1}`, `example1.pdf`): lines 421–430.
- Non-parent ratio $\zeta = 2/3$ verification on Figure 2: line 785.
-/

public section

namespace Papers.arxiv_2405_08599

open SimpleGraph

section Fig1Benchmark

/-- Initial state $z(0) = (5, 10)$ of the 2-node graph in Figure 1 (`\label{fig:example2}`,
`example2.png`). -/
def fig1Init : Fin 2 → ℝ := ![5, 10]

lemma fig1Init_def : fig1Init = ![5, 10] := by rfl

@[simp, grind =] lemma fig1Init_zero : fig1Init 0 = 5 := by rfl

@[simp, grind =] lemma fig1Init_one : fig1Init 1 = 10 := by rfl

private lemma neighborFinset_completeGraph_fin2_zero :
    (completeGraph (Fin 2)).neighborFinset 0 = {1} := by decide

private lemma neighborFinset_completeGraph_fin2_one :
    (completeGraph (Fin 2)).neighborFinset 1 = {0} := by decide

/-- On the 2-node complete graph `completeGraph (Fin 2)`, one step of discrete-time min-consensus
swaps the two nodes' states. -/
theorem minConsensusStep_completeGraph_fin2 (z : Fin 2 → ℝ) :
    minConsensusStep (completeGraph (Fin 2)) z = ![z 1, z 0] := by
  ext i; fin_cases i
  · change minConsensusStep (completeGraph (Fin 2)) z 0 = z 1
    rw [minConsensusStep_def]
    simp only [neighborFinset_completeGraph_fin2_zero, Finset.singleton_nonempty, ↓reduceDIte,
      Finset.inf'_singleton]
  · change minConsensusStep (completeGraph (Fin 2)) z 1 = z 0
    rw [minConsensusStep_def]
    simp only [neighborFinset_completeGraph_fin2_one, Finset.singleton_nonempty, ↓reduceDIte,
      Finset.inf'_singleton]

/-- Figure 1 (`\label{fig:example2}`, `example2.png`): at every even time step `2 * k`, the
discrete-time min-consensus state on `completeGraph (Fin 2)` from `fig1Init` is `![5, 10]`. -/
theorem minConsensusIter_fig1_even (k : ℕ) :
    minConsensusIter (completeGraph (Fin 2)) fig1Init (2 * k) = ![5, 10] := by
  induction k with
  | zero => simp [fig1Init]
  | succ k ih =>
    have hstep1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hstep1, minConsensusIter_succ, minConsensusIter_succ, ih,
      minConsensusStep_completeGraph_fin2, minConsensusStep_completeGraph_fin2]
    rfl

/-- Figure 1 (`\label{fig:example2}`, `example2.png`): at every odd time step `2 * k + 1`, the
discrete-time min-consensus state on `completeGraph (Fin 2)` from `fig1Init` is `![10, 5]`. -/
theorem minConsensusIter_fig1_odd (k : ℕ) :
    minConsensusIter (completeGraph (Fin 2)) fig1Init (2 * k + 1) = ![10, 5] := by
  rw [minConsensusIter_succ, minConsensusIter_fig1_even, minConsensusStep_completeGraph_fin2]; rfl

/-- Figure 1 (`\label{fig:example2}`, `example2.png`): without the non-increasing property, node 0
and node 1 exchange their initial states `5` and `10` forever and never achieve min-consensus. -/
theorem minConsensusIter_fig1_ne (k : ℕ) :
    minConsensusIter (completeGraph (Fin 2)) fig1Init k 0 ≠
      minConsensusIter (completeGraph (Fin 2)) fig1Init k 1 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [minConsensusIter_fig1_even]; norm_num
  · rw [minConsensusIter_fig1_odd]; norm_num

end Fig1Benchmark

section Fig2Benchmark

/-- Boolean adjacency matrix of the 9-node undirected graph in Figure 2 (`\label{fig:example1}`,
`example1.pdf`), where `Fin 9` indices `0..8` correspond to 1-indexed nodes `1..9`. -/
@[expose] def fig2Adj (i j : Fin 9) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 1 && j == 3) || (i == 3 && j == 1) ||
  (i == 1 && j == 4) || (i == 4 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) ||
  (i == 2 && j == 4) || (i == 4 && j == 2) ||
  (i == 3 && j == 5) || (i == 5 && j == 3) ||
  (i == 4 && j == 6) || (i == 6 && j == 4) ||
  (i == 5 && j == 7) || (i == 7 && j == 5) ||
  (i == 5 && j == 8) || (i == 8 && j == 5) ||
  (i == 6 && j == 7) || (i == 7 && j == 6) ||
  (i == 7 && j == 8) || (i == 8 && j == 7)

lemma fig2Adj_def (i j : Fin 9) :
    fig2Adj i j =
      ((i == 0 && j == 1) || (i == 1 && j == 0) ||
       (i == 0 && j == 2) || (i == 2 && j == 0) ||
       (i == 1 && j == 3) || (i == 3 && j == 1) ||
       (i == 1 && j == 4) || (i == 4 && j == 1) ||
       (i == 2 && j == 3) || (i == 3 && j == 2) ||
       (i == 2 && j == 4) || (i == 4 && j == 2) ||
       (i == 3 && j == 5) || (i == 5 && j == 3) ||
       (i == 4 && j == 6) || (i == 6 && j == 4) ||
       (i == 5 && j == 7) || (i == 7 && j == 5) ||
       (i == 5 && j == 8) || (i == 8 && j == 5) ||
       (i == 6 && j == 7) || (i == 7 && j == 6) ||
       (i == 7 && j == 8) || (i == 8 && j == 7)) := by rfl

/-- The 9-node undirected benchmark graph of Figure 2 (`\label{fig:example1}`, `example1.pdf`). -/
@[expose] def fig2Graph : SimpleGraph (Fin 9) where
  Adj i j := fig2Adj i j = true
  symm := ⟨fun i j ↦ by revert i j; decide⟩
  loopless := ⟨fun i ↦ by revert i; decide⟩

/-- Decidable adjacency predicate for `fig2Graph`. -/
local instance instDecidableRelFig2GraphAdj : DecidableRel fig2Graph.Adj :=
  fun i j ↦ by
    change Decidable (fig2Adj i j = true)
    infer_instance

/-- Edge weights of the 9-node graph in Figure 2 (`\label{fig:example1}`, lines 427–428): all edges
have weight `1` except $w_{69} = w_{96} = 2$ (0-indexed nodes `5` and `8`). -/
def fig2Weight (i j : Fin 9) : ℝ :=
  if (i = 5 ∧ j = 8) ∨ (i = 8 ∧ j = 5) then 2 else 1

lemma fig2Weight_def (i j : Fin 9) :
    fig2Weight i j = if (i = 5 ∧ j = 8) ∨ (i = 8 ∧ j = 5) then 2 else 1 := by rfl

/-- Source set $S = \{1, 9\}$ (0-indexed `{0, 8}`) of the 9-node graph in Figure 2. -/
def fig2Sources : Set (Fin 9) := {0, 8}

lemma fig2Sources_def : fig2Sources = ({0, 8} : Set (Fin 9)) := by rfl

private lemma fig2Graph_reachable_zero (v : Fin 9) : fig2Graph.Reachable 0 v := by
  have h01 : fig2Graph.Reachable 0 1 := Adj.reachable (by decide)
  have h02 : fig2Graph.Reachable 0 2 := Adj.reachable (by decide)
  have h03 : fig2Graph.Reachable 0 3 := h01.trans (Adj.reachable (by decide))
  have h04 : fig2Graph.Reachable 0 4 := h01.trans (Adj.reachable (by decide))
  have h05 : fig2Graph.Reachable 0 5 := h03.trans (Adj.reachable (by decide))
  have h06 : fig2Graph.Reachable 0 6 := h04.trans (Adj.reachable (by decide))
  have h07 : fig2Graph.Reachable 0 7 := h06.trans (Adj.reachable (by decide))
  have h08 : fig2Graph.Reachable 0 8 := h05.trans (Adj.reachable (by decide))
  fin_cases v
  · exact Reachable.refl 0
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · exact h07
  · exact h08

/-- The 9-node benchmark graph of Figure 2 satisfies the standing DBMC
graph hypothesis (`IsDBMCGraph`). -/
theorem isDBMCGraph_fig2 : IsDBMCGraph fig2Graph fig2Weight fig2Sources := by
  rw [isDBMCGraph_iff]
  refine ⟨inferInstance,
    ⟨fun u v ↦ (fig2Graph_reachable_zero u).symm.trans (fig2Graph_reachable_zero v)⟩,
    ⟨fun i j _ ↦ ?_, fun i j ↦ ?_⟩, ⟨0, by simp [fig2Sources]⟩, ?_⟩
  · dsimp [fig2Weight]
    split_ifs <;> norm_num
  · dsimp [fig2Weight]
    split_ifs <;> tauto
  · intro h
    have h1 : (1 : Fin 9) ∈ fig2Sources := h ▸ Set.mem_univ 1
    simp [fig2Sources] at h1

private def fig2DistNat : Fin 9 → ℕ := ![0, 1, 1, 2, 2, 2, 2, 1, 0]

private def fig2WeightNat (i j : Fin 9) : ℕ :=
  if (i = 5 ∧ j = 8) ∨ (i = 8 ∧ j = 5) then 2 else 1

private lemma fig2Weight_eq_natCast (i j : Fin 9) :
    fig2Weight i j = (fig2WeightNat i j : ℝ) := by
  dsimp [fig2Weight, fig2WeightNat]
  split_ifs <;> norm_num

private lemma fig2DistNat_bellman :
    ∀ i : Fin 9, i ≠ 0 ∧ i ≠ 8 →
      (∀ j : Fin 9, fig2Graph.Adj i j → fig2DistNat i ≤ fig2DistNat j + fig2WeightNat i j) ∧
      (∃ j : Fin 9, fig2Graph.Adj i j ∧ fig2DistNat i = fig2DistNat j + fig2WeightNat i j) := by
  decide

private lemma fig2Dist_eq_natCast :
    (![0, 1, 1, 2, 2, 2, 2, 1, 0] : Fin 9 → ℝ) = fun i ↦ (fig2DistNat i : ℝ) := by
  ext i
  fin_cases i <;> norm_num [fig2DistNat]

/-- Exact shortest path distances $x = (0, 1, 1, 2, 2, 2, 2, 1, 0)$ for the 9-node graph of
Figure 2. -/
theorem sourceDist_fig2 :
    sourceDist fig2Graph fig2Weight fig2Sources = ![0, 1, 1, 2, 2, 2, 2, 1, 0] := by
  rw [fig2Dist_eq_natCast]
  symm
  refine eq_sourceDist_of_bellman isDBMCGraph_fig2 (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rcases hi with rfl | rfl <;> norm_num [fig2DistNat]
  · have hi' : i ≠ 0 ∧ i ≠ 8 := by
      simpa [fig2Sources] using hi
    obtain ⟨h1, j, hadj, hj⟩ := fig2DistNat_bellman i hi'
    refine ⟨fun k hhadj ↦ ?_, j, hadj, ?_⟩
    · rw [fig2Weight_eq_natCast]
      exact_mod_cast h1 k hhadj
    · rw [fig2Weight_eq_natCast]
      exact_mod_cast hj

private lemma mem_trueParents_fig2_iff (i j : Fin 9) :
    j ∈ trueParents fig2Graph fig2Weight fig2Sources i ↔
      (i ≠ 0 ∧ i ≠ 8) ∧ fig2Graph.Adj i j ∧
        fig2DistNat i = fig2DistNat j + fig2WeightNat i j := by
  have hcast : ∀ k : Fin 9,
      sourceDist fig2Graph fig2Weight fig2Sources k = (fig2DistNat k : ℝ) := by
    intro k
    rw [sourceDist_fig2, fig2Dist_eq_natCast]
  rw [mem_trueParents_iff, hcast i, hcast j, fig2Weight_eq_natCast]
  simp only [fig2Sources, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  norm_cast

/-- Figure 2 (`\label{fig:example1}`, line 427): the true parent set of node 4 (0-indexed `3`) is
$\mathcal{P}(4) = \{2, 3\}$ (0-indexed `{1, 2}`). -/
theorem trueParents_fig2_node4 :
    trueParents fig2Graph fig2Weight fig2Sources 3 = {1, 2} := by
  ext j
  rw [mem_trueParents_fig2_iff]
  revert j
  decide

/-- Figure 2 (`\label{fig:example1}`, line 429): the true parent set of node 6 (0-indexed `5`) is
$\mathcal{P}(6) = \{8, 9\}$ (0-indexed `{7, 8}`). -/
theorem trueParents_fig2_node6 :
    trueParents fig2Graph fig2Weight fig2Sources 5 = {7, 8} := by
  ext j
  rw [mem_trueParents_fig2_iff]
  revert j
  decide

/-- Section IV (line 785): in Figure 2, the true parent set of node 8 (0-indexed `7`) is
$\mathcal{P}(8) = \{9\}$ (0-indexed `{8}`). -/
theorem trueParents_fig2_node8 :
    trueParents fig2Graph fig2Weight fig2Sources 7 = {8} := by
  ext j
  rw [mem_trueParents_fig2_iff]
  revert j
  decide

private def fig2HopsNat : Fin 9 → ℕ := ![0, 1, 1, 2, 2, 2, 2, 1, 0]

private lemma fig2_hops_step :
    (∀ i : Fin 9, (fig2HopsNat i = 0 ↔ i = 0 ∨ i = 8)) ∧
    (∀ i j : Fin 9, ((i ≠ 0 ∧ i ≠ 8) ∧ fig2Graph.Adj i j ∧
      fig2DistNat i = fig2DistNat j + fig2WeightNat i j) →
        fig2HopsNat j + 1 ≤ fig2HopsNat i) ∧
    (∀ i : Fin 9, (i ≠ 0 ∧ i ≠ 8) →
      ∃ j : Fin 9, ((i ≠ 0 ∧ i ≠ 8) ∧ fig2Graph.Adj i j ∧
        fig2DistNat i = fig2DistNat j + fig2WeightNat i j) ∧
        fig2HopsNat i = fig2HopsNat j + 1) := by
  decide

private lemma maxShortestPathHops_fig2_eq (i : Fin 9) :
    maxShortestPathHops fig2Graph fig2Weight fig2Sources i = fig2HopsNat i := by
  suffices ∀ n (u : Fin 9), fig2HopsNat u = n →
      maxShortestPathHops fig2Graph fig2Weight fig2Sources u = n from
    this (fig2HopsNat i) i rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    by_cases huS : u ∈ fig2Sources
    · have h0 : fig2HopsNat u = 0 :=
        (fig2_hops_step.1 u).mpr (by simpa [fig2Sources] using huS)
      rw [← hu, h0]
      exact (maxShortestPathHops_eq_zero_iff isDBMCGraph_fig2 u).mpr huS
    · have hu' : u ≠ 0 ∧ u ≠ 8 := by simpa [fig2Sources] using huS
      refine le_antisymm ?_ ?_
      · obtain ⟨j, hj, hjeq⟩ :=
          exists_mem_trueParents_maxShortestPathHops_eq isDBMCGraph_fig2 huS
        have hle : fig2HopsNat j + 1 ≤ fig2HopsNat u :=
          fig2_hops_step.2.1 u j ((mem_trueParents_fig2_iff u j).mp hj)
        have hj_hops : maxShortestPathHops fig2Graph fig2Weight fig2Sources j = fig2HopsNat j :=
          ih (fig2HopsNat j) (by omega) j rfl
        omega
      · obtain ⟨j, hj_raw, hjeq⟩ := fig2_hops_step.2.2 u hu'
        have hj : j ∈ trueParents fig2Graph fig2Weight fig2Sources u :=
          (mem_trueParents_fig2_iff u j).mpr hj_raw
        have hj_hops : maxShortestPathHops fig2Graph fig2Weight fig2Sources j = fig2HopsNat j :=
          ih (fig2HopsNat j) (by omega) j rfl
        have hlt := maxShortestPathHops_lt_of_mem_trueParents isDBMCGraph_fig2 hj
        omega

/-- Figure 2 (`\label{fig:example1}`, line 429): node 6 (0-indexed `5`) belongs to layer
$\mathcal{F}_2$. -/
theorem mem_longestShortestPathLayer_fig2_node6 :
    (5 : Fin 9) ∈ longestShortestPathLayer fig2Graph fig2Weight fig2Sources 2 := by
  rw [mem_longestShortestPathLayer_iff, maxShortestPathHops_fig2_eq]
  rfl

/-- Figure 2 (`\label{fig:example1}`, line 429): node 6 (0-indexed `5`) does not belong to layer
$\mathcal{F}_1$. -/
theorem notMem_longestShortestPathLayer_fig2_node6 :
    (5 : Fin 9) ∉ longestShortestPathLayer fig2Graph fig2Weight fig2Sources 1 := by
  rw [mem_longestShortestPathLayer_iff, maxShortestPathHops_fig2_eq]
  decide

/-- Figure 2 (`\label{fig:example1}`, line 427): the effective diameter of the 9-node benchmark
graph is $\mathcal{D}(G) = 3$. -/
theorem effectiveDiameter_fig2 :
    effectiveDiameter fig2Graph fig2Weight fig2Sources = 3 := by
  obtain ⟨i, hi⟩ :=
    exists_maxShortestPathHops_add_one_eq_effectiveDiameter isDBMCGraph_fig2
  have hle : effectiveDiameter fig2Graph fig2Weight fig2Sources ≤ 3 := by
    rw [← hi, maxShortestPathHops_fig2_eq]
    clear hi
    revert i
    decide
  have hlt : 2 < effectiveDiameter fig2Graph fig2Weight fig2Sources := by
    have h5 := maxShortestPathHops_lt_effectiveDiameter isDBMCGraph_fig2 5
    rwa [maxShortestPathHops_fig2_eq] at h5
  omega

/-- Section IV (line 785): for node 8 (0-indexed `7`) in Figure 2, the non-parent neighbor ratios
satisfy $x_8 / (x_6 + w_{68}) = x_8 / (x_7 + w_{78}) = 1/3$. -/
theorem fig2_node8_nonParent_ratios :
    sourceDist fig2Graph fig2Weight fig2Sources 7 /
        (sourceDist fig2Graph fig2Weight fig2Sources 5 + fig2Weight 7 5) = 1 / 3 ∧
      sourceDist fig2Graph fig2Weight fig2Sources 7 /
        (sourceDist fig2Graph fig2Weight fig2Sources 6 + fig2Weight 7 6) = 1 / 3 := by
  rw [sourceDist_fig2]
  dsimp [fig2Weight]
  norm_num

private lemma fig2_nonParent_nat_bound :
    ∀ i l : Fin 9, fig2Graph.Adj i l →
      ¬ ((i ≠ 0 ∧ i ≠ 8) ∧ fig2Graph.Adj i l ∧
        fig2DistNat i = fig2DistNat l + fig2WeightNat i l) →
      3 * fig2DistNat i ≤ 2 * (fig2DistNat l + fig2WeightNat i l) := by
  decide

/-- Section IV (line 785): the 9-node graph of Figure 2 satisfies the non-parent gain ratio bound
Eq. (44) with $\zeta = 2 / 3$. -/
theorem isNonParentGainRatio_fig2 :
    IsNonParentGainRatio fig2Graph fig2Weight fig2Sources (2 / 3) := by
  rw [isNonParentGainRatio_iff]
  refine ⟨by norm_num, by norm_num, fun i l hadj hnot ↦ ?_⟩
  have hnat : 3 * fig2DistNat i ≤ 2 * (fig2DistNat l + fig2WeightNat i l) :=
    fig2_nonParent_nat_bound i l hadj fun h ↦ hnot ((mem_trueParents_fig2_iff i l).mpr h)
  have hcast : ∀ k : Fin 9,
      sourceDist fig2Graph fig2Weight fig2Sources k = (fig2DistNat k : ℝ) := fun k ↦ by
    rw [sourceDist_fig2, fig2Dist_eq_natCast]
  rw [hcast i, hcast l, fig2Weight_eq_natCast]
  have hr : (3 : ℝ) * (fig2DistNat i : ℝ) ≤
      (2 : ℝ) * ((fig2DistNat l : ℝ) + (fig2WeightNat i l : ℝ)) := by
    exact_mod_cast hnat
  linarith

end Fig2Benchmark

end Papers.arxiv_2405_08599
