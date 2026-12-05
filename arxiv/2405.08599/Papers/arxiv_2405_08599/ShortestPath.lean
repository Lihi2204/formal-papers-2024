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

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Combinatorics.WeightedGraph.Metric

import Mathlib.Tactic.Linarith

/-!
# Shortest Path Distance, Bellman Optimality, and Nominal DBMC Protocol

This module formalizes the foundational graph, ordering, shortest-path, and nominal DBMC
definitions from Section II of Yuanqiu Mo and He Wang, *"The distributed
biased min-consensus protocol revisited: pre-specified finite time control strategies and
small-gain based analysis"* (`arXiv:2405.08599v1`).

## Main declarations

- `Papers.arxiv_2405_08599.VecStrictLt`, `Papers.arxiv_2405_08599.VecNotGe`:
  componentwise strict vector inequality ($x < y$) and non-dominance ($x \not\ge y$).
- `Papers.arxiv_2405_08599.minConsensusStep`, `Papers.arxiv_2405_08599.minConsensusIter`,
  `Papers.arxiv_2405_08599.antitone_minConsensusIter`: discrete-time min-consensus protocol
  Eq. (2).
- `IsDBMCGraph`: standing graph hypothesis (Assumption 1) for a finite connected undirected
  graph with positive symmetric edge weights
  and nonempty proper source set $S \subsetneq V$.
- `Papers.arxiv_2405_08599.sourceDist`,
  `Papers.arxiv_2405_08599.sourceDist_eq_inf'_neighborFinset`,
  `Papers.arxiv_2405_08599.eq_sourceDist_of_bellman`: shortest path distance to $S$
  (Definition 1), Bellman's principle of optimality Eq. (1), and
  uniqueness of the Bellman fixed point.
- `Papers.arxiv_2405_08599.dbmcNeighborMin`, `Papers.arxiv_2405_08599.dbmcVecField`,
  `Papers.arxiv_2405_08599.norm_dbmcNeighborMin_sub_le`,
  `Papers.arxiv_2405_08599.norm_dbmcVecField_sub_le`,
  `Papers.arxiv_2405_08599.dbmcVecField_sourceDist_eq_zero`: the nominal continuous-time
  DBMC vector field Eq. (3), global Lipschitz bounds, and
  equilibrium at `sourceDist`.

## Source correspondence

Corresponds to Section II of `manuscript.tex`:
- Comparison functions $\mathcal{K}, \mathcal{K}_\infty$ reused from
  `PaperLib.Analysis.ODE.ControlBarrier` (`ODE.IsClassK`, `ODE.IsClassKInf`): line 363.
- Componentwise partial orders (`VecStrictLt`, `VecNotGe`): line 364.
- Definition 1 and Bellman optimality Eq. (1): lines 373–382.
- Discrete-time min-consensus Eq. (2): lines 385–389.
- Nominal DBMC protocol Eq. (3): lines 391–398.
- Assumption 1: lines 432–434.
-/

public section

namespace Papers.arxiv_2405_08599

open SimpleGraph

section ComponentwiseOrdering

/-- Componentwise strict inequality $x < y$ on vectors `x y : V → ℝ`, meaning `x i < y i` for every
`i : V`. -/
def VecStrictLt {V : Type*} (x y : V → ℝ) : Prop := ∀ i : V, x i < y i

lemma vecStrictLt_def {V : Type*} (x y : V → ℝ) :
    VecStrictLt x y = (∀ i : V, x i < y i) := by rfl

@[grind =]
lemma vecStrictLt_iff {V : Type*} (x y : V → ℝ) :
    VecStrictLt x y ↔ ∀ i : V, x i < y i := by exact Iff.rfl

/-- Componentwise non-dominance relation $x \not\ge y$ on vectors `x y : V → ℝ`, meaning there
exists at least one index `i : V` such that `x i < y i`. -/
def VecNotGe {V : Type*} (x y : V → ℝ) : Prop := ∃ i : V, x i < y i

lemma vecNotGe_def {V : Type*} (x y : V → ℝ) :
    VecNotGe x y = (∃ i : V, x i < y i) := by rfl

@[grind =]
lemma vecNotGe_iff {V : Type*} (x y : V → ℝ) :
    VecNotGe x y ↔ ∃ i : V, x i < y i := by exact Iff.rfl

@[grind =]
lemma not_le_iff_vecNotGe {V : Type*} (x y : V → ℝ) : ¬ (y ≤ x) ↔ VecNotGe x y := by
  simp [Pi.le_def, VecNotGe]

end ComponentwiseOrdering

section DiscreteMinConsensus

variable {V : Type*}

/-- One step of the discrete-time min-consensus protocol Eq. (2):
$z_i(k + 1) = \min_{j \in \mathcal{N}(i)} z_j(k)$ (defaulting to $z_i(k)$ if $\mathcal{N}(i)$ is
empty). -/
def minConsensusStep [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → ℝ) (i : V) : ℝ :=
  if h : (G.neighborFinset i).Nonempty then (G.neighborFinset i).inf' h z else z i

lemma minConsensusStep_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → ℝ) (i : V) :
    minConsensusStep G z i =
      if h : (G.neighborFinset i).Nonempty then (G.neighborFinset i).inf' h z else z i := by rfl

lemma minConsensusStep_of_nonempty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → ℝ) {i : V} (h : (G.neighborFinset i).Nonempty) :
    minConsensusStep G z i = (G.neighborFinset i).inf' h z := by
  simp [minConsensusStep, h]

/-- The $k$-th iterate of the discrete-time min-consensus protocol Eq. (2)
from initial state `z₀`. -/
def minConsensusIter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z₀ : V → ℝ) (k : ℕ) : V → ℝ :=
  (minConsensusStep G)^[k] z₀

lemma minConsensusIter_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z₀ : V → ℝ) (k : ℕ) :
    minConsensusIter G z₀ k = (minConsensusStep G)^[k] z₀ := by rfl

@[simp, grind =]
lemma minConsensusIter_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z₀ : V → ℝ) :
    minConsensusIter G z₀ 0 = z₀ := by rfl

@[simp, grind =]
lemma minConsensusIter_succ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z₀ : V → ℝ) (k : ℕ) :
    minConsensusIter G z₀ (k + 1) = minConsensusStep G (minConsensusIter G z₀ k) := by
  exact Function.iterate_succ_apply' (minConsensusStep G) k z₀

/-- If the discrete-time min-consensus trajectory is step-by-step non-increasing, then every node's
trajectory is antitone in the step index `k`. -/
theorem antitone_minConsensusIter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {z₀ : V → ℝ}
    (hstep : ∀ k i, minConsensusIter G z₀ (k + 1) i ≤ minConsensusIter G z₀ k i) (i : V) :
    Antitone (fun k ↦ minConsensusIter G z₀ k i) :=
  antitone_nat_of_succ_le fun k ↦ hstep k i

end DiscreteMinConsensus

section StandingGraphHypothesis

variable {V : Type*}

/-- Standing graph hypothesis for the distributed biased min-consensus (DBMC) protocol
(Assumption 1): the finite undirected graph `G` is connected, `w` is a positive
symmetric edge weight on `G`, and the source set `S` is a nonempty proper subset of `V`. -/
def IsDBMCGraph (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) : Prop :=
  Finite V ∧ G.Connected ∧ G.IsPosEdgeWeight w ∧ S.Nonempty ∧ S ≠ Set.univ

lemma isDBMCGraph_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) :
    IsDBMCGraph G w S =
      (Finite V ∧ G.Connected ∧ G.IsPosEdgeWeight w ∧ S.Nonempty ∧ S ≠ Set.univ) := by rfl

@[grind =]
lemma isDBMCGraph_iff (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) :
    IsDBMCGraph G w S ↔
      Finite V ∧ G.Connected ∧ G.IsPosEdgeWeight w ∧ S.Nonempty ∧ S ≠ Set.univ := by exact Iff.rfl

lemma IsDBMCGraph.finite {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) : Finite V := hG.1

lemma IsDBMCGraph.connected {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) : G.Connected := hG.2.1

lemma IsDBMCGraph.isPosEdgeWeight {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) : G.IsPosEdgeWeight w := hG.2.2.1

lemma IsDBMCGraph.sources_nonempty {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) : S.Nonempty := hG.2.2.2.1

lemma IsDBMCGraph.sources_ne_univ {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) : S ≠ Set.univ := hG.2.2.2.2

/-- Under `IsDBMCGraph`, there exists at least one non-source vertex `i ∉ S`. -/
theorem IsDBMCGraph.exists_notMem_sources {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) : ∃ i : V, i ∉ S := by
  by_contra! h; exact hG.sources_ne_univ (Set.eq_univ_of_forall h)

/-- Under `IsDBMCGraph`, the vertex type `V` is nontrivial (contains at least one source and one
non-source vertex). -/
theorem IsDBMCGraph.nontrivial {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) : Nontrivial V := by
  obtain ⟨s, hs⟩ := hG.sources_nonempty
  obtain ⟨u, hu⟩ := hG.exists_notMem_sources
  exact ⟨⟨s, u, fun h ↦ hu (h ▸ hs)⟩⟩

/-- Under `IsDBMCGraph`, the vertex type `V` is nonempty. -/
theorem IsDBMCGraph.nonempty {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) : Nonempty V :=
  ⟨hG.sources_nonempty.some⟩

/-- Under `IsDBMCGraph`, every vertex has at least one neighbor in `G`. -/
theorem IsDBMCGraph.neighborFinset_nonempty [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) (i : V) :
    (G.neighborFinset i).Nonempty := by
  have : Nontrivial V := hG.nontrivial
  obtain ⟨v, hv⟩ := exists_ne i
  obtain ⟨p⟩ := hG.connected i v
  cases p with
  | nil => exact absurd rfl hv.symm
  | cons hadj _ => exact ⟨_, (G.mem_neighborFinset i _).mpr hadj⟩

end StandingGraphHypothesis

section SourceDistanceAndBellman

variable {V : Type*}

/-- Shortest path distance $x_i = \inf_{s \in S} d_w(i, s)$ from vertex `i` to the source set `S`
(Definition 1, lines 373–376). -/
noncomputable def sourceDist (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (i : V) : ℝ :=
  sInf ((fun s ↦ G.weightedDist w i s) '' S)

lemma sourceDist_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (i : V) :
    sourceDist G w S i = sInf ((fun s ↦ G.weightedDist w i s) '' S) := by rfl

/-- Under `IsDBMCGraph`, the shortest path distance `sourceDist G w S i` is attained by some
nearest source `s ∈ S`. -/
theorem exists_mem_sources_sourceDist_eq {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) (i : V) :
    ∃ s ∈ S, sourceDist G w S i = G.weightedDist w i s := by
  have : Finite V := hG.finite
  rcases Set.Nonempty.csInf_mem (hG.sources_nonempty.image (fun s ↦ G.weightedDist w i s))
    (Set.toFinite _) with ⟨s, hs, heq⟩
  exact ⟨s, hs, heq.symm⟩

/-- The shortest path distance to `S` is at most the weighted distance to any individual source
`s ∈ S`. -/
theorem sourceDist_le_weightedDist {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {s : V} (hs : s ∈ S) (i : V) :
    sourceDist G w S i ≤ G.weightedDist w i s := by
  have : Finite V := hG.finite
  exact csInf_le (Set.toFinite _).bddBelow ⟨s, hs, rfl⟩

/-- Shortest path distance to the source set is nonnegative for all vertices. -/
theorem sourceDist_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) (i : V) : 0 ≤ sourceDist G w S i := by
  obtain ⟨s, _, hs⟩ := exists_mem_sources_sourceDist_eq hG i
  rw [hs]; exact G.weightedDist_nonneg (fun _ _ h ↦ hG.isPosEdgeWeight.nonneg h) i s

/-- Every source vertex `i ∈ S` has zero shortest path distance to `S`. -/
theorem sourceDist_eq_zero_of_mem {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {i : V} (hi : i ∈ S) : sourceDist G w S i = 0 :=
  le_antisymm
    ((sourceDist_le_weightedDist hG hi i).trans_eq
      (G.weightedDist_self (fun _ _ h ↦ hG.isPosEdgeWeight.nonneg h) i))
    (sourceDist_nonneg hG i)

/-- Every non-source vertex `i ∉ S` has strictly positive shortest path distance to `S`. -/
theorem sourceDist_pos_of_notMem {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {i : V} (hi : i ∉ S) : 0 < sourceDist G w S i := by
  classical
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨s, hs, heq⟩ := exists_mem_sources_sourceDist_eq hG i
  rw [heq]
  exact G.weightedDist_pos_of_ne hG.connected (fun _ _ h ↦ hG.isPosEdgeWeight.pos h)
    fun h ↦ hi (h ▸ hs)

/-- A vertex has zero shortest path distance to `S` if and only if it belongs to `S`. -/
@[simp, grind =]
theorem sourceDist_eq_zero_iff {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) (i : V) : sourceDist G w S i = 0 ↔ i ∈ S :=
  ⟨fun h ↦ by_contra fun hi ↦ (sourceDist_pos_of_notMem hG hi).ne' h,
    sourceDist_eq_zero_of_mem hG⟩

/-- Dynamic programming triangle inequality along an edge: for any adjacent `i` and `j`,
$x_i \le x_j + w_{ij}$. -/
theorem sourceDist_le_add_weight {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {i j : V} (hadj : G.Adj i j) :
    sourceDist G w S i ≤ sourceDist G w S j + w i j := by
  obtain ⟨s, hs, hjs⟩ := exists_mem_sources_sourceDist_eq hG j
  have h1 := sourceDist_le_weightedDist hG hs i
  have h2 := G.weightedDist_triangle hG.connected (fun _ _ h ↦ hG.isPosEdgeWeight.nonneg h) i j s
  have h3 := G.weightedDist_adj_le (fun _ _ h ↦ hG.isPosEdgeWeight.nonneg h) hadj
  linarith

/-- For every non-source vertex `i ∉ S`, there exists an adjacent vertex `j` attaining Bellman
optimality $x_i = x_j + w_{ij}$. -/
theorem exists_adj_sourceDist_eq_add_weight {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {i : V} (hi : i ∉ S) :
    ∃ j, G.Adj i j ∧ sourceDist G w S i = sourceDist G w S j + w i j := by
  classical
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨s, hs, his⟩ := exists_mem_sources_sourceDist_eq hG i
  have hcomp : CompleteSpace (G.WeightedMetric w hG.connected hG.isPosEdgeWeight) :=
    (G.completeSpace_weightedMetric_iff_forall_closedBall_finite
      hG.connected hG.isPosEdgeWeight).mpr fun _ _ ↦ Set.toFinite _
  obtain ⟨p, _, hp_wt⟩ :=
    G.exists_isPath_weight_eq_weightedDist_of_complete hG.connected hG.isPosEdgeWeight hcomp i s
  cases p with
  | nil => exact absurd hs hi
  | @cons _ j _ hadj q =>
    refine ⟨j, hadj, le_antisymm (sourceDist_le_add_weight hG hadj) ?_⟩
    have hq := G.weightedDist_le_weight (fun _ _ h ↦ hG.isPosEdgeWeight.nonneg h) q
    have hj := sourceDist_le_weightedDist hG hs j
    rw [Walk.weight_cons] at hp_wt; linarith

/-- **Bellman's Principle of Optimality** (Eq. (1)): for every non-source
vertex `i ∉ S`, $x_i = \min_{j \in \mathcal{N}(i)} (x_j + w_{ij})$. -/
theorem sourceDist_eq_inf'_neighborFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {i : V} (hi : i ∉ S) :
    sourceDist G w S i =
      (G.neighborFinset i).inf' (hG.neighborFinset_nonempty i)
        (fun j ↦ sourceDist G w S j + w i j) := by
  refine le_antisymm (Finset.le_inf' _ _ fun j hj ↦
    sourceDist_le_add_weight hG ((G.mem_neighborFinset i j).mp hj)) ?_
  obtain ⟨j, hadj, heq⟩ := exists_adj_sourceDist_eq_add_weight hG hi
  rw [heq]
  exact Finset.inf'_le (fun k ↦ sourceDist G w S k + w i k) ((G.mem_neighborFinset i j).mpr hadj)

private lemma bellman_le_of_sub_super {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {y₁ y₂ : V → ℝ}
    (hy₁S : ∀ i ∈ S, y₁ i = 0) (hy₁N : ∀ i ∉ S, ∃ j, G.Adj i j ∧ y₁ i = y₁ j + w i j)
    (hy₂S : ∀ i ∈ S, y₂ i = 0) (hy₂N : ∀ i ∉ S, ∀ j, G.Adj i j → y₂ i ≤ y₂ j + w i j) :
    ∀ i : V, y₂ i ≤ y₁ i := by
  classical
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  intro i₀; by_contra hlt₀; push Not at hlt₀
  let A : Finset V := Finset.univ.filter (fun i ↦ y₁ i < y₂ i)
  obtain ⟨i, hiA, hmin⟩ :=
    A.exists_min_image y₁ ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hlt₀⟩⟩
  have hlt : y₁ i < y₂ i := (Finset.mem_filter.mp hiA).2
  have hiS : i ∉ S := fun hi ↦ by rw [hy₁S i hi, hy₂S i hi] at hlt; exact lt_irrefl 0 hlt
  obtain ⟨j, hadj, heq⟩ := hy₁N i hiS
  have hw_pos : 0 < w i j := hG.isPosEdgeWeight.pos hadj
  have hjA : j ∉ A := fun hj ↦ not_le_of_gt (by linarith : y₁ j < y₁ i) (hmin j hj)
  have hj_le : y₂ j ≤ y₁ j := by
    by_contra hlt_j; push Not at hlt_j
    exact hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt_j⟩)
  have hi_le : y₂ i ≤ y₂ j + w i j := hy₂N i hiS j hadj
  linarith

/-- **Uniqueness of the Bellman fixed point**: any vector `x : V → ℝ` satisfying $x_i = 0$ on $S$
and $x_i = \min_{j \in \mathcal{N}(i)} (x_j + w_{ij})$ outside $S$ is equal to
`sourceDist G w S`. -/
theorem eq_sourceDist_of_bellman {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {x : V → ℝ} (hxS : ∀ i ∈ S, x i = 0)
    (hxN : ∀ i ∉ S, (∀ j, G.Adj i j → x i ≤ x j + w i j) ∧
      (∃ j, G.Adj i j ∧ x i = x j + w i j)) :
    x = sourceDist G w S := by
  funext i
  exact le_antisymm
    (bellman_le_of_sub_super hG (fun k hk ↦ sourceDist_eq_zero_of_mem hG hk)
      (fun k hk ↦ exists_adj_sourceDist_eq_add_weight hG hk) hxS (fun k hk ↦ (hxN k hk).1) i)
    (bellman_le_of_sub_super hG hxS (fun k hk ↦ (hxN k hk).2)
      (fun k hk ↦ sourceDist_eq_zero_of_mem hG hk)
      (fun k _ _ hadj ↦ sourceDist_le_add_weight hG hadj) i)

end SourceDistanceAndBellman

section NominalDBMCProtocol

variable {V : Type*}

/-- Minimum neighbor biased state $\min_{j \in \mathcal{N}(i)} (x_j + w_{ij})$ appearing in the
distributed biased min-consensus (DBMC) protocol Eq. (3),
defaulting to `x i` if $\mathcal{N}(i)$ is empty. -/
def dbmcNeighborMin [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  if h : (G.neighborFinset i).Nonempty then
    (G.neighborFinset i).inf' h (fun j ↦ x j + w i j)
  else
    x i

lemma dbmcNeighborMin_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (x : V → ℝ) (i : V) :
    dbmcNeighborMin G w x i =
      if h : (G.neighborFinset i).Nonempty then
        (G.neighborFinset i).inf' h (fun j ↦ x j + w i j)
      else
        x i := by rfl

lemma dbmcNeighborMin_of_nonempty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (x : V → ℝ) {i : V} (h : (G.neighborFinset i).Nonempty) :
    dbmcNeighborMin G w x i = (G.neighborFinset i).inf' h (fun j ↦ x j + w i j) := by
  simp [dbmcNeighborMin, h]

/-- For any adjacent vertices `i` and `j`, the minimum neighbor biased state at `i` is at most
`x j + w i j`. -/
theorem dbmcNeighborMin_le_add_weight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (x : V → ℝ) {i j : V} (hadj : G.Adj i j) :
    dbmcNeighborMin G w x i ≤ x j + w i j := by
  have hj : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hadj
  rw [dbmcNeighborMin_of_nonempty G w x ⟨j, hj⟩]
  exact Finset.inf'_le (fun k ↦ x k + w i k) hj

/-- Under `IsDBMCGraph`, the minimum in `dbmcNeighborMin` is attained at some neighbor `j` of
`i`. -/
theorem exists_adj_dbmcNeighborMin_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) (x : V → ℝ) (i : V) :
    ∃ j, G.Adj i j ∧ dbmcNeighborMin G w x i = x j + w i j := by
  have hne := hG.neighborFinset_nonempty i
  rw [dbmcNeighborMin_of_nonempty G w x hne]
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ x k + w i k)
  exact ⟨j, (G.mem_neighborFinset i j).mp hj, heq⟩

/-- Under `IsDBMCGraph`, a real bound `c` is at most `dbmcNeighborMin G w x i` if and only if
`c ≤ x j + w i j` for all neighbors `j` of `i`. -/
theorem le_dbmcNeighborMin_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) (x : V → ℝ) (i : V) (c : ℝ) :
    c ≤ dbmcNeighborMin G w x i ↔ ∀ j, G.Adj i j → c ≤ x j + w i j := by
  rw [dbmcNeighborMin_of_nonempty G w x (hG.neighborFinset_nonempty i), Finset.le_inf'_iff]
  simp [G.mem_neighborFinset]

/-- At the true shortest path distance vector `sourceDist G w S`, every non-source vertex `i ∉ S`
satisfies `dbmcNeighborMin G w (sourceDist G w S) i = sourceDist G w S i`. -/
@[simp, grind =]
theorem dbmcNeighborMin_sourceDist_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {i : V} (hi : i ∉ S) :
    dbmcNeighborMin G w (sourceDist G w S) i = sourceDist G w S i := by
  rw [dbmcNeighborMin_of_nonempty G w _ (hG.neighborFinset_nonempty i),
    ← sourceDist_eq_inf'_neighborFinset hG hi]

/-- Non-expansiveness (1-Lipschitz continuity in the $\ell_\infty$ norm) of `dbmcNeighborMin` under
any edge-weight perturbation (`w₁` vs `w₂`). -/
theorem abs_dbmcNeighborMin_sub_le_of_weights [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w₁ w₂ : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w₁ S)
    (x y : V → ℝ) (i : V) :
    |dbmcNeighborMin G w₁ x i - dbmcNeighborMin G w₂ y i| ≤
      Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ |x j - y j|) +
        (G.neighborFinset i).sup' (hG.neighborFinset_nonempty i) (fun j ↦ |w₁ i j - w₂ i j|) := by
  have hne := hG.neighborFinset_nonempty i
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [dbmcNeighborMin_of_nonempty G w₂ y hne]
    obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ y k + w₂ i k)
    have hx := dbmcNeighborMin_le_add_weight G w₁ x ((G.mem_neighborFinset i j).mp hj)
    have hs1 : x j - y j ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun k ↦ |x k - y k|) :=
      (le_abs_self _).trans (Finset.le_sup' (fun k ↦ |x k - y k|) (Finset.mem_univ j))
    have hs2 : w₁ i j - w₂ i j ≤
        (G.neighborFinset i).sup' hne (fun k ↦ |w₁ i k - w₂ i k|) :=
      (le_abs_self _).trans (Finset.le_sup' (fun k ↦ |w₁ i k - w₂ i k|) hj)
    linarith
  · rw [dbmcNeighborMin_of_nonempty G w₁ x hne]
    obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ x k + w₁ i k)
    have hy := dbmcNeighborMin_le_add_weight G w₂ y ((G.mem_neighborFinset i j).mp hj)
    have hs1 : y j - x j ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun k ↦ |x k - y k|) :=
      (abs_sub_comm (x j) (y j) ▸ le_abs_self (y j - x j)).trans
        (Finset.le_sup' (fun k ↦ |x k - y k|) (Finset.mem_univ j))
    have hs2 : w₂ i j - w₁ i j ≤
        (G.neighborFinset i).sup' hne (fun k ↦ |w₁ i k - w₂ i k|) :=
      (abs_sub_comm (w₁ i j) (w₂ i j) ▸ le_abs_self (w₂ i j - w₁ i j)).trans
        (Finset.le_sup' (fun k ↦ |w₁ i k - w₂ i k|) hj)
    linarith

/-- Non-expansiveness (1-Lipschitz continuity in the $\ell_\infty$ norm) of `dbmcNeighborMin` under
`IsDBMCGraph`. -/
theorem abs_dbmcNeighborMin_sub_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) (x y : V → ℝ) (i : V) :
    |dbmcNeighborMin G w x i - dbmcNeighborMin G w y i| ≤
      Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ |x j - y j|) := by
  have hne := hG.neighborFinset_nonempty i
  have h0 : (G.neighborFinset i).sup' hne (fun j ↦ |w i j - w i j|) = 0 := by simp
  simpa [h0] using abs_dbmcNeighborMin_sub_le_of_weights (w₂ := w) hG x y i

/-- Sup-norm (`Pi` norm) non-expansiveness of `dbmcNeighborMin`. -/
theorem norm_dbmcNeighborMin_sub_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) (x y : V → ℝ) :
    ‖dbmcNeighborMin G w x - dbmcNeighborMin G w y‖ ≤ ‖x - y‖ := by
  have : Nonempty V := hG.nonempty
  refine (pi_norm_le_iff_of_nonempty (dbmcNeighborMin G w x - dbmcNeighborMin G w y)).mpr
    fun i ↦ ?_
  calc
    |dbmcNeighborMin G w x i - dbmcNeighborMin G w y i|
      ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ |x j - y j|) :=
        abs_dbmcNeighborMin_sub_le hG x y i
    _ ≤ ‖x - y‖ := Finset.sup'_le _ _ fun j _ ↦ by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j

/-- Nominal continuous-time distributed biased min-consensus (DBMC) vector field Eq. (3):
$\dot{x}_i = 0$ for $i \in S$ and
$\dot{x}_i = -\eta (x_i - \min_{j \in \mathcal{N}(i)} (x_j + w_{ij}))$ for $i \notin S$. -/
def dbmcVecField [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  if i ∈ S then 0 else -η * (x i - dbmcNeighborMin G w x i)

lemma dbmcVecField_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ) (i : V) :
    dbmcVecField G w S η x i =
      if i ∈ S then 0 else -η * (x i - dbmcNeighborMin G w x i) := by rfl

@[simp, grind =]
lemma dbmcVecField_of_mem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ)
    {i : V} (hi : i ∈ S) :
    dbmcVecField G w S η x i = 0 := by
  simp [dbmcVecField, hi]

@[simp, grind =]
lemma dbmcVecField_of_notMem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ)
    {i : V} (hi : i ∉ S) :
    dbmcVecField G w S η x i = -η * (x i - dbmcNeighborMin G w x i) := by
  simp [dbmcVecField, hi]

/-- The shortest path distance vector `sourceDist G w S` is an equilibrium of the nominal DBMC
vector field Eq. (3). -/
@[simp, grind =]
theorem dbmcVecField_sourceDist_eq_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (η : ℝ) (i : V) :
    dbmcVecField G w S η (sourceDist G w S) i = 0 := by
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, dbmcNeighborMin_sourceDist_eq hG hi]

/-- Global `2 * |η|`-Lipschitz bound in the `ℓ_∞` norm for `dbmcVecField G w S η`. -/
theorem norm_dbmcVecField_sub_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (η : ℝ) (x y : V → ℝ) :
    ‖dbmcVecField G w S η x - dbmcVecField G w S η y‖ ≤ 2 * |η| * ‖x - y‖ := by
  have : Nonempty V := hG.nonempty
  refine (pi_norm_le_iff_of_nonempty (dbmcVecField G w S η x - dbmcVecField G w S η y)).mpr
    fun i ↦ ?_
  by_cases hi : i ∈ S
  · simp [hi, mul_nonneg (by positivity : 0 ≤ 2 * |η|) (norm_nonneg (x - y))]
  · have hx := dbmcVecField_of_notMem G w S η x hi
    have hy := dbmcVecField_of_notMem G w S η y hi
    have hdiff : dbmcVecField G w S η x i - dbmcVecField G w S η y i =
        -η * ((x i - y i) - (dbmcNeighborMin G w x i - dbmcNeighborMin G w y i)) := by
      rw [hx, hy]; ring
    have h1 : |x i - y i| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
    have h2 : |dbmcNeighborMin G w x i - dbmcNeighborMin G w y i| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using
        (norm_le_pi_norm (dbmcNeighborMin G w x - dbmcNeighborMin G w y) i).trans
          (norm_dbmcNeighborMin_sub_le hG x y)
    rw [Pi.sub_apply, Real.norm_eq_abs, hdiff, abs_mul, abs_neg]
    calc
      |η| * |(x i - y i) - (dbmcNeighborMin G w x i - dbmcNeighborMin G w y i)|
        ≤ |η| * (|x i - y i| + |dbmcNeighborMin G w x i - dbmcNeighborMin G w y i|) := by
          gcongr; exact abs_sub _ _
      _ ≤ |η| * (‖x - y‖ + ‖x - y‖) := by gcongr
      _ = 2 * |η| * ‖x - y‖ := by ring

/-- Joint continuity of `(η, x) ↦ dbmcVecField G w S η x` on `ℝ × (V → ℝ)`. -/
theorem continuous_dbmcVecField [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S) :
    Continuous (fun p : ℝ × (V → ℝ) ↦ dbmcVecField G w S p.1 p.2) := by
  rw [continuous_pi_iff]
  intro i
  by_cases hi : i ∈ S
  · simp [dbmcVecField_of_mem G w S _ _ hi, continuous_const]
  · simp_rw [dbmcVecField_of_notMem G w S _ _ hi]
    refine (continuous_fst.neg).mul (((continuous_apply i).comp continuous_snd).sub ?_)
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {q} hq ↦ ?_⟩
    have hdist : ‖q.2 - p.2‖ < ε := (le_max_right _ _).trans_lt hq
    have hlip : dist (dbmcNeighborMin G w q.2 i) (dbmcNeighborMin G w p.2 i) ≤ ‖q.2 - p.2‖ := by
      simpa [Real.dist_eq, Real.norm_eq_abs] using
        (norm_le_pi_norm (dbmcNeighborMin G w q.2 - dbmcNeighborMin G w p.2) i).trans
          (norm_dbmcNeighborMin_sub_le hG q.2 p.2)
    exact hlip.trans_lt hdist

end NominalDBMCProtocol

end Papers.arxiv_2405_08599
