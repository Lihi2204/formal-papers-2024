module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Powell, Ann Melissa Campbell, Mojtaba
   Hosseini, "Underground Freight Transportation for Package Delivery in Urban Environments",
   arXiv:2405.04618, https://arxiv.org/abs/2405.04618. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The $n_d$-UFT Network Design Model: Core Definitions and Feasibility

Formalizes the mixed integer programming (MIP) formulation of the $n_d$-depot Underground Freight
Transportation ($n_d$-UFT) network design problem introduced in Section 2 of Sarah Powell,
Ann Melissa Campbell, and Mojtaba Hosseini, *Underground Freight Transportation for Package
Delivery in Urban Environments* (`arXiv:2405.04618`).

## Main declarations

- `Papers.arxiv_2405_04618.Node`, `Papers.arxiv_2405_04618.Node.microhub`,
  `Papers.arxiv_2405_04618.Node.depot`: disjoint union $\mathcal{M} \oplus \mathcal{H}$ of
  potential microhubs $\mathcal{M}$ and candidate depot locations $\mathcal{H}$.
- `Papers.arxiv_2405_04618.UFTInstance`: parameter bundle $(\mathcal{M}, \mathcal{H},
  \mathcal{A}', n_d, P, P_{\max}, D, d)$ encoding candidate directed arcs, number of depots, daily
  microhub demands, depot loading capacity, tunnel length budget, and arc distances.
- `Papers.arxiv_2405_04618.UFTSolution`: binary node-selection variables $y_i$, binary
  arc-selection variables $x_{ij}$, and multicommodity flow variables $f^v_{ij}$.
- `Papers.arxiv_2405_04618.UFTInstance.objective`,
  `Papers.arxiv_2405_04618.UFTInstance.FlowConservationAtTarget`,
  `Papers.arxiv_2405_04618.UFTInstance.FlowConservationAtOther`,
  `Papers.arxiv_2405_04618.UFTInstance.WithinDistBudget`,
  `Papers.arxiv_2405_04618.UFTInstance.DepotOutDegree`,
  `Papers.arxiv_2405_04618.UFTInstance.ExactDepotCount`,
  `Papers.arxiv_2405_04618.UFTInstance.MicrohubInDegree`,
  `Papers.arxiv_2405_04618.UFTInstance.DepotLoadCapacity`,
  `Papers.arxiv_2405_04618.UFTInstance.FlowBounds`,
  `Papers.arxiv_2405_04618.UFTInstance.BinaryNodeVars`,
  `Papers.arxiv_2405_04618.UFTInstance.BinaryArcVars`,
  `Papers.arxiv_2405_04618.UFTInstance.IsFeasible`,
  `Papers.arxiv_2405_04618.UFTInstance.IsOptimal`: objective function and constraints
  \eqref{obj}--\eqref{mcf8} of the $n_d$-UFT MIP.
- `Papers.arxiv_2405_04618.UFTInstance.toDigraph`,
  `Papers.arxiv_2405_04618.UFTInstance.toSimpleGraph`: directed and underlying undirected graphs
  induced by the selected tunnel arcs.
- `Papers.arxiv_2405_04618.twoDepotBenchmarkUFT`,
  `Papers.arxiv_2405_04618.twoDepotBenchmarkUFT_exists_isOptimal`: non-vacuity benchmark on a
  two-depot network verifying joint satisfiability of `IsFeasible` and `IsOptimal`.

## Source correspondence

- `template.tex` (`\label{Description}`,
  Tables `\label{Tab:Parameters}` and `\label{Tab:Variables1}`,
  equations \eqref{obj}--\eqref{mcf8}).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04618

open Finset

/-- Network vertex type representing the disjoint union $\mathcal{M} \cup \mathcal{H}$ of
potential microhub locations (`M`) and candidate depot locations (`H`). -/
abbrev Node (M H : Type*) : Type _ := M ⊕ H

/-- Embed a microhub `i : M` into `Node M H`. -/
abbrev Node.microhub {M H : Type*} (i : M) : Node M H := Sum.inl i

/-- Embed a candidate depot `h : H` into `Node M H`. -/
abbrev Node.depot {M H : Type*} (h : H) : Node M H := Sum.inr h

/-- Parameter bundle for an $n_d$-UFT network design instance (`\label{Model1}`,
Table `\label{Tab:Parameters}`). Every candidate arc in $\mathcal{A}'$ is loopless and directed
into a microhub in $\mathcal{M}$. -/
structure UFTInstance (M H : Type*) where
  /-- Set $\mathcal{A}'$ of candidate directed tunnel arcs between nodes in
  $\mathcal{M} \cup \mathcal{H}$. -/
  arcs : Finset (Node M H × Node M H)
  /-- Every candidate arc is loopless and enters a microhub in $\mathcal{M}$. -/
  arcs_valid : ∀ e ∈ arcs, e.1 ≠ e.2 ∧ ∃ j : M, e.2 = Node.microhub j
  /-- Number $n_d$ of depots to open. -/
  numDepots : ℕ
  /-- Daily package demand $P_i$ at each microhub $i \in \mathcal{M}$. -/
  demand : M → ℝ
  /-- Maximum daily package loading capacity $P_{\max}$ per depot. -/
  maxLoad : ℝ
  /-- Maximum total two-way tunnel distance budget $D$. -/
  distBudget : ℝ
  /-- Length $d_{ij}$ of each candidate directed arc $(i, j)$. -/
  dist : Node M H × Node M H → ℝ

/-- Decision variables $(y, x, f)$ for an $n_d$-UFT network design instance
(Table `\label{Tab:Variables1}`). -/
structure UFTSolution (M H : Type*) where
  /-- Node selection indicator $y_i \in \{0, 1\}$ for $i \in \mathcal{M} \cup \mathcal{H}$. -/
  y : Node M H → ℝ
  /-- Arc selection indicator $x_{ij} \in \{0, 1\}$ for $(i, j) \in \mathcal{A}'$. -/
  x : Node M H × Node M H → ℝ
  /-- Flow $f^v_{ij}$ of commodity $v \in \mathcal{M}$ along arc $(i, j) \in \mathcal{A}'$. -/
  f : M → Node M H × Node M H → ℝ

namespace UFTInstance

/-- Total daily package demand served by the UFT network, $\sum_{i \in \mathcal{M}} P_i y_i$
(\eqref{obj}). -/
def objective {M H : Type*} [Fintype M] (I : UFTInstance M H) (s : UFTSolution M H) : ℝ :=
  ∑ i : M, I.demand i * s.y (Node.microhub i)

/-- Definitional unfolding of `UFTInstance.objective`. -/
lemma objective_def {M H : Type*} [Fintype M] (I : UFTInstance M H) (s : UFTSolution M H) :
    I.objective s = ∑ i : M, I.demand i * s.y (Node.microhub i) := by
  unfold objective; rfl

/-- Flow conservation at the destination microhub $i = v$ for each commodity $v \in \mathcal{M}$
(\eqref{mcf4}). -/
def FlowConservationAtTarget {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  by classical exact
  ∀ v : M,
    (∑ e ∈ I.arcs with e.2 = Node.microhub v, s.f v e) -
      (∑ e ∈ I.arcs with e.1 = Node.microhub v, s.f v e) = s.y (Node.microhub v)

/-- Definitional unfolding of `UFTInstance.FlowConservationAtTarget`. -/
lemma flowConservationAtTarget_def {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) :
    I.FlowConservationAtTarget s =
      by classical exact
      ∀ v : M,
        (∑ e ∈ I.arcs with e.2 = Node.microhub v, s.f v e) -
          (∑ e ∈ I.arcs with e.1 = Node.microhub v, s.f v e) = s.y (Node.microhub v) := by
  unfold FlowConservationAtTarget; rfl

/-- Flow conservation at intermediate microhubs $i \neq v$ for each commodity $v \in \mathcal{M}$
(\eqref{mcf5}). -/
def FlowConservationAtOther {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  by classical exact
  ∀ i v : M, i ≠ v →
    (∑ e ∈ I.arcs with e.2 = Node.microhub i, s.f v e) -
      (∑ e ∈ I.arcs with e.1 = Node.microhub i, s.f v e) = 0

/-- Definitional unfolding of `UFTInstance.FlowConservationAtOther`. -/
lemma flowConservationAtOther_def {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) :
    I.FlowConservationAtOther s =
      by classical exact
      ∀ i v : M, i ≠ v →
        (∑ e ∈ I.arcs with e.2 = Node.microhub i, s.f v e) -
          (∑ e ∈ I.arcs with e.1 = Node.microhub i, s.f v e) = 0 := by
  unfold FlowConservationAtOther; rfl

/-- Total built tunnel length does not exceed the distance budget $D$ (\eqref{c1}). -/
def WithinDistBudget {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  ∑ e ∈ I.arcs, I.dist e * s.x e ≤ I.distBudget

/-- Definitional unfolding of `UFTInstance.WithinDistBudget`. -/
lemma withinDistBudget_def {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) :
    I.WithinDistBudget s = (∑ e ∈ I.arcs, I.dist e * s.x e ≤ I.distBudget) := by
  unfold WithinDistBudget; rfl

/-- Each depot $h \in \mathcal{H}$ has out-degree equal to $y_h$ (\eqref{c2}). -/
def DepotOutDegree {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  by classical exact
  ∀ h : H, (∑ e ∈ I.arcs with e.1 = Node.depot h, s.x e) = s.y (Node.depot h)

/-- Definitional unfolding of `UFTInstance.DepotOutDegree`. -/
lemma depotOutDegree_def {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) :
    I.DepotOutDegree s =
      by classical exact
      ∀ h : H, (∑ e ∈ I.arcs with e.1 = Node.depot h, s.x e) = s.y (Node.depot h) := by
  unfold DepotOutDegree; rfl

/-- Exactly $n_d$ candidate depots are opened (\eqref{mcf10}). -/
def ExactDepotCount {M H : Type*} [Fintype H] (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  (∑ h : H, s.y (Node.depot h)) = I.numDepots

/-- Definitional unfolding of `UFTInstance.ExactDepotCount`. -/
lemma exactDepotCount_def {M H : Type*} [Fintype H] (I : UFTInstance M H) (s : UFTSolution M H) :
    I.ExactDepotCount s = ((∑ h : H, s.y (Node.depot h)) = I.numDepots) := by
  unfold ExactDepotCount; rfl

/-- Each microhub $j \in \mathcal{M}$ has in-degree equal to $y_j$ (\eqref{c4}). -/
def MicrohubInDegree {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  by classical exact
  ∀ j : M, (∑ e ∈ I.arcs with e.2 = Node.microhub j, s.x e) = s.y (Node.microhub j)

/-- Definitional unfolding of `UFTInstance.MicrohubInDegree`. -/
lemma microhubInDegree_def {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) :
    I.MicrohubInDegree s =
      by classical exact
      ∀ j : M, (∑ e ∈ I.arcs with e.2 = Node.microhub j, s.x e) = s.y (Node.microhub j) := by
  unfold MicrohubInDegree; rfl

/-- Total package flow departing each depot $h \in \mathcal{H}$ does not exceed $P_{\max}$
(\eqref{c3}). -/
def DepotLoadCapacity {M H : Type*} [Fintype M] (I : UFTInstance M H) (s : UFTSolution M H) :
    Prop :=
  by classical exact
  ∀ h : H,
    (∑ v : M, ∑ e ∈ I.arcs with e.1 = Node.depot h, I.demand v * s.f v e) ≤ I.maxLoad

/-- Definitional unfolding of `UFTInstance.DepotLoadCapacity`. -/
lemma depotLoadCapacity_def {M H : Type*} [Fintype M] (I : UFTInstance M H) (s : UFTSolution M H) :
    I.DepotLoadCapacity s =
      by classical exact
      ∀ h : H,
        (∑ v : M, ∑ e ∈ I.arcs with e.1 = Node.depot h, I.demand v * s.f v e) ≤ I.maxLoad := by
  unfold DepotLoadCapacity; rfl

/-- Flow nonnegativity and arc-capacity coupling $0 \le f^v_{ij} \le x_{ij}$ (\eqref{mcf6}). -/
def FlowBounds {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  ∀ e ∈ I.arcs, ∀ v : M, 0 ≤ s.f v e ∧ s.f v e ≤ s.x e

/-- Definitional unfolding of `UFTInstance.FlowBounds`. -/
lemma flowBounds_def {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) :
    I.FlowBounds s = (∀ e ∈ I.arcs, ∀ v : M, 0 ≤ s.f v e ∧ s.f v e ≤ s.x e) := by
  unfold FlowBounds; rfl

/-- Integrality $y_i \in \{0, 1\}$ for all nodes $i \in \mathcal{M} \cup \mathcal{H}$
(\eqref{mcf7}). -/
def BinaryNodeVars {M H : Type*} (s : UFTSolution M H) : Prop :=
  ∀ i : Node M H, s.y i = 0 ∨ s.y i = 1

/-- Definitional unfolding of `UFTInstance.BinaryNodeVars`. -/
lemma binaryNodeVars_def {M H : Type*} (s : UFTSolution M H) :
    BinaryNodeVars s = (∀ i : Node M H, s.y i = 0 ∨ s.y i = 1) := by
  unfold BinaryNodeVars; rfl

/-- Integrality $x_{ij} \in \{0, 1\}$ for all candidate arcs $(i, j) \in \mathcal{A}'$
(\eqref{mcf8}). -/
def BinaryArcVars {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  ∀ e ∈ I.arcs, s.x e = 0 ∨ s.x e = 1

/-- Definitional unfolding of `UFTInstance.BinaryArcVars`. -/
lemma binaryArcVars_def {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) :
    I.BinaryArcVars s = (∀ e ∈ I.arcs, s.x e = 0 ∨ s.x e = 1) := by
  unfold BinaryArcVars; rfl

/-- Full MIP feasibility of `(y, x, f)` for the $n_d$-UFT formulation \eqref{mcf4}--\eqref{mcf8}. -/
def IsFeasible {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  I.FlowConservationAtTarget s ∧
  I.FlowConservationAtOther s ∧
  I.WithinDistBudget s ∧
  I.DepotOutDegree s ∧
  I.ExactDepotCount s ∧
  I.MicrohubInDegree s ∧
  I.DepotLoadCapacity s ∧
  I.FlowBounds s ∧
  BinaryNodeVars s ∧
  I.BinaryArcVars s

/-- Definitional unfolding of `UFTInstance.IsFeasible`. -/
lemma isFeasible_def {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (s : UFTSolution M H) :
    I.IsFeasible s =
      (I.FlowConservationAtTarget s ∧ I.FlowConservationAtOther s ∧
       I.WithinDistBudget s ∧ I.DepotOutDegree s ∧ I.ExactDepotCount s ∧
       I.MicrohubInDegree s ∧ I.DepotLoadCapacity s ∧ I.FlowBounds s ∧
       BinaryNodeVars s ∧ I.BinaryArcVars s) := by
  unfold IsFeasible; rfl

/-- Optimality of a feasible solution `s` for the $n_d$-UFT maximization problem \eqref{obj}. -/
def IsOptimal {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (s : UFTSolution M H) : Prop :=
  I.IsFeasible s ∧ ∀ s' : UFTSolution M H, I.IsFeasible s' → I.objective s' ≤ I.objective s

/-- Definitional unfolding of `UFTInstance.IsOptimal`. -/
lemma isOptimal_def {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (s : UFTSolution M H) :
    I.IsOptimal s =
      (I.IsFeasible s ∧
        ∀ s' : UFTSolution M H, I.IsFeasible s' → I.objective s' ≤ I.objective s) := by
  unfold IsOptimal; rfl

/-- Directed graph on `Node M H` induced by selected tunnel arcs `(i, j) ∈ I.arcs` with
`s.x (i, j) = 1`. -/
def toDigraph {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) : Digraph (Node M H) where
  Adj u v := (u, v) ∈ I.arcs ∧ s.x (u, v) = 1

/-- Adjacency characterization for `UFTInstance.toDigraph`. -/
@[simp]
lemma toDigraph_adj {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) (u v : Node M H) :
    (I.toDigraph s).Adj u v ↔ (u, v) ∈ I.arcs ∧ s.x (u, v) = 1 := by
  unfold toDigraph; rfl

/-- Underlying undirected simple graph on `Node M H` induced by selected tunnel arcs. -/
def toSimpleGraph {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) :
    SimpleGraph (Node M H) where
  Adj u v := u ≠ v ∧ ((I.toDigraph s).Adj u v ∨ (I.toDigraph s).Adj v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `UFTInstance.toSimpleGraph`. -/
@[simp]
lemma toSimpleGraph_adj {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H)
    (u v : Node M H) :
    (I.toSimpleGraph s).Adj u v ↔
      u ≠ v ∧ (((u, v) ∈ I.arcs ∧ s.x (u, v) = 1) ∨ ((v, u) ∈ I.arcs ∧ s.x (v, u) = 1)) := by
  unfold toSimpleGraph toDigraph; rfl

section FeasibleAPI

variable {M H : Type*} [Fintype M] [Fintype H] {I : UFTInstance M H} {s : UFTSolution M H}

/-- Every feasible solution has node variables in `{0, 1}`. -/
lemma IsFeasible.y_mem_zero_one (hs : I.IsFeasible s) (i : Node M H) : s.y i = 0 ∨ s.y i = 1 := by
  rw [isFeasible_def, binaryNodeVars_def] at hs
  exact hs.2.2.2.2.2.2.2.2.1 i

/-- Every feasible solution has `0 ≤ s.y i`. -/
lemma IsFeasible.y_nonneg (hs : I.IsFeasible s) (i : Node M H) : 0 ≤ s.y i := by
  rcases hs.y_mem_zero_one i with h0 | h1 <;> linarith

/-- Every feasible solution has `s.y i ≤ 1`. -/
lemma IsFeasible.y_le_one (hs : I.IsFeasible s) (i : Node M H) : s.y i ≤ 1 := by
  rcases hs.y_mem_zero_one i with h0 | h1 <;> linarith

/-- Every feasible solution has candidate arc variables in `{0, 1}`. -/
lemma IsFeasible.x_mem_zero_one (hs : I.IsFeasible s) {e : Node M H × Node M H} (he : e ∈ I.arcs) :
    s.x e = 0 ∨ s.x e = 1 := by
  rw [isFeasible_def, binaryArcVars_def] at hs
  exact hs.2.2.2.2.2.2.2.2.2 e he

/-- Every feasible solution has `0 ≤ s.x e` for `e ∈ I.arcs`. -/
lemma IsFeasible.x_nonneg (hs : I.IsFeasible s) {e : Node M H × Node M H} (he : e ∈ I.arcs) :
    0 ≤ s.x e := by
  rcases hs.x_mem_zero_one he with h0 | h1 <;> linarith

/-- Every feasible solution has `s.x e ≤ 1` for `e ∈ I.arcs`. -/
lemma IsFeasible.x_le_one (hs : I.IsFeasible s) {e : Node M H × Node M H} (he : e ∈ I.arcs) :
    s.x e ≤ 1 := by
  rcases hs.x_mem_zero_one he with h0 | h1 <;> linarith

/-- Every feasible solution satisfies `0 ≤ s.f v e` on candidate arcs. -/
lemma IsFeasible.f_nonneg (hs : I.IsFeasible s) {e : Node M H × Node M H} (he : e ∈ I.arcs)
    (v : M) : 0 ≤ s.f v e := by
  rw [isFeasible_def, flowBounds_def] at hs
  exact (hs.2.2.2.2.2.2.2.1 e he v).1

/-- Every feasible solution satisfies `s.f v e ≤ s.x e` on candidate arcs. -/
lemma IsFeasible.f_le_x (hs : I.IsFeasible s) {e : Node M H × Node M H} (he : e ∈ I.arcs)
    (v : M) : s.f v e ≤ s.x e := by
  rw [isFeasible_def, flowBounds_def] at hs
  exact (hs.2.2.2.2.2.2.2.1 e he v).2

end FeasibleAPI

end UFTInstance

/-- Concrete two-depot, three-microhub benchmark instance verifying that the $n_d$-UFT MIP
constraints \eqref{mcf4}--\eqref{mcf8} are jointly satisfiable on a non-degenerate multi-depot
network. -/
def twoDepotBenchmarkUFT : UFTInstance (Fin 3) (Fin 2) where
  arcs :=
    {(Node.depot 0, Node.microhub 0),
     (Node.microhub 0, Node.microhub 1),
     (Node.depot 1, Node.microhub 2)}
  arcs_valid := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by decide, 0, rfl⟩
    · exact ⟨by decide, 1, rfl⟩
    · exact ⟨by decide, 2, rfl⟩
  numDepots := 2
  demand := fun i ↦ match i with | 0 => 100 | 1 => 150 | 2 => 200
  maxLoad := 300
  distBudget := 10
  dist := fun _ ↦ 2

/-- Optimal feasible solution serving all three microhubs across two depots in
`twoDepotBenchmarkUFT`. -/
def twoDepotBenchmarkSolution : UFTSolution (Fin 3) (Fin 2) where
  y := fun _ ↦ 1
  x := fun e ↦ if e ∈ twoDepotBenchmarkUFT.arcs then 1 else 0
  f := fun v e ↦
    match v with
    | 0 => if e = (Node.depot 0, Node.microhub 0) then 1 else 0
    | 1 => if e = (Node.depot 0, Node.microhub 0) ∨ e = (Node.microhub 0, Node.microhub 1)
           then 1 else 0
    | 2 => if e = (Node.depot 1, Node.microhub 2) then 1 else 0

/-- Joint non-vacuity and optimality check: `twoDepotBenchmarkSolution` is feasible and attains the
maximum possible objective `450` on `twoDepotBenchmarkUFT`. -/
theorem twoDepotBenchmarkUFT_exists_isOptimal :
    ∃ s : UFTSolution (Fin 3) (Fin 2),
      twoDepotBenchmarkUFT.IsOptimal s ∧ twoDepotBenchmarkUFT.objective s = 450 := by
  refine ⟨twoDepotBenchmarkSolution, ⟨?_, ?_⟩, ?_⟩
  · rw [UFTInstance.isFeasible_def, UFTInstance.flowConservationAtTarget_def,
      UFTInstance.flowConservationAtOther_def, UFTInstance.withinDistBudget_def,
      UFTInstance.depotOutDegree_def, UFTInstance.exactDepotCount_def,
      UFTInstance.microhubInDegree_def, UFTInstance.depotLoadCapacity_def,
      UFTInstance.flowBounds_def, UFTInstance.binaryNodeVars_def, UFTInstance.binaryArcVars_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      fin_cases v <;>
        simp [Finset.filter_insert, Finset.filter_singleton,
          twoDepotBenchmarkUFT, twoDepotBenchmarkSolution]
    · intro i v hiv
      fin_cases i <;> fin_cases v <;> simp at hiv <;>
        simp [Finset.filter_insert, Finset.filter_singleton,
          twoDepotBenchmarkUFT, twoDepotBenchmarkSolution]
    · norm_num [Finset.sum_insert, Finset.sum_singleton,
        twoDepotBenchmarkUFT, twoDepotBenchmarkSolution]
    · intro h
      fin_cases h <;>
        simp [Finset.filter_insert, Finset.filter_singleton,
          twoDepotBenchmarkUFT, twoDepotBenchmarkSolution]
    · norm_num [twoDepotBenchmarkUFT, twoDepotBenchmarkSolution, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;>
        simp [Finset.filter_insert, Finset.filter_singleton,
          twoDepotBenchmarkUFT, twoDepotBenchmarkSolution]
    · intro h
      fin_cases h <;>
        norm_num [Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton,
          twoDepotBenchmarkUFT, twoDepotBenchmarkSolution, Fin.sum_univ_succ]
    · intro e he v
      simp only [twoDepotBenchmarkUFT, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> fin_cases v <;>
        simp [twoDepotBenchmarkUFT, twoDepotBenchmarkSolution]
    · intro i
      exact Or.inr rfl
    · intro e he
      exact Or.inr (by dsimp [twoDepotBenchmarkSolution]; exact ite_eq_left he)
  · intro s' hs'
    have hy0 : s'.y (Node.microhub 0) ≤ 1 := hs'.y_le_one _
    have hy1 : s'.y (Node.microhub 1) ≤ 1 := hs'.y_le_one _
    have hy2 : s'.y (Node.microhub 2) ≤ 1 := hs'.y_le_one _
    simp only [UFTInstance.objective_def, twoDepotBenchmarkUFT, twoDepotBenchmarkSolution,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    change 100 * 1 + (150 * 1 + (200 * 1 + 0)) ≥
      100 * s'.y (Node.microhub 0) +
        (150 * s'.y (Node.microhub 1) + (200 * s'.y (Node.microhub 2) + 0))
    linarith
  · norm_num [UFTInstance.objective_def, twoDepotBenchmarkUFT, twoDepotBenchmarkSolution,
      Fin.sum_univ_succ, Fin.sum_univ_zero]

/-- Nonnegativity of depot loading capacity `maxLoad` on `twoDepotBenchmarkUFT`. -/
lemma twoDepotBenchmarkUFT_maxLoad_nonneg : 0 ≤ twoDepotBenchmarkUFT.maxLoad := by
  dsimp [twoDepotBenchmarkUFT]
  norm_num

/-- Nonnegativity of microhub demands on `twoDepotBenchmarkUFT`. -/
lemma twoDepotBenchmarkUFT_demand_nonneg (i : Fin 3) : 0 ≤ twoDepotBenchmarkUFT.demand i := by
  fin_cases i <;> dsimp [twoDepotBenchmarkUFT] <;> norm_num

/-- Every microhub demand in `twoDepotBenchmarkUFT` is bounded above by `maxLoad`. -/
lemma twoDepotBenchmarkUFT_demand_le_maxLoad (i : Fin 3) :
    twoDepotBenchmarkUFT.demand i ≤ twoDepotBenchmarkUFT.maxLoad := by
  fin_cases i <;> dsimp [twoDepotBenchmarkUFT] <;> norm_num

end Papers.arxiv_2405_04618
