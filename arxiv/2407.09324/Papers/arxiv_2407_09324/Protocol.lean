module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Qiongxiu Li, Milan
   Lopuhaä-Zwakenberg, Mads Græsbøll Christensen, Richard Heusdens, "Provable Privacy Advantages
   of Decentralized Federated Learning via Distributed Optimization", arXiv:2407.09324 (v1),
   https://arxiv.org/abs/2407.09324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.MeasureTheory.Group.Arithmetic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Federated Learning Protocols, Subspace Perturbation, and Adversarial Observations

Formalizes the network topology, FedAvg (CFL), differential A/PDMM (DFL), the subspace
perturbation decomposition on graph darts (`SimpleGraph.Dart`), and adversarial observation maps
from arXiv:2407.09324v1 under standard Lean axioms.

## Source correspondence

* `\label{ssec.dfl}`, `\label{eq.pmFor}` (`main.tex`, Section 2.2):
  `honestNeighbors`, `corruptNeighbors`, `edgeSign`, `IsConsensusConstraints`.
* `\label{eq.w_ave}`, `\label{alg:pdmm}` (`main.tex`, Sections 2.1, 2.2.3, 4.1):
  `IsCflFedAvg`, `dflLocalObj`, `IsDflLocalMin`, `IsDflAuxUpdate`, `IsDflStationary`, `deltaZ`,
  `z_eq_z_zero_add_sum_delta`, `isDflStationary_of_isDflLocalMin`.
* `\label{eq:zupc}` (`main.tex`, Section 4.2, lines 285-296): `swapMap`, `incUpper`, `incLower`,
  `Ψ`, `IsCompactAuxUpdate`, `starProjection_Ψ_orthogonal_eq`,
  `IsTree.orthogonalComplement_Ψ_eq_bot`, `finrank_Ψ_le`,
  `orthogonalComplement_Ψ_ne_bot_of_card_le`, `starGraph_orthogonalComplement_Ψ_eq_bot`,
  `triangleWitness`.
* `\label{eq.miCFLp}`,
  `\label{prop.inter}` (`main.tex`, Section 5): `honestSubgraph`, `HonestComponent`,
  `honestComponentNodes`, `honestEdges`, `corruptEdges`, `cflObs`, `dflObs`, `dflInterObs`,
  `dflLowerObs`, measurability lemmas, and `threeNode_path_nonvacuous`.

## Formalization Notes

* Equation `\label{eq:zupc}` (`main.tex:286`) writes `c` for `\rho` of `\label{eq.zupNQ}`; we use
  `\rho` uniformly.
* Equation `\label{eq.miDFLp}` (`main.tex:368`) omits corrupt nodes' final weights
  `{W_j^{(t_{\max})}}_{j \in \mathcal{V}_c}` used in `\label{pf.prop}` (`main.tex:706`); `dflObs`
  includes them explicitly.
* Equation `\label{eq.miLower}` (`main.tex:408`) indexes honest gradient differences over
  `t < t_{\max}` so all time indices remain within `0 ≤ t ≤ t_{\max}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_09324

section HonestPartition

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (honest : Finset V)

/-- Honest neighbors of node `i` in graph `G`. -/
def honestNeighbors (i : V) : Finset V := (G.neighborFinset i).filter (· ∈ honest)

/-- Definition of `honestNeighbors`. -/
theorem honestNeighbors_def (i : V) :
    honestNeighbors G honest i = (G.neighborFinset i).filter (· ∈ honest) := by rfl

@[simp] theorem mem_honestNeighbors {i j : V} :
    j ∈ honestNeighbors G honest i ↔ G.Adj i j ∧ j ∈ honest := by simp [honestNeighbors_def]

/-- Corrupt neighbors of node `i` in graph `G`. -/
def corruptNeighbors (i : V) : Finset V := (G.neighborFinset i).filter (· ∉ honest)

/-- Definition of `corruptNeighbors`. -/
theorem corruptNeighbors_def (i : V) :
    corruptNeighbors G honest i = (G.neighborFinset i).filter (· ∉ honest) := by rfl

@[simp] theorem mem_corruptNeighbors {i j : V} :
    j ∈ corruptNeighbors G honest i ↔ G.Adj i j ∧ j ∉ honest := by simp [corruptNeighbors_def]

/-- Honest and corrupt neighbor sets of node `i` are disjoint. -/
theorem disjoint_honestNeighbors_corruptNeighbors (i : V) :
    Disjoint (honestNeighbors G honest i) (corruptNeighbors G honest i) := by
  rw [Finset.disjoint_left]; intro j h1 h2
  exact ((mem_corruptNeighbors G honest).mp h2).2 ((mem_honestNeighbors G honest).mp h1).2

/-- A sum over `G.neighborFinset i` splits into honest and corrupt neighbor sums. -/
theorem sum_neighborFinset_eq_honest_add_corrupt {M : Type*} [AddCommMonoid M]
    (i : V) (f : V → M) : ∑ j ∈ G.neighborFinset i, f j =
      ∑ j ∈ honestNeighbors G honest i, f j + ∑ j ∈ corruptNeighbors G honest i, f j := by
  have hu : honestNeighbors G honest i ∪ corruptNeighbors G honest i = G.neighborFinset i := by
    ext j; simp only [Finset.mem_union, mem_honestNeighbors, mem_corruptNeighbors,
      SimpleGraph.mem_neighborFinset]; tauto
  rw [← Finset.sum_union (disjoint_honestNeighbors_corruptNeighbors G honest i), hu]

/-- Directed edges (`G.Dart`) whose endpoints are both honest. -/
def honestEdges : Finset G.Dart :=
  Finset.univ.filter fun e => e.fst ∈ honest ∧ e.snd ∈ honest

/-- Definition of `honestEdges`. -/
theorem honestEdges_def : honestEdges G honest =
    Finset.univ.filter fun e : G.Dart => e.fst ∈ honest ∧ e.snd ∈ honest := by rfl

@[simp] theorem mem_honestEdges {e : G.Dart} :
    e ∈ honestEdges G honest ↔ e.fst ∈ honest ∧ e.snd ∈ honest := by simp [honestEdges_def]

/-- Directed edges (`G.Dart`) having at least one corrupt endpoint. -/
def corruptEdges : Finset G.Dart :=
  Finset.univ.filter fun e => e.fst ∉ honest ∨ e.snd ∉ honest

/-- Definition of `corruptEdges`. -/
theorem corruptEdges_def : corruptEdges G honest =
    Finset.univ.filter fun e : G.Dart => e.fst ∉ honest ∨ e.snd ∉ honest := by rfl

@[simp] theorem mem_corruptEdges {e : G.Dart} :
    e ∈ corruptEdges G honest ↔ e.fst ∉ honest ∨ e.snd ∉ honest := by simp [corruptEdges_def]

end HonestPartition

section HonestComponents

/-- Induced subgraph on the honest vertex set `honest`. -/
def honestSubgraph {V : Type*} (G : SimpleGraph V) (honest : Finset V) :
    SimpleGraph (honest : Set V) := G.induce (honest : Set V)

/-- Definition of `honestSubgraph`. -/
theorem honestSubgraph_def {V : Type*} (G : SimpleGraph V) (honest : Finset V) :
    honestSubgraph G honest = G.induce (honest : Set V) := by rfl

@[simp] theorem honestSubgraph_adj {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    (u v : (honest : Set V)) : (honestSubgraph G honest).Adj u v ↔ G.Adj u.1 v.1 := by
  rw [honestSubgraph_def]; rfl

/-- Connected components of the honest subgraph $\mathcal{G}_h$. -/
abbrev HonestComponent {V : Type*} (G : SimpleGraph V) (honest : Finset V) : Type _ :=
  (honestSubgraph G honest).ConnectedComponent

/-- Vertex set in `V` belonging to a connected component `C` of the honest subgraph. -/
def honestComponentNodes {V : Type*} [DecidableEq V] (G : SimpleGraph V) (honest : Finset V)
    (C : HonestComponent G honest) : Finset V := by
  classical
  exact (Finset.univ.filter fun v : (honest : Set V) =>
    (honestSubgraph G honest).connectedComponentMk v = C).image Subtype.val

@[simp] theorem mem_honestComponentNodes {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (honest : Finset V) (C : HonestComponent G honest) {j : V} :
    j ∈ honestComponentNodes G honest C ↔
      ∃ hj : j ∈ honest, (honestSubgraph G honest).connectedComponentMk ⟨j, hj⟩ = C := by
  classical
  change j ∈ (Finset.univ.filter fun v : (honest : Set V) =>
    (honestSubgraph G honest).connectedComponentMk v = C).image Subtype.val ↔ _
  simp [Subtype.exists]

/-- Adjacent honest vertices belong to the same honest component node set. -/
theorem mem_honestComponentNodes_of_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (honest : Finset V) (C : HonestComponent G honest) {j k : V}
    (hj : j ∈ honestComponentNodes G honest C) (hadj : G.Adj j k) (hk : k ∈ honest) :
    k ∈ honestComponentNodes G honest C := by
  obtain ⟨hj_hon, hC⟩ := (mem_honestComponentNodes G honest C).mp hj
  refine (mem_honestComponentNodes G honest C).mpr ⟨hk, ?_⟩
  have hadj' : (honestSubgraph G honest).Adj ⟨j, hj_hon⟩ ⟨k, hk⟩ :=
    (honestSubgraph_adj G honest _ _).mpr hadj
  exact (SimpleGraph.ConnectedComponent.sound hadj'.reachable).symm.trans hC

end HonestComponents

section EdgeSignAndConsensus

/-- Orientation sign $B_{i|j}$: `+1` if `i < j`, `-1` if `j < i`, `0` if `i = j`. -/
def edgeSign {V : Type*} [LinearOrder V] (i j : V) : ℝ :=
  if i < j then 1 else if j < i then -1 else 0

/-- Definition of `edgeSign`. -/
theorem edgeSign_def {V : Type*} [LinearOrder V] (i j : V) :
    edgeSign i j = if i < j then 1 else if j < i then -1 else 0 := by rfl

@[simp] theorem edgeSign_self {V : Type*} [LinearOrder V] (i : V) : edgeSign i i = 0 := by
  simp [edgeSign_def]

/-- `edgeSign i j = 1` when `i < j`. -/
theorem edgeSign_of_lt {V : Type*} [LinearOrder V] {i j : V} (h : i < j) :
    edgeSign i j = 1 := by simp [edgeSign_def, h]

/-- `edgeSign i j = -1` when `j < i`. -/
theorem edgeSign_of_gt {V : Type*} [LinearOrder V] {i j : V} (h : j < i) :
    edgeSign i j = -1 := by simp [edgeSign_def, h, not_lt.mpr h.le]

/-- Skew-symmetry `B_{j|i} = -B_{i|j}` of edge orientation signs. -/
theorem edgeSign_skew {V : Type*} [LinearOrder V] (i j : V) : edgeSign j i = -edgeSign i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [edgeSign_of_lt h, edgeSign_of_gt h]
  · simp
  · simp [edgeSign_of_lt h, edgeSign_of_gt h]

/-- For distinct vertices `i ≠ j`, `(edgeSign i j)^2 = 1`. -/
theorem edgeSign_sq_of_ne {V : Type*} [LinearOrder V] {i j : V} (h : i ≠ j) :
    edgeSign i j * edgeSign i j = 1 := by
  rcases lt_or_gt_of_ne h with hlt | hgt <;> simp [edgeSign_of_lt, edgeSign_of_gt, *]

/-- For distinct vertices `i ≠ j`, `edgeSign i j * edgeSign j i = -1`. -/
theorem edgeSign_mul_edgeSign_of_ne {V : Type*} [LinearOrder V] {i j : V} (h : i ≠ j) :
    edgeSign i j * edgeSign j i = -1 := by
  rw [edgeSign_skew i j, mul_neg, edgeSign_sq_of_ne h]

/-- For distinct vertices `i ≠ j`, `edgeSign i j ≠ 0`. -/
theorem edgeSign_ne_zero_of_ne {V : Type*} [LinearOrder V] {i j : V} (h : i ≠ j) :
    edgeSign i j ≠ 0 := by
  intro hz; have hsq := edgeSign_sq_of_ne h; rw [hz, mul_zero] at hsq; exact zero_ne_one hsq

/-- Linear edge consensus constraints $B_{i|j} w_i + B_{j|i} w_j = 0$ on edges. -/
def IsConsensusConstraints {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph V) (w : V → E) : Prop :=
  ∀ i j, G.Adj i j → edgeSign i j • w i + edgeSign j i • w j = 0

/-- Definition of `IsConsensusConstraints`. -/
theorem isConsensusConstraints_def {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph V) (w : V → E) : IsConsensusConstraints G w =
      ∀ i j, G.Adj i j → edgeSign i j • w i + edgeSign j i • w j = 0 := by rfl

/-- Single-edge consensus equivalence `B_{i|j} x + B_{j|i} y = 0 ↔ x = y` for `i ≠ j`. -/
theorem edgeSign_smul_add_eq_zero_iff {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    {i j : V} (hne : i ≠ j) (x y : E) : edgeSign i j • x + edgeSign j i • y = 0 ↔ x = y := by
  rw [edgeSign_skew i j, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  refine ⟨fun h => ?_, fun h => by rw [h, sub_self, smul_zero]⟩
  have hmul : (edgeSign i j * edgeSign i j) • (x - y) = 0 := by rw [mul_smul, h, smul_zero]
  rw [edgeSign_sq_of_ne hne, one_smul] at hmul; exact sub_eq_zero.mp hmul

@[simp] theorem isConsensusConstraints_iff {V E : Type*} [LinearOrder V] [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph V) (w : V → E) :
    IsConsensusConstraints G w ↔ ∀ i j, G.Adj i j → w i = w j := by
  rw [isConsensusConstraints_def]
  exact forall₂_congr fun i j => forall_congr' fun hadj =>
    edgeSign_smul_add_eq_zero_iff hadj.ne (w i) (w j)

/-- On a connected graph, consensus constraints hold iff `w` is constant across all vertices. -/
theorem isConsensusConstraints_iff_const {V E : Type*} [LinearOrder V] [AddCommGroup E]
    [Module ℝ E] {G : SimpleGraph V} (hG : G.Connected) (w : V → E) :
    IsConsensusConstraints G w ↔ ∀ i j, w i = w j := by
  rw [isConsensusConstraints_iff]; refine ⟨fun h i j => ?_, fun h i j _ => h i j⟩
  obtain ⟨p⟩ := hG.preconnected i j
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

end EdgeSignAndConsensus

section ProtocolExecution

/-- FedAvg update $w_i^{(t+1)} = w_i^{(t)} - \frac{\mu}{n}\sum_j \nabla f_j(w_j^{(t)})$. -/
def IsCflFedAvg {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (grad : V → E → E) (w : ℕ → V → E) : Prop :=
  ∀ t i, w (t + 1) i = w t i - (μ / (Fintype.card V : ℝ)) • ∑ j : V, grad j (w t j)

/-- Definition of `IsCflFedAvg`. -/
theorem isCflFedAvg_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (grad : V → E → E) (w : ℕ → V → E) : IsCflFedAvg μ grad w =
      ∀ t i, w (t + 1) i = w t i - (μ / (Fintype.card V : ℝ)) • ∑ j : V, grad j (w t j) := by
  rfl

/-- Differential A/PDMM auxiliary variable update along directed edges. -/
def IsDflAuxUpdate {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph V) (θ ρ : ℝ) (w : ℕ → V → E) (z : ℕ → V → V → E) : Prop :=
  ∀ t i j, G.Adj i j →
    z (t + 1) j i = (1 - θ) • z t j i + θ • (z t i j + (2 * ρ * edgeSign i j) • w t i)

/-- Definition of `IsDflAuxUpdate`. -/
theorem isDflAuxUpdate_def {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph V) (θ ρ : ℝ) (w : ℕ → V → E) (z : ℕ → V → V → E) :
    IsDflAuxUpdate G θ ρ w z = ∀ t i j, G.Adj i j →
      z (t + 1) j i = (1 - θ) • z t j i + θ • (z t i j + (2 * ρ * edgeSign i j) • w t i) := by
  rfl

/-- Auxiliary increment $\Delta z_{j|i}^{(t+1)} = z_{j|i}^{(t+1)} - z_{j|i}^{(t)}$. -/
def deltaZ {V E : Type*} [Sub E] (z : ℕ → V → V → E) (t : ℕ) (j i : V) : E :=
  z (t + 1) j i - z t j i

/-- Definition of `deltaZ`. -/
theorem deltaZ_def {V E : Type*} [Sub E] (z : ℕ → V → V → E) :
    deltaZ z = fun t j i => z (t + 1) j i - z t j i := by rfl

@[simp] theorem deltaZ_apply {V E : Type*} [Sub E] (z : ℕ → V → V → E) (t : ℕ) (j i : V) :
    deltaZ z t j i = z (t + 1) j i - z t j i := by rfl

/-- Reconstruction of auxiliary variable from initial value and transmitted differences. -/
theorem z_eq_z_zero_add_sum_delta {V E : Type*} [AddCommGroup E]
    (z : ℕ → V → V → E) (t : ℕ) (j i : V) :
    z t j i = z 0 j i + ∑ τ ∈ Finset.range t, deltaZ z τ j i := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih, deltaZ_apply, add_sub_cancel]

section LocalObjective

variable {V E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : ℝ) (f : V → E → ℝ)

/-- Local augmented subproblem objective minimized by node `i` at iteration `t`. -/
def dflLocalObj (z : ℕ → V → V → E) (t : ℕ) (i : V) (v : E) : ℝ :=
  f i v + ∑ j ∈ G.neighborFinset i, inner ℝ (edgeSign i j • z t i j) v +
    (ρ * (G.degree i : ℝ) / 2) * ‖v‖ ^ 2

/-- Definition of `dflLocalObj`. -/
theorem dflLocalObj_def (z : ℕ → V → V → E) (t : ℕ) (i : V) : dflLocalObj G ρ f z t i = fun v =>
    f i v + ∑ j ∈ G.neighborFinset i, inner ℝ (edgeSign i j • z t i j) v +
      (ρ * (G.degree i : ℝ) / 2) * ‖v‖ ^ 2 := by rfl

@[simp] theorem dflLocalObj_apply (z : ℕ → V → V → E) (t : ℕ) (i : V) (v : E) :
    dflLocalObj G ρ f z t i v = f i v +
      ∑ j ∈ G.neighborFinset i, inner ℝ (edgeSign i j • z t i j) v +
        (ρ * (G.degree i : ℝ) / 2) * ‖v‖ ^ 2 := by rfl

/-- Primal minimization condition $w_i^{(t)} = \arg\min_{w_i} \mathrm{obj}_i^{(t)}(w_i)$. -/
def IsDflLocalMin (w : ℕ → V → E) (z : ℕ → V → V → E) : Prop :=
  ∀ t i v, dflLocalObj G ρ f z t i (w t i) ≤ dflLocalObj G ρ f z t i v

/-- Definition of `IsDflLocalMin`. -/
theorem isDflLocalMin_def (w : ℕ → V → E) (z : ℕ → V → V → E) : IsDflLocalMin G ρ f w z =
    ∀ t i v, dflLocalObj G ρ f z t i (w t i) ≤ dflLocalObj G ρ f z t i v := by rfl

end LocalObjective

/-- Global minimization of `dflLocalObj` implies `IsLocalMin` at `w t i`. -/
theorem IsDflLocalMin.isLocalMin {V E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} {f : V → E → ℝ} {w : ℕ → V → E} {z : ℕ → V → V → E}
    (hmin : IsDflLocalMin G ρ f w z) (t : ℕ) (i : V) :
    IsLocalMin (dflLocalObj G ρ f z t i) (w t i) := by
  rw [isDflLocalMin_def] at hmin; exact Filter.Eventually.of_forall (hmin t i)

/-- First-order stationarity $\nabla f_i(w_i^{(t)}) + \sum_{j \in \mathcal{N}_i}
B_{i|j} z_{i|j}^{(t)} + \rho d_i w_i^{(t)} = 0$. -/
def IsDflStationary {V E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E]
    (ρ : ℝ) (grad : V → E → E) (w : ℕ → V → E) (z : ℕ → V → V → E) : Prop :=
  ∀ t i, grad i (w t i) + ∑ j ∈ G.neighborFinset i, edgeSign i j • z t i j +
    (ρ * (G.degree i : ℝ)) • w t i = 0

/-- Definition of `IsDflStationary`. -/
theorem isDflStationary_def {V E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E]
    (ρ : ℝ) (grad : V → E → E) (w : ℕ → V → E) (z : ℕ → V → V → E) :
    IsDflStationary G ρ grad w z = ∀ t i, grad i (w t i) +
      ∑ j ∈ G.neighborFinset i, edgeSign i j • z t i j +
        (ρ * (G.degree i : ℝ)) • w t i = 0 := by rfl

/-- Local optimality `IsLocalMin` of `dflLocalObj` implies `IsDflStationary`. -/
theorem isDflStationary_of_isLocalMin {V E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} {f : V → E → ℝ} {grad : V → E → E}
    {w : ℕ → V → E} {z : ℕ → V → V → E}
    (hgrad : ∀ t i, HasGradientAt (f i) (grad i (w t i)) (w t i))
    (hmin : ∀ t i, IsLocalMin (dflLocalObj G ρ f z t i) (w t i)) :
    IsDflStationary G ρ grad w z := by
  rw [isDflStationary_def]; intro t i
  let g1 : E →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ E (∑ j ∈ G.neighborFinset i, edgeSign i j • z t i j)
  have hg1 : HasFDerivAt
      (fun v => ∑ j ∈ G.neighborFinset i, inner ℝ (edgeSign i j • z t i j) v) g1 (w t i) := by
    have hfun : (fun v => ∑ j ∈ G.neighborFinset i, inner ℝ (edgeSign i j • z t i j) v) =
        fun v => g1 v := by
      ext v; simp [g1, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    rw [hfun]; exact g1.hasFDerivAt
  have hg2 : HasFDerivAt (fun v : E => (ρ * (G.degree i : ℝ) / 2) * ‖v‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((ρ * (G.degree i : ℝ)) • w t i)) (w t i) := by
    have hsq := (hasStrictFDerivAt_norm_sq (w t i)).hasFDerivAt.const_smul
      (ρ * (G.degree i : ℝ) / 2)
    convert hsq using 1; ext v
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, nsmul_eq_mul]
    change _ = ρ * ↑(G.degree i) / 2 * (2 * inner ℝ (w t i) v); ring
  have htotal : HasFDerivAt (dflLocalObj G ρ f z t i) (InnerProductSpace.toDual ℝ E
      (grad i (w t i) + ∑ j ∈ G.neighborFinset i, edgeSign i j • z t i j +
        (ρ * (G.degree i : ℝ)) • w t i)) (w t i) := by
    convert ((hgrad t i).hasFDerivAt.add hg1).add hg2 using 1
    · ext v; simp [dflLocalObj_apply]
    · simp only [map_add, g1]
  have hzero := (hmin t i).hasFDerivAt_eq_zero htotal
  exact (InnerProductSpace.toDual ℝ E).injective (hzero.trans (map_zero _).symm)

/-- Global minimization `IsDflLocalMin` implies `IsDflStationary`. -/
theorem isDflStationary_of_isDflLocalMin {V E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} {f : V → E → ℝ} {grad : V → E → E}
    {w : ℕ → V → E} {z : ℕ → V → V → E}
    (hgrad : ∀ t i, HasGradientAt (f i) (grad i (w t i)) (w t i))
    (hmin : IsDflLocalMin G ρ f w z) : IsDflStationary G ρ grad w z :=
  isDflStationary_of_isLocalMin G hgrad fun t i => hmin.isLocalMin G t i

end ProtocolExecution

section SubspacePerturbation

section Operators

variable {V : Type*} (G : SimpleGraph V)

/-- Edge-reversal permutation operator `P` on `EuclideanSpace ℝ G.Dart`. -/
def swapMap : EuclideanSpace ℝ G.Dart →ₗ[ℝ] EuclideanSpace ℝ G.Dart where
  toFun z := WithLp.toLp 2 fun p => z p.symm
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definition of `swapMap`. -/
theorem swapMap_def : swapMap G =
    { toFun := fun z => WithLp.toLp 2 fun p => z p.symm
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } := by rfl

@[simp] theorem swapMap_apply (z : EuclideanSpace ℝ G.Dart) (p : G.Dart) :
    swapMap G z p = z p.symm := by rfl

@[simp] theorem swapMap_swapMap (z : EuclideanSpace ℝ G.Dart) :
    swapMap G (swapMap G z) = z := by ext p; simp

/-- Self-adjointness of `swapMap G` with respect to the $\ell_2$ inner product. -/
theorem inner_swapMap_left [Fintype V] [DecidableRel G.Adj]
    (x y : EuclideanSpace ℝ G.Dart) : inner ℝ (swapMap G x) y = inner ℝ x (swapMap G y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, swapMap_apply]
  refine (Equiv.sum_comp
    ((SimpleGraph.Dart.symm_involutive (G := G)).toPerm SimpleGraph.Dart.symm)
      fun p => y p * x p.symm).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
  change y p.symm * x p.symm.symm = y p.symm * x p
  rw [SimpleGraph.Dart.symm_symm]

variable [LinearOrder V]

/-- Upper incidence operator $C : \mathbb{R}^V \to \mathbb{R}^{\mathcal{E}}$. -/
def incUpper : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ G.Dart where
  toFun w := WithLp.toLp 2 fun p => edgeSign p.fst p.snd * w p.fst
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by ext p; simp [mul_left_comm]

/-- Definition of `incUpper`. -/
theorem incUpper_def : incUpper G =
    { toFun := fun w => WithLp.toLp 2 fun p => edgeSign p.fst p.snd * w p.fst
      map_add' := fun _ _ => by ext p; simp [mul_add]
      map_smul' := fun _ _ => by ext p; simp [mul_left_comm] } := by rfl

@[simp] theorem incUpper_apply (w : V → ℝ) (p : G.Dart) :
    incUpper G w p = edgeSign p.fst p.snd * w p.fst := by rfl

/-- Lower incidence operator $P C : \mathbb{R}^V \to \mathbb{R}^{\mathcal{E}}$. -/
def incLower : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ G.Dart := (swapMap G).comp (incUpper G)

/-- Definition of `incLower`. -/
theorem incLower_def : incLower G = (swapMap G).comp (incUpper G) := by rfl

@[simp] theorem incLower_apply (w : V → ℝ) (p : G.Dart) :
    incLower G w p = edgeSign p.snd p.fst * w p.snd := by rfl

/-- Subspace $\Psi = \mathrm{ran}(C) + \mathrm{ran}(PC)$ spanned by primal incidence images. -/
def Ψ : Submodule ℝ (EuclideanSpace ℝ G.Dart) :=
  LinearMap.range (incUpper G) + LinearMap.range (incLower G)

/-- Definition of `Ψ`. -/
theorem Ψ_def : Ψ G = LinearMap.range (incUpper G) + LinearMap.range (incLower G) := by rfl

/-- Membership characterization for $\Psi$. -/
theorem mem_Ψ_iff (z : EuclideanSpace ℝ G.Dart) :
    z ∈ Ψ G ↔ ∃ w₁ w₂ : V → ℝ, incUpper G w₁ + incLower G w₂ = z := by
  rw [Ψ_def, Submodule.add_eq_sup, Submodule.mem_sup]
  exact ⟨fun ⟨_, ⟨w₁, rfl⟩, _, ⟨w₂, rfl⟩, h⟩ => ⟨w₁, w₂, h⟩,
    fun ⟨w₁, w₂, h⟩ => ⟨incUpper G w₁, ⟨w₁, rfl⟩, incLower G w₂, ⟨w₂, rfl⟩, h⟩⟩

/-- `incUpper G w` lies in `Ψ G`. -/
theorem incUpper_mem_Ψ (w : V → ℝ) : incUpper G w ∈ Ψ G := (mem_Ψ_iff G _).mpr ⟨w, 0, by simp⟩

/-- `incLower G w` lies in `Ψ G`. -/
theorem incLower_mem_Ψ (w : V → ℝ) : incLower G w ∈ Ψ G := (mem_Ψ_iff G _).mpr ⟨0, w, by simp⟩

/-- `Ψ G` is invariant under `swapMap G`. -/
theorem swapMap_mem_Ψ {z : EuclideanSpace ℝ G.Dart} (hz : z ∈ Ψ G) : swapMap G z ∈ Ψ G := by
  obtain ⟨w₁, w₂, rfl⟩ := (mem_Ψ_iff G z).mp hz
  refine (mem_Ψ_iff G _).mpr ⟨w₂, w₁, ?_⟩; ext p
  simp only [PiLp.add_apply, swapMap_apply, incUpper_apply, incLower_apply]
  simp [SimpleGraph.Dart.symm, add_comm]

/-- `(Ψ G)ᗮ` is invariant under `swapMap G`. -/
theorem swapMap_mem_Ψ_orthogonal [Fintype V] [DecidableRel G.Adj]
    {z : EuclideanSpace ℝ G.Dart} (hz : z ∈ (Ψ G)ᗮ) : swapMap G z ∈ (Ψ G)ᗮ := by
  rw [Submodule.mem_orthogonal] at hz ⊢
  intro u hu; rw [real_inner_comm, inner_swapMap_left, real_inner_comm]
  exact hz (swapMap G u) (swapMap_mem_Ψ G hu)

/-- `swapMap` commutes with orthogonal projection onto `(Ψ G)ᗮ`. -/
theorem starProjection_swapMap_Ψ_orthogonal [Fintype V] [DecidableRel G.Adj]
    (z : EuclideanSpace ℝ G.Dart) :
    (Ψ G)ᗮ.starProjection (swapMap G z) = swapMap G ((Ψ G)ᗮ.starProjection z) := by
  let z₁ := (Ψ G).starProjection z; let z₂ := (Ψ G)ᗮ.starProjection z
  have hdecomp : swapMap G z = swapMap G z₁ + swapMap G z₂ := by
    have hsum : z₁ + z₂ = z := by simp [z₁, z₂, Submodule.starProjection_orthogonal_val]
    rw [← hsum, map_add]
  have hproj : (Ψ G).starProjection (swapMap G z) = swapMap G z₁ :=
    Submodule.eq_starProjection_of_mem_orthogonal'
      (swapMap_mem_Ψ G (Submodule.starProjection_apply_mem _ z))
      (swapMap_mem_Ψ_orthogonal G (Submodule.starProjection_apply_mem _ z)) hdecomp
  rw [Submodule.starProjection_orthogonal_val, hproj, hdecomp, add_sub_cancel_left]

end Operators

section CompactUpdate

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V)

/-- Compact update $z^{(t+1)} = (1 - \theta) z^{(t)} + \theta(P z^{(t)} + 2\rho P C w^{(t)})$. -/
def IsCompactAuxUpdate (θ ρ : ℝ) (w : ℕ → V → ℝ)
    (z : ℕ → EuclideanSpace ℝ G.Dart) : Prop :=
  ∀ t, z (t + 1) = (1 - θ) • z t + θ • (swapMap G (z t) + (2 * ρ) • incLower G (w t))

/-- Definition of `IsCompactAuxUpdate`. -/
theorem isCompactAuxUpdate_def (θ ρ : ℝ) (w : ℕ → V → ℝ)
    (z : ℕ → EuclideanSpace ℝ G.Dart) : IsCompactAuxUpdate G θ ρ w z = ∀ t,
      z (t + 1) = (1 - θ) • z t + θ • (swapMap G (z t) + (2 * ρ) • incLower G (w t)) := by rfl

/-- Coordinatewise bridge from `IsDflAuxUpdate` on `EuclideanSpace ℝ (Fin u)` to
`IsCompactAuxUpdate`. -/
theorem isCompactAuxUpdate_of_isDflAuxUpdate {u : ℕ} {θ ρ : ℝ}
    {w : ℕ → V → EuclideanSpace ℝ (Fin u)} {z : ℕ → V → V → EuclideanSpace ℝ (Fin u)}
    (h : IsDflAuxUpdate G θ ρ w z) (k : Fin u) :
    IsCompactAuxUpdate G θ ρ (fun t i => w t i k)
      (fun t => WithLp.toLp 2 fun e : G.Dart => z t e.fst e.snd k) := by
  rw [isCompactAuxUpdate_def]; intro t; ext e
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin u) => v k)
    (h t e.snd e.fst (G.adj_symm e.adj))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk
  change (z (t + 1) e.fst e.snd) k = _; rw [hk]
  change _ = (1 - θ) * (z t e.fst e.snd) k +
    θ * ((z t e.snd e.fst) k + 2 * ρ * (edgeSign e.snd e.fst * (w t e.snd) k)); ring

private lemma starProjection_Ψ_orthogonal_incLower [Fintype V] [DecidableRel G.Adj]
    (w : V → ℝ) : (Ψ G)ᗮ.starProjection (incLower G w) = 0 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
  rw [sub_zero]; exact Submodule.le_orthogonal_orthogonal _ (incLower_mem_Ψ G w)

private lemma starProjection_Ψ_orthogonal_step [Fintype V] [DecidableRel G.Adj]
    {θ ρ : ℝ} {w : ℕ → V → ℝ} {z : ℕ → EuclideanSpace ℝ G.Dart}
    (h : IsCompactAuxUpdate G θ ρ w z) (t : ℕ) :
    (Ψ G)ᗮ.starProjection (z (t + 1)) =
      (1 - θ) • (Ψ G)ᗮ.starProjection (z t) + θ • swapMap G ((Ψ G)ᗮ.starProjection (z t)) := by
  rw [isCompactAuxUpdate_def] at h
  rw [h t, map_add, map_smul, map_smul, map_add, map_smul,
    starProjection_Ψ_orthogonal_incLower, smul_zero, add_zero,
    starProjection_swapMap_Ψ_orthogonal]

/-- Closed-form evolution of the orthogonal projection $z_{\Psi^\perp}^{(t)}$ under `eq:zupc`. -/
theorem starProjection_Ψ_orthogonal_eq [Fintype V] [DecidableRel G.Adj]
    {θ ρ : ℝ} {w : ℕ → V → ℝ} {z : ℕ → EuclideanSpace ℝ G.Dart}
    (h : IsCompactAuxUpdate G θ ρ w z) (t : ℕ) :
    (Ψ G)ᗮ.starProjection (z t) =
      (1 / 2 : ℝ) • ((Ψ G)ᗮ.starProjection (z 0) + swapMap G ((Ψ G)ᗮ.starProjection (z 0))) +
        ((1 / 2 : ℝ) * (1 - 2 * θ) ^ t) •
          ((Ψ G)ᗮ.starProjection (z 0) - swapMap G ((Ψ G)ᗮ.starProjection (z 0))) := by
  let p : ℕ → EuclideanSpace ℝ G.Dart := fun s => (Ψ G)ᗮ.starProjection (z s)
  have hsp : ∀ s, swapMap G (p (s + 1)) = (1 - θ) • swapMap G (p s) + θ • p s := fun s => by
    change swapMap G ((Ψ G)ᗮ.starProjection (z (s + 1))) = _
    rw [starProjection_Ψ_orthogonal_step G h s, map_add, map_smul, map_smul, swapMap_swapMap]
  have hsum : ∀ s, p s + swapMap G (p s) = p 0 + swapMap G (p 0) := by
    intro s; induction s with
    | zero => rfl
    | succ s ih =>
      have hs := starProjection_Ψ_orthogonal_step G h s
      calc p (s + 1) + swapMap G (p (s + 1))
          = ((1 - θ) • p s + θ • swapMap G (p s)) + ((1 - θ) • swapMap G (p s) + θ • p s) := by
            change (Ψ G)ᗮ.starProjection (z (s + 1)) + _ = _; rw [hs, hsp s]
        _ = p 0 + swapMap G (p 0) := by rw [← ih]; module
  have hdiff : ∀ s, p s - swapMap G (p s) = (1 - 2 * θ) ^ s • (p 0 - swapMap G (p 0)) := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
      have hs := starProjection_Ψ_orthogonal_step G h s
      calc p (s + 1) - swapMap G (p (s + 1))
          = ((1 - θ) • p s + θ • swapMap G (p s)) - ((1 - θ) • swapMap G (p s) + θ • p s) := by
            change (Ψ G)ᗮ.starProjection (z (s + 1)) - _ = _; rw [hs, hsp s]
        _ = (1 - 2 * θ) • (p s - swapMap G (p s)) := by module
        _ = (1 - 2 * θ) ^ (s + 1) • (p 0 - swapMap G (p 0)) := by rw [ih, smul_smul, pow_succ']
  calc (Ψ G)ᗮ.starProjection (z t)
      = (1 / 2 : ℝ) • ((p t + swapMap G (p t)) + (p t - swapMap G (p t))) := by module
    _ = (1 / 2 : ℝ) • (p 0 + swapMap G (p 0)) +
        ((1 / 2 : ℝ) * (1 - 2 * θ) ^ t) • (p 0 - swapMap G (p 0)) := by
        rw [hsum t, hdiff t, smul_add, smul_smul]

end CompactUpdate

section DimensionAndTopology

section GeneralGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Edge vector `z` extended by `0` outside adjacent pairs. -/
def edgeVal [DecidableRel G.Adj] (z : EuclideanSpace ℝ G.Dart) (i j : V) : ℝ :=
  if h : G.Adj i j then z ⟨(i, j), h⟩ else 0

/-- Definition of `edgeVal`. -/
theorem edgeVal_def [DecidableRel G.Adj] (z : EuclideanSpace ℝ G.Dart) (i j : V) :
    edgeVal G z i j = if h : G.Adj i j then z ⟨(i, j), h⟩ else 0 := by rfl

@[simp] theorem edgeVal_of_adj [DecidableRel G.Adj] (z : EuclideanSpace ℝ G.Dart)
    {i j : V} (h : G.Adj i j) : edgeVal G z i j = z ⟨(i, j), h⟩ := by simp [edgeVal_def, h]

@[simp] theorem edgeVal_of_not_adj [DecidableRel G.Adj] (z : EuclideanSpace ℝ G.Dart)
    {i j : V} (h : ¬G.Adj i j) : edgeVal G z i j = 0 := by simp [edgeVal_def, h]

private lemma inner_incUpper_eq [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (w : V → ℝ) (z : EuclideanSpace ℝ G.Dart) :
    inner ℝ (incUpper G w) z = ∑ i : V, w i * ∑ j : V, edgeSign i j * edgeVal G z i j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, incUpper_apply]
  let S : Finset (V × V) := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2
  let e : G.Dart ≃ S :=
    { toFun := fun p => ⟨p.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.adj⟩⟩
      invFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let g : V × V → ℝ := fun p =>
    if h : G.Adj p.1 p.2 then z ⟨p, h⟩ * (edgeSign p.1 p.2 * w p.1) else 0
  have h1 : ∑ p : G.Dart, z p * (edgeSign p.fst p.snd * w p.fst) = ∑ q : S, g q.1 :=
    Fintype.sum_equiv e _ _ fun p => by simp [e, g, p.adj]
  have h2 : (∑ q : S, g q.1) = ∑ p : V × V, g p := by
    rw [Finset.sum_coe_sort S g, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : G.Adj p.1 p.2 <;> simp [g, hp]
  rw [h1, h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hadj : G.Adj i j <;> simp [g, hadj]; ring

private lemma inner_incLower_eq [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (w : V → ℝ) (z : EuclideanSpace ℝ G.Dart) :
    inner ℝ (incLower G w) z = ∑ j : V, w j * ∑ i : V, edgeSign j i * edgeVal G z i j := by
  rw [incLower_def, LinearMap.comp_apply, inner_swapMap_left, inner_incUpper_eq]
  refine Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hadj : G.Adj j i
  · simp [hadj, swapMap_apply, SimpleGraph.Dart.symm_mk, edgeVal_of_adj G z (G.adj_symm hadj)]
  · have hnot : ¬G.Adj i j := fun h => hadj (G.adj_symm h)
    simp [hadj, hnot]

/-- Characterization of `(Ψ G)ᗮ` by vertex-wise zero-divergence equations. -/
theorem mem_Ψ_orthogonal_iff [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (z : EuclideanSpace ℝ G.Dart) :
    z ∈ (Ψ G)ᗮ ↔ (∀ i : V, ∑ j : V, edgeSign i j * edgeVal G z i j = 0) ∧
      (∀ j : V, ∑ i : V, edgeSign j i * edgeVal G z i j = 0) := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hz => ⟨fun i => ?_, fun j => ?_⟩, fun ⟨h1, h2⟩ u hu => ?_⟩
  · have hi := hz (incUpper G (Pi.single i 1)) (incUpper_mem_Ψ G _)
    rw [inner_incUpper_eq, Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · exact fun hmem => absurd (Finset.mem_univ i) hmem
  · have hj := hz (incLower G (Pi.single j 1)) (incLower_mem_Ψ G _)
    rw [inner_incLower_eq, Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · exact fun hmem => absurd (Finset.mem_univ j) hmem
  · obtain ⟨w₁, w₂, rfl⟩ := (mem_Ψ_iff G u).mp hu
    rw [inner_add_left, inner_incUpper_eq, inner_incLower_eq]
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]

/-- On any finite acyclic graph (forest), `Ψᗮ = ⊥`. -/
theorem IsAcyclic.orthogonalComplement_Ψ_eq_bot [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (hG : G.IsAcyclic) : (Ψ G)ᗮ = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]; intro z hz
  obtain ⟨h1, h2⟩ := (mem_Ψ_orthogonal_iff G z).mp hz; by_contra hzne
  have hex : ∃ p : G.Dart, z p ≠ 0 := by
    by_contra hall; push Not at hall; exact hzne (by ext p; exact hall p)
  obtain ⟨p0, hp0⟩ := hex
  let H : SimpleGraph V :=
    { Adj := fun i j => G.Adj i j ∧ (edgeVal G z i j ≠ 0 ∨ edgeVal G z j i ≠ 0)
      symm := ⟨fun _ _ ⟨hadj, hne⟩ => ⟨hadj.symm, hne.symm⟩⟩
      loopless := ⟨fun i ⟨hadj, _⟩ => G.loopless.irrefl i hadj⟩ }
  let C : H.ConnectedComponent := H.connectedComponentMk p0.fst
  have hadj0 : H.Adj p0.fst p0.snd :=
    ⟨p0.adj, Or.inl (by rw [edgeVal_of_adj G z p0.adj]; exact hp0)⟩
  have hm0 : p0.fst ∈ C := SimpleGraph.ConnectedComponent.mem_supp_iff C p0.fst |>.mpr rfl
  have hnt : Nontrivial C.supp := ⟨⟨p0.fst, hm0⟩, ⟨p0.snd, C.mem_supp_of_adj_mem_supp hm0 hadj0⟩,
    fun h => hadj0.ne (congrArg Subtype.val h)⟩
  have hH_acyc : H.IsAcyclic := SimpleGraph.IsAcyclic.anti (show H ≤ G from fun _ _ h => h.1) hG
  obtain ⟨v, hv⟩ := (hH_acyc.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hadjC, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hadjH : H.Adj v.1 u.1 := hadjC
  have hH_uniq : ∀ w : V, H.Adj v.1 w → w = u.1 := fun w hw =>
    congrArg Subtype.val (hu_uniq ⟨w, C.mem_supp_of_adj_mem_supp v.2 hw⟩ hw)
  have hcollapse : ∀ f : V → ℝ, (∀ w, G.Adj v.1 w → ¬H.Adj v.1 w → f w = 0) →
      (∀ w, ¬G.Adj v.1 w → f w = 0) → (∑ w : V, edgeSign v.1 w * f w = 0) → f u.1 = 0 := by
    intro f hnotH hnotG hsum; rw [Finset.sum_eq_single u.1] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_left (edgeSign_ne_zero_of_ne hadjH.ne)
    · intro w _ hwu; by_cases hGw : G.Adj v.1 w
      · simp [hnotH w hGw (fun hw => hwu (hH_uniq w hw))]
      · simp [hnotG w hGw]
    · exact fun hm => absurd (Finset.mem_univ u.1) hm
  have hz1 : edgeVal G z v.1 u.1 = 0 := hcollapse (fun w => edgeVal G z v.1 w)
    (fun w hGw hnotH => by
      have hb : ¬(edgeVal G z v.1 w ≠ 0 ∨ edgeVal G z w v.1 ≠ 0) := fun ho => hnotH ⟨hGw, ho⟩
      push Not at hb; exact hb.1) (fun w hGw => edgeVal_of_not_adj G z hGw) (h1 v.1)
  have hz2 : edgeVal G z u.1 v.1 = 0 := hcollapse (fun w => edgeVal G z w v.1)
    (fun w hGw hnotH => by
      have hb : ¬(edgeVal G z v.1 w ≠ 0 ∨ edgeVal G z w v.1 ≠ 0) := fun ho => hnotH ⟨hGw, ho⟩
      push Not at hb; exact hb.2) (fun w hGw => edgeVal_of_not_adj G z fun h => hGw h.symm)
    (h2 v.1)
  rcases hadjH.2 with h | h <;> [exact h hz1; exact h hz2]

/-- On any finite tree (e.g. a centralized star topology), `Ψᗮ = ⊥`. -/
theorem IsTree.orthogonalComplement_Ψ_eq_bot [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (hG : G.IsTree) : (Ψ G)ᗮ = ⊥ := IsAcyclic.orthogonalComplement_Ψ_eq_bot G hG.isAcyclic

/-- General rank bound $\dim(\Psi) \le 2|V| - 1$ for any nonempty finite graph. -/
theorem finrank_Ψ_le [Fintype V] [LinearOrder V] [Nonempty V] :
    Module.finrank ℝ (Ψ G) ≤ 2 * Fintype.card V - 1 := by
  let φ : (V → ℝ) × (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ G.Dart :=
    LinearMap.coprod (incUpper G) (incLower G)
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : LinearMap.range φ = Ψ G := by
    rw [Ψ_def, Submodule.add_eq_sup, LinearMap.range_coprod]
  have hdom : Module.finrank ℝ ((V → ℝ) × (V → ℝ)) = 2 * Fintype.card V := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]; omega
  rw [hrange, hdom] at hrk; let c : V → ℝ := fun _ => 1
  have hker : (c, c) ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, LinearMap.coprod_apply]; ext p
    simp only [PiLp.add_apply, PiLp.zero_apply, incUpper_apply, incLower_apply, c, mul_one]
    rw [edgeSign_skew p.fst p.snd]; ring
  have hne : (⟨(c, c), hker⟩ : LinearMap.ker φ) ≠ 0 := by
    intro h0; have h1 := congrArg (fun x : LinearMap.ker φ => x.1.1 (Classical.arbitrary V)) h0
    simp [c] at h1
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker φ) :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨(c, c), hker⟩, 0, hne⟩⟩
  omega

/-- Whenever $|E| \ge |V|$ on a nonempty finite graph, `(Ψ G)ᗮ ≠ ⊥`. -/
theorem orthogonalComplement_Ψ_ne_bot_of_card_le [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] [Nonempty V] (hle : Fintype.card V ≤ G.edgeFinset.card) :
    (Ψ G)ᗮ ≠ ⊥ := by
  have hsum := (Ψ G).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace, SimpleGraph.dart_card_eq_twice_card_edges] at hsum
  have hleΨ := finrank_Ψ_le G; have hcard : 0 < Fintype.card V := Fintype.card_pos
  have hpos : 0 < Module.finrank ℝ (Ψ G)ᗮ := by omega
  intro hbot; rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos

end GeneralGraph

section Examples

/-- Star graphs have trivial orthogonal perturbation subspace `Ψᗮ = ⊥`. -/
theorem starGraph_orthogonalComplement_Ψ_eq_bot {V : Type*} [Fintype V] [LinearOrder V]
    [DecidableEq V] (r : V) : (Ψ (SimpleGraph.starGraph r))ᗮ = ⊥ :=
  IsTree.orthogonalComplement_Ψ_eq_bot (SimpleGraph.starGraph r)
    (SimpleGraph.isTree_starGraph r)

/-- Explicit nonzero vector in `(Ψ K₃)ᗮ` on the triangle `⊤ : SimpleGraph (Fin 3)`. -/
def triangleWitness : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart :=
  WithLp.toLp 2 fun p =>
    if (p.fst = 0 ∧ p.snd = 2) ∨ (p.fst = 2 ∧ p.snd = 0) then -1 else 1

/-- Definition of `triangleWitness`. -/
theorem triangleWitness_def :
    triangleWitness = WithLp.toLp 2 fun p : (⊤ : SimpleGraph (Fin 3)).Dart =>
      if (p.fst = 0 ∧ p.snd = 2) ∨ (p.fst = 2 ∧ p.snd = 0) then -1 else 1 := by rfl

/-- `triangleWitness` is nonzero. -/
theorem triangleWitness_ne_zero : triangleWitness ≠ 0 := by
  intro h0
  have h01 := congrArg (fun z : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart =>
    z ⟨(0, 1), by decide⟩) h0
  simp [triangleWitness_def] at h01

/-- `triangleWitness` is fixed by `swapMap` on $K_3$. -/
theorem swapMap_triangleWitness :
    swapMap (⊤ : SimpleGraph (Fin 3)) triangleWitness = triangleWitness := by
  ext p; rcases p with ⟨⟨a, b⟩, h⟩
  simp only [swapMap_apply, SimpleGraph.Dart.symm_mk, triangleWitness_def]
  fin_cases a <;> fin_cases b <;> simp

/-- `triangleWitness` belongs to `(Ψ K₃)ᗮ`. -/
theorem triangleWitness_mem_Ψ_orthogonal : triangleWitness ∈ (Ψ (⊤ : SimpleGraph (Fin 3)))ᗮ := by
  rw [mem_Ψ_orthogonal_iff]
  constructor <;> intro i <;> fin_cases i <;>
    simp [Fin.sum_univ_three, edgeSign_def, edgeVal_def, triangleWitness_def]

/-- On $K_3$, the orthogonal perturbation subspace `(Ψ K₃)ᗮ` is nontrivial. -/
theorem triangle_orthogonalComplement_Ψ_ne_bot : (Ψ (⊤ : SimpleGraph (Fin 3)))ᗮ ≠ ⊥ :=
  orthogonalComplement_Ψ_ne_bot_of_card_le _ (by decide)

end Examples

end DimensionAndTopology

end SubspacePerturbation

section AdversarialObservations

section CflObs

variable {V D E : Type*} (honest : Finset V) (tMax : ℕ) (X : V → D) (W gradVal : ℕ → V → E)

/-- CFL adversary observation map (`eq.miCFLp`). -/
def cflObs :
    ({j : V // j ∉ honest} → D) × (Fin (tMax + 1) → V → E) × (Fin (tMax + 1) → V → E) :=
  (fun j => X j.1, fun t j => W t j, fun t j => gradVal t j)

/-- Definition of `cflObs`. -/
theorem cflObs_def : cflObs honest tMax X W gradVal =
    (fun j : {j : V // j ∉ honest} => X j.1, fun (t : Fin (tMax + 1)) j => W t j,
      fun (t : Fin (tMax + 1)) j => gradVal t j) := by rfl

@[simp] theorem cflObs_fst_apply (j : {j : V // j ∉ honest}) :
    (cflObs honest tMax X W gradVal).1 j = X j.1 := by rfl

@[simp] theorem cflObs_snd_fst_apply (t : Fin (tMax + 1)) (j : V) :
    (cflObs honest tMax X W gradVal).2.1 t j = W t j := by rfl

@[simp] theorem cflObs_snd_snd_apply (t : Fin (tMax + 1)) (j : V) :
    (cflObs honest tMax X W gradVal).2.2 t j = gradVal t j := by rfl

end CflObs

section DflObs

variable {V D E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (honest : Finset V) (tMax : ℕ) [Sub E] (X : V → D) (W : ℕ → V → E) (Z : ℕ → V → V → E)

/-- DFL adversary observation map (`eq.miDFLp` with corrupt final weights). -/
def dflObs : ({j : V // j ∉ honest} → D) × ({e : G.Dart // e ∈ corruptEdges G honest} → E) ×
    (Fin (tMax + 1) → G.Dart → E) × ({j : V // j ∉ honest} → E) :=
  (fun j => X j.1, fun e => Z 0 e.1.fst e.1.snd,
    fun t e => deltaZ Z t e.fst e.snd, fun j => W tMax j.1)

/-- Definition of `dflObs`. -/
theorem dflObs_def : dflObs G honest tMax X W Z =
    (fun j : {j : V // j ∉ honest} => X j.1,
      fun e : {e : G.Dart // e ∈ corruptEdges G honest} => Z 0 e.1.fst e.1.snd,
      fun (t : Fin (tMax + 1)) (e : G.Dart) => deltaZ Z t e.fst e.snd,
      fun j : {j : V // j ∉ honest} => W tMax j.1) := by rfl

@[simp] theorem dflObs_fst_apply (j : {j : V // j ∉ honest}) :
    (dflObs G honest tMax X W Z).1 j = X j.1 := by rfl

@[simp] theorem dflObs_snd_fst_apply (e : {e : G.Dart // e ∈ corruptEdges G honest}) :
    (dflObs G honest tMax X W Z).2.1 e = Z 0 e.1.fst e.1.snd := by rfl

@[simp] theorem dflObs_snd_snd_fst_apply (t : Fin (tMax + 1)) (e : G.Dart) :
    (dflObs G honest tMax X W Z).2.2.1 t e = deltaZ Z t e.fst e.snd := by rfl

@[simp] theorem dflObs_snd_snd_snd_apply (j : {j : V // j ∉ honest}) :
    (dflObs G honest tMax X W Z).2.2.2 j = W tMax j.1 := by rfl

end DflObs

section DflInterAndLowerObs

/-- Intermediate DFL adversary observation map (`eq.miDFLp_inter`). -/
def dflInterObs {V D E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E]
    (X : V → D) (W gradVal : ℕ → V → E) (Z : ℕ → V → V → E) :
    ({j : V // j ∉ honest} → D) × ({e : G.Dart // e ∈ corruptEdges G honest} → E) ×
      (Fin (tMax + 1) → V → E) × (Fin (tMax + 1) → {j : V // j ∉ honest} → E) ×
      ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
      (Fin (tMax + 1) → {j : V // j ∈ honest} → E) :=
  (fun j => X j.1, fun e => Z 0 e.1.fst e.1.snd, fun t j => W t j,
    fun t j => gradVal t j.1, fun e => Z 0 e.1.fst e.1.snd - Z 0 e.1.snd e.1.fst,
    fun t j => gradVal t j.1 + ∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k • Z 0 j.1 k)

/-- Definition of `dflInterObs`. -/
theorem dflInterObs_def {V D E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E]
    (X : V → D) (W gradVal : ℕ → V → E) (Z : ℕ → V → V → E) :
    dflInterObs G honest tMax X W gradVal Z =
      (fun j : {j : V // j ∉ honest} => X j.1,
        fun e : {e : G.Dart // e ∈ corruptEdges G honest} => Z 0 e.1.fst e.1.snd,
        fun (t : Fin (tMax + 1)) j => W t j,
        fun (t : Fin (tMax + 1)) (j : {j : V // j ∉ honest}) => gradVal t j.1,
        fun e : {e : G.Dart // e ∈ honestEdges G honest} =>
          Z 0 e.1.fst e.1.snd - Z 0 e.1.snd e.1.fst,
        fun (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) => gradVal t j.1 +
          ∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k • Z 0 j.1 k) := by rfl

/-- Lower-bound DFL observation map (`eq.miLower`). -/
def dflLowerObs {V D E : Type*} [DecidableEq V] (G : SimpleGraph V) (honest : Finset V)
    (tMax : ℕ) [AddCommGroup E] (X : V → D) (W gradVal : ℕ → V → E) :
    ({j : V // j ∉ honest} → D) × (Fin (tMax + 1) → V → E) ×
      (Fin (tMax + 1) → {j : V // j ∉ honest} → E) ×
      (Fin tMax → {j : V // j ∈ honest} → E) × (Fin (tMax + 1) → HonestComponent G honest → E) :=
  (fun j => X j.1, fun t j => W t j, fun t j => gradVal t j.1,
    fun t j => gradVal (t.1 + 1) j.1 - gradVal t.1 j.1,
    fun t C => ∑ j ∈ honestComponentNodes G honest C, gradVal t j)

/-- Definition of `dflLowerObs`. -/
theorem dflLowerObs_def {V D E : Type*} [DecidableEq V] (G : SimpleGraph V) (honest : Finset V)
    (tMax : ℕ) [AddCommGroup E] (X : V → D) (W gradVal : ℕ → V → E) :
    dflLowerObs G honest tMax X W gradVal =
      (fun j : {j : V // j ∉ honest} => X j.1, fun (t : Fin (tMax + 1)) j => W t j,
        fun (t : Fin (tMax + 1)) (j : {j : V // j ∉ honest}) => gradVal t j.1,
        fun (t : Fin tMax) (j : {j : V // j ∈ honest}) =>
          gradVal (t.1 + 1) j.1 - gradVal t.1 j.1,
        fun (t : Fin (tMax + 1)) (C : HonestComponent G honest) =>
          ∑ j ∈ honestComponentNodes G honest C, gradVal t j) := by rfl

end DflInterAndLowerObs

section Measurability

variable {V D E Ω : Type*} [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace Ω]

/-- Measurability of `cflObs` on the trajectory product space. -/
theorem measurable_cflObs (honest : Finset V) (tMax : ℕ) :
    Measurable fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) =>
      cflObs honest tMax p.1 p.2.1 p.2.2 := by
  simp_rw [cflObs_def]
  refine Measurable.prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply j.1).comp measurable_fst) ?_
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun j =>
    (measurable_pi_apply j).comp
      ((measurable_pi_apply (t : ℕ)).comp (measurable_fst.comp measurable_snd))) ?_
  exact Measurable.of_eval fun t => Measurable.of_eval fun j => (measurable_pi_apply j).comp
    ((measurable_pi_apply (t : ℕ)).comp (measurable_snd.comp measurable_snd))

/-- Composition measurability for `cflObs` on random trajectories. -/
theorem Measurable.cflObs {honest : Finset V} {tMax : ℕ}
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) :
    Measurable fun ω => cflObs honest tMax (X ω) (W ω) (gradVal ω) :=
  (measurable_cflObs honest tMax).comp (hX.prodMk (hW.prodMk hg))

/-- Measurability of `dflObs` on the trajectory product space. -/
theorem measurable_dflObs [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [Sub E] [MeasurableSub₂ E] :
    Measurable fun p : (V → D) × (ℕ → V → E) × (ℕ → V → V → E) =>
      dflObs G honest tMax p.1 p.2.1 p.2.2 := by
  simp_rw [dflObs_def, deltaZ_apply]
  have hZ : ∀ s (a b : V), Measurable
      (fun p : (V → D) × (ℕ → V → E) × (ℕ → V → V → E) => p.2.2 s a b) :=
    fun s a b => (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)))
  refine Measurable.prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply j.1).comp measurable_fst) ?_
  refine Measurable.prodMk (Measurable.of_eval fun e => hZ 0 e.1.fst e.1.snd) ?_
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun e =>
    (hZ (t.1 + 1) e.fst e.snd).sub (hZ t.1 e.fst e.snd)) ?_
  exact Measurable.of_eval fun j => (measurable_pi_apply j.1).comp
    ((measurable_pi_apply tMax).comp (measurable_fst.comp measurable_snd))

/-- Composition measurability for `dflObs` on random trajectories. -/
theorem Measurable.dflObs [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {honest : Finset V} {tMax : ℕ} [Sub E] [MeasurableSub₂ E]
    {X : Ω → V → D} {W : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (hX : Measurable X) (hW : Measurable W) (hZ : Measurable Z) :
    Measurable fun ω => dflObs G honest tMax (X ω) (W ω) (Z ω) :=
  (measurable_dflObs G honest tMax).comp (hX.prodMk (hW.prodMk hZ))

/-- Measurability of `dflInterObs` on the trajectory product space. -/
theorem measurable_dflInterObs [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E] :
    Measurable fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) × (ℕ → V → V → E) =>
      dflInterObs G honest tMax p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp_rw [dflInterObs_def]
  have hZ0 : ∀ a b : V, Measurable
      (fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) × (ℕ → V → V → E) => p.2.2.2 0 a b) :=
    fun a b => (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      ((measurable_pi_apply 0).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hG : ∀ t (j : V), Measurable
      (fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) × (ℕ → V → V → E) => p.2.2.1 t j) :=
    fun t j => (measurable_pi_apply j).comp ((measurable_pi_apply t).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  refine Measurable.prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply j.1).comp measurable_fst) ?_
  refine Measurable.prodMk (Measurable.of_eval fun e => hZ0 e.1.fst e.1.snd) ?_
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply (t : ℕ)).comp
      (measurable_fst.comp measurable_snd))) ?_
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun j =>
    hG t j.1) ?_
  refine Measurable.prodMk (Measurable.of_eval fun e =>
    (hZ0 e.1.fst e.1.snd).sub (hZ0 e.1.snd e.1.fst)) ?_
  exact Measurable.of_eval fun t => Measurable.of_eval fun j =>
    (hG t j.1).add (Finset.measurable_sum _ fun k _ => (hZ0 j.1 k).const_smul _)

/-- Composition measurability for `dflInterObs` on random trajectories. -/
theorem Measurable.dflInterObs [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {honest : Finset V} {tMax : ℕ} [AddCommGroup E] [Module ℝ E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z) :
    Measurable fun ω => dflInterObs G honest tMax (X ω) (W ω) (gradVal ω) (Z ω) :=
  (measurable_dflInterObs G honest tMax).comp (hX.prodMk (hW.prodMk (hg.prodMk hZ)))

/-- Measurability of `dflLowerObs` on the trajectory product space. -/
theorem measurable_dflLowerObs [DecidableEq V] (G : SimpleGraph V) (honest : Finset V)
    (tMax : ℕ) [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableSub₂ E] :
    Measurable fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) =>
      dflLowerObs G honest tMax p.1 p.2.1 p.2.2 := by
  simp_rw [dflLowerObs_def]
  have hG : ∀ t (j : V), Measurable
      (fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) => p.2.2 t j) :=
    fun t j => (measurable_pi_apply j).comp ((measurable_pi_apply t).comp
      (measurable_snd.comp measurable_snd))
  refine Measurable.prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply j.1).comp measurable_fst) ?_
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply (t : ℕ)).comp
      (measurable_fst.comp measurable_snd))) ?_
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun j =>
    hG t j.1) ?_
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun j =>
    (hG (t.1 + 1) j.1).sub (hG t.1 j.1)) ?_
  exact Measurable.of_eval fun t => Measurable.of_eval fun C =>
    Finset.measurable_sum _ fun j _ => hG t j

/-- Composition measurability for `dflLowerObs` on random trajectories. -/
theorem Measurable.dflLowerObs [DecidableEq V] {G : SimpleGraph V} {honest : Finset V}
    {tMax : ℕ} [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) :
    Measurable fun ω => dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω) :=
  (measurable_dflLowerObs G honest tMax).comp (hX.prodMk (hW.prodMk hg))

end Measurability

section ThreeNodeWitness

private lemma path3_nb0 : (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by
  ext x; fin_cases x <;> simp [SimpleGraph.pathGraph_adj]

private lemma path3_nb1 : (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by
  ext x; fin_cases x <;> simp [SimpleGraph.pathGraph_adj]

private lemma path3_nb2 : (SimpleGraph.pathGraph 3).neighborFinset 2 = {1} := by
  ext x; fin_cases x <;> simp [SimpleGraph.pathGraph_adj]

private lemma path3_deg0 : (SimpleGraph.pathGraph 3).degree 0 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, path3_nb0, Finset.card_singleton]

private lemma path3_deg1 : (SimpleGraph.pathGraph 3).degree 1 = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, path3_nb1]; decide

private lemma path3_deg2 : (SimpleGraph.pathGraph 3).degree 2 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, path3_nb2, Finset.card_singleton]

/-- Concrete 3-node path non-vacuity witness on `0 - 1 - 2` (`honest = {0, 1}`, `corrupt = {2}`,
`u = 1`) jointly satisfying consensus, FedAvg, DFL local minimization, DFL stationarity, DFL
auxiliary updates, and non-degenerate honest/corrupt partitions and observations. -/
theorem threeNode_path_nonvacuous (μ : ℝ) :
    ∃ (X : Fin 3 → ℝ) (cost : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (grad : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (w : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1))
      (z : ℕ → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 1)),
      let G := SimpleGraph.pathGraph 3; let honest : Finset (Fin 3) := {0, 1}
      G.IsTree ∧ (∀ i, w 0 i ≠ 0) ∧ (∀ t, IsConsensusConstraints G (w t)) ∧
        IsCflFedAvg μ grad w ∧ IsDflLocalMin G 1 cost w z ∧ IsDflStationary G 1 grad w z ∧
        IsDflAuxUpdate G 1 1 w z ∧ honestNeighbors G honest 1 = {0} ∧
        corruptNeighbors G honest 1 = {2} ∧ (0 : Fin 3) ∈ honestComponentNodes G honest
          ((honestSubgraph G honest).connectedComponentMk ⟨0, by simp [honest]⟩) ∧
        (dflObs G honest 1 X w z).2.2.2 ⟨2, by simp [honest]⟩ = w 1 2 := by
  let X : Fin 3 → ℝ := ![2, 1, 0]
  let cost : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i v => (1 / 2 : ℝ) * (v 0 - X i) ^ 2
  let grad : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i v => WithLp.toLp 2 fun _ => v 0 - X i
  let w : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ _ => WithLp.toLp 2 fun _ => 1
  let z : ℕ → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    fun _ j i => WithLp.toLp 2 fun _ => if (j = 1 ∧ i = 0) ∨ (j = 2 ∧ i = 1) then 2 else 0
  refine ⟨X, cost, grad, w, z, SimpleGraph.isTree_pathGraph.mpr (by decide), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, rfl⟩
  · intro i h0; have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) h0; simp [w] at h1
  · intro t; rw [isConsensusConstraints_iff]; intro i j _; rfl
  · rw [isCflFedAvg_def]; intro t i; ext k; fin_cases k
    have hsum : (∑ j : Fin 3, grad j (w t j)) 0 = 0 := by
      simp [Fin.sum_univ_three, grad, w, X]; norm_num
    simp [w, hsum]
  · rw [isDflLocalMin_def]; intro t i v; have h02 : (0 : Fin 3) ≠ 2 := by decide
    fin_cases i
    · rw [dflLocalObj_apply, dflLocalObj_apply, show (⟨0, _⟩ : Fin 3) = 0 from rfl,
        path3_nb0, path3_deg0]
      simp only [cost, w, X, z, Finset.sum_singleton, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one]
      norm_num [edgeSign_def]; nlinarith [sq_nonneg (v 0 - 1)]
    · rw [dflLocalObj_apply, dflLocalObj_apply, show (⟨1, _⟩ : Fin 3) = 1 from rfl,
        path3_nb1, path3_deg1]
      simp only [cost, w, X, z, Finset.sum_pair h02, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one]
      norm_num [edgeSign_def]; nlinarith [sq_nonneg (v 0 - 1)]
    · rw [dflLocalObj_apply, dflLocalObj_apply, show (⟨2, _⟩ : Fin 3) = 2 from rfl,
        path3_nb2, path3_deg2]
      simp only [cost, w, X, z, Finset.sum_singleton, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one]
      norm_num [edgeSign_def]; nlinarith [sq_nonneg (v 0 - 1)]
  · rw [isDflStationary_def]; intro t i; ext k; fin_cases k
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    fin_cases i
    · rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, path3_nb0, path3_deg0]
      simp [grad, w, X, z, edgeSign_def]; norm_num
    · rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, path3_nb1, path3_deg1]
      simp [grad, w, X, z, Finset.sum_pair h02, edgeSign_def]
    · rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, path3_nb2, path3_deg2]
      simp [grad, w, X, z, edgeSign_def]; norm_num
  · rw [isDflAuxUpdate_def]; intro t i j hadj
    fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj] at hadj <;>
      · ext k; fin_cases k; simp [z, w, edgeSign_def]
  · ext x; fin_cases x <;> simp [SimpleGraph.pathGraph_adj]
  · ext x; fin_cases x <;> simp [SimpleGraph.pathGraph_adj]
  · simp

end ThreeNodeWitness

end AdversarialObservations

end Papers.arxiv_2407_09324
