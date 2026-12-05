/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeming Xu, Ziyuan Guo, Kaihong Lu, Huanshui
   Zhang, "Distributed Optimization Algorithm with Superlinear Convergence Rate",
   arXiv:2409.12392, https://arxiv.org/abs/2409.12392, DOI:
   https://doi.org/10.1007/s11432-025-4848-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Penalty Formulation, Decentralised Gradient Descent, and Optimal Control Reformulation

This module formalizes Sections I and II of Xu–Guo–Lu–Zhang (`arxiv-2409.12392`), casting a
multi-agent consensus optimization problem over an undirected graph into a smooth quadratic-penalty
problem on the Hilbert product space `PiLp 2` and then into a discrete-time optimal control problem:

1. **Consensus network weights (`IsConsensusWeight`)**: symmetric doubly stochastic
   weight matrices with positive diagonal and off-diagonal support matching `G.neighborSet i`,
   supplying localized neighbor-set summation and the diagonal balance identity.
2. **Multi-agent spaces, block Hessian, mixing operator, and penalty objective (`Optimization`)**:
   `consensusObj`, `MultiAgentSpace`, `networkHess`, `consensusMix`, and `penaltyObj`, together with
   exact first-order (`gradient`) and second-order (`TauCeti.hessianOperator`) Fréchet calculus.
3. **Decentralised gradient descent (`Optimization.dgdStep`)**: equivalence between penalty gradient
   descent and the distributed neighbor-averaging update.
4. **Optimal control reformulation (`Optimization.ocpState`, `Optimization.ocpCost`)**:
   additive-input state rollout on `Dynamics.stateRollout`, finite-horizon objective,
   recovery of decentralised gradient descent under proportional feedback, and tail splitting.

## Main declarations

* `IsConsensusWeight`, `isConsensusWeight_iff`,
  `IsConsensusWeight.sum_insert_neighborFinset_smul`,
  `IsConsensusWeight.diag_eq_one_sub_sum_neighborFinset`.
* `Optimization.consensusObj`, `Optimization.MultiAgentSpace`, `Optimization.networkCost_const`,
  `Optimization.networkHess`, `Optimization.isSelfAdjoint_networkHess`,
  `Optimization.consensusMix`, `Optimization.isSelfAdjoint_consensusMix`,
  `Optimization.penaltyObj`, `Optimization.penaltyObj_const_of_mem_doublyStochastic`.
* `Optimization.gradient_networkCost`, `Optimization.hessianOperator_networkCost`,
  `Optimization.hasGradientAt_penaltyObj`, `Optimization.gradient_penaltyObj`,
  `Optimization.hessianOperator_penaltyObj`.
* `Optimization.dgdStep`, `Optimization.dgdStep_eq_consensusMix_sub`,
  `Optimization.dgdStep_apply_of_isConsensusWeight`.
* `Optimization.ocpState`, `Optimization.ocpState_eq_add_sum_range`,
  `Optimization.ocpState_dgd_control`, `Optimization.ocpCost`,
  `Optimization.ocpCost_split_at`, `Optimization.ocpCost_tail_eq`.

## Source correspondence

From `Superlinear_optimization_based_on_optimal_control.tex`:
* Equation `\label{original problem}` (lines 83–87): `Optimization.consensusObj`.
* Section `\label{s2}` network model (lines 116–119): `IsConsensusWeight`.
* Equation `\label{P2}` (lines 123–126): `Optimization.MultiAgentSpace`,
  `Optimization.networkCost`, `Optimization.consensusMix`, `Optimization.penaltyObj`.
* Equations `\label{GD}` and `\label{traditionl method}` (lines 127–133): `Optimization.dgdStep`,
  `Optimization.dgdStep_eq_consensusMix_sub`, `Optimization.dgdStep_apply_of_isConsensusWeight`.
* Equations `\label{ztfc}`, and Remark 1 (lines 149–178): `Optimization.ocpState`,
  `Optimization.ocpState_dgd_control`, `Optimization.ocpCost`, `Optimization.ocpCost_split_at`,
  `Optimization.ocpCost_tail_eq`.

## Formalization Notes

Two localized textual inaccuracies in Sections I–II of the source are corrected here:
1. Line 118 states "$w_{ij} = 0$ if and only if $j \notin \mathcal{N}_i$, and
   $w_{ii} = 1 - \sum_{j \in \mathcal{N}_i} w_{ij} > 0$". In a simple graph
   $i \notin \mathcal{N}_i$, so the zero-entry equivalence only holds off the diagonal ($j \ne i$);
   `IsConsensusWeight` explicitly guards `j ≠ i` in `offDiag_eq_zero_iff`.
2. Equation `\label{traditionl method}` (line 132) prints the gradient term inside the neighbor sum
   at $x_k^j$ rather than at $x_k^i$: `dgdStep_apply_of_isConsensusWeight` records the true
   componentwise formula `(∑ j ∈ insert i (G.neighborFinset i), W i j • x j) - lam • ∇ f_i (x i)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_12392

open PaperLib PaperLib.Optimization.FirstOrder

open Finset Matrix
open scoped InnerProductSpace

/-! ### Section II: Network Weight Matrices on Simple Graphs -/


/-- A symmetric, doubly stochastic weight matrix `W` on `Fin n` is compatible with a simple graph
`G` when every diagonal weight is strictly positive and, off the diagonal (`j ≠ i`), `W i j = 0`
if and only if `j ∉ G.neighborSet i`. -/
def IsConsensusWeight {n : ℕ} (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin n) ∧ (∀ i, 0 < W i i) ∧
    ∀ i j, j ≠ i → (W i j = 0 ↔ j ∉ G.neighborSet i)

/-- Definitional expansion of `IsConsensusWeight`. -/
theorem isConsensusWeight_def {n : ℕ} (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) :
    IsConsensusWeight G W =
      (W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin n) ∧ (∀ i, 0 < W i i) ∧
        ∀ i j, j ≠ i → (W i j = 0 ↔ j ∉ G.neighborSet i)) :=
  rfl

/-- Characterization of `IsConsensusWeight`. -/
@[simp, grind =]
theorem isConsensusWeight_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} :
    IsConsensusWeight G W ↔
      W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin n) ∧ (∀ i, 0 < W i i) ∧
        ∀ i j, j ≠ i → (W i j = 0 ↔ j ∉ G.neighborSet i) :=
  Iff.rfl

namespace IsConsensusWeight

variable {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}

/-- Symmetry of a consensus weight matrix. -/
theorem isSymm (h : IsConsensusWeight G W) : W.IsSymm := h.1

/-- Double stochasticity of a consensus weight matrix. -/
theorem mem_doublyStochastic (h : IsConsensusWeight G W) :
    W ∈ doublyStochastic ℝ (Fin n) := h.2.1

/-- Positivity of diagonal entries of a consensus weight matrix. -/
theorem diag_pos (h : IsConsensusWeight G W) (i : Fin n) : 0 < W i i := h.2.2.1 i

/-- Off-diagonal sparsity pattern of a consensus weight matrix. -/
theorem offDiag_eq_zero_iff (h : IsConsensusWeight G W) {i j : Fin n} (hij : j ≠ i) :
    W i j = 0 ↔ j ∉ G.neighborSet i :=
  h.2.2.2 i j hij

/-- Entrywise nonnegativity of a consensus weight matrix. -/
theorem nonneg (h : IsConsensusWeight G W) (i j : Fin n) : 0 ≤ W i j :=
  nonneg_of_mem_doublyStochastic h.mem_doublyStochastic

/-- Entrywise unit upper bound for a consensus weight matrix. -/
theorem le_one (h : IsConsensusWeight G W) (i j : Fin n) : W i j ≤ 1 :=
  le_one_of_mem_doublyStochastic h.mem_doublyStochastic

/-- Non-neighbors other than `i` carry zero weight in row `i`. -/
theorem eq_zero_of_notMem_insert_neighborFinset (h : IsConsensusWeight G W) {i j : Fin n}
    [Fintype (G.neighborSet i)] (hj : j ∉ insert i (G.neighborFinset i)) : W i j = 0 := by
  have hne : j ≠ i := fun heq ↦ by subst heq; exact hj (Finset.mem_insert_self _ _)
  have hnot : j ∉ G.neighborSet i := by
    intro hmem
    exact hj (Finset.mem_insert_of_mem ((G.mem_neighborFinset i j).mpr hmem))
  exact (h.offDiag_eq_zero_iff hne).mpr hnot

/-- Weighted row combination over the closed neighborhood `insert i (G.neighborFinset i)` equals
the full sum over all agents. -/
theorem sum_insert_neighborFinset_smul (h : IsConsensusWeight G W) (i : Fin n)
    [Fintype (G.neighborSet i)] {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (x : Fin n → M) :
    ∑ j ∈ insert i (G.neighborFinset i), W i j • x j = ∑ j : Fin n, W i j • x j := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [h.eq_zero_of_notMem_insert_neighborFinset hj, zero_smul]

/-- Diagonal weight balance `W i i = 1 - ∑ j ∈ G.neighborFinset i, W i j`. -/
theorem diag_eq_one_sub_sum_neighborFinset (h : IsConsensusWeight G W) (i : Fin n)
    [Fintype (G.neighborSet i)] :
    W i i = 1 - ∑ j ∈ G.neighborFinset i, W i j := by
  have hrow : ∑ j : Fin n, W i j = 1 :=
    sum_row_of_mem_doublyStochastic h.mem_doublyStochastic i
  have hsub : ∑ j ∈ insert i (G.neighborFinset i), W i j = ∑ j : Fin n, W i j := by
    simpa [smul_eq_mul, mul_one] using h.sum_insert_neighborFinset_smul i (fun _ ↦ (1 : ℝ))
  have hi : i ∉ G.neighborFinset i := (G.mem_neighborFinset i i).not.mpr (G.loopless.irrefl i)
  rw [Finset.sum_insert hi, hrow] at hsub
  linarith

end IsConsensusWeight


/-! ### Sections I & II: Consensus Objective, Penalty Function, Calculus, DGD, and OCP -/

namespace Optimization

section CarriersAndObjectives

/-- Global consensus optimization objective `y ↦ ∑ i, f i y` on `EuclideanSpace ℝ (Fin p)`. -/
def consensusObj {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin n, f i y

/-- Curried definitional formula for `Optimization.consensusObj`. -/
theorem consensusObj_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) :
    consensusObj f = fun y ↦ ∑ i : Fin n, f i y :=
  rfl

/-- Evaluation of `Optimization.consensusObj`. -/
@[simp, grind =]
theorem consensusObj_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    consensusObj f y = ∑ i : Fin n, f i y :=
  rfl

/-- Joint multi-agent Euclidean space `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p))`
modeling `(x^1, …, x^n) ∈ ℝ^{np}` with the canonical `ℓ²` inner product. -/
abbrev MultiAgentSpace (n p : ℕ) : Type :=
  PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p))

/-- Separable network cost `x ↦ ∑ i, f i (x i)` on `MultiAgentSpace n p`. -/
def networkCost {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : MultiAgentSpace n p) : ℝ :=
  ∑ i : Fin n, f i (x i)

/-- Definitional formula for `Optimization.networkCost`. -/
theorem networkCost_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : MultiAgentSpace n p) :
    networkCost f x = ∑ i : Fin n, f i (x i) :=
  rfl

/-- Block-diagonal network gradient map `x ↦ WithLp.toLp 2 (fun i ↦ g i (x i))` on
`MultiAgentSpace n p`. -/
def networkGrad {n p : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : MultiAgentSpace n p) : MultiAgentSpace n p :=
  WithLp.toLp 2 fun i ↦ g i (x i)

/-- Coordinate evaluation of `Optimization.networkGrad`. -/
@[simp, grind =]
theorem networkGrad_apply {n p : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : MultiAgentSpace n p) (i : Fin n) :
    networkGrad g x i = g i (x i) :=
  rfl

/-- Evaluating `Optimization.networkCost` on a consensus vector recovers
`Optimization.consensusObj`. -/
theorem networkCost_const {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    networkCost f (WithLp.toLp 2 fun _ : Fin n ↦ y) = consensusObj f y := by
  simp [networkCost_def, consensusObj_apply]

/-- Block-diagonal Hessian operator `∇² h(x)` on `MultiAgentSpace n p`, acting in block `i` by
`TauCeti.hessianOperator (f i) (x i)`. -/
def networkHess {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : MultiAgentSpace n p) : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      (TauCeti.hessianOperator (f i) (x i)).comp
        (PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) i))

/-- Definitional formula for `Optimization.networkHess`. -/
theorem networkHess_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : MultiAgentSpace n p) :
    networkHess f x =
      (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          (TauCeti.hessianOperator (f i) (x i)).comp
            (PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) i)) :=
  rfl

/-- Coordinate block evaluation of `Optimization.networkHess`. -/
@[simp, grind =]
theorem networkHess_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x v : MultiAgentSpace n p) (i : Fin n) :
    networkHess f x v i = TauCeti.hessianOperator (f i) (x i) (v i) :=
  rfl

/-- Inner product of `Optimization.networkHess f x v` with `w`. -/
theorem inner_networkHess_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x v w : MultiAgentSpace n p) :
    ⟪networkHess f x v, w⟫_ℝ =
      ∑ i : Fin n, ⟪TauCeti.hessianOperator (f i) (x i) (v i), w i⟫_ℝ := by
  simp [PiLp.inner_apply]

/-- `Optimization.networkHess f x` is self-adjoint when each local cost `f i` is `C²` at `x i`. -/
theorem isSelfAdjoint_networkHess {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {x : MultiAgentSpace n p} (hf : ∀ i, ContDiffAt ℝ 2 (f i) (x i)) :
    IsSelfAdjoint (networkHess f x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪networkHess f x v, w⟫_ℝ = ⟪v, networkHess f x w⟫_ℝ
  rw [inner_networkHess_apply, real_inner_comm, inner_networkHess_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (real_inner_comm _ _).trans
    ((hf i).isSelfAdjoint_hessianOperator.isSymmetric (w i) (v i)).symm

/-- Kronecker consensus mixing operator `Z = W ⊗ I_p` on `MultiAgentSpace n p`. -/
def consensusMix {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin n, W i j • PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) j)

/-- Definitional formula for `Optimization.consensusMix`. -/
theorem consensusMix_def {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    consensusMix (p := p) W =
      (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          ∑ j : Fin n, W i j • PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) j) :=
  rfl

/-- Componentwise evaluation of `Optimization.consensusMix`. -/
@[simp, grind =]
theorem consensusMix_apply {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : MultiAgentSpace n p) (i : Fin n) :
    consensusMix W x i = ∑ j : Fin n, W i j • x j := by
  simp [consensusMix_def]

/-- Under `IsConsensusWeight G W`, agent `i`'s mixed state uses only its closed neighborhood
`insert i (G.neighborFinset i)`. -/
theorem consensusMix_apply_of_isConsensusWeight {n p : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (h : IsConsensusWeight G W) (x : MultiAgentSpace n p)
    (i : Fin n) [Fintype (G.neighborSet i)] :
    consensusMix W x i = ∑ j ∈ insert i (G.neighborFinset i), W i j • x j := by
  rw [consensusMix_apply, h.sum_insert_neighborFinset_smul]

/-- Doubly stochastic mixing fixes consensus vectors `WithLp.toLp 2 fun _ ↦ y`. -/
theorem consensusMix_const_of_mem_doublyStochastic {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    consensusMix W (WithLp.toLp 2 fun _ : Fin n ↦ y) = WithLp.toLp 2 fun _ : Fin n ↦ y := by
  refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
  change consensusMix W (WithLp.toLp 2 fun _ : Fin n ↦ y) i = y
  rw [consensusMix_apply]
  simp [← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i]

/-- Expansion of the inner product `⟪consensusMix W x, y⟫_ℝ`. -/
theorem inner_consensusMix_left {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x y : MultiAgentSpace n p) :
    ⟪consensusMix W x, y⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, W i j * ⟪x j, y i⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [consensusMix_apply, sum_inner]
  simp [real_inner_smul_left]

/-- `Optimization.consensusMix W` is self-adjoint when `W` is symmetric. -/
theorem isSelfAdjoint_consensusMix {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) : IsSelfAdjoint (consensusMix (p := p) W) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪consensusMix W x, y⟫_ℝ = ⟪x, consensusMix W y⟫_ℝ
  rw [inner_consensusMix_left, real_inner_comm, inner_consensusMix_left, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hW.apply i j, real_inner_comm]

/-- Distributed penalty objective
`F(x) = ∑ i, f i (x i) + (1 / (2 * lam)) * ⟪(1 - consensusMix W) x, x⟫_ℝ`. -/
def penaltyObj {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : MultiAgentSpace n p) : ℝ :=
  networkCost f x + (1 / (2 * lam)) * ⟪(1 - consensusMix W) x, x⟫_ℝ

/-- Definitional formula for `Optimization.penaltyObj`. -/
theorem penaltyObj_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : MultiAgentSpace n p) :
    penaltyObj f W lam x = networkCost f x + (1 / (2 * lam)) * ⟪(1 - consensusMix W) x, x⟫_ℝ :=
  rfl

/-- On consensus vectors, `Optimization.penaltyObj` agrees with `Optimization.consensusObj`
whenever `W` is doubly stochastic. -/
@[simp]
theorem penaltyObj_const_of_mem_doublyStochastic {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (lam : ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    penaltyObj f W lam (WithLp.toLp 2 fun _ : Fin n ↦ y) = consensusObj f y := by
  rw [penaltyObj_def, FunLike.coe_sub, Pi.sub_apply, one_apply_eq_self,
    consensusMix_const_of_mem_doublyStochastic hW, sub_self, inner_zero_left, mul_zero,
    add_zero, networkCost_const]

end CarriersAndObjectives

section Calculus

private lemma hasFDerivAt_networkCost_grad {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : MultiAgentSpace n p}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    HasFDerivAt (networkCost f)
      (innerSL ℝ (networkGrad (fun i ↦ gradient (f i)) x)) x := by
  have hterm : ∀ i : Fin n, HasFDerivAt (fun z : MultiAgentSpace n p ↦ f i (z i))
      ((innerSL ℝ (gradient (f i) (x i))).comp
        (PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) i)) x := fun i ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i).hasGradientAt).comp x
      (PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) i).hasFDerivAt
  have hsum_raw := HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hterm i
  have hsum : HasFDerivAt (networkCost f)
      (∑ i : Fin n, (innerSL ℝ (gradient (f i) (x i))).comp
        (PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) i)) x := by
    convert hsum_raw using 1
    ext z
    rw [networkCost_def]
  have hclm : (∑ i : Fin n, (innerSL ℝ (gradient (f i) (x i))).comp
      (PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) i)) =
      innerSL ℝ (networkGrad (fun i ↦ gradient (f i)) x) := by
    ext v
    simp [PiLp.inner_apply, PiLp.proj_apply]
  rwa [hclm] at hsum

private lemma hasFDerivAt_networkGrad_gradient {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : MultiAgentSpace n p) :
    HasFDerivAt (networkGrad (fun i ↦ gradient (f i))) (networkHess f x) x := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun z : MultiAgentSpace n p ↦ gradient (f i) (z i))
      ((TauCeti.hessianOperator (f i) (x i)).comp
        (PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) i)) x := fun i ↦
    ((hf i).contDiffAt.hasFDerivAt_gradient).comp x
      (PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) i).hasFDerivAt
  have hpi := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr hcoord)
  refine (hpi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
    WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl)).congr_fderiv ?_
  ext v i
  rfl

private lemma hasFDerivAt_quadPenalty {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam : ℝ) (x : MultiAgentSpace n p) :
    HasFDerivAt (fun z : MultiAgentSpace n p ↦ (1 / (2 * lam)) * ⟪(1 - consensusMix W) z, z⟫_ℝ)
      (innerSL ℝ (lam⁻¹ • (1 - consensusMix W) x)) x := by
  let Q : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p := 1 - consensusMix W
  have hinner := (Q.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)
  have hmul := hinner.const_mul (1 / (2 * lam))
  refine hmul.congr_fderiv ?_
  ext v
  have hsym : ⟪Q v, x⟫_ℝ = ⟪Q x, v⟫_ℝ := by
    have hZ : ⟪consensusMix W v, x⟫_ℝ = ⟪v, consensusMix W x⟫_ℝ :=
      (isSelfAdjoint_consensusMix hW).isSymmetric v x
    simp only [Q, FunLike.coe_sub, Pi.sub_apply, one_apply_eq_self, inner_sub_left, hZ]
    rw [real_inner_comm v x, real_inner_comm v (consensusMix W x)]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply,
    smul_eq_mul, real_inner_smul_left]
  rw [hsym, ← two_mul, one_div, _root_.mul_inv_rev]
  ring

/-- `Optimization.networkCost f` is Fréchet differentiable at `x` if each `f i` is differentiable
at `x i`. -/
theorem differentiableAt_networkCost {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {x : MultiAgentSpace n p} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    DifferentiableAt ℝ (networkCost f) x :=
  (hasFDerivAt_networkCost_grad hf).differentiableAt

/-- `Optimization.networkCost f` is globally Fréchet differentiable if each `f i` is. -/
theorem differentiable_networkCost {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) :
    Differentiable ℝ (networkCost f) :=
  fun x ↦ differentiableAt_networkCost fun i ↦ hf i (x i)

/-- `Optimization.networkCost f` is `C^k` if each `f i` is `C^k`. -/
theorem contDiff_networkCost {n p : ℕ} {k : WithTop ℕ∞}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (hf : ∀ i, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (networkCost f) := by
  have heq : networkCost f = fun z : MultiAgentSpace n p ↦ ∑ i : Fin n, f i (z i) :=
    funext fun z ↦ networkCost_def f z
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    (hf i).comp ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)) i).contDiff)

/-- Gradient of `Optimization.networkCost f` at `x` under pointwise differentiability. -/
theorem gradient_networkCost {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {x : MultiAgentSpace n p} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    gradient (networkCost f) x = networkGrad (fun i ↦ gradient (f i)) x :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_networkCost_grad hf)).gradient

/-- Coordinate evaluation of `gradient (networkCost f) x`. -/
theorem gradient_networkCost_apply {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {x : MultiAgentSpace n p} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) (i : Fin n) :
    gradient (networkCost f) x i = gradient (f i) (x i) := by
  rw [gradient_networkCost hf, networkGrad_apply]

/-- The Hessian operator of `Optimization.networkCost f` equals `Optimization.networkHess f` when
each `f i` is `C²`. -/
theorem hessianOperator_networkCost {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : MultiAgentSpace n p) :
    TauCeti.hessianOperator (networkCost f) x = networkHess f x := by
  have hdiff : ∀ i z, DifferentiableAt ℝ (f i) z :=
    fun i z ↦ (hf i).differentiable (by norm_num) z
  have hgrad : gradient (networkCost f) = networkGrad (fun i ↦ gradient (f i)) :=
    funext fun z ↦ gradient_networkCost fun i ↦ hdiff i (z i)
  rw [← TauCeti.fderiv_gradient, hgrad]
  exact (hasFDerivAt_networkGrad_gradient hf x).fderiv

/-- Coordinate evaluation of `TauCeti.hessianOperator (networkCost f) x`. -/
theorem hessianOperator_networkCost_apply {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i))
    (x v : MultiAgentSpace n p) (i : Fin n) :
    TauCeti.hessianOperator (networkCost f) x v i =
      TauCeti.hessianOperator (f i) (x i) (v i) := by
  rw [hessianOperator_networkCost hf x, networkHess_apply]

/-- Gradient of `Optimization.penaltyObj` when `W` is symmetric and each `f i` is differentiable
at `x i`. -/
theorem hasGradientAt_penaltyObj {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam : ℝ) {x : MultiAgentSpace n p}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    HasGradientAt (penaltyObj f W lam)
      (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have heq : penaltyObj f W lam =
      fun z ↦ networkCost f z + (1 / (2 * lam)) * ⟪(1 - consensusMix W) z, z⟫_ℝ :=
    funext fun z ↦ penaltyObj_def f W lam z
  rw [heq]
  refine ((hasFDerivAt_networkCost_grad hf).add (hasFDerivAt_quadPenalty hW lam x)).congr_fderiv ?_
  ext v
  simp

/-- `Optimization.penaltyObj f W lam` is Fréchet differentiable at `x` when each `f i` is
differentiable at `x i`. -/
theorem differentiableAt_penaltyObj {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) {x : MultiAgentSpace n p}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    DifferentiableAt ℝ (penaltyObj f W lam) x := by
  have heq : penaltyObj f W lam =
      fun z ↦ networkCost f z + (1 / (2 * lam)) * ⟪(1 - consensusMix W) z, z⟫_ℝ :=
    funext fun z ↦ penaltyObj_def f W lam z
  rw [heq]
  exact (differentiableAt_networkCost hf).add
    ((((1 - consensusMix (p := p) W).differentiableAt (x := x)).inner ℝ
      (differentiableAt_id)).const_mul _)

/-- `Optimization.penaltyObj f W lam` is globally Fréchet differentiable when each `f i` is. -/
theorem differentiable_penaltyObj {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (hf : ∀ i, Differentiable ℝ (f i)) :
    Differentiable ℝ (penaltyObj f W lam) :=
  fun x ↦ differentiableAt_penaltyObj W lam fun i ↦ hf i (x i)

/-- `Optimization.penaltyObj f W lam` is `C^k` whenever each `f i` is `C^k`. -/
theorem contDiff_penaltyObj {n p : ℕ} {k : WithTop ℕ∞}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (hf : ∀ i, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (penaltyObj f W lam) := by
  have heq : penaltyObj f W lam =
      fun z ↦ networkCost f z + (1 / (2 * lam)) * ⟪(1 - consensusMix W) z, z⟫_ℝ :=
    funext fun z ↦ penaltyObj_def f W lam z
  rw [heq]
  exact (contDiff_networkCost hf).add
    (contDiff_const.mul ((1 - consensusMix (p := p) W).contDiff.inner ℝ contDiff_id))

/-- Gradient formula `∇ F(x) = ∇ h(x) + lam⁻¹ • (I - Z) x` for symmetric `W`. -/
theorem gradient_penaltyObj {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam : ℝ) {x : MultiAgentSpace n p}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    gradient (penaltyObj f W lam) x =
      networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x :=
  (hasGradientAt_penaltyObj hW lam hf).gradient

/-- Coordinatewise gradient formula for `Optimization.penaltyObj`. -/
theorem gradient_penaltyObj_apply {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam : ℝ) {x : MultiAgentSpace n p}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) (i : Fin n) :
    gradient (penaltyObj f W lam) x i =
      gradient (f i) (x i) + lam⁻¹ • (x i - ∑ j : Fin n, W i j • x j) := by
  rw [gradient_penaltyObj hW lam hf]
  simp

/-- Hessian operator formula `∇² F(x) = ∇² h(x) + lam⁻¹ • (I - Z)` for symmetric `W` and `C²`
local objectives. -/
theorem hessianOperator_penaltyObj {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (x : MultiAgentSpace n p) :
    TauCeti.hessianOperator (penaltyObj f W lam) x =
      networkHess f x + lam⁻¹ • (1 - consensusMix W) := by
  have hdiff : ∀ i z, DifferentiableAt ℝ (f i) z :=
    fun i z ↦ (hf i).differentiable (by norm_num) z
  have hgrad : gradient (penaltyObj f W lam) =
      fun z ↦ networkGrad (fun i ↦ gradient (f i)) z + lam⁻¹ • (1 - consensusMix W) z :=
    funext fun z ↦ gradient_penaltyObj hW lam fun i ↦ hdiff i (z i)
  rw [← TauCeti.fderiv_gradient, hgrad]
  have hD := (hasFDerivAt_networkGrad_gradient hf x).add
    (lam⁻¹ • (1 - consensusMix (p := p) W)).hasFDerivAt
  exact hD.fderiv

/-- Coordinate evaluation of `TauCeti.hessianOperator (penaltyObj f W lam) x`. -/
theorem hessianOperator_penaltyObj_apply {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (x v : MultiAgentSpace n p) (i : Fin n) :
    TauCeti.hessianOperator (penaltyObj f W lam) x v i =
      TauCeti.hessianOperator (f i) (x i) (v i) + lam⁻¹ • (v i - ∑ j : Fin n, W i j • v j) := by
  rw [hessianOperator_penaltyObj hW lam hf x]
  simp

end Calculus

section DecentralizedGradientDescent

/-- One step of gradient descent on the penalty objective `penaltyObj f W lam` with stepsize
`lam`: `x - lam • ∇ F(x)`. -/
def dgdStep {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : MultiAgentSpace n p) : MultiAgentSpace n p :=
  x - lam • gradient (penaltyObj f W lam) x

/-- Definitional formula for `Optimization.dgdStep`. -/
theorem dgdStep_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : MultiAgentSpace n p) :
    dgdStep f W lam x = x - lam • gradient (penaltyObj f W lam) x :=
  rfl

/-- For symmetric `W` and `lam ≠ 0`, `dgdStep` equals consensus mixing minus the scaled local
gradient vector `lam • networkGrad (fun i ↦ gradient (f i)) x`. -/
theorem dgdStep_eq_consensusMix_sub {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {x : MultiAgentSpace n p}
    (hW : W.IsSymm) (hlam : lam ≠ 0) (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    dgdStep f W lam x =
      consensusMix W x - lam • networkGrad (fun i ↦ gradient (f i)) x := by
  rw [dgdStep_def, gradient_penaltyObj hW lam hf, smul_add, smul_smul, mul_inv_cancel₀ hlam,
    one_smul, FunLike.coe_sub, Pi.sub_apply, one_apply_eq_self]
  abel

/-- Distributed componentwise implementation of `Optimization.dgdStep` along graph neighborhoods:
`dgdStep f W lam x i = (∑ j ∈ insert i (G.neighborFinset i), W i j • x j) - lam • ∇ f_i (x i)`. -/
theorem dgdStep_apply_of_isConsensusWeight {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {x : MultiAgentSpace n p}
    (hGW : IsConsensusWeight G W) (hlam : lam ≠ 0)
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) (i : Fin n) [Fintype (G.neighborSet i)] :
    dgdStep f W lam x i =
      (∑ j ∈ insert i (G.neighborFinset i), W i j • x j) - lam • gradient (f i) (x i) := by
  rw [dgdStep_eq_consensusMix_sub hGW.isSymm hlam hf, PiLp.sub_apply, PiLp.smul_apply,
    networkGrad_apply, consensusMix_apply_of_isConsensusWeight hGW]

end DecentralizedGradientDescent

section OptimalControlReformulation

/-- Discrete-time LTI state trajectory `x_{k+1} = x_k + u_k` starting from `x₀`, defined via
`Dynamics.stateRollout`. -/
abbrev ocpState {n p : ℕ} (x₀ : MultiAgentSpace n p) (u : ℕ → MultiAgentSpace n p) :
    ℕ → MultiAgentSpace n p :=
  Dynamics.stateRollout (fun _ x w ↦ x + w) x₀ u

/-- Closed-form sum representation `ocpState x₀ u k = x₀ + ∑ t ∈ Finset.range k, u t`. -/
theorem ocpState_eq_add_sum_range {n p : ℕ} (x₀ : MultiAgentSpace n p)
    (u : ℕ → MultiAgentSpace n p) (k : ℕ) :
    ocpState x₀ u k = x₀ + ∑ t ∈ Finset.range k, u t := by
  induction k with
  | zero => simp
  | succ k ih => simp [Dynamics.stateRollout_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Proportional gradient-feedback control `u t = -(lam • ∇ F(x_t))` generates the iterated
`dgdStep` trajectory. -/
theorem ocpState_dgd_control {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x₀ : MultiAgentSpace n p) (k : ℕ) :
    ocpState x₀
        (fun t ↦ -(lam • gradient (penaltyObj f W lam) ((dgdStep f W lam)^[t] x₀))) k =
      (dgdStep f W lam)^[k] x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [Dynamics.stateRollout_succ, ih, Function.iterate_succ_apply', dgdStep_def, sub_eq_add_neg]

/-- Finite-horizon optimal control objective
`∑ k ∈ range (N + 1), (F (x_k) + (1 / 2) * ⟪R u_k, u_k⟫_ℝ) + F (x_{N+1})`. -/
def ocpCost {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) (N : ℕ)
    (x₀ : MultiAgentSpace n p) (u : ℕ → MultiAgentSpace n p) : ℝ :=
  (∑ k ∈ Finset.range (N + 1), (F (ocpState x₀ u k) + (1 / 2 : ℝ) * ⟪R (u k), u k⟫_ℝ)) +
    F (ocpState x₀ u (N + 1))

/-- Definitional formula for `Optimization.ocpCost`. -/
theorem ocpCost_def {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) (N : ℕ)
    (x₀ : MultiAgentSpace n p) (u : ℕ → MultiAgentSpace n p) :
    ocpCost F R N x₀ u =
      (∑ k ∈ Finset.range (N + 1), (F (ocpState x₀ u k) + (1 / 2 : ℝ) * ⟪R (u k), u k⟫_ℝ)) +
        F (ocpState x₀ u (N + 1)) :=
  rfl

/-- Splitting `Optimization.ocpCost` at step `t ≤ N` into prefix stage costs up to `t` and tail
cost from `t + 1` to the terminal time `N + 1`. -/
theorem ocpCost_split_at {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) {N t : ℕ} (ht : t ≤ N)
    (x₀ : MultiAgentSpace n p) (u : ℕ → MultiAgentSpace n p) :
    ocpCost F R N x₀ u =
      (∑ k ∈ Finset.range (t + 1), (F (ocpState x₀ u k) + (1 / 2 : ℝ) * ⟪R (u k), u k⟫_ℝ)) +
        ((∑ k ∈ Finset.Ico (t + 1) (N + 1),
            (F (ocpState x₀ u k) + (1 / 2 : ℝ) * ⟪R (u k), u k⟫_ℝ)) +
          F (ocpState x₀ u (N + 1))) := by
  rw [ocpCost_def, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ ht), add_assoc]

/-- Tail identification for `t < N`: the remaining cost from time `t + 1` onward equals `ocpCost`
on the horizon `N - (t + 1)` starting from `ocpState x₀ u (t + 1)` under the shifted control
`fun s ↦ u (t + 1 + s)`. -/
theorem ocpCost_tail_eq {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) {N t : ℕ} (ht : t < N)
    (x₀ : MultiAgentSpace n p) (u : ℕ → MultiAgentSpace n p) :
    (∑ k ∈ Finset.Ico (t + 1) (N + 1),
        (F (ocpState x₀ u k) + (1 / 2 : ℝ) * ⟪R (u k), u k⟫_ℝ)) +
      F (ocpState x₀ u (N + 1)) =
      ocpCost F R (N - (t + 1)) (ocpState x₀ u (t + 1)) (fun s ↦ u (t + 1 + s)) := by
  rw [ocpCost_def, Finset.sum_Ico_eq_sum_range]
  have hlen : N + 1 - (t + 1) = N - (t + 1) + 1 := by omega
  have hterm : t + 1 + (N - (t + 1) + 1) = N + 1 := by omega
  rw [hlen]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Dynamics.stateRollout_add]
  · rw [← hterm]
    simp [Dynamics.stateRollout_add]

end OptimalControlReformulation

section Witnesses

/-- Concrete two-agent network witness on the complete graph `⊤ : SimpleGraph (Fin 2)` over
`EuclideanSpace ℝ (Fin 1)` with heterogeneous quadratic local costs `(y₀², 2 y₀²)` and lazy
symmetric doubly stochastic weight matrix `W = [[1/2, 1/2], [1/2, 1/2]]`, verifying
`IsConsensusWeight`, consensus invariance of `penaltyObj`, non-vanishing penalty gradient off
consensus, and the localized `dgdStep` formula. -/
theorem consensusPenalty_twoAgent_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i y ↦ if i = 0 then (y 0) ^ 2 else 2 * (y 0) ^ 2
    let xCons : MultiAgentSpace 2 1 :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let xOff : MultiAgentSpace 2 1 :=
      WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then (1 : ℝ) else 0
    IsConsensusWeight G W ∧
      penaltyObj f W 1 xCons = consensusObj f (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) ∧
      consensusObj f (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) = 3 ∧
      gradient (penaltyObj f W 1) xOff ≠ 0 ∧
      dgdStep f W 1 xOff 0 0 = -3 / 2 := by
  classical
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  set f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i y ↦ if i = 0 then (y 0) ^ 2 else 2 * (y 0) ^ 2
  set y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  set xCons : MultiAgentSpace 2 1 := WithLp.toLp 2 fun _ ↦ y₁
  set xOff : MultiAgentSpace 2 1 :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then (1 : ℝ) else 0
  have hGW : IsConsensusWeight G W := by
    refine ⟨?_, ?_, fun _ ↦ by norm_num [W], fun i j hij ↦ ?_⟩
    · ext i j; simp [W]
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun _ _ ↦ by norm_num [W], fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> norm_num [W, Fin.sum_univ_two]
      · fin_cases j <;> norm_num [W, Fin.sum_univ_two]
    · constructor
      · intro h0; exfalso; revert h0; norm_num [W]
      · intro hnot; exfalso; exact hnot ((SimpleGraph.mem_neighborSet G i j).mpr hij.symm)
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (f i) := fun i y ↦ by
    have hproj : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).differentiable
    fin_cases i
    · simpa [f] using (hproj y).fun_pow 2
    · simpa [f] using ((hproj y).fun_pow 2).const_mul (2 : ℝ)
  have hgrad0 : gradient (f 0) (xOff 0) 0 = 2 := by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) (xOff 0) :=
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    have h0 : HasFDerivAt (f 0)
        ((2 : ℝ) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)) (xOff 0) := by
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2)
          ((2 : ℝ) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)) (xOff 0) := by
        simpa [pow_two, xOff, two_smul] using hp.fun_mul hp
      simpa only [f, ↓reduceIte] using hsq
    have hg : HasGradientAt (f 0) (WithLp.toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)) (xOff 0) := by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      refine h0.congr_fderiv ?_
      ext v
      simp [PiLp.inner_apply, PiLp.proj_apply]
      ring
    simp [hg.gradient]
  have hdgd0 : dgdStep f W 1 xOff 0 0 = -3 / 2 := by
    rw [dgdStep_apply_of_isConsensusWeight hGW one_ne_zero (fun i ↦ hdiff i (xOff i)) 0]
    have hnb : insert (0 : Fin 2) (G.neighborFinset 0) = Finset.univ := by
      ext j; fin_cases j <;> simp [G]
    rw [hnb, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, one_smul, hgrad0]
    norm_num [W, xOff]
  refine ⟨hGW, penaltyObj_const_of_mem_doublyStochastic f hGW.mem_doublyStochastic 1 y₁, ?_, ?_,
    hdgd0⟩
  · norm_num [consensusObj_apply, Fin.sum_univ_two, f, y₁]
  · intro hg0
    have hstep' : dgdStep f W 1 xOff 0 0 = xOff 0 0 := by
      rw [dgdStep_def, PiLp.sub_apply, PiLp.smul_apply, one_smul, hg0, PiLp.zero_apply, sub_zero]
    rw [hdgd0] at hstep'
    norm_num [xOff] at hstep'

end Witnesses

end Optimization

end Papers.arxiv_2409_12392

end
