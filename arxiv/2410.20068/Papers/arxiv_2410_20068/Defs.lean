module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Chen, Johannes Schmidt-Hieber,
   Claire Donnat, Olga Klopp, "Understanding the Effect of GCN Convolutions in Regression
   Tasks", arXiv:2410.20068 (v1), https://arxiv.org/abs/2410.20068v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Graph Convolutional Operators, Estimators, and Regression Model Definitions

This module formalizes the foundational graph matrices, propagation operators ($S$, $T$),
$k$-hop closed neighborhoods $\mathcal{N}^k(i)$ (`SimpleGraph.closedBallFinset`), canonical vector
and Frobenius matrix norm bridges, deep ReLU and linear GCN architectures, least-squares denoising
estimator $\mathbf{\hat{f}}_L = \widehat{W} P^L \mathbf{Y}$, graph regularization objectives,
signal roughness functionals, the fixed-design regression noise model, smoothness assumptions, and
local graph topology predicates from Sections 1--6 of Chen, Schmidt-Hieber, Donnat, and Klopp
(`arXiv:2410.20068v1`).

## Main declarations

- `Papers.arxiv_2410_20068.augDegMat`, `augDegInv`, `augDegSqrt`, `augDegInvSqrt`: augmented
  diagonal degree matrix $\tilde{D} = D + I_n = \mathrm{diag}(d_i + 1)$ and its powers.
- `Papers.arxiv_2410_20068.graphSageOp`, `gcnOp`: GraphSAGE ($S = \tilde{D}^{-1}\tilde{A}$) and
  GCN ($T = \tilde{D}^{-1/2}\tilde{A}\tilde{D}^{-1/2}$) propagation operators using the looped
  adjacency matrix `(G.withLoops Set.univ).adjMatrix ℝ`, with similarity
  $T^L = \tilde{D}^{1/2} S^L \tilde{D}^{-1/2}$.
- `Papers.arxiv_2410_20068.frob_norm_sq_eq_sum`, `frob_norm_sq_eq_trace`,
  `euclidean_norm_le_sqrt_card_mul_pi_norm`, `pi_norm_graphSageOp_mulVec_le`: canonical norm bridges
  for `EuclideanSpace ℝ V`, `V → ℝ`, and `Matrix.Norms.Frobenius`.
- `Papers.arxiv_2410_20068.gcnLayerReLU`, `gcnReLU`, `deepLinearGCNMulti`, `linearGCN`,
  `linearGCNClass`, `lsOptimalWeight`, `lsGCNEstimator`, `isMinOn_lsGCNEstimator`,
  `eq_lsGCNEstimator_of_isMinOn`: GCN propagation classes and least-squares optimality.
- `Papers.arxiv_2410_20068.penalizedObjective`, `classPenalizedObjective`,
  `graphTrendFilteringObjective`, `cosineSignal`, `edgeRoughnessL2Sq`, `edgeRoughnessL2`,
  `edgeRoughnessLInf`: regularization objectives and roughness measures.
- `Papers.arxiv_2410_20068.responseVec`, `IsCenteredUnitUncorrelatedNoise`,
  `IsGraphSageSmooth`, `IsGCNSmooth`, `IsGCNSmoothLiteral`, `IsLocallyRootedTree`,
  `HasAttachedCycle`: regression noise model, Assumption 1 smoothness predicates, and topology
  hypotheses.

## Source correspondence

- `\label{eq:model}` (`camera-ready.tex:48-50`) -> `responseVec`,
  `IsCenteredUnitUncorrelatedNoise`
- Penalized objectives (`camera-ready.tex:58-62, 83`) -> `penalizedObjective`,
  `classPenalizedObjective`, `graphTrendFilteringObjective`
- `\label{update-rule-function}` (`camera-ready.tex:106-108`) -> `gcnLayerReLU`, `gcnReLU`
- `\label{def-T}` (`camera-ready.tex:110-112`) -> `gcnOp`
- `\label{def-S}` (`camera-ready.tex:120-122`) -> `graphSageOp`
- `\label{gcn-id}`, `\label{gcn-id-onepara}` (`camera-ready.tex:127-136`) ->
  `deepLinearGCNMulti`, `deepLinearGCNMulti_eq`, `deepLinearGCNMulti_mem_linearGCNClass`,
  `linearGCN`, `linearGCNClass`
- `\label{estimation-procedure}` (`camera-ready.tex:145-148`) -> `lsOptimalWeight`,
  `lsOptimalWeight_eq_quadForm`, `lsGCNEstimator`, `isMinOn_lsGCNEstimator`,
  `eq_lsGCNEstimator_of_isMinOn`
- `\label{smoothness-ass}`, `\label{eq.fiw2}` (`camera-ready.tex:163-173`) ->
  `IsGraphSageSmooth`, `IsGCNSmooth`, `IsGCNSmoothLiteral`
- `\label{tree-structure}` (`camera-ready.tex:256-260`) -> `IsLocallyRootedTree`
- `\label{circle-lem}` (`camera-ready.tex:274-279`) -> `HasAttachedCycle`
- `\label{exp-sig-design}`, roughness (`camera-ready.tex:294-303, 662`) -> `cosineSignal`,
  `edgeRoughnessL2Sq`, `edgeRoughnessL2`, `edgeRoughnessLInf`
- `\label{SL-TL-trans}`, `\label{S-T-connection}` (`camera-ready.tex:442-447, 519-521`) ->
  `gcnOp_pow_eq_conj`, `gcnOp_pow_mulVec_sub_self`

## Formalization Notes

See `README.md#formalization-notes` for the degree-normalization discrepancy in equation (7)
(`\label{eq.fiw2}`, `camera-ready.tex:171`) versus Appendix A.1 (`camera-ready.tex:449`).
-/

public section

/-- Compatibility carrier for a simple graph augmented with a set of self-loops,
replacing the removed `PaperLib.Combinatorics.LoopedGraph.Basic`. -/
@[expose] def LoopedGraph (V : Type*) : Type _ := SimpleGraph V × Set V

/-- Adjacency relation of a looped graph (self-loops allowed on the loop set). -/
@[expose] def LoopedGraph.Adj {V : Type*} (G : LoopedGraph V) (u v : V) : Prop :=
  (u = v ∧ u ∈ G.2) ∨ G.1.Adj u v

/-- Adjacency matrix of a looped graph over a type with `0` and `1`. -/
@[expose] noncomputable def LoopedGraph.adjMatrix {V : Type*} (G : LoopedGraph V) (R : Type*)
    [Zero R] [One R] : Matrix V V R := by
  classical
  exact Matrix.of fun i j ↦ if G.Adj i j then 1 else 0

/-- Augment a simple graph `G` with self-loops on every vertex in `S`. -/
@[expose] def _root_.SimpleGraph.withLoops {V : Type*} (G : SimpleGraph V) (S : Set V) :
    LoopedGraph V :=
  (G, S)

@[simp]
theorem _root_.SimpleGraph.withLoops_adj {V : Type*} (G : SimpleGraph V) (S : Set V) (u v : V) :
    (G.withLoops S).Adj u v ↔ (u = v ∧ u ∈ S) ∨ G.Adj u v :=
  Iff.rfl

@[simp]
theorem LoopedGraph.adjMatrix_withLoops_self {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Zero R] [One R] (i : V) : (G.withLoops Set.univ).adjMatrix R i i = 1 := by
  classical
  simp [LoopedGraph.adjMatrix]

theorem _root_.SimpleGraph.adjMatrix_withLoops {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (R : Type*) [AddZeroClass R] [One R] :
    (G.withLoops Set.univ).adjMatrix R = 1 + G.adjMatrix R := by
  classical
  ext i j
  simp only [LoopedGraph.adjMatrix, Matrix.of_apply, SimpleGraph.withLoops_adj, Set.mem_univ,
    and_true, Matrix.add_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

namespace Papers.arxiv_2410_20068

open Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped Matrix.Norms.Frobenius

variable {V Ω : Type*}

section AugmentedAdjacencyAndDegrees

theorem augAdjMatrix_self (G : SimpleGraph V) (i : V) :
    (G.withLoops Set.univ).adjMatrix ℝ i i = 1 := by
  simp

section WithDecidableAdj

variable (G : SimpleGraph V) [DecidableRel G.Adj]

section WithDecidableEq

variable [DecidableEq V]

@[simp]
theorem augAdjMatrix_apply (i j : V) :
    (G.withLoops Set.univ).adjMatrix ℝ i j =
      (if G.Adj i j then (1 : ℝ) else 0) + (if i = j then (1 : ℝ) else 0) := by
  rw [SimpleGraph.adjMatrix_withLoops]
  simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply, add_comm]

theorem augAdjMatrix_apply_ite (i j : V) :
    (G.withLoops Set.univ).adjMatrix ℝ i j = if i = j ∨ G.Adj i j then 1 else 0 := by
  rw [augAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

end WithDecidableEq

theorem augAdjMatrix_of_ne {i j : V} (hij : i ≠ j) :
    (G.withLoops Set.univ).adjMatrix ℝ i j = if G.Adj i j then 1 else 0 := by
  classical
  simp [hij]

end WithDecidableAdj

theorem augAdjMatrix_symm (G : SimpleGraph V) (i j : V) :
    (G.withLoops Set.univ).adjMatrix ℝ i j = (G.withLoops Set.univ).adjMatrix ℝ j i := by
  classical
  rw [augAdjMatrix_apply_ite, augAdjMatrix_apply_ite]
  simp [adj_comm, eq_comm]

theorem augAdjMatrix_nonneg (G : SimpleGraph V) (i j : V) :
    0 ≤ (G.withLoops Set.univ).adjMatrix ℝ i j := by
  classical
  rw [augAdjMatrix_apply_ite]
  split_ifs <;> norm_num

section WithDecidableAdjFintype

variable (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V]

private theorem deg_add_one_pos (i : V) : (0 : ℝ) < (G.degree i : ℝ) + 1 := by
  positivity

private theorem deg_add_one_ne_zero (i : V) : (G.degree i : ℝ) + 1 ≠ 0 :=
  ne_of_gt (deg_add_one_pos G i)

private theorem sqrt_deg_add_one_pos (i : V) : (0 : ℝ) < Real.sqrt ((G.degree i : ℝ) + 1) :=
  Real.sqrt_pos.mpr (deg_add_one_pos G i)

private theorem sqrt_deg_add_one_ne_zero (i : V) : Real.sqrt ((G.degree i : ℝ) + 1) ≠ 0 :=
  ne_of_gt (sqrt_deg_add_one_pos G i)

theorem sum_adjMatrix_row (i : V) : ∑ j : V, G.adjMatrix ℝ i j = (G.degree i : ℝ) := by
  simp [G.degree_eq_sum_if_adj]

theorem sum_augAdjMatrix_row (i : V) :
    ∑ j : V, (G.withLoops Set.univ).adjMatrix ℝ i j = (G.degree i : ℝ) + 1 := by
  classical
  rw [← sum_adjMatrix_row G i]
  simp_rw [augAdjMatrix_apply, sum_add_distrib, SimpleGraph.adjMatrix_apply]
  simp

section WithDecidableEqFintype

variable [DecidableEq V]

theorem lapMatrix_eq_degMatrix_sub_adjMatrix :
    G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ := by
  rfl

/-- The augmented diagonal degree matrix $\tilde{D} = D + I_n = \mathrm{diag}(d_i + 1)$. -/
def augDegMat : Matrix V V ℝ :=
  diagonal (fun i ↦ (G.degree i : ℝ) + 1)

theorem augDegMat_def : augDegMat G = diagonal (fun i ↦ (G.degree i : ℝ) + 1) := by
  rfl

theorem augDegMat_eq_degMatrix_add_one : augDegMat G = G.degMatrix ℝ + 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [augDegMat_def, SimpleGraph.degMatrix]
  · simp [augDegMat_def, SimpleGraph.degMatrix, hij]

@[simp]
theorem augDegMat_apply_self (i : V) : augDegMat G i i = (G.degree i : ℝ) + 1 := by
  simp [augDegMat_def]

theorem augDegMat_apply_of_ne {i j : V} (hij : i ≠ j) : augDegMat G i j = 0 := by
  simp [augDegMat_def, hij]

/-- The inverse augmented degree matrix $\tilde{D}^{-1} = \mathrm{diag}((d_i + 1)^{-1})$. -/
noncomputable def augDegInv : Matrix V V ℝ :=
  diagonal (fun i ↦ ((G.degree i : ℝ) + 1)⁻¹)

theorem augDegInv_def : augDegInv G = diagonal (fun i ↦ ((G.degree i : ℝ) + 1)⁻¹) := by
  rfl

@[simp]
theorem augDegInv_apply_self (i : V) : augDegInv G i i = ((G.degree i : ℝ) + 1)⁻¹ := by
  simp [augDegInv_def]

theorem augDegInv_apply_of_ne {i j : V} (hij : i ≠ j) : augDegInv G i j = 0 := by
  simp [augDegInv_def, hij]

/-- The positive square root $\tilde{D}^{1/2} = \mathrm{diag}(\sqrt{d_i + 1})$. -/
noncomputable def augDegSqrt : Matrix V V ℝ :=
  diagonal (fun i ↦ Real.sqrt ((G.degree i : ℝ) + 1))

theorem augDegSqrt_def : augDegSqrt G = diagonal (fun i ↦ Real.sqrt ((G.degree i : ℝ) + 1)) := by
  rfl

@[simp]
theorem augDegSqrt_apply_self (i : V) :
    augDegSqrt G i i = Real.sqrt ((G.degree i : ℝ) + 1) := by
  simp [augDegSqrt_def]

theorem augDegSqrt_apply_of_ne {i j : V} (hij : i ≠ j) : augDegSqrt G i j = 0 := by
  simp [augDegSqrt_def, hij]

@[simp]
theorem augDegSqrt_mulVec (v : V → ℝ) (i : V) :
    (augDegSqrt G *ᵥ v) i = Real.sqrt ((G.degree i : ℝ) + 1) * v i := by
  simp [augDegSqrt_def, mulVec_diagonal]

/-- The inverse square root $\tilde{D}^{-1/2} = \mathrm{diag}((d_i + 1)^{-1/2})$. -/
noncomputable def augDegInvSqrt : Matrix V V ℝ :=
  diagonal (fun i ↦ (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹)

theorem augDegInvSqrt_def :
    augDegInvSqrt G = diagonal (fun i ↦ (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹) := by
  rfl

@[simp]
theorem augDegInvSqrt_apply_self (i : V) :
    augDegInvSqrt G i i = (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ := by
  simp [augDegInvSqrt_def]

theorem augDegInvSqrt_apply_of_ne {i j : V} (hij : i ≠ j) : augDegInvSqrt G i j = 0 := by
  simp [augDegInvSqrt_def, hij]

@[simp]
theorem augDegInvSqrt_mulVec (v : V → ℝ) (i : V) :
    (augDegInvSqrt G *ᵥ v) i = v i / Real.sqrt ((G.degree i : ℝ) + 1) := by
  simp [augDegInvSqrt_def, mulVec_diagonal, div_eq_inv_mul]

@[simp]
theorem augDegMat_mul_augDegInv : augDegMat G * augDegInv G = 1 := by
  rw [augDegMat_def, augDegInv_def, diagonal_mul_diagonal]
  convert diagonal_one using 2
  ext i
  exact mul_inv_cancel₀ (deg_add_one_ne_zero G i)

@[simp]
theorem augDegInv_mul_augDegMat : augDegInv G * augDegMat G = 1 := by
  rw [augDegInv_def, augDegMat_def, diagonal_mul_diagonal]
  convert diagonal_one using 2
  ext i
  exact inv_mul_cancel₀ (deg_add_one_ne_zero G i)

@[simp]
theorem augDegSqrt_mul_augDegInvSqrt : augDegSqrt G * augDegInvSqrt G = 1 := by
  rw [augDegSqrt_def, augDegInvSqrt_def, diagonal_mul_diagonal]
  convert diagonal_one using 2
  ext i
  exact mul_inv_cancel₀ (sqrt_deg_add_one_ne_zero G i)

@[simp]
theorem augDegInvSqrt_mul_augDegSqrt : augDegInvSqrt G * augDegSqrt G = 1 := by
  rw [augDegInvSqrt_def, augDegSqrt_def, diagonal_mul_diagonal]
  convert diagonal_one using 2
  ext i
  exact inv_mul_cancel₀ (sqrt_deg_add_one_ne_zero G i)

@[simp]
theorem augDegSqrt_mul_augDegInv : augDegSqrt G * augDegInv G = augDegInvSqrt G := by
  rw [augDegSqrt_def, augDegInv_def, augDegInvSqrt_def, diagonal_mul_diagonal]
  congr 1
  ext i
  have hne : Real.sqrt ((G.degree i : ℝ) + 1) ≠ 0 := sqrt_deg_add_one_ne_zero G i
  calc
    Real.sqrt ((G.degree i : ℝ) + 1) * ((G.degree i : ℝ) + 1)⁻¹
      = Real.sqrt ((G.degree i : ℝ) + 1) *
          (Real.sqrt ((G.degree i : ℝ) + 1) * Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ := by
        congr 2
        exact (Real.mul_self_sqrt (le_of_lt (deg_add_one_pos G i))).symm
    _ = (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end WithDecidableEqFintype

end WithDecidableAdjFintype

end AugmentedAdjacencyAndDegrees

section PropagationOperators

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The GraphSAGE row-normalized propagation operator $S := \tilde{D}^{-1}\tilde{A}$. -/
noncomputable def graphSageOp : Matrix V V ℝ :=
  augDegInv G * (G.withLoops Set.univ).adjMatrix ℝ

theorem graphSageOp_def :
    graphSageOp G = augDegInv G * (G.withLoops Set.univ).adjMatrix ℝ := by
  rfl

@[simp]
theorem graphSageOp_apply (i j : V) :
    graphSageOp G i j = (G.withLoops Set.univ).adjMatrix ℝ i j / ((G.degree i : ℝ) + 1) := by
  rw [graphSageOp_def, augDegInv_def, diagonal_mul, div_eq_inv_mul]

theorem graphSageOp_nonneg (i j : V) : 0 ≤ graphSageOp G i j := by
  rw [graphSageOp_apply]
  exact div_nonneg (augAdjMatrix_nonneg G i j) (le_of_lt (deg_add_one_pos G i))

theorem sum_graphSageOp_row (i : V) : ∑ j : V, graphSageOp G i j = 1 := by
  have hsum : ∑ j : V, graphSageOp G i j =
      (∑ j : V, (G.withLoops Set.univ).adjMatrix ℝ i j) * ((G.degree i : ℝ) + 1)⁻¹ := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [graphSageOp_apply, div_eq_mul_inv]
  rw [hsum, sum_augAdjMatrix_row]
  exact mul_inv_cancel₀ (deg_add_one_ne_zero G i)

theorem graphSageOp_pow_nonneg (L : ℕ) (i j : V) : 0 ≤ (graphSageOp G ^ L) i j := by
  induction L generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ L ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (graphSageOp_nonneg G k j)

theorem sum_graphSageOp_pow_row (L : ℕ) (i : V) : ∑ j : V, (graphSageOp G ^ L) i j = 1 := by
  induction L generalizing i with
  | zero =>
    simp [Matrix.one_apply]
  | succ L ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, sum_graphSageOp_row, mul_one]
    exact ih i

theorem graphSageOp_mulVec_apply (v : V → ℝ) (i : V) :
    (graphSageOp G *ᵥ v) i =
      ∑ j : V, (G.withLoops Set.univ).adjMatrix ℝ i j / ((G.degree i : ℝ) + 1) * v j := by
  simp [mulVec, dotProduct]

/-- Single-step difference $(S\mathbf{v} - \mathbf{v})_i =
\sum_{j \in \mathcal{N}(i)} (v_j - v_i) / (d_i + 1)$. -/
theorem graphSageOp_mulVec_sub_self (v : V → ℝ) (i : V) :
    (graphSageOp G *ᵥ v - v) i =
      ∑ j ∈ G.neighborFinset i, (v j - v i) / ((G.degree i : ℝ) + 1) := by
  change (graphSageOp G *ᵥ v) i - v i = _
  have hrow : v i =
      ∑ j : V, (G.withLoops Set.univ).adjMatrix ℝ i j / ((G.degree i : ℝ) + 1) * v i := by
    simp_rw [← graphSageOp_apply]
    rw [← sum_mul, sum_graphSageOp_row, one_mul]
  rw [graphSageOp_mulVec_apply]
  conv_lhs => rw [hrow]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [← sum_subset (subset_univ (G.neighborFinset i))]
  · refine sum_congr rfl fun j hj ↦ ?_
    have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
    have hij : i ≠ j := G.ne_of_adj hadj
    rw [augAdjMatrix_of_ne G hij]
    simp [hadj, div_eq_inv_mul]
  · intro j _ hjnot
    by_cases hij : i = j
    · subst hij
      simp
    · have hnotadj : ¬G.Adj i j := by
        rwa [G.mem_neighborFinset] at hjnot
      rw [augAdjMatrix_of_ne G hij]
      simp [hnotadj]

/-- The symmetrically normalized GCN propagation operator
$T := \tilde{D}^{-1/2}\tilde{A}\tilde{D}^{-1/2}$. -/
noncomputable def gcnOp : Matrix V V ℝ :=
  augDegInvSqrt G * (G.withLoops Set.univ).adjMatrix ℝ * augDegInvSqrt G

theorem gcnOp_def :
    gcnOp G = augDegInvSqrt G * (G.withLoops Set.univ).adjMatrix ℝ * augDegInvSqrt G := by
  rfl

@[simp]
theorem gcnOp_apply (i j : V) :
    gcnOp G i j = (G.withLoops Set.univ).adjMatrix ℝ i j /
      (Real.sqrt ((G.degree i : ℝ) + 1) * Real.sqrt ((G.degree j : ℝ) + 1)) := by
  rw [gcnOp_def, augDegInvSqrt_def, mul_diagonal, diagonal_mul]
  ring

theorem gcnOp_symm (i j : V) : gcnOp G i j = gcnOp G j i := by
  rw [gcnOp_apply, gcnOp_apply, augAdjMatrix_symm G i j, mul_comm (Real.sqrt _)]

theorem gcnOp_transpose : (gcnOp G)ᵀ = gcnOp G := by
  ext i j
  exact gcnOp_symm G j i

theorem gcnOp_nonneg (i j : V) : 0 ≤ gcnOp G i j := by
  rw [gcnOp_apply]
  exact div_nonneg (augAdjMatrix_nonneg G i j)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Similarity relation $T = \tilde{D}^{1/2} S \tilde{D}^{-1/2}$. -/
theorem gcnOp_eq_conj : gcnOp G = augDegSqrt G * graphSageOp G * augDegInvSqrt G := by
  rw [gcnOp_def, graphSageOp_def, ← Matrix.mul_assoc (augDegSqrt G), augDegSqrt_mul_augDegInv]

/-- The $L$-th power similarity relation $T^L = \tilde{D}^{1/2} S^L \tilde{D}^{-1/2}$. -/
theorem gcnOp_pow_eq_conj (L : ℕ) :
    gcnOp G ^ L = augDegSqrt G * (graphSageOp G ^ L) * augDegInvSqrt G := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [pow_succ, ih, gcnOp_eq_conj]
    calc
      augDegSqrt G * graphSageOp G ^ L * augDegInvSqrt G *
          (augDegSqrt G * graphSageOp G * augDegInvSqrt G)
        = augDegSqrt G * graphSageOp G ^ L * (augDegInvSqrt G * augDegSqrt G) *
            graphSageOp G * augDegInvSqrt G := by
          simp only [Matrix.mul_assoc]
      _ = augDegSqrt G * (graphSageOp G ^ L * graphSageOp G) * augDegInvSqrt G := by
          rw [augDegInvSqrt_mul_augDegSqrt, Matrix.mul_one, Matrix.mul_assoc (augDegSqrt G)]
      _ = augDegSqrt G * (graphSageOp G ^ (L + 1)) * augDegInvSqrt G := by
          rw [← pow_succ]

/-- Entrywise formula $t_{ij}^L = \frac{\sqrt{d_i + 1}}{\sqrt{d_j + 1}} s_{ij}^L$. -/
theorem gcnOp_pow_apply (L : ℕ) (i j : V) :
    (gcnOp G ^ L) i j =
      Real.sqrt ((G.degree i : ℝ) + 1) / Real.sqrt ((G.degree j : ℝ) + 1) *
        (graphSageOp G ^ L) i j := by
  rw [gcnOp_pow_eq_conj, augDegSqrt_def, augDegInvSqrt_def, mul_diagonal, diagonal_mul]
  ring

theorem gcnOp_pow_nonneg (L : ℕ) (i j : V) : 0 ≤ (gcnOp G ^ L) i j := by
  rw [gcnOp_pow_apply]
  exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (graphSageOp_pow_nonneg G L i j)

/-- Vector difference identity $T^L \mathbf{v} - \mathbf{v} =
\tilde{D}^{1/2}(S^L - I_n)\tilde{D}^{-1/2}\mathbf{v}$. -/
theorem gcnOp_pow_mulVec_sub_self (L : ℕ) (v : V → ℝ) :
    (gcnOp G ^ L) *ᵥ v - v =
      augDegSqrt G *ᵥ (((graphSageOp G ^ L) - 1) *ᵥ (augDegInvSqrt G *ᵥ v)) := by
  rw [gcnOp_pow_eq_conj, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have hid : augDegSqrt G *ᵥ (augDegInvSqrt G *ᵥ v) = v := by
    rw [mulVec_mulVec, augDegSqrt_mul_augDegInvSqrt, one_mulVec]
  rw [mulVec_sub, hid]

end PropagationOperators

section Neighborhoods

variable [Fintype V] (G : SimpleGraph V)

theorem mem_closedBallFinset_iff_mem_closedBallSet {i j : V} {k : ℕ} :
    j ∈ G.closedBallFinset i k ↔ j ∈ G.closedBallSet i k := by
  rw [SimpleGraph.mem_closedBallFinset, SimpleGraph.closedBallSet_def]
  rfl

theorem card_closedBallFinset_cast_pos (k : ℕ) (i : V) :
    (0 : ℝ) < ((G.closedBallFinset i k).card : ℝ) :=
  Nat.cast_pos.mpr (G.one_le_card_closedBallFinset i k)

theorem card_closedBallFinset_cast_ne_zero (k : ℕ) (i : V) :
    ((G.closedBallFinset i k).card : ℝ) ≠ 0 :=
  ne_of_gt (card_closedBallFinset_cast_pos G k i)

@[simp]
theorem card_closedBallFinset_one [DecidableRel G.Adj] (i : V) :
    (G.closedBallFinset i 1).card = G.degree i + 1 := by
  classical
  rw [SimpleGraph.closedBallFinset_one_eq_insert_neighborFinset,
    card_insert_of_notMem (G.notMem_neighborFinset_self i),
    G.card_neighborFinset_eq_degree]

theorem mem_closedBallFinset_succ_iff {k : ℕ} {i j : V} :
    j ∈ G.closedBallFinset i (k + 1) ↔
      ∃ u ∈ G.closedBallFinset i k, (G.withLoops Set.univ).Adj u j := by
  have hj_set : j ∈ G.closedBallFinset i (k + 1) ↔ j ∈ G.closedBallSet i (k + 1) :=
    mem_closedBallFinset_iff_mem_closedBallSet G
  rw [hj_set, SimpleGraph.closedBallSet_succ_eq_biUnion, Set.mem_iUnion₂]
  simp only [← mem_closedBallFinset_iff_mem_closedBallSet G, Set.mem_insert_iff,
    SimpleGraph.mem_neighborSet, SimpleGraph.withLoops_adj, Set.mem_univ, and_true, exists_prop]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ or_congr_left eq_comm

theorem mem_closedBallFinset_of_adj {k : ℕ} {i u j : V}
    (hu : u ∈ G.closedBallFinset i k) (hadj : G.Adj u j) :
    j ∈ G.closedBallFinset i (k + 1) :=
  (mem_closedBallFinset_succ_iff G).mpr ⟨u, hu, (G.withLoops_adj _ _ _).mpr (Or.inr hadj)⟩

/-- Entries $(S^L)_{ij}$ vanish outside the $L$-hop closed ball $\mathcal{N}^L(i)$. -/
theorem graphSageOp_pow_eq_zero_of_not_mem_closedBallFinset [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {L : ℕ} {i j : V}, j ∉ G.closedBallFinset i L → (graphSageOp G ^ L) i j = 0
  | 0, i, j, hj => by
    rw [SimpleGraph.closedBallFinset_zero, mem_singleton, eq_comm] at hj
    rw [pow_zero, Matrix.one_apply]
    simp [hj]
  | L + 1, i, j, hj => by
    rw [pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ G.closedBallFinset i L
    · have hnot : ¬(u = j ∨ G.Adj u j) := by
        intro huj
        exact hj ((mem_closedBallFinset_succ_iff G).mpr
          ⟨u, hu, (G.withLoops_adj _ _ _).mpr (huj.imp (fun h ↦ ⟨h, Set.mem_univ _⟩) id)⟩)
      have hA : (G.withLoops Set.univ).adjMatrix ℝ u j = 0 := by
        rw [augAdjMatrix_apply_ite]
        simp [hnot]
      rw [graphSageOp_apply, hA, zero_div, mul_zero]
    · rw [graphSageOp_pow_eq_zero_of_not_mem_closedBallFinset hu, zero_mul]

/-- The row sum of $S^L$ over the $L$-hop neighborhood $\mathcal{N}^L(i)$ equals $1$. -/
theorem sum_graphSageOp_pow_closedBallFinset [DecidableEq V] [DecidableRel G.Adj]
    (L : ℕ) (i : V) :
    ∑ j ∈ G.closedBallFinset i L, (graphSageOp G ^ L) i j = 1 := by
  rw [← sum_graphSageOp_pow_row G L i]
  refine sum_subset (subset_univ _) fun j _ hj ↦ ?_
  exact graphSageOp_pow_eq_zero_of_not_mem_closedBallFinset G hj

end Neighborhoods

section CanonicalNormBridges

variable [Fintype V]

theorem euclidean_norm_sq_eq_dotProduct (v : V → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

theorem abs_dotProduct_le_euclidean_norm_mul (u v : V → ℝ) :
    |dotProduct u v| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hinner : |dotProduct u v| = |@inner ℝ (EuclideanSpace ℝ V) _
      (WithLp.toLp 2 v) (WithLp.toLp 2 u)| := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp
  rw [hinner, mul_comm ‖WithLp.toLp 2 u‖]
  exact abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 u)

/-- Euclidean-to-supremum norm bound $\|\mathbf{v}\|_2 \le \sqrt{|V|} \|\mathbf{v}\|_\infty$. -/
theorem euclidean_norm_le_sqrt_card_mul_pi_norm (v : V → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card V) * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Fintype.card V : ℝ) * ‖v‖ ^ 2 := by
    calc
      ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : V, (v i) ^ 2 := EuclideanSpace.real_norm_sq_eq _
      _ = ∑ i : V, ‖v i‖ ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : V, ‖v‖ ^ 2 := by
        refine sum_le_sum fun i _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      _ = (Fintype.card V : ℝ) * ‖v‖ ^ 2 := by simp
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 v)), ← Real.sqrt_sq (norm_nonneg v),
    ← Real.sqrt_mul (Nat.cast_nonneg (Fintype.card V))]
  exact Real.sqrt_le_sqrt hsq

/-- The GraphSAGE operator $S$ is a contraction in the supremum norm $\|\cdot\|_\infty$. -/
theorem pi_norm_graphSageOp_mulVec_le [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    ‖graphSageOp G *ᵥ v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  rw [Real.norm_eq_abs]
  calc
    |(graphSageOp G *ᵥ v) i| = |∑ j : V, graphSageOp G i j * v j| := by
      simp [mulVec, dotProduct]
    _ ≤ ∑ j : V, |graphSageOp G i j * v j| := abs_sum_le_sum_abs _ _
    _ = ∑ j : V, graphSageOp G i j * |v j| := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (graphSageOp_nonneg G i j)]
    _ ≤ ∑ j : V, graphSageOp G i j * ‖v‖ := by
      refine sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
        (graphSageOp_nonneg G i j)
    _ = ‖v‖ := by
      rw [← sum_mul, sum_graphSageOp_row, one_mul]

/-- Squared Frobenius norm expansion $\|M\|_F^2 = \sum_{i, j \in V} M_{ij}^2$. -/
theorem frob_norm_sq_eq_sum (M : Matrix V V ℝ) :
    ‖M‖ ^ 2 = ∑ i : V, ∑ j : V, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hsum : ∑ i : V, ∑ j : V, ‖M i j‖ ^ (2 : ℝ) = ∑ i : V, ∑ j : V, (M i j) ^ 2 := by
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  set s : ℝ := ∑ i : V, ∑ j : V, (M i j) ^ 2
  have hs : 0 ≤ s := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.rpow_natCast (s ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hs]
  norm_num

/-- Trace identity $\|M\|_F^2 = \mathrm{Tr}(M^\top M)$. -/
theorem frob_norm_sq_eq_trace (M : Matrix V V ℝ) :
    ‖M‖ ^ 2 = trace (Mᵀ * M) := by
  rw [frob_norm_sq_eq_sum, trace]
  have hdiag : ∑ i : V, (Mᵀ * M).diag i = ∑ i : V, ∑ j : V, (M j i) ^ 2 := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [transpose_apply, sq]
  rw [hdiag]
  exact sum_comm

end CanonicalNormBridges

section LinearAndReLUGCN

/-- The ReLU activation function $\sigma(x) = \max(x, 0)$. -/
def relu (x : ℝ) : ℝ :=
  max x 0

theorem relu_def (x : ℝ) : relu x = max x 0 := by
  rfl

@[simp]
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := by
  rw [relu_def]
  exact le_max_right x 0

/-- Single-layer GCN propagation rule $g_\sigma(\mathbf{y}, A) = \sigma(T \mathbf{y} W)$ with
component-wise ReLU activation. -/
noncomputable def gcnLayerReLU [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℝ) (y : V → ℝ) : V → ℝ :=
  fun i ↦ relu ((gcnOp G *ᵥ y) i * W)

theorem gcnLayerReLU_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℝ) (y : V → ℝ) (i : V) :
    gcnLayerReLU G W y i = relu ((gcnOp G *ᵥ y) i * W) := by
  rfl

/-- Multi-layer ReLU GCN $g_\sigma(\mathbf{y}, A)^{\circ L}$ defined by $L$-fold iteration of
`gcnLayerReLU` (`camera-ready.tex:101-108`). -/
noncomputable def gcnReLU [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℝ) (L : ℕ) (y : V → ℝ) : V → ℝ :=
  (gcnLayerReLU G W)^[L] y

@[simp]
theorem gcnReLU_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℝ) (y : V → ℝ) :
    gcnReLU G W 0 y = y := by
  rfl

theorem gcnReLU_succ [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℝ) (L : ℕ) (y : V → ℝ) :
    gcnReLU G W (L + 1) y = gcnLayerReLU G W (gcnReLU G W L y) := by
  rw [gcnReLU, gcnReLU, Function.iterate_succ_apply']

theorem gcnReLU_succ_nonneg [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℝ) (L : ℕ) (y : V → ℝ) (i : V) :
    0 ≤ gcnReLU G W (L + 1) y i := by
  rw [gcnReLU_succ, gcnLayerReLU_def]
  exact relu_nonneg _

variable [Fintype V]

/-- Recursive multi-layer linear GCN output $H_{\ell+1} = P H_\ell W_\ell$ with
$H_0 = \mathbf{y}$. -/
def deepLinearGCNMulti (P : Matrix V V ℝ) : (L : ℕ) → (Fin L → ℝ) → (V → ℝ) → (V → ℝ)
  | 0, _, y => y
  | L + 1, W, y => W (Fin.last L) • (P *ᵥ deepLinearGCNMulti P L (W ∘ Fin.castSucc) y)

@[simp]
theorem deepLinearGCNMulti_zero (P : Matrix V V ℝ) (W : Fin 0 → ℝ) (y : V → ℝ) :
    deepLinearGCNMulti P 0 W y = y := by
  rfl

theorem deepLinearGCNMulti_succ (P : Matrix V V ℝ) (L : ℕ) (W : Fin (L + 1) → ℝ) (y : V → ℝ) :
    deepLinearGCNMulti P (L + 1) W y =
      W (Fin.last L) • (P *ᵥ deepLinearGCNMulti P L (W ∘ Fin.castSucc) y) := by
  rfl

/-- Multi-layer linear GCN reduction $g_{\mathrm{id}}(\mathbf{y}, A)^{\circ L} =
(W_{L-1}\cdots W_0) P^L \mathbf{y}$. -/
theorem deepLinearGCNMulti_eq [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (W : Fin L → ℝ) (y : V → ℝ) :
    deepLinearGCNMulti P L W y = (∏ ℓ : Fin L, W ℓ) • ((P ^ L) *ᵥ y) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [deepLinearGCNMulti_succ, ih, mulVec_smul, smul_smul, Fin.prod_univ_castSucc, mul_comm,
      pow_succ', ← mulVec_mulVec]
    rfl

/-- One-parameter deep linear GCN map $\mathbf{y} \mapsto W P^L \mathbf{y}$. -/
def linearGCN [DecidableEq V] (P : Matrix V V ℝ) (L : ℕ) (W : ℝ) (y : V → ℝ) : V → ℝ :=
  W • ((P ^ L) *ᵥ y)

theorem linearGCN_def [DecidableEq V] (P : Matrix V V ℝ) (L : ℕ) (W : ℝ) (y : V → ℝ) :
    linearGCN P L W y = W • ((P ^ L) *ᵥ y) := by
  rfl

@[simp]
theorem linearGCN_apply [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (W : ℝ) (y : V → ℝ) (i : V) :
    linearGCN P L W y i = W * ((P ^ L) *ᵥ y) i := by
  rfl

/-- The hypothesis class $\mathcal{F}_{\mathrm{GCN}}(L) = \{\mathbf{y} \mapsto W P^L \mathbf{y}
\mid W \in \mathbb{R}\}$. -/
def linearGCNClass [DecidableEq V] (P : Matrix V V ℝ) (L : ℕ) : Set ((V → ℝ) → (V → ℝ)) :=
  {g | ∃ W : ℝ, g = linearGCN P L W}

theorem mem_linearGCNClass_iff [DecidableEq V]
    {P : Matrix V V ℝ} {L : ℕ} {g : (V → ℝ) → (V → ℝ)} :
    g ∈ linearGCNClass P L ↔ ∃ W : ℝ, g = linearGCN P L W := by
  rfl

theorem deepLinearGCNMulti_mem_linearGCNClass [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (W : Fin L → ℝ) :
    deepLinearGCNMulti P L W ∈ linearGCNClass P L := by
  exact ⟨∏ ℓ : Fin L, W ℓ, funext fun y ↦ deepLinearGCNMulti_eq P L W y⟩

/-- The closed-form least-squares optimal scalar weight
$\widehat{W} = \frac{\mathbf{Y}^\top P^L \mathbf{Y}}{\|P^L \mathbf{Y}\|_2^2}$. -/
noncomputable def lsOptimalWeight [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (y : V → ℝ) : ℝ :=
  dotProduct y ((P ^ L) *ᵥ y) / ‖WithLp.toLp 2 ((P ^ L) *ᵥ y)‖ ^ 2

theorem lsOptimalWeight_def [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (y : V → ℝ) :
    lsOptimalWeight P L y =
      dotProduct y ((P ^ L) *ᵥ y) / ‖WithLp.toLp 2 ((P ^ L) *ᵥ y)‖ ^ 2 := by
  rfl

/-- Quadratic-form representation
$\widehat{W} = \frac{\mathbf{Y}^\top P^L \mathbf{Y}}{\mathbf{Y}^\top (P^L)^\top P^L \mathbf{Y}}$. -/
theorem lsOptimalWeight_eq_quadForm [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (y : V → ℝ) :
    lsOptimalWeight P L y =
      dotProduct y ((P ^ L) *ᵥ y) / dotProduct y (((P ^ L)ᵀ * (P ^ L)) *ᵥ y) := by
  rw [lsOptimalWeight_def, euclidean_norm_sq_eq_dotProduct, ← mulVec_mulVec,
    dotProduct_mulVec y (P ^ L)ᵀ, vecMul_transpose]

/-- The least-squares depth-$L$ linear GCN estimator
$\mathbf{\hat{f}}_L = \widehat{W} P^L \mathbf{Y}$. -/
noncomputable def lsGCNEstimator [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (y : V → ℝ) : V → ℝ :=
  linearGCN P L (lsOptimalWeight P L y) y

theorem lsGCNEstimator_def [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (y : V → ℝ) :
    lsGCNEstimator P L y = linearGCN P L (lsOptimalWeight P L y) y := by
  rfl

theorem linearGCN_lsOptimalWeight_mem_linearGCNClass [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (y : V → ℝ) :
    linearGCN P L (lsOptimalWeight P L y) ∈ linearGCNClass P L := by
  exact ⟨lsOptimalWeight P L y, rfl⟩

private theorem euclidean_normSq_sub_smul_eq (y u : V → ℝ) (w : ℝ) :
    ‖WithLp.toLp 2 (y - w • u)‖ ^ 2 =
      ‖WithLp.toLp 2 y‖ ^ 2 - 2 * w * dotProduct y u + w ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : V, (y i - w * u i) ^ 2 =
      ∑ i : V, (y i ^ 2 - 2 * w * (y i * u i) + w ^ 2 * u i ^ 2) := by
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]

/-- Least-squares optimality on $\mathcal{F}_{\mathrm{GCN}}(L)$. -/
theorem isMinOn_lsGCNEstimator [DecidableEq V]
    (P : Matrix V V ℝ) (L : ℕ) (y : V → ℝ) :
    IsMinOn (fun g : (V → ℝ) → (V → ℝ) ↦ ‖WithLp.toLp 2 (y - g y)‖ ^ 2)
      (linearGCNClass P L) (linearGCN P L (lsOptimalWeight P L y)) := by
  rintro g ⟨W, rfl⟩
  set u := (P ^ L) *ᵥ y
  change ‖WithLp.toLp 2 (y - lsOptimalWeight P L y • u)‖ ^ 2 ≤ ‖WithLp.toLp 2 (y - W • u)‖ ^ 2
  by_cases hu : ‖WithLp.toLp 2 u‖ ^ 2 = 0
  · have hnorm0 : ‖WithLp.toLp 2 u‖ = 0 := by simpa using hu
    have hdu : dotProduct y u = 0 := by
      have hcs := abs_dotProduct_le_euclidean_norm_mul y u
      rw [hnorm0, mul_zero] at hcs
      exact abs_nonpos_iff.mp hcs
    have hw0 : lsOptimalWeight P L y = 0 := by
      rw [lsOptimalWeight_def]
      change dotProduct y u / ‖WithLp.toLp 2 u‖ ^ 2 = 0
      rw [hu, div_zero]
    rw [euclidean_normSq_sub_smul_eq, euclidean_normSq_sub_smul_eq, hu, hdu, hw0]
    ring_nf
    exact le_rfl
  · have hpos : 0 < ‖WithLp.toLp 2 u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu)
    have hnorm_ne : ‖WithLp.toLp 2 u‖ ≠ 0 := by
      intro h0
      apply hu
      simp [h0]
    have hdiff :
        ‖WithLp.toLp 2 (y - W • u)‖ ^ 2 - ‖WithLp.toLp 2 (y - lsOptimalWeight P L y • u)‖ ^ 2 =
          (W - lsOptimalWeight P L y) ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [euclidean_normSq_sub_smul_eq, euclidean_normSq_sub_smul_eq, lsOptimalWeight_def]
      change (‖WithLp.toLp 2 y‖ ^ 2 - 2 * W * dotProduct y u + W ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2) -
        (‖WithLp.toLp 2 y‖ ^ 2 - 2 * (dotProduct y u / ‖WithLp.toLp 2 u‖ ^ 2) * dotProduct y u +
          (dotProduct y u / ‖WithLp.toLp 2 u‖ ^ 2) ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2) =
        (W - dotProduct y u / ‖WithLp.toLp 2 u‖ ^ 2) ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2
      field_simp [hnorm_ne]
      ring
    linarith [mul_nonneg (sq_nonneg (W - lsOptimalWeight P L y)) (le_of_lt hpos)]

/-- Uniqueness of the least-squares output vector on $\mathbf{y}$.
-/
theorem eq_lsGCNEstimator_of_isMinOn [DecidableEq V]
    {P : Matrix V V ℝ} {L : ℕ} {y : V → ℝ} {g : (V → ℝ) → (V → ℝ)}
    (hg : g ∈ linearGCNClass P L)
    (hmin : IsMinOn (fun h : (V → ℝ) → (V → ℝ) ↦ ‖WithLp.toLp 2 (y - h y)‖ ^ 2)
      (linearGCNClass P L) g) :
    g y = lsGCNEstimator P L y := by
  rcases hg with ⟨W, rfl⟩
  set u := (P ^ L) *ᵥ y
  by_cases hu : ‖WithLp.toLp 2 u‖ ^ 2 = 0
  · have hnorm0 : ‖WithLp.toLp 2 u‖ = 0 := by simpa using hu
    have hu0 : u = 0 := by
      have htolp : WithLp.toLp 2 u = 0 := norm_eq_zero.mp hnorm0
      exact congrArg WithLp.ofLp htolp
    rw [lsGCNEstimator_def, linearGCN_def, linearGCN_def]
    simp [u, hu0]
  · have hle : ‖WithLp.toLp 2 (y - W • u)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (y - lsOptimalWeight P L y • u)‖ ^ 2 := by
      simpa [linearGCN_def, u] using hmin (linearGCN_lsOptimalWeight_mem_linearGCNClass P L y)
    have hnorm_ne : ‖WithLp.toLp 2 u‖ ≠ 0 := by
      intro h0
      apply hu
      simp [h0]
    have hdiff :
        ‖WithLp.toLp 2 (y - W • u)‖ ^ 2 - ‖WithLp.toLp 2 (y - lsOptimalWeight P L y • u)‖ ^ 2 =
          (W - lsOptimalWeight P L y) ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [euclidean_normSq_sub_smul_eq, euclidean_normSq_sub_smul_eq, lsOptimalWeight_def]
      change (‖WithLp.toLp 2 y‖ ^ 2 - 2 * W * dotProduct y u + W ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2) -
        (‖WithLp.toLp 2 y‖ ^ 2 - 2 * (dotProduct y u / ‖WithLp.toLp 2 u‖ ^ 2) * dotProduct y u +
          (dotProduct y u / ‖WithLp.toLp 2 u‖ ^ 2) ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2) =
        (W - dotProduct y u / ‖WithLp.toLp 2 u‖ ^ 2) ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2
      field_simp [hnorm_ne]
      ring
    have hpos : 0 < ‖WithLp.toLp 2 u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu)
    have hsq0 : (W - lsOptimalWeight P L y) ^ 2 ≤ 0 := by
      nlinarith
    have hW : W = lsOptimalWeight P L y := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0
      (sq_nonneg _)))
    rw [hW, lsGCNEstimator_def]

end LinearAndReLUGCN

section RegularizationAndRoughness

/-- Synthetic cosine node signal $f_i^* = 2 \cos(U_{i\cdot}\beta)$ with
$\beta = (-\alpha, \alpha)^\top$. -/
noncomputable def cosineSignal (U : V → Fin 2 → ℝ) (α : ℝ) (i : V) : ℝ :=
  2 * Real.cos (-α * U i 0 + α * U i 1)

theorem cosineSignal_def (U : V → Fin 2 → ℝ) (α : ℝ) (i : V) :
    cosineSignal U α i = 2 * Real.cos (-α * U i 0 + α * U i 1) := by
  rfl

theorem abs_cosineSignal_le_two (U : V → Fin 2 → ℝ) (α : ℝ) (i : V) :
    |cosineSignal U α i| ≤ 2 := by
  rw [cosineSignal_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

variable [Fintype V]

/-- Vector-argument graph-penalized least-squares objective
$\|\mathbf{Y} - \mathbf{x}\|_2^2 + \lambda \sum_{\{i,j\} \in \mathcal{E}} \mathrm{Pen}(x_i - x_j)$
with symmetric edge penalty $\mathrm{Pen}$. -/
noncomputable def penalizedObjective (G : SimpleGraph V) [DecidableRel G.Adj]
    (pen : ℝ → ℝ) (hpen : ∀ t, pen (-t) = pen t) (lam : ℝ) (y x : V → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (y - x)‖ ^ 2 +
    lam * ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ pen (x u - x v), fun u v ↦ by simpa [neg_sub] using hpen (x v - x u)⟩ e

theorem penalizedObjective_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (pen : ℝ → ℝ) (hpen : ∀ t, pen (-t) = pen t) (lam : ℝ) (y x : V → ℝ) :
    penalizedObjective G pen hpen lam y x =
      ‖WithLp.toLp 2 (y - x)‖ ^ 2 +
        lam * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ pen (x u - x v),
            fun u v ↦ by simpa [neg_sub] using hpen (x v - x u)⟩ e := by
  rfl

/-- Function-class graph-penalized objective evaluated at $g(\mathbf{Y})$
(`camera-ready.tex:58-62`). -/
noncomputable def classPenalizedObjective (G : SimpleGraph V) [DecidableRel G.Adj]
    (pen : ℝ → ℝ) (hpen : ∀ t, pen (-t) = pen t) (lam : ℝ)
    (y : V → ℝ) (g : (V → ℝ) → (V → ℝ)) : ℝ :=
  penalizedObjective G pen hpen lam y (g y)

theorem classPenalizedObjective_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (pen : ℝ → ℝ) (hpen : ∀ t, pen (-t) = pen t) (lam : ℝ)
    (y : V → ℝ) (g : (V → ℝ) → (V → ℝ)) :
    classPenalizedObjective G pen hpen lam y g = penalizedObjective G pen hpen lam y (g y) := by
  rfl

/-- Graph-trend filtering objective
$\|\mathbf{Y} - \mathbf{x}\|_2^2 + \lambda \sum_{\{i,j\} \in \mathcal{E}} |x_i - x_j|$
(`camera-ready.tex:83`). -/
noncomputable def graphTrendFilteringObjective (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (y x : V → ℝ) : ℝ :=
  penalizedObjective G abs abs_neg lam y x

theorem graphTrendFilteringObjective_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (y x : V → ℝ) :
    graphTrendFilteringObjective G lam y x = penalizedObjective G abs abs_neg lam y x := by
  rfl

/-- Mean squared edge variation
$\|\Delta \mathbf{f}\|_2^2 / |\mathcal{E}| =
|\mathcal{E}|^{-1} \sum_{\{i,j\} \in \mathcal{E}} (f_i - f_j)^2$ (`camera-ready.tex:662`). -/
noncomputable def edgeRoughnessL2Sq (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  (∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun u v ↦ by ring⟩ e) / (G.edgeFinset.card : ℝ)

theorem edgeRoughnessL2Sq_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    edgeRoughnessL2Sq G f =
      (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun u v ↦ by ring⟩ e) /
          (G.edgeFinset.card : ℝ) := by
  rfl

theorem edgeRoughnessL2Sq_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    0 ≤ edgeRoughnessL2Sq G f := by
  rw [edgeRoughnessL2Sq_def]
  refine div_nonneg (sum_nonneg fun e _ ↦ ?_) (Nat.cast_nonneg _)
  induction e using Sym2.ind with
  | _ u v => exact sq_nonneg (f u - f v)

/-- The $\ell_2$ graph signal roughness
$\|\Delta \mathbf{f}\|_2 = \sqrt{|\mathcal{E}|^{-1} \sum_{\{i,j\} \in \mathcal{E}} (f_i - f_j)^2}$
(`camera-ready.tex:303`). -/
noncomputable def edgeRoughnessL2 (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  Real.sqrt (edgeRoughnessL2Sq G f)

theorem edgeRoughnessL2_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    edgeRoughnessL2 G f = Real.sqrt (edgeRoughnessL2Sq G f) := by
  rfl

/-- Maximum absolute edge variation $\|\Delta \mathbf{f}\|_{\max} =
\max_{\{i, j\} \in \mathcal{E}} |f_i - f_j|$ (`camera-ready.tex:662`). -/
noncomputable def edgeRoughnessLInf (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  (G.edgeFinset.sup fun e ↦
    Sym2.lift ⟨fun u v ↦ ‖f u - f v‖₊, fun u v ↦ by dsimp only; rw [← nnNorm_neg, neg_sub]⟩ e :
      NNReal)

theorem edgeRoughnessLInf_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    edgeRoughnessLInf G f =
      (G.edgeFinset.sup fun e ↦
        Sym2.lift ⟨fun u v ↦ ‖f u - f v‖₊, fun u v ↦ by dsimp only; rw [← nnNorm_neg, neg_sub]⟩
          e : NNReal) := by
  rfl

theorem edgeRoughnessLInf_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    0 ≤ edgeRoughnessLInf G f := by
  rw [edgeRoughnessLInf_def]
  exact NNReal.coe_nonneg _

theorem edgeRoughnessLInf_le_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    edgeRoughnessLInf G f ≤ Δ ↔ ∀ i j : V, G.Adj i j → |f i - f j| ≤ Δ := by
  let Δnn : NNReal := ⟨Δ, hΔ⟩
  have hcoe : (Δnn : ℝ) = Δ := rfl
  rw [edgeRoughnessLInf_def, ← hcoe, NNReal.coe_le_coe, Finset.sup_le_iff]
  constructor
  · intro h i j hadj
    have hmem : s(i, j) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    have hle : ‖f i - f j‖₊ ≤ Δnn := by simpa using h s(i, j) hmem
    simpa [Δnn, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      exact NNReal.coe_le_coe.mp (by simpa [Δnn, Real.norm_eq_abs] using h u v hadj)

end RegularizationAndRoughness

section RegressionModelAndTopologyPredicates

/-- Observed response vector $Y_i(\omega) = f_i^* + \varepsilon_i(\omega)$. -/
def responseVec (fStar : V → ℝ) (ε : Ω → V → ℝ) (ω : Ω) : V → ℝ :=
  fun i ↦ fStar i + ε ω i

theorem responseVec_def (fStar : V → ℝ) (ε : Ω → V → ℝ) (ω : Ω) :
    responseVec fStar ε ω = fStar + ε ω := by
  rfl

@[simp]
theorem responseVec_apply (fStar : V → ℝ) (ε : Ω → V → ℝ) (ω : Ω) (i : V) :
    responseVec fStar ε ω i = fStar i + ε ω i := by
  rfl

/-- Fixed-design noise assumptions of Model: centered, uncorrelated,
unit-variance components in $L^2(\mu)$ via `ProbabilityTheory.vecMean` and
`ProbabilityTheory.vecCov`. -/
structure IsCenteredUnitUncorrelatedNoise [DecidableEq V] [MeasurableSpace Ω]
    (μ : Measure Ω) (ε : Ω → V → ℝ) : Prop where
  /-- Each noise component $\varepsilon_i$ has finite second moment. -/
  memLp : ∀ i : V, MemLp (fun ω ↦ ε ω i) 2 μ
  /-- The noise vector is centered: $\mathbb{E}[\bm{\varepsilon}] = \mathbf{0}$. -/
  vecMean_eq_zero : vecMean μ ε = 0
  /-- The covariance matrix of $\bm{\varepsilon}$ is the identity matrix $I_n$. -/
  vecCov_eq_one : vecCov μ ε = 1

namespace IsCenteredUnitUncorrelatedNoise

variable [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → V → ℝ}

theorem integrable [IsFiniteMeasure μ] (hε : IsCenteredUnitUncorrelatedNoise μ ε) (i : V) :
    Integrable (fun ω ↦ ε ω i) μ :=
  (hε.memLp i).integrable one_le_two

theorem integrable_mul (hε : IsCenteredUnitUncorrelatedNoise μ ε) (i j : V) :
    Integrable (fun ω ↦ ε ω i * ε ω j) μ :=
  (hε.memLp i).integrable_mul (hε.memLp j)

theorem mean_zero (hε : IsCenteredUnitUncorrelatedNoise μ ε) (i : V) :
    ∫ ω, ε ω i ∂μ = 0 := by
  simpa [vecMean_apply] using congrFun hε.vecMean_eq_zero i

theorem variance_eq_one (hε : IsCenteredUnitUncorrelatedNoise μ ε) (i : V) :
    Var[fun ω ↦ ε ω i; μ] = 1 := by
  rw [← covariance_self (hε.memLp i).aestronglyMeasurable.aemeasurable]
  have hcov := congrFun (congrFun hε.vecCov_eq_one i) i
  simpa [vecCov_apply] using hcov

theorem cov_eq [IsProbabilityMeasure μ] (hε : IsCenteredUnitUncorrelatedNoise μ ε) (i j : V) :
    ∫ ω, ε ω i * ε ω j ∂μ = if i = j then 1 else 0 := by
  have hcov := congrFun (congrFun hε.vecCov_eq_one i) j
  rw [vecCov_apply, Matrix.one_apply, covariance_eq_sub (hε.memLp i) (hε.memLp j)] at hcov
  have hi := hε.mean_zero i
  have hj := hε.mean_zero j
  simpa [Pi.mul_apply, hi, hj] using hcov

end IsCenteredUnitUncorrelatedNoise

/-- Neighbor smoothness assumption for GraphSAGE $P = S$:
$|f_i^* - f_j^*| \le \Delta$ along edges. -/
def IsGraphSageSmooth (G : SimpleGraph V) (fStar : V → ℝ) (Δ : ℝ) : Prop :=
  ∀ i j : V, G.Adj i j → |fStar i - fStar j| ≤ Δ

theorem isGraphSageSmooth_def (G : SimpleGraph V) (fStar : V → ℝ) (Δ : ℝ) :
    IsGraphSageSmooth G fStar Δ ↔ ∀ i j : V, G.Adj i j → |fStar i - fStar j| ≤ Δ := by
  rfl

theorem isGraphSageSmooth_iff_edgeRoughnessLInf_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (fStar : V → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsGraphSageSmooth G fStar Δ ↔ edgeRoughnessLInf G fStar ≤ Δ := by
  exact (edgeRoughnessLInf_le_iff G fStar hΔ).symm

section GCNSmoothness

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree-normalized neighbor smoothness assumption for GCN $P = T$:
$|f_i^* / \sqrt{d_i + 1} - f_j^* / \sqrt{d_j + 1}| \le \Delta$ along edges, matching
Appendix A.1 (`camera-ready.tex:449`). -/
def IsGCNSmooth (fStar : V → ℝ) (Δ : ℝ) : Prop :=
  ∀ i j : V, G.Adj i j →
    |fStar i / Real.sqrt ((G.degree i : ℝ) + 1) -
      fStar j / Real.sqrt ((G.degree j : ℝ) + 1)| ≤ Δ

theorem isGCNSmooth_def (fStar : V → ℝ) (Δ : ℝ) :
    IsGCNSmooth G fStar Δ ↔
      ∀ i j : V, G.Adj i j →
        |fStar i / Real.sqrt ((G.degree i : ℝ) + 1) -
          fStar j / Real.sqrt ((G.degree j : ℝ) + 1)| ≤ Δ := by
  rfl

/-- Literal printed equation:
$|\sqrt{d_i + 1}\, f_i^* - \sqrt{d_j + 1}\, f_j^*| \le \Delta$ along edges. -/
def IsGCNSmoothLiteral (fStar : V → ℝ) (Δ : ℝ) : Prop :=
  ∀ i j : V, G.Adj i j →
    |Real.sqrt ((G.degree i : ℝ) + 1) * fStar i -
      Real.sqrt ((G.degree j : ℝ) + 1) * fStar j| ≤ Δ

theorem isGCNSmoothLiteral_def (fStar : V → ℝ) (Δ : ℝ) :
    IsGCNSmoothLiteral G fStar Δ ↔
      ∀ i j : V, G.Adj i j →
        |Real.sqrt ((G.degree i : ℝ) + 1) * fStar i -
          Real.sqrt ((G.degree j : ℝ) + 1) * fStar j| ≤ Δ := by
  rfl

/-- On any $d$-regular graph, `IsGCNSmoothLiteral` with threshold $(d + 1)\Delta$ implies
`IsGCNSmooth` with threshold $\Delta$. -/
theorem isGCNSmooth_of_isGCNSmoothLiteral_regular {d : ℕ} (hreg : ∀ i : V, G.degree i = d)
    {fStar : V → ℝ} {Δ : ℝ} (hlit : IsGCNSmoothLiteral G fStar (((d : ℝ) + 1) * Δ)) :
    IsGCNSmooth G fStar Δ := by
  intro i j hadj
  have h1 := hlit i j hadj
  rw [hreg i, hreg j] at h1 ⊢
  set s := Real.sqrt ((d : ℝ) + 1)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s * s = (d : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
  have hfactor : |fStar i / s - fStar j / s| * (s * s) = |s * fStar i - s * fStar j| := by
    have hpos2 : 0 < s * s := mul_pos hspos hspos
    rw [← abs_of_pos hpos2, ← abs_mul]
    congr 1
    field_simp [ne_of_gt hspos]
  rw [← hsq] at h1
  exact le_of_mul_le_mul_right (by linarith [hfactor, h1]) (mul_pos hspos hspos)

theorem isGCNSmooth_iff_isGraphSageSmooth_augDegInvSqrt [DecidableEq V] (fStar : V → ℝ) (Δ : ℝ) :
    IsGCNSmooth G fStar Δ ↔ IsGraphSageSmooth G (augDegInvSqrt G *ᵥ fStar) Δ := by
  simp [IsGCNSmooth, IsGraphSageSmooth]

end GCNSmoothness

section TopologyPredicates

/-- Local rooted-tree assumption (`\label{tree-structure}`, `camera-ready.tex:256-260`): the
subgraph induced by the $L$-hop closed ball $\mathcal{N}^L(i)$ (`G.closedBallGraph i L`) is a
tree, and every vertex in $\mathcal{N}^L(i)$ has edge degree $d$ in $G$. -/
structure IsLocallyRootedTree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) (i : V) (d : ℕ) : Prop where
  /-- The induced subgraph `G.closedBallGraph i L` on $\mathcal{N}^L(i)$ is a tree. -/
  isTree_induce : (G.closedBallGraph i L).IsTree
  /-- Every vertex in $\mathcal{N}^L(i)$ has edge degree $d$ in $G$. -/
  degree_eq : ∀ v ∈ G.closedBallFinset i L, G.degree v = d

/-- Attached-cycle hypothesis (`\label{circle-lem}`, `camera-ready.tex:274-279`): $G$ decomposes
into a cycle $\mathcal{C}$ of length $r \ge 3$ and a subgraph $\mathcal{H}$ meeting only at
$i = \mathcal{C} \cap \mathcal{H}$ with no edges connecting $\mathcal{C} \setminus \{i\}$ and
$\mathcal{H} \setminus \{i\}$. -/
def HasAttachedCycle [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) (r : ℕ) : Prop :=
  ∃ hr : 3 ≤ r, ∃ cycleVerts : Fin r ↪ V,
    cycleVerts ⟨0, by omega⟩ = i ∧
    (∀ k : Fin r,
      G.Adj (cycleVerts k) (cycleVerts ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) ∧
    (∀ k : Fin r, k.val ≠ 0 → G.degree (cycleVerts k) = 2)

theorem hasAttachedCycle_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) (r : ℕ) :
    HasAttachedCycle G i r ↔
      ∃ hr : 3 ≤ r, ∃ cycleVerts : Fin r ↪ V,
        cycleVerts ⟨0, by omega⟩ = i ∧
        (∀ k : Fin r,
          G.Adj (cycleVerts k) (cycleVerts ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) ∧
        (∀ k : Fin r, k.val ≠ 0 → G.degree (cycleVerts k) = 2) := by
  rfl

end TopologyPredicates

end RegressionModelAndTopologyPredicates

end Papers.arxiv_2410_20068
