module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Sérgio
   Pequito, "Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent
   Networks", arXiv:2410.20345 (v1), https://arxiv.org/abs/2410.20345. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Problem Formulation, Directed Network Graphs, and Quantized Laplacian Spectrum

This module formalizes the multi-agent distributed optimization problem, smoothness and
aggregate convexity assumptions, weighted directed communication graphs, and spectral gap
properties of logarithmically quantized graph Laplacians under standard Lean axioms.

## Main declarations

- **Weighted directed graphs and Laplacians**:
  `Papers.«arxiv-2410.20345».WeightedDigraph`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.IsWeightBalanced`,
  `Papers.«arxiv-2410.20345».DirectedReach`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.IsStronglyConnected`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.laplacian`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.laplacian_mulVec_one`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.one_vecMul_laplacian`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.dotProduct_laplacian_mulVec_eq`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.re_star_laplacian_mulVec_eq`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.const_of_sum_weight_mul_sq_eq_zero`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.laplacian_mulVec_eq_zero_iff`.
- **Algebraic connectivity and quantized Laplacian spectrum**:
  `Papers.«arxiv-2410.20345».WeightedDigraph.symmetricLaplacian`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.algebraicConnectivity`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.algebraicConnectivity_pos`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.quantizedLaplacian`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.quantizedLaplacian_zero_simple`,
  `Papers.«arxiv-2410.20345».WeightedDigraph.quantizedLaplacian_eigenvalue_re_le`.
- **Multi-agent consensus optimization and Hessian conditions**:
  `Papers.«arxiv-2410.20345».AgentVec`,
  `Papers.«arxiv-2410.20345».stackAgents`,
  `Papers.«arxiv-2410.20345».unstackAgents`,
  `Papers.«arxiv-2410.20345».consensusVec`,
  `Papers.«arxiv-2410.20345».globalObjective`,
  `Papers.«arxiv-2410.20345».gradVec`,
  `Papers.«arxiv-2410.20345».hessianMatrix`,
  `Papers.«arxiv-2410.20345».hessianMatrix_isSymm`,
  `Papers.«arxiv-2410.20345».fderiv_gradient_eq_hessian_mulVec`,
  `Papers.«arxiv-2410.20345».hasDerivAt_gradient_comp`,
  `Papers.«arxiv-2410.20345».agentBlockDiag`,
  `Papers.«arxiv-2410.20345».IsSmoothCost`,
  `Papers.«arxiv-2410.20345».HasAggregatePosDefHessian`,
  `Papers.«arxiv-2410.20345».HasUniformHessianUpperBound`,
  `Papers.«arxiv-2410.20345».isConsensusMinimizer_iff_sum_grad_eq_zero`,
  `Papers.«arxiv-2410.20345».eq_of_isConsensusMinimizer`.

## Source correspondence

Corresponds to `quant_revis3_revised_short2.tex`, Section II
(`\label{sec_prob}`: problem `\eqref{eq_prob}`, consensus optimality condition
$\sum_{i=1}^n \nabla f_i(\overline{\mathbf{x}}^*) = \mathbf{0}_m$, Assumption 1
`\label{ass_cost}` / `\eqref{eq_sum_df}`, Assumption 2 `\label{ass_net}`) and the Laplacian and
quantized-Laplacian eigenspectrum properties in Section III (`\label{sec_dyn}`).
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2410_20345

/-! ### Weighted Directed Graphs and Laplacians -/

/-- A finite weighted directed graph on `n` vertices with nonnegative off-diagonal edge weights
and zero self-loop weights. -/
@[ext]
structure WeightedDigraph (n : ℕ) where
  /-- Edge weight matrix $W = \{w_{ij}\}$, where $w_{ij} > 0$ encodes a directed edge $i \to j$. -/
  weight : Fin n → Fin n → ℝ
  /-- All edge weights are nonnegative. -/
  weight_nonneg : ∀ i j, 0 ≤ weight i j
  /-- Self-loops carry zero weight. -/
  diag_zero : ∀ i, weight i i = 0

/-- Directed reachability from vertex `i` to vertex `j` along edges of strictly positive weight. -/
inductive DirectedReach {n : ℕ} (G : WeightedDigraph n) : Fin n → Fin n → Prop where
  | refl (i : Fin n) : DirectedReach G i i
  | step {i k j : Fin n} (hik : 0 < G.weight i k) (hkj : DirectedReach G k j) :
      DirectedReach G i j

/-- Directed reachability is transitive. -/
lemma DirectedReach.trans {n : ℕ} {G : WeightedDigraph n} {i k j : Fin n}
    (hik : DirectedReach G i k) (hkj : DirectedReach G k j) :
    DirectedReach G i j := by
  induction hik with
  | refl _ => exact hkj
  | step h _ ih => exact .step h (ih hkj)

namespace WeightedDigraph

/-- A weighted directed graph is weight-balanced if the total outgoing weight at every vertex
equals its total incoming weight: $\sum_{j=1}^n w_{ij} = \sum_{j=1}^n w_{ji}$. -/
def IsWeightBalanced {n : ℕ} (G : WeightedDigraph n) : Prop :=
  ∀ i : Fin n, ∑ j : Fin n, G.weight i j = ∑ j : Fin n, G.weight j i

lemma isWeightBalanced_def {n : ℕ} (G : WeightedDigraph n) :
    G.IsWeightBalanced ↔ ∀ i : Fin n, ∑ j : Fin n, G.weight i j = ∑ j : Fin n, G.weight j i :=
  Iff.rfl

@[simp, grind =]
lemma isWeightBalanced_iff {n : ℕ} (G : WeightedDigraph n) :
    G.IsWeightBalanced ↔ ∀ i : Fin n, ∑ j : Fin n, G.weight i j = ∑ j : Fin n, G.weight j i :=
  Iff.rfl

/-- A weighted directed graph is strongly connected if every vertex can reach every other vertex
via a directed path of strictly positive edge weights. -/
def IsStronglyConnected {n : ℕ} (G : WeightedDigraph n) : Prop :=
  ∀ i j : Fin n, DirectedReach G i j

lemma isStronglyConnected_def {n : ℕ} (G : WeightedDigraph n) :
    G.IsStronglyConnected ↔ ∀ i j : Fin n, DirectedReach G i j :=
  Iff.rfl

@[simp, grind =]
lemma isStronglyConnected_iff {n : ℕ} (G : WeightedDigraph n) :
    G.IsStronglyConnected ↔ ∀ i j : Fin n, DirectedReach G i j :=
  Iff.rfl

/-- The negative-semidefinite graph Laplacian matrix $\overline{W}$ with off-diagonal entries
$\overline{w}_{ij} = w_{ij}$ ($i \neq j$) and diagonal entries
$\overline{w}_{ii} = -\sum_{k=1}^n w_{ik}$. -/
def laplacian {n : ℕ} (G : WeightedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then -(∑ k : Fin n, G.weight i k) else G.weight i j

lemma laplacian_apply {n : ℕ} (G : WeightedDigraph n) (i j : Fin n) :
    G.laplacian i j = if i = j then -(∑ k : Fin n, G.weight i k) else G.weight i j :=
  rfl

@[simp]
lemma laplacian_apply_diag {n : ℕ} (G : WeightedDigraph n) (i : Fin n) :
    G.laplacian i i = -(∑ k : Fin n, G.weight i k) := by
  simp [laplacian]

@[simp]
lemma laplacian_apply_of_ne {n : ℕ} (G : WeightedDigraph n) {i j : Fin n} (h : i ≠ j) :
    G.laplacian i j = G.weight i j := by
  simp [laplacian, h]

/-- Action of the graph Laplacian on a vector `x : Fin n → ℝ` expressed in edge-difference form:
$(\overline{W} x)_i = \sum_{j=1}^n w_{ij}(x_j - x_i)$. -/
lemma laplacian_mulVec_apply {n : ℕ} (G : WeightedDigraph n) (x : Fin n → ℝ) (i : Fin n) :
    (G.laplacian *ᵥ x) i = ∑ j : Fin n, G.weight i j * (x j - x i) := by
  rw [Matrix.mulVec, dotProduct]
  have h1 : ∑ j : Fin n, G.laplacian i j * x j =
      -(∑ k : Fin n, G.weight i k) * x i +
        ∑ j ∈ Finset.univ.erase i, G.weight i j * x j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), laplacian_apply_diag]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [laplacian_apply_of_ne G (Finset.ne_of_mem_erase hj).symm]
  have h2 : ∑ j ∈ Finset.univ.erase i, G.weight i j * x j =
      ∑ j : Fin n, G.weight i j * x j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => G.weight i j * x j) (Finset.mem_univ i),
      G.diag_zero i, zero_mul, zero_add]
  rw [h1, h2]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- The all-ones vector lies in the right kernel of the Laplacian: $\overline{W}\mathbf{1} = 0$. -/
theorem laplacian_mulVec_one {n : ℕ} (G : WeightedDigraph n) :
    G.laplacian *ᵥ (1 : Fin n → ℝ) = 0 := by
  ext i
  simp [laplacian_mulVec_apply]

/-- For a weight-balanced digraph, the all-ones vector lies in the left kernel of the graph
Laplacian: $\mathbf{1}^\top \overline{W} = 0$. -/
theorem one_vecMul_laplacian {n : ℕ} {G : WeightedDigraph n} (hbal : G.IsWeightBalanced) :
    (1 : Fin n → ℝ) ᵥ* G.laplacian = 0 := by
  ext j
  rw [Matrix.vecMul, dotProduct]
  simp only [Pi.one_apply, one_mul, Pi.zero_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), laplacian_apply_diag]
  have herase : ∑ i ∈ Finset.univ.erase j, G.laplacian i j = ∑ i : Fin n, G.weight i j := by
    have hcongr : ∑ i ∈ Finset.univ.erase j, G.laplacian i j =
        ∑ i ∈ Finset.univ.erase j, G.weight i j :=
      Finset.sum_congr rfl fun i hi =>
        laplacian_apply_of_ne G (Finset.ne_of_mem_erase hi)
    rw [hcongr, ← Finset.add_sum_erase Finset.univ (fun i => G.weight i j) (Finset.mem_univ j),
      G.diag_zero j, zero_add]
  rw [herase, ← hbal j, neg_add_cancel]

/-- Quadratic form identity for the Laplacian of a weight-balanced digraph:
$x^\top \overline{W} x = -\frac{1}{2} \sum_{i,j} w_{ij}(x_i - x_j)^2$. -/
theorem dotProduct_laplacian_mulVec_eq {n : ℕ} {G : WeightedDigraph n} (hbal : G.IsWeightBalanced)
    (x : Fin n → ℝ) :
    dotProduct x (G.laplacian *ᵥ x) =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2 := by
  let S1 : ℝ := ∑ i : Fin n, ∑ j : Fin n, G.weight i j * x i ^ 2
  let S2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, G.weight i j * x i * x j
  have hlhs : dotProduct x (G.laplacian *ᵥ x) = S2 - S1 := by
    calc
      dotProduct x (G.laplacian *ᵥ x)
          = ∑ i : Fin n, ∑ j : Fin n, (G.weight i j * x i * x j - G.weight i j * x i ^ 2) := by
            rw [dotProduct]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [laplacian_mulVec_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = S2 - S1 := by simp only [S1, S2, Finset.sum_sub_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, G.weight i j * x j ^ 2) = S1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← hbal j, Finset.sum_mul]
  have hsq : ∑ i : Fin n, ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2 = 2 * S1 - 2 * S2 := by
    have hexp : ∑ i : Fin n, ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2 =
        S1 + (∑ i : Fin n, ∑ j : Fin n, G.weight i j * x j ^ 2) - 2 * S2 := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2
            = ∑ i : Fin n, ∑ j : Fin n,
                (G.weight i j * x i ^ 2 + G.weight i j * x j ^ 2 -
                  2 * (G.weight i j * x i * x j)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = S1 + (∑ i : Fin n, ∑ j : Fin n, G.weight i j * x j ^ 2) - 2 * S2 := by
          simp only [S1, S2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hexp, hswap]
    ring
  rw [hlhs, hsq]
  ring

/-- The Laplacian quadratic form of a weight-balanced digraph is nonpositive:
$x^\top \overline{W} x \le 0$. -/
theorem dotProduct_laplacian_mulVec_nonpos {n : ℕ} {G : WeightedDigraph n}
    (hbal : G.IsWeightBalanced) (x : Fin n → ℝ) :
    dotProduct x (G.laplacian *ᵥ x) ≤ 0 := by
  rw [dotProduct_laplacian_mulVec_eq hbal x]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (G.weight_nonneg i j) (sq_nonneg _)
  linarith

/-- Complex Hermitian quadratic form identity for the Laplacian of a weight-balanced digraph:
$\mathrm{Re}(v^* \overline{W} v) = -\frac{1}{2} \sum_{i,j} w_{ij} \|v_i - v_j\|^2$. -/
theorem re_star_laplacian_mulVec_eq {n : ℕ} {G : WeightedDigraph n} (hbal : G.IsWeightBalanced)
    (v : Fin n → ℂ) :
    (dotProduct (star v) (G.laplacian.map Complex.ofReal *ᵥ v)).re =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.weight i j * ‖v i - v j‖ ^ 2 := by
  let a : Fin n → ℝ := fun i => (v i).re
  let b : Fin n → ℝ := fun i => (v i).im
  have hre : (dotProduct (star v) (G.laplacian.map Complex.ofReal *ᵥ v)).re =
      dotProduct a (G.laplacian *ᵥ a) + dotProduct b (G.laplacian *ᵥ b) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
      Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [a, b, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre, dotProduct_laplacian_mulVec_eq hbal a, dotProduct_laplacian_mulVec_eq hbal b]
  have hnorm : ∑ i : Fin n, ∑ j : Fin n, G.weight i j * ‖v i - v j‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, G.weight i j * (a i - a j) ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, G.weight i j * (b i - b j) ^ 2) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [a, b, Complex.sub_re, Complex.sub_im, sq]
    ring
  rw [hnorm]
  ring

/-- The real part of the complex Laplacian quadratic form is nonpositive for a weight-balanced
digraph. -/
theorem re_star_laplacian_mulVec_nonpos {n : ℕ} {G : WeightedDigraph n}
    (hbal : G.IsWeightBalanced) (v : Fin n → ℂ) :
    (dotProduct (star v) (G.laplacian.map Complex.ofReal *ᵥ v)).re ≤ 0 := by
  rw [re_star_laplacian_mulVec_eq hbal v]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, G.weight i j * ‖v i - v j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (G.weight_nonneg i j) (sq_nonneg _)
  linarith

/-- On a strongly connected weighted digraph, vanishing of the weighted edge-difference energy
$\sum_{i,j} w_{ij}(x_i - x_j)^2 = 0$ forces `x` to be constant across all vertices. -/
theorem const_of_sum_weight_mul_sq_eq_zero {n : ℕ} {G : WeightedDigraph n}
    (hconn : G.IsStronglyConnected) {x : Fin n → ℝ}
    (hsum : ∑ i : Fin n, ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2 = 0) :
    ∀ i j : Fin n, x i = x j := by
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (G.weight_nonneg i j) (sq_nonneg _)).mp hsum
  have hedge : ∀ i j : Fin n, 0 < G.weight i j → x i = x j := by
    intro i j hij
    have hcol : ∀ k ∈ (Finset.univ : Finset (Fin n)), G.weight i k * (x i - x k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (G.weight_nonneg i k) (sq_nonneg _)).mp (hrow i (Finset.mem_univ i))
    have h0 := hcol j (Finset.mem_univ j)
    rcases mul_eq_zero.mp h0 with hw | hsq
    · exact absurd hw hij.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  intro i j
  induction hconn i j with
  | refl _ => rfl
  | step hik _ ih => exact (hedge _ _ hik).trans ih

/-- Complex version of `const_of_sum_weight_mul_sq_eq_zero`: vanishing of
$\sum_{i,j} w_{ij} \|v_i - v_j\|^2$ on a strongly connected digraph forces `v` to be constant. -/
theorem const_of_sum_weight_mul_norm_sq_eq_zero {n : ℕ} {G : WeightedDigraph n}
    (hconn : G.IsStronglyConnected) {v : Fin n → ℂ}
    (hsum : ∑ i : Fin n, ∑ j : Fin n, G.weight i j * ‖v i - v j‖ ^ 2 = 0) :
    ∀ i j : Fin n, v i = v j := by
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∑ j : Fin n, G.weight i j * ‖v i - v j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (G.weight_nonneg i j) (sq_nonneg _)).mp hsum
  have hedge : ∀ i j : Fin n, 0 < G.weight i j → v i = v j := by
    intro i j hij
    have hcol : ∀ k ∈ (Finset.univ : Finset (Fin n)), G.weight i k * ‖v i - v k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (G.weight_nonneg i k) (sq_nonneg _)).mp (hrow i (Finset.mem_univ i))
    have h0 := hcol j (Finset.mem_univ j)
    rcases mul_eq_zero.mp h0 with hw | hsq
    · exact absurd hw hij.ne'
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  intro i j
  induction hconn i j with
  | refl _ => rfl
  | step hik _ ih => exact (hedge _ _ hik).trans ih

/-- On a strongly connected weight-balanced digraph with `0 < n`, the right kernel of the
Laplacian consists precisely of the constant vectors. -/
theorem laplacian_mulVec_eq_zero_iff {n : ℕ} {G : WeightedDigraph n}
    (hconn : G.IsStronglyConnected) (hbal : G.IsWeightBalanced) (hn : 0 < n) (x : Fin n → ℝ) :
    G.laplacian *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ => c := by
  constructor
  · intro hx
    have hdot : dotProduct x (G.laplacian *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [dotProduct_laplacian_mulVec_eq hbal x] at hdot
    have hsum : ∑ i : Fin n, ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2 = 0 := by linarith
    have hconst := const_of_sum_weight_mul_sq_eq_zero hconn hsum
    exact ⟨x ⟨0, hn⟩, funext fun i => hconst i ⟨0, hn⟩⟩
  · rintro ⟨c, rfl⟩
    have hc : (fun _ : Fin n => c) = c • (1 : Fin n → ℝ) := by ext; simp
    rw [hc, Matrix.mulVec_smul, laplacian_mulVec_one, smul_zero]

/-! ### Algebraic Connectivity and Quantized Laplacian Spectrum -/

/-- The symmetric positive-semidefinite mirror Laplacian
$L_{\mathrm{sym}} = -\frac{1}{2}(\overline{W} + \overline{W}^\top)$. -/
noncomputable def symmetricLaplacian {n : ℕ} (G : WeightedDigraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  -((1 / 2 : ℝ) • (G.laplacian + G.laplacianᵀ))

lemma symmetricLaplacian_isSymm {n : ℕ} (G : WeightedDigraph n) :
    G.symmetricLaplacian.IsSymm := by
  rw [Matrix.IsSymm, symmetricLaplacian]
  simp [add_comm]

lemma dotProduct_symmetricLaplacian_mulVec {n : ℕ} (G : WeightedDigraph n) (x : Fin n → ℝ) :
    dotProduct x (G.symmetricLaplacian *ᵥ x) = -dotProduct x (G.laplacian *ᵥ x) := by
  have htr : dotProduct x (G.laplacianᵀ *ᵥ x) = dotProduct x (G.laplacian *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [symmetricLaplacian, Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.add_mulVec, dotProduct_add, htr]
  simp only [smul_eq_mul]
  ring

theorem symmetricLaplacian_posSemidef {n : ℕ} {G : WeightedDigraph n}
    (hbal : G.IsWeightBalanced) :
    G.symmetricLaplacian.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact symmetricLaplacian_isSymm G
  · simp only [star_trivial, dotProduct_symmetricLaplacian_mulVec, neg_nonneg]
    exact dotProduct_laplacian_mulVec_nonpos hbal x

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {n : ℕ}
    (f : Fin n → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : Fin n, f i x) := by
  have h : ∀ s : Finset (Fin n), Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hadd : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := (hf a).add ih
      simpa [Finset.sum_insert ha] using hadd
  exact h Finset.univ

/-- Unit sphere inside the zero-sum hyperplane $\{x \in \mathbb{R}^n : x^\top \mathbf{1} = 0\}$. -/
private abbrev orthogOneUnitSphere (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | dotProduct x 1 = 0 ∧ dotProduct x x = 1}

private lemma orthogOneUnitSphere_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (orthogOneUnitSphere n).Nonempty := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let s : ℝ := 1 / Real.sqrt 2
  let x : Fin n → ℝ := fun i => if i = i₀ then s else if i = i₁ then -s else 0
  refine ⟨x, ?_, ?_⟩
  · rw [dotProduct]
    have h1 : ∑ i : Fin n, x i * (1 : Fin n → ℝ) i = ∑ i : Fin n, x i := by simp
    rw [h1, ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)]
    have hi₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i₀) x hi₁]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, x i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hne0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [x, hne0, hne1]
    rw [hrest]
    simp [x, h01.symm]
  · rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, x i * x i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hne0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [x, hne0, hne1]
    rw [hrest]
    have hsq : s * s = 1 / 2 := by
      simp only [s, one_div]
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp only [x, ite_true, h01.symm, ite_false, neg_mul_neg, hsq, add_zero]
    norm_num

private lemma orthogOneUnitSphere_isCompact (n : ℕ) :
    IsCompact (orthogOneUnitSphere n) := by
  have hcont1 : Continuous (fun x : Fin n → ℝ => dotProduct x 1) := by
    simp_rw [dotProduct]
    exact continuous_sum_univ _ fun i => (continuous_apply i).mul continuous_const
  have hcont2 : Continuous (fun x : Fin n → ℝ => dotProduct x x) := by
    simp_rw [dotProduct]
    exact continuous_sum_univ _ fun i => (continuous_apply i).mul (continuous_apply i)
  have hclosed : IsClosed (orthogOneUnitSphere n) :=
    (isClosed_eq hcont1 continuous_const).inter (isClosed_eq hcont2 continuous_const)
  have hsub : orthogOneUnitSphere n ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have hle : x i * x i ≤ ∑ j : Fin n, x j * x j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    rw [← dotProduct, hx.2] at hle
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  exact (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hclosed hsub

/-- Algebraic connectivity (Fiedler value) of the symmetric mirror Laplacian
$L_{\mathrm{sym}} = -\frac{1}{2}(\overline{W} + \overline{W}^\top)$, defined for $n \ge 2$ as
$\min \{ x^\top L_{\mathrm{sym}} x : x^\top \mathbf{1} = 0,\ \|x\|_2^2 = 1 \}$ and $0$ otherwise. -/
noncomputable def algebraicConnectivity {n : ℕ} (G : WeightedDigraph n) : ℝ :=
  if 2 ≤ n then
    sInf ((fun x : Fin n → ℝ => dotProduct x (G.symmetricLaplacian *ᵥ x)) ''
      {x : Fin n → ℝ | dotProduct x 1 = 0 ∧ dotProduct x x = 1})
  else 0

private lemma exists_minimizer_algebraicConnectivity {n : ℕ} (G : WeightedDigraph n)
    (hn : 2 ≤ n) :
    ∃ xMin ∈ orthogOneUnitSphere n,
      G.algebraicConnectivity = dotProduct xMin (G.symmetricLaplacian *ᵥ xMin) ∧
      ∀ x ∈ orthogOneUnitSphere n,
        G.algebraicConnectivity ≤ dotProduct x (G.symmetricLaplacian *ᵥ x) := by
  let qf : (Fin n → ℝ) → ℝ := fun x => dotProduct x (G.symmetricLaplacian *ᵥ x)
  have hcont : Continuous qf := by
    simp_rw [qf, dotProduct, Matrix.mulVec, dotProduct]
    exact continuous_sum_univ _ fun i =>
      (continuous_apply i).mul <| continuous_sum_univ _ fun j =>
        continuous_const.mul (continuous_apply j)
  obtain ⟨xMin, hxMin_mem, hxMin_min⟩ :=
    (orthogOneUnitSphere_isCompact n).exists_isMinOn
      (orthogOneUnitSphere_nonempty hn) hcont.continuousOn
  have hne : (qf '' orthogOneUnitSphere n).Nonempty := ⟨qf xMin, xMin, hxMin_mem, rfl⟩
  have hbdd : BddBelow (qf '' orthogOneUnitSphere n) :=
    ⟨qf xMin, by rintro _ ⟨x, hx, rfl⟩; exact hxMin_min hx⟩
  have hsInf : sInf (qf '' orthogOneUnitSphere n) = qf xMin :=
    le_antisymm (csInf_le hbdd ⟨xMin, hxMin_mem, rfl⟩)
      (le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact hxMin_min hx))
  have halg : G.algebraicConnectivity = qf xMin := by
    rw [algebraicConnectivity]
    split_ifs
    exact hsInf
  exact ⟨xMin, hxMin_mem, halg, fun x hx => halg ▸ hxMin_min hx⟩

/-- Rayleigh-quotient lower bound for the algebraic connectivity on the zero-sum hyperplane:
when `2 ≤ n` and $y^\top \mathbf{1} = 0$,
$\lambda_2(L_{\mathrm{sym}}) \, \|y\|_2^2 \le y^\top L_{\mathrm{sym}} y$. -/
theorem algebraicConnectivity_mul_dotProduct_le {n : ℕ} (G : WeightedDigraph n) (hn : 2 ≤ n)
    {y : Fin n → ℝ} (hy : dotProduct y 1 = 0) :
    G.algebraicConnectivity * dotProduct y y ≤ dotProduct y (G.symmetricLaplacian *ᵥ y) := by
  rcases eq_or_ne y 0 with rfl | hne
  · simp
  · have hpos : 0 < dotProduct y y := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ => mul_self_nonneg (y i)) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    let r : ℝ := Real.sqrt (dotProduct y y)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = dotProduct y y := Real.sq_sqrt hpos.le
    let x : Fin n → ℝ := r⁻¹ • y
    have hx_mem : x ∈ orthogOneUnitSphere n := by
      refine ⟨?_, ?_⟩
      · simp [x, smul_dotProduct, hy]
      · simp only [x, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← mul_assoc, ← sq, inv_pow, ← hr_sq, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
    obtain ⟨_, _, _, hmin⟩ := exists_minimizer_algebraicConnectivity G hn
    have hle := hmin x hx_mem
    simp only [x, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hle
    have hle' : G.algebraicConnectivity ≤ r⁻¹ ^ 2 * dotProduct y (G.symmetricLaplacian *ᵥ y) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle' hpos.le
    rw [mul_comm]
    calc
      dotProduct y y * G.algebraicConnectivity
          ≤ dotProduct y y * (r⁻¹ ^ 2 * dotProduct y (G.symmetricLaplacian *ᵥ y)) := hmul
      _ = (r ^ 2 * r⁻¹ ^ 2) * dotProduct y (G.symmetricLaplacian *ᵥ y) := by rw [hr_sq]; ring
      _ = dotProduct y (G.symmetricLaplacian *ᵥ y) := by
          rw [← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul]

/-- For a strongly connected weight-balanced digraph on `n ≥ 2` vertices, the algebraic
connectivity is strictly positive. -/
theorem algebraicConnectivity_pos {n : ℕ} {G : WeightedDigraph n} (hn : 2 ≤ n)
    (hconn : G.IsStronglyConnected) (hbal : G.IsWeightBalanced) :
    0 < G.algebraicConnectivity := by
  obtain ⟨xMin, hxMin_mem, halg, _⟩ := exists_minimizer_algebraicConnectivity G hn
  rw [halg, dotProduct_symmetricLaplacian_mulVec, dotProduct_laplacian_mulVec_eq hbal xMin]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, G.weight i j * (xMin i - xMin j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (G.weight_nonneg i j) (sq_nonneg _)
  rcases eq_or_lt_of_le hnonneg with heq | hpos
  · exfalso
    have hconst := const_of_sum_weight_mul_sq_eq_zero hconn heq.symm
    let i₀ : Fin n := ⟨0, by omega⟩
    let c : ℝ := xMin i₀
    have hx_eq : xMin = fun _ => c := funext fun i => hconst i i₀
    have hdot1 : dotProduct xMin 1 = (n : ℝ) * c := by
      rw [hx_eq, dotProduct]
      simp
    rw [hxMin_mem.1] at hdot1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc0 : c = 0 := (mul_eq_zero.mp hdot1.symm).resolve_left hn_ne
    have hx0 : xMin = 0 := by ext i; rw [hx_eq, hc0]; rfl
    have hnorm := hxMin_mem.2
    rw [hx0, dotProduct_zero] at hnorm
    exact zero_ne_one hnorm
  · linarith

/-- The quantized graph Laplacian $L_q = \overline{W} \mathrm{diag}(q)$ associated with
positive entrywise quantization ratios $q : \mathrm{Fin} n \to \mathbb{R}$. -/
def quantizedLaplacian {n : ℕ} (G : WeightedDigraph n) (q : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  G.laplacian * Matrix.diagonal q

lemma quantizedLaplacian_mulVec {n : ℕ} (G : WeightedDigraph n) (q x : Fin n → ℝ) :
    G.quantizedLaplacian q *ᵥ x = G.laplacian *ᵥ fun i => q i * x i := by
  rw [quantizedLaplacian, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  exact Matrix.mulVec_diagonal q x i

/-- On a strongly connected weight-balanced digraph with `2 ≤ n` and positive quantization
ratios `q`, the zero eigenvalue of $L_q = \overline{W} \mathrm{diag}(q)$ has geometric
multiplicity $1$ (kernel spanned by $i \mapsto q_i^{-1}$) and admits no generalized eigenvector
solving $L_q w = (q_i^{-1})_i$. -/
theorem quantizedLaplacian_zero_simple {n : ℕ} {G : WeightedDigraph n} (hn : 2 ≤ n)
    (hconn : G.IsStronglyConnected) (hbal : G.IsWeightBalanced)
    {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    (∀ x : Fin n → ℝ,
      G.quantizedLaplacian q *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • fun i => (q i)⁻¹) ∧
    (∀ w : Fin n → ℝ, G.quantizedLaplacian q *ᵥ w ≠ fun i => (q i)⁻¹) := by
  refine ⟨fun x => ?_, fun w hw => ?_⟩
  · constructor
    · intro hx
      rw [quantizedLaplacian_mulVec,
        laplacian_mulVec_eq_zero_iff hconn hbal (by omega)] at hx
      obtain ⟨c, hc⟩ := hx
      refine ⟨c, funext fun i => ?_⟩
      have hi : q i * x i = c := congrFun hc i
      rw [mul_comm] at hi
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (eq_mul_inv_iff_mul_eq₀ (hq i).ne').mpr hi
    · rintro ⟨c, rfl⟩
      rw [quantizedLaplacian_mulVec]
      have hvec : (fun i => q i * (c • fun j => (q j)⁻¹) i) = c • (1 : Fin n → ℝ) := by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
        rw [mul_left_comm, mul_inv_cancel₀ (hq i).ne', mul_one]
      rw [hvec, Matrix.mulVec_smul, laplacian_mulVec_one, smul_zero]
  · have hleft : dotProduct (1 : Fin n → ℝ) (G.quantizedLaplacian q *ᵥ w) = 0 := by
      rw [quantizedLaplacian_mulVec, Matrix.dotProduct_mulVec,
        one_vecMul_laplacian hbal, zero_dotProduct]
    rw [hw, dotProduct] at hleft
    have hpos : 0 < ∑ i : Fin n, (1 : Fin n → ℝ) i * (q i)⁻¹ := by
      refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      simp only [Pi.one_apply, one_mul, inv_pos]
      exact hq i
    linarith

private lemma map_ofReal_mul {l m k : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m k ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma one_vecMul_laplacian_complex {n : ℕ} {G : WeightedDigraph n}
    (hbal : G.IsWeightBalanced) :
    (1 : Fin n → ℂ) ᵥ* G.laplacian.map Complex.ofReal = 0 := by
  ext j
  rw [Matrix.vecMul, dotProduct]
  simp only [Pi.one_apply, one_mul, Matrix.map_apply, Pi.zero_apply]
  have hsum : ∑ i : Fin n, (G.laplacian i j : ℂ) =
      Complex.ofReal (∑ i : Fin n, G.laplacian i j) := by
    simp [Complex.ofReal_sum]
  rw [hsum]
  have h0 : ∑ i : Fin n, G.laplacian i j = 0 := by
    simpa [Matrix.vecMul, dotProduct] using congrFun (one_vecMul_laplacian hbal) j
  rw [h0, Complex.ofReal_zero]

/-- Spectral gap bound for the quantized Laplacian $L_q = \overline{W} \mathrm{diag}(q)$:
for `2 ≤ n`, strongly connected weight-balanced `G`, and `q i ≥ qMin > 0`, every nonzero complex
eigenvalue $\mu$ of $L_q$ satisfies
$\mathrm{Re}(\mu) \le -\frac{q_{\min}}{2} \lambda_2(L_{\mathrm{sym}}) < 0$. -/
theorem quantizedLaplacian_eigenvalue_re_le {n : ℕ} {G : WeightedDigraph n} (hn : 2 ≤ n)
    (hconn : G.IsStronglyConnected) (hbal : G.IsWeightBalanced)
    {qMin : ℝ} (hqMin : 0 < qMin) {q : Fin n → ℝ} (hq : ∀ i, qMin ≤ q i)
    {μ : ℂ} (hμ : μ ≠ 0) {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : (G.quantizedLaplacian q).map Complex.ofReal *ᵥ v = μ • v) :
    μ.re ≤ -(qMin / 2) * G.algebraicConnectivity ∧
      -(qMin / 2) * G.algebraicConnectivity < 0 := by
  have hq_pos : ∀ i, 0 < q i := fun i => hqMin.trans_le (hq i)
  have halg_pos : 0 < G.algebraicConnectivity := algebraicConnectivity_pos hn hconn hbal
  have hneg : -(qMin / 2) * G.algebraicConnectivity < 0 := by nlinarith
  refine ⟨?_, hneg⟩
  let u : Fin n → ℂ := fun i => (q i : ℂ) * v i
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hv
    ext i
    have hi : (q i : ℂ) * v i = 0 := congrFun hu0 i
    have hqi : (q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq_pos i).ne'
    exact (mul_eq_zero.mp hi).resolve_left hqi
  have hv_eq : ∀ i, v i = ((q i)⁻¹ : ℂ) * u i := by
    intro i
    have hqi : (q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq_pos i).ne'
    have hinv : ((q i : ℂ))⁻¹ * (q i : ℂ) = 1 := inv_mul_cancel₀ hqi
    simp only [u]
    rw [← mul_assoc, hinv, one_mul]
  have hLu : G.laplacian.map Complex.ofReal *ᵥ u = μ • v := by
    have hmap : (G.quantizedLaplacian q).map Complex.ofReal =
        G.laplacian.map Complex.ofReal * Matrix.diagonal (fun i => (q i : ℂ)) := by
      rw [quantizedLaplacian, map_ofReal_mul]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    have hdiag : Matrix.diagonal (fun i => (q i : ℂ)) *ᵥ v = u :=
      funext fun i => Matrix.mulVec_diagonal (fun i => (q i : ℂ)) v i
    rw [hmap, ← Matrix.mulVec_mulVec, hdiag] at heig
    exact heig
  have horth : ∑ i : Fin n, ((q i)⁻¹ : ℂ) * u i = 0 := by
    have h1 : dotProduct (1 : Fin n → ℂ) (G.laplacian.map Complex.ofReal *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec, one_vecMul_laplacian_complex hbal, zero_dotProduct]
    rw [hLu, dotProduct_smul, smul_eq_mul] at h1
    have hsum1 : dotProduct (1 : Fin n → ℂ) v = ∑ i : Fin n, ((q i)⁻¹ : ℂ) * u i := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hv_eq i]
    rw [hsum1] at h1
    exact (mul_eq_zero.mp h1).resolve_left hμ
  let D : ℝ := ∑ i : Fin n, (q i)⁻¹ * ‖u i‖ ^ 2
  have hD_pos : 0 < D := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (inv_nonneg.mpr (hq_pos i).le) (sq_nonneg _)) ?_
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
    exact ⟨i₀, Finset.mem_univ i₀,
      mul_pos (inv_pos.mpr (hq_pos i₀)) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
  have hid :
      μ.re * D = -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.weight i j * ‖u i - u j‖ ^ 2 := by
    have hdot : dotProduct (star u) (G.laplacian.map Complex.ofReal *ᵥ u) =
        μ * Complex.ofReal D := by
      rw [hLu, dotProduct]
      dsimp only [D]
      rw [Complex.ofReal_sum]
      simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv_eq i, Complex.ofReal_mul, Complex.ofReal_inv, RCLike.star_def]
      have hconj : starRingEnd ℂ (u i) * u i = Complex.ofReal (‖u i‖ ^ 2) := by
        rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
      calc
        starRingEnd ℂ (u i) * (μ * ((↑(q i))⁻¹ * u i))
            = μ * ((↑(q i))⁻¹ * (starRingEnd ℂ (u i) * u i)) := by ring
        _ = μ * ((↑(q i))⁻¹ * ↑(‖u i‖ ^ 2)) := by rw [hconj]
    have hre := congrArg Complex.re hdot
    rw [re_star_laplacian_mulVec_eq hbal u, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hre
    exact hre.symm
  let uBar : ℂ := ((n : ℂ)⁻¹) * ∑ i : Fin n, u i
  let w : Fin n → ℂ := fun i => u i - uBar
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, uBar]
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]
  have hw_rayleigh : G.algebraicConnectivity * (∑ i : Fin n, ‖w i‖ ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.weight i j * ‖u i - u j‖ ^ 2 := by
    let wre : Fin n → ℝ := fun i => (w i).re
    let wim : Fin n → ℝ := fun i => (w i).im
    have hwre_sum : dotProduct wre 1 = 0 := by
      rw [dotProduct]
      simpa [wre, Complex.re_sum] using congrArg Complex.re hw_sum
    have hwim_sum : dotProduct wim 1 = 0 := by
      rw [dotProduct]
      simpa [wim, Complex.re_sum] using congrArg Complex.im hw_sum
    have h1 := algebraicConnectivity_mul_dotProduct_le G hn hwre_sum
    have h2 := algebraicConnectivity_mul_dotProduct_le G hn hwim_sum
    rw [dotProduct_symmetricLaplacian_mulVec, dotProduct_laplacian_mulVec_eq hbal wre] at h1
    rw [dotProduct_symmetricLaplacian_mulVec, dotProduct_laplacian_mulVec_eq hbal wim] at h2
    have hnorm_w : ∑ i : Fin n, ‖w i‖ ^ 2 = dotProduct wre wre + dotProduct wim wim := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hdiff_w : ∑ i : Fin n, ∑ j : Fin n, G.weight i j * ‖u i - u j‖ ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, G.weight i j * (wre i - wre j) ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, G.weight i j * (wim i - wim j) ^ 2) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : u i - u j = w i - w j := by simp [w]
      rw [hij, Complex.sq_norm, Complex.normSq_apply]
      simp only [wre, wim, Complex.sub_re, Complex.sub_im, sq]
      ring
    rw [hnorm_w, mul_add, hdiff_w]
    linarith
  have hD_le : D ≤ qMin⁻¹ * ∑ i : Fin n, ‖w i‖ ^ 2 := by
    have hshift : D ≤ ∑ i : Fin n, (q i)⁻¹ * ‖w i‖ ^ 2 := by
      have hexp : ∑ i : Fin n, (q i)⁻¹ * ‖w i‖ ^ 2 =
          D - 2 * ((∑ i : Fin n, ((q i)⁻¹ : ℂ) * star (u i)) * uBar).re +
            (∑ i : Fin n, (q i)⁻¹) * ‖uBar‖ ^ 2 := by
        calc
          ∑ i : Fin n, (q i)⁻¹ * ‖w i‖ ^ 2
              = ∑ i : Fin n,
                  ((q i)⁻¹ * ‖u i‖ ^ 2 - 2 * (((q i)⁻¹ : ℂ) * star (u i) * uBar).re +
                    (q i)⁻¹ * ‖uBar‖ ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hnsq : ‖w i‖ ^ 2 =
                    ‖u i‖ ^ 2 - 2 * (star (u i) * uBar).re + ‖uBar‖ ^ 2 := by
                  dsimp only [w]
                  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
                  simp [Complex.normSq_apply, RCLike.star_def]
                  ring
                have hre_mul : (((q i)⁻¹ : ℂ) * star (u i) * uBar).re =
                    (q i)⁻¹ * (star (u i) * uBar).re := by
                  rw [mul_assoc, ← Complex.ofReal_inv, Complex.mul_re]
                  simp
                rw [hnsq, hre_mul]
                ring
          _ = D - 2 * ((∑ i : Fin n, ((q i)⁻¹ : ℂ) * star (u i)) * uBar).re +
                (∑ i : Fin n, (q i)⁻¹) * ‖uBar‖ ^ 2 := by
              dsimp only [D]
              have hmid : ∑ i : Fin n, (((q i)⁻¹ : ℂ) * star (u i) * uBar).re =
                  ((∑ i : Fin n, ((q i)⁻¹ : ℂ) * star (u i)) * uBar).re := by
                rw [Finset.sum_mul, Complex.re_sum]
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                ← Finset.sum_mul, hmid]
      have hstar_zero : ∑ i : Fin n, ((q i)⁻¹ : ℂ) * star (u i) = 0 := by
        have h := congrArg star horth
        simpa [star_sum] using h
      have hnonneg_tail : 0 ≤ (∑ i : Fin n, (q i)⁻¹) * ‖uBar‖ ^ 2 :=
        mul_nonneg (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hq_pos i).le) (sq_nonneg _)
      rw [hstar_zero, zero_mul, Complex.zero_re, mul_zero, sub_zero] at hexp
      linarith
    have hq_inv : ∑ i : Fin n, (q i)⁻¹ * ‖w i‖ ^ 2 ≤ qMin⁻¹ * ∑ i : Fin n, ‖w i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hqMin (hq i)) (sq_nonneg _)
    exact hshift.trans hq_inv
  have hqMinD : qMin * D ≤ ∑ i : Fin n, ‖w i‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hD_le hqMin.le
    rwa [← mul_assoc, mul_inv_cancel₀ hqMin.ne', one_mul] at this
  have hchain : (qMin * G.algebraicConnectivity) * D ≤ (-μ.re) * D := by
    calc
      (qMin * G.algebraicConnectivity) * D
          = G.algebraicConnectivity * (qMin * D) := by ring
      _ ≤ G.algebraicConnectivity * (∑ i : Fin n, ‖w i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hqMinD halg_pos.le
      _ ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.weight i j * ‖u i - u j‖ ^ 2 := hw_rayleigh
      _ = (-μ.re) * D := by linarith [hid]
  have htight : qMin * G.algebraicConnectivity ≤ -μ.re :=
    le_of_mul_le_mul_right hchain hD_pos
  nlinarith

end WeightedDigraph

export WeightedDigraph (laplacian_mulVec_one one_vecMul_laplacian dotProduct_laplacian_mulVec_eq
  dotProduct_laplacian_mulVec_nonpos re_star_laplacian_mulVec_eq re_star_laplacian_mulVec_nonpos
  const_of_sum_weight_mul_sq_eq_zero const_of_sum_weight_mul_norm_sq_eq_zero
  laplacian_mulVec_eq_zero_iff symmetricLaplacian symmetricLaplacian_isSymm
  symmetricLaplacian_posSemidef algebraicConnectivity algebraicConnectivity_mul_dotProduct_le
  algebraicConnectivity_pos quantizedLaplacian quantizedLaplacian_mulVec
  quantizedLaplacian_zero_simple quantizedLaplacian_eigenvalue_re_le)

/-! ### Multi-Agent Consensus Optimization and Hessian Conditions -/

/-- Local Euclidean state space $\mathbb{R}^m$ of a single agent. -/
abbrev AgentVec (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Stack `n` agent vectors in `AgentVec m` into a flat coordinate vector on `Fin n × Fin m`. -/
def stackAgents {n m : ℕ} (x : Fin n → AgentVec m) : Fin n × Fin m → ℝ :=
  fun p => (x p.1).ofLp p.2

/-- Unstack a flat coordinate vector on `Fin n × Fin m` into `n` agent vectors in `AgentVec m`. -/
def unstackAgents {n m : ℕ} (v : Fin n × Fin m → ℝ) : Fin n → AgentVec m :=
  fun i => WithLp.toLp 2 (fun k => v (i, k))

@[simp]
lemma stackAgents_apply {n m : ℕ} (x : Fin n → AgentVec m) (p : Fin n × Fin m) :
    stackAgents x p = (x p.1).ofLp p.2 :=
  rfl

@[simp]
lemma unstackAgents_apply {n m : ℕ} (v : Fin n × Fin m → ℝ) (i : Fin n) (k : Fin m) :
    (unstackAgents v i).ofLp k = v (i, k) :=
  rfl

@[simp]
lemma unstackAgents_stackAgents {n m : ℕ} (x : Fin n → AgentVec m) :
    unstackAgents (stackAgents x) = x := by
  ext i k
  rfl

@[simp]
lemma stackAgents_unstackAgents {n m : ℕ} (v : Fin n × Fin m → ℝ) :
    stackAgents (unstackAgents v) = v := by
  ext ⟨i, k⟩
  rfl

@[simp]
lemma stackAgents_zero {n m : ℕ} : stackAgents (0 : Fin n → AgentVec m) = 0 :=
  rfl

@[simp]
lemma stackAgents_add {n m : ℕ} (x y : Fin n → AgentVec m) :
    stackAgents (x + y) = stackAgents x + stackAgents y :=
  rfl

@[simp]
lemma stackAgents_sub {n m : ℕ} (x y : Fin n → AgentVec m) :
    stackAgents (x - y) = stackAgents x - stackAgents y :=
  rfl

@[simp]
lemma stackAgents_smul {n m : ℕ} (c : ℝ) (x : Fin n → AgentVec m) :
    stackAgents (c • x) = c • stackAgents x :=
  rfl

@[simp]
lemma unstackAgents_zero {n m : ℕ} : unstackAgents (0 : Fin n × Fin m → ℝ) = 0 :=
  rfl

@[simp]
lemma unstackAgents_add {n m : ℕ} (u v : Fin n × Fin m → ℝ) :
    unstackAgents (u + v) = unstackAgents u + unstackAgents v :=
  rfl

@[simp]
lemma unstackAgents_sub {n m : ℕ} (u v : Fin n × Fin m → ℝ) :
    unstackAgents (u - v) = unstackAgents u - unstackAgents v :=
  rfl

@[simp]
lemma unstackAgents_smul {n m : ℕ} (c : ℝ) (v : Fin n × Fin m → ℝ) :
    unstackAgents (c • v) = c • unstackAgents v :=
  rfl

/-- Consensus state $\mathbf{1}_n \otimes \overline{x}$ assigning `xBar` to every agent. -/
def consensusVec {n m : ℕ} (xBar : AgentVec m) : Fin n → AgentVec m :=
  fun _ => xBar

@[simp]
lemma consensusVec_apply {n m : ℕ} (xBar : AgentVec m) (i : Fin n) :
    consensusVec xBar i = xBar :=
  rfl

/-- Global multi-agent objective $F(x) = \sum_{i=1}^n f_i(x_i)$. -/
def globalObjective {n m : ℕ} (f : Fin n → AgentVec m → ℝ) (x : Fin n → AgentVec m) : ℝ :=
  ∑ i : Fin n, f i (x i)

lemma globalObjective_def {n m : ℕ} (f : Fin n → AgentVec m → ℝ) (x : Fin n → AgentVec m) :
    globalObjective f x = ∑ i : Fin n, f i (x i) :=
  rfl

@[simp]
lemma globalObjective_consensusVec {n m : ℕ} (f : Fin n → AgentVec m → ℝ) (xBar : AgentVec m) :
    globalObjective f (consensusVec xBar) = ∑ i : Fin n, f i xBar :=
  rfl

/-- Euclidean gradient $\nabla g(z) \in \mathbb{R}^m$ of $g : \mathbb{R}^m \to \mathbb{R}$. -/
noncomputable def gradVec {m : ℕ} (g : AgentVec m → ℝ) (z : AgentVec m) : AgentVec m :=
  gradient g z

lemma gradVec_def {m : ℕ} (g : AgentVec m → ℝ) (z : AgentVec m) :
    gradVec g z = gradient g z :=
  rfl

/-- Hessian matrix $\nabla^2 g(z) \in \mathbb{R}^{m \times m}$ whose $(k, l)$-entry is the second
directional derivative $D^2 g(z)(e_k, e_l)$. -/
noncomputable def hessianMatrix {m : ℕ} (g : AgentVec m → ℝ) (z : AgentVec m) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun k l =>
    fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single l 1)) z (EuclideanSpace.single k 1)

lemma hessianMatrix_apply {m : ℕ} (g : AgentVec m → ℝ) (z : AgentVec m) (k l : Fin m) :
    hessianMatrix g z k l =
      fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single l 1)) z (EuclideanSpace.single k 1) :=
  rfl

private lemma fderiv_apply_fderiv {m : ℕ} {g : AgentVec m → ℝ} (hg : ContDiff ℝ 2 g)
    (z v w : AgentVec m) :
    fderiv ℝ (fun y => fderiv ℝ g y w) z v = fderiv ℝ (fderiv ℝ g) z v w := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right le_rfl).differentiable one_ne_zero) z
  let ev : (AgentVec m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hcomp : HasFDerivAt (fun y => ev (fderiv ℝ g y)) (ev.comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    ev.hasFDerivAt.comp z hdiff.hasFDerivAt
  exact DFunLike.congr_fun hcomp.fderiv v

/-- The Hessian matrix of a $C^2$ function on `AgentVec m` is symmetric. -/
theorem hessianMatrix_isSymm {m : ℕ} {g : AgentVec m → ℝ} (hg : ContDiff ℝ 2 g)
    (z : AgentVec m) :
    (hessianMatrix g z).IsSymm := by
  ext k l
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply,
    fderiv_apply_fderiv hg, fderiv_apply_fderiv hg]
  have hsymm := (hg.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  exact hsymm.eq (EuclideanSpace.single l 1) (EuclideanSpace.single k 1)

private lemma fderiv_gradient_apply {m : ℕ} {g : AgentVec m → ℝ} (hg : ContDiff ℝ 2 g)
    (z v : AgentVec m) :
    fderiv ℝ (gradient g) z v =
      (InnerProductSpace.toDual ℝ (AgentVec m)).symm (fderiv ℝ (fderiv ℝ g) z v) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right le_rfl).differentiable one_ne_zero) z
  let e : (AgentVec m →L[ℝ] ℝ) →L[ℝ] AgentVec m :=
    (InnerProductSpace.toDual ℝ (AgentVec m)).symm.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y => e (fderiv ℝ g y)) (e.comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    e.hasFDerivAt.comp z hdiff.hasFDerivAt
  have hgrad : gradient g = fun y => e (fderiv ℝ g y) := rfl
  rw [hgrad]
  exact DFunLike.congr_fun hcomp.fderiv v

/-- The Fréchet derivative of `gradient g` at `z` in direction `v` equals multiplication of
`v` by `hessianMatrix g z`. -/
theorem fderiv_gradient_eq_hessian_mulVec {m : ℕ} {g : AgentVec m → ℝ} (hg : ContDiff ℝ 2 g)
    (z v : AgentVec m) :
    (fderiv ℝ (gradient g) z v).ofLp = hessianMatrix g z *ᵥ v.ofLp := by
  ext k
  have hk : (fderiv ℝ (gradient g) z v).ofLp k =
      ⟪EuclideanSpace.single k (1 : ℝ), fderiv ℝ (gradient g) z v⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [hk, real_inner_comm, fderiv_gradient_apply hg, InnerProductSpace.toDual_symm_apply]
  have hv : v = ∑ l : Fin m, (v.ofLp l) • EuclideanSpace.single l (1 : ℝ) := by
    ext j
    have hsum_ofLp : ∀ s : Finset (Fin m),
        (∑ l ∈ s, (v.ofLp l) • EuclideanSpace.single l (1 : ℝ)).ofLp j =
          ∑ l ∈ s, (v.ofLp l) * (EuclideanSpace.single l (1 : ℝ)).ofLp j := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg (v.ofLp a * (EuclideanSpace.single a (1 : ℝ)).ofLp j + ·) ih
    rw [hsum_ofLp Finset.univ, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have h0 : (EuclideanSpace.single b (1 : ℝ)).ofLp j = 0 := by
        simp [hb.symm]
      rw [h0, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hsymm := (hg.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  conv_lhs => rw [hv]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
    hsymm.eq (EuclideanSpace.single l 1) (EuclideanSpace.single k 1),
    ← fderiv_apply_fderiv hg, hessianMatrix_apply]

/-- Chain rule for `gradient g` along a differentiable curve $t \mapsto x(t)$:
$\frac{d}{dt} \nabla g(x(t)) = \nabla^2 g(x(t)) \dot{x}(t)$. -/
theorem hasDerivAt_gradient_comp {m : ℕ} {g : AgentVec m → ℝ} (hg : ContDiff ℝ 2 g)
    {x : ℝ → AgentVec m} {x' : AgentVec m} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => gradient g (x s))
      (WithLp.toLp 2 (hessianMatrix g (x t) *ᵥ x'.ofLp)) t := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) (x t) :=
    ((hg.fderiv_right le_rfl).differentiable one_ne_zero) (x t)
  let e : (AgentVec m →L[ℝ] ℝ) →L[ℝ] AgentVec m :=
    (InnerProductSpace.toDual ℝ (AgentVec m)).symm.toContinuousLinearMap
  have hgrad_diff : DifferentiableAt ℝ (gradient g) (x t) :=
    e.differentiableAt.comp (x t) hdiff
  have hcomp := hgrad_diff.hasFDerivAt.comp_hasDerivAt t hx
  have heq : fderiv ℝ (gradient g) (x t) x' = WithLp.toLp 2 (hessianMatrix g (x t) *ᵥ x'.ofLp) := by
    ext k
    exact congrFun (fderiv_gradient_eq_hessian_mulVec hg (x t) x') k
  simpa [Function.comp_def, heq] using hcomp

/-- Block-diagonal matrix $\mathrm{diag}(H_1, \dots, H_n)$ acting independently on each
agent's $\mathbb{R}^m$ block inside $\mathbb{R}^{nm}$. -/
def agentBlockDiag {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then H p.1 p.2 q.2 else 0

@[simp]
lemma agentBlockDiag_apply {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (p q : Fin n × Fin m) :
    agentBlockDiag H p q = if p.1 = q.1 then H p.1 p.2 q.2 else 0 :=
  rfl

@[simp]
lemma agentBlockDiag_mulVec {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin n × Fin m → ℝ) (p : Fin n × Fin m) :
    (agentBlockDiag H *ᵥ v) p = (H p.1 *ᵥ fun l => v (p.1, l)) p.2 := by
  rcases p with ⟨i, k⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      ∑ l : Fin m, agentBlockDiag H (i, k) (j, l) * v (j, l) = 0 := by
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l _ => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [hij]
  rw [hrest, add_zero]
  simp [Matrix.mulVec, dotProduct]

@[simp]
lemma agentBlockDiag_one {n m : ℕ} :
    agentBlockDiag (fun _ : Fin n => (1 : Matrix (Fin m) (Fin m) ℝ)) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [Matrix.one_apply, Prod.ext_iff, hij, hkl]

@[simp]
lemma agentBlockDiag_transpose {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ) :
    (agentBlockDiag H)ᵀ = agentBlockDiag (fun i => (H i)ᵀ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Smoothness condition on local agent objectives: every $f_i$ is $C^2$ on $\mathbb{R}^m$. -/
def IsSmoothCost {n m : ℕ} (f : Fin n → AgentVec m → ℝ) : Prop :=
  ∀ i : Fin n, ContDiff ℝ 2 (f i)

lemma isSmoothCost_def {n m : ℕ} (f : Fin n → AgentVec m → ℝ) :
    IsSmoothCost f ↔ ∀ i : Fin n, ContDiff ℝ 2 (f i) :=
  Iff.rfl

@[simp, grind =]
lemma isSmoothCost_iff {n m : ℕ} (f : Fin n → AgentVec m → ℝ) :
    IsSmoothCost f ↔ ∀ i : Fin n, ContDiff ℝ 2 (f i) :=
  Iff.rfl

/-- Aggregate strong-convexity Hessian condition: for all $x = (x_1, \dots, x_n)$,
$\sum_{i=1}^n \nabla^2 f_i(x_i) \succ 0$. -/
def HasAggregatePosDefHessian {n m : ℕ} (f : Fin n → AgentVec m → ℝ) : Prop :=
  ∀ x : Fin n → AgentVec m, (∑ i : Fin n, hessianMatrix (f i) (x i)).PosDef

lemma hasAggregatePosDefHessian_def {n m : ℕ} (f : Fin n → AgentVec m → ℝ) :
    HasAggregatePosDefHessian f ↔
      ∀ x : Fin n → AgentVec m, (∑ i : Fin n, hessianMatrix (f i) (x i)).PosDef :=
  Iff.rfl

@[simp, grind =]
lemma hasAggregatePosDefHessian_iff {n m : ℕ} (f : Fin n → AgentVec m → ℝ) :
    HasAggregatePosDefHessian f ↔
      ∀ x : Fin n → AgentVec m, (∑ i : Fin n, hessianMatrix (f i) (x i)).PosDef :=
  Iff.rfl

/-- Uniform upper Hessian bound $\gamma > 0$ with $\nabla^2 f_i(z) \preceq \gamma I_m$ for all
$i$ and $z$. -/
def HasUniformHessianUpperBound {n m : ℕ} (f : Fin n → AgentVec m → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ (i : Fin n) (z : AgentVec m),
    (γ • (1 : Matrix (Fin m) (Fin m) ℝ) - hessianMatrix (f i) z).PosSemidef

lemma hasUniformHessianUpperBound_def {n m : ℕ} (f : Fin n → AgentVec m → ℝ) (γ : ℝ) :
    HasUniformHessianUpperBound f γ ↔
      0 < γ ∧ ∀ (i : Fin n) (z : AgentVec m),
        (γ • (1 : Matrix (Fin m) (Fin m) ℝ) - hessianMatrix (f i) z).PosSemidef :=
  Iff.rfl

@[simp, grind =]
lemma hasUniformHessianUpperBound_iff {n m : ℕ} (f : Fin n → AgentVec m → ℝ) (γ : ℝ) :
    HasUniformHessianUpperBound f γ ↔
      0 < γ ∧ ∀ (i : Fin n) (z : AgentVec m),
        (γ • (1 : Matrix (Fin m) (Fin m) ℝ) - hessianMatrix (f i) z).PosSemidef :=
  Iff.rfl

private lemma globalObjective_consensusVec_lt_of_sum_grad_eq_zero {n m : ℕ}
    {f : Fin n → AgentVec m → ℝ} (hf : IsSmoothCost f) (hpd : HasAggregatePosDefHessian f)
    {xBar y : AgentVec m} (hgrad : ∑ i : Fin n, gradVec (f i) xBar = 0) (hy : y ≠ xBar) :
    globalObjective f (consensusVec xBar) < globalObjective f (consensusVec y) := by
  let d : AgentVec m := y - xBar
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hy
  have hd_ofLp : d.ofLp ≠ 0 := fun h => hd_ne (by ext k; exact congrFun h k)
  let g : AgentVec m → ℝ := fun z => ∑ i : Fin n, f i z
  let φ : ℝ → ℝ := fun t => g (xBar + t • d)
  let φ' : ℝ → ℝ := fun t => ⟪∑ i : Fin n, gradient (f i) (xBar + t • d), d⟫_ℝ
  let φ'' : ℝ → ℝ := fun t =>
    ⟪∑ i : Fin n, WithLp.toLp 2 (hessianMatrix (f i) (xBar + t • d) *ᵥ d.ofLp), d⟫_ℝ
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => xBar + s • d) d t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const d).const_add xBar
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hg_at : HasFDerivAt g (∑ i : Fin n, fderiv ℝ (f i) (xBar + t • d)) (xBar + t • d) := by
      have h := HasFDerivAt.sum (𝕜 := ℝ) (u := Finset.univ)
        (x := xBar + t • d) fun i _ =>
          ((hf i).differentiable two_ne_zero (xBar + t • d)).hasFDerivAt
      convert h using 1
      ext z
      simp [g]
    have hcomp := hg_at.comp_hasDerivAt t (hp t)
    have hval : (∑ i : Fin n, fderiv ℝ (f i) (xBar + t • d)) d = φ' t := by
      simp only [φ', FunLike.coe_sum, Finset.sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
    simpa [φ, Function.comp_def, hval] using hcomp
  have hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := by
    intro t
    have hsum_grad :
        HasDerivAt (fun s => ∑ i : Fin n, gradient (f i) (xBar + s • d))
          (∑ i : Fin n, WithLp.toLp 2 (hessianMatrix (f i) (xBar + t • d) *ᵥ d.ofLp)) t := by
      have h := HasDerivAt.sum (𝕜 := ℝ) (u := Finset.univ) fun i _ =>
        hasDerivAt_gradient_comp (hf i) (hp t)
      convert h using 1
      ext s
      simp
    simpa [φ', φ''] using hsum_grad.inner (𝕜 := ℝ) (hasDerivAt_const t d)
  have hφ''_pos : ∀ t : ℝ, 0 < φ'' t := by
    intro t
    have hofLp_sum : ∀ s : Finset (Fin n),
        (∑ i ∈ s, WithLp.toLp 2 (hessianMatrix (f i) (xBar + t • d) *ᵥ d.ofLp)).ofLp =
          ∑ i ∈ s, hessianMatrix (f i) (xBar + t • d) *ᵥ d.ofLp := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg (hessianMatrix (f a) (xBar + t • d) *ᵥ d.ofLp + ·) ih
    have hmat_sum : ∀ (k l : Fin m) (s : Finset (Fin n)),
        (∑ i ∈ s, hessianMatrix (f i) (xBar + t • d)) k l =
          ∑ i ∈ s, hessianMatrix (f i) (xBar + t • d) k l := by
      intro k l s
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]
    have hvec_sum : ∀ (k : Fin m) (s : Finset (Fin n)),
        (∑ i ∈ s, hessianMatrix (f i) (xBar + t • d) *ᵥ d.ofLp) k =
          ∑ i ∈ s, (hessianMatrix (f i) (xBar + t • d) *ᵥ d.ofLp) k := by
      intro k s
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]
    have hvec :
        (∑ i : Fin n, WithLp.toLp 2 (hessianMatrix (f i) (xBar + t • d) *ᵥ d.ofLp)).ofLp =
          (∑ i : Fin n, hessianMatrix (f i) (xBar + t • d)) *ᵥ d.ofLp := by
      rw [hofLp_sum Finset.univ]
      ext k
      rw [hvec_sum k Finset.univ]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hmat_sum k l Finset.univ, Finset.sum_mul]
    have hquad :
        φ'' t =
          dotProduct d.ofLp ((∑ i : Fin n, hessianMatrix (f i) (xBar + t • d)) *ᵥ d.ofLp) := by
      dsimp only [φ'']
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, hvec, dotProduct_comm]
      simp only [star_trivial]
    rw [hquad]
    have hposdef := hpd (consensusVec (xBar + t • d))
    simpa [star_trivial] using hposdef.dotProduct_mulVec_pos hd_ofLp
  have hφ'_cont : Continuous φ' :=
    continuous_iff_continuousAt.mpr fun t => (hφ' t).continuousAt
  have hφ'_mono : StrictMonoOn φ' (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ'_cont.continuousOn fun t _ => ?_
    rw [(hφ' t).deriv]
    exact hφ''_pos t
  have hφ'0 : φ' 0 = 0 := by
    have h0 : ∑ i : Fin n, gradient (f i) xBar = 0 := hgrad
    simp [φ', h0]
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have hφ_mono : StrictMonoOn φ (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ_cont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hφ t).deriv, ← hφ'0]
    exact hφ'_mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have hlt := hφ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have h0_eq : φ 0 = globalObjective f (consensusVec xBar) := by simp [φ, g]
  have h1_eq : φ 1 = globalObjective f (consensusVec y) := by simp [φ, g, d]
  linarith

/-- First-order necessary and sufficient optimality condition for consensus optimization under
smoothness and aggregate positive definiteness of Hessians:
$\overline{x}$ minimizes $\sum_{i=1}^n f_i(z)$ iff $\sum_{i=1}^n \nabla f_i(\overline{x}) = 0$. -/
theorem isConsensusMinimizer_iff_sum_grad_eq_zero {n m : ℕ} {f : Fin n → AgentVec m → ℝ}
    (hf : IsSmoothCost f) (hpd : HasAggregatePosDefHessian f) (xBar : AgentVec m) :
    IsMinOn (fun z => globalObjective f (consensusVec z)) Set.univ xBar ↔
      ∑ i : Fin n, gradVec (f i) xBar = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin (fun z => globalObjective f (consensusVec z)) xBar :=
      hmin.isLocalMin Filter.univ_mem
    have hfderiv0 : fderiv ℝ (fun z => globalObjective f (consensusVec z)) xBar = 0 :=
      hloc.fderiv_eq_zero
    have hsum_fderiv :
        HasFDerivAt (fun z => globalObjective f (consensusVec z))
          (∑ i : Fin n, fderiv ℝ (f i) xBar) xBar := by
      have h := HasFDerivAt.sum (𝕜 := ℝ) (u := Finset.univ) fun i _ =>
        ((hf i).differentiable two_ne_zero xBar).hasFDerivAt
      convert h using 1
      ext z
      simp [globalObjective, consensusVec]
    have hsum0 : ∑ i : Fin n, fderiv ℝ (f i) xBar = 0 := by
      rw [← hsum_fderiv.fderiv, hfderiv0]
    have hdual := congrArg (InnerProductSpace.toDual ℝ (AgentVec m)).symm hsum0
    simpa [gradVec, gradient] using hdual
  · intro hgrad y _
    rcases eq_or_ne y xBar with rfl | hy
    · exact le_rfl
    · exact (globalObjective_consensusVec_lt_of_sum_grad_eq_zero hf hpd hgrad hy).le

/-- Uniqueness of the global consensus minimizer under smoothness and aggregate positive
definiteness of Hessians. -/
theorem eq_of_isConsensusMinimizer {n m : ℕ} {f : Fin n → AgentVec m → ℝ}
    (hf : IsSmoothCost f) (hpd : HasAggregatePosDefHessian f) {xBar₁ xBar₂ : AgentVec m}
    (h1 : IsMinOn (fun z => globalObjective f (consensusVec z)) Set.univ xBar₁)
    (h2 : IsMinOn (fun z => globalObjective f (consensusVec z)) Set.univ xBar₂) :
    xBar₁ = xBar₂ := by
  by_contra hne
  have hgrad1 : ∑ i : Fin n, gradVec (f i) xBar₁ = 0 :=
    (isConsensusMinimizer_iff_sum_grad_eq_zero hf hpd xBar₁).mp h1
  have hlt := globalObjective_consensusVec_lt_of_sum_grad_eq_zero hf hpd hgrad1 (Ne.symm hne)
  have hle : globalObjective f (consensusVec xBar₂) ≤ globalObjective f (consensusVec xBar₁) :=
    h2 (Set.mem_univ xBar₁)
  linarith

/-! ### Benchmark Intended-Domain Witnesses -/

/-- The directed $3$-cycle $0 \to 1 \to 2 \to 0$ with unit edge weights, a canonical non-symmetric
weight-balanced strongly connected digraph. -/
def directedCycle3 : WeightedDigraph 3 where
  weight i j := if j = i + 1 then (1 : ℝ) else 0
  weight_nonneg i j := by
    by_cases h : j = i + 1 <;> simp [h]
  diag_zero i := by
    have h : i ≠ i + 1 := by fin_cases i <;> decide
    simp [h]

theorem directedCycle3_isWeightBalanced : directedCycle3.IsWeightBalanced := by
  intro i
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> simp [directedCycle3]

theorem directedCycle3_isStronglyConnected : directedCycle3.IsStronglyConnected := by
  have h01 : DirectedReach directedCycle3 0 1 :=
    .step (by simp [directedCycle3]) (.refl 1)
  have h12 : DirectedReach directedCycle3 1 2 :=
    .step (by simp [directedCycle3]) (.refl 2)
  have h20 : DirectedReach directedCycle3 2 0 :=
    .step (by simp [directedCycle3]) (.refl 0)
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl 0
  · exact h01
  · exact h01.trans h12
  · exact h12.trans h20
  · exact .refl 1
  · exact h12
  · exact h20
  · exact h20.trans h01
  · exact .refl 2

theorem directedCycle3_algebraicConnectivity_pos :
    0 < directedCycle3.algebraicConnectivity :=
  WeightedDigraph.algebraicConnectivity_pos (by norm_num)
    directedCycle3_isStronglyConnected directedCycle3_isWeightBalanced

private lemma hessianMatrix_smul_norm_sq {m : ℕ} (c : ℝ) (z : AgentVec m) :
    hessianMatrix (fun y : AgentVec m => c * ‖y‖ ^ 2) z =
      (2 * c) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext k l
  rw [hessianMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hf1 : ∀ y : AgentVec m,
      fderiv ℝ (fun w : AgentVec m => c * ‖w‖ ^ 2) y =
        (2 * c) • innerSL ℝ y := by
    intro y
    rw [((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c).fderiv]
    ext w
    simp
    ring
  let L : AgentVec m →L[ℝ] ℝ := (2 * c) • innerSL ℝ (EuclideanSpace.single l (1 : ℝ))
  have hf2 : (fun y : AgentVec m =>
      fderiv ℝ (fun w : AgentVec m => c * ‖w‖ ^ 2) y (EuclideanSpace.single l (1 : ℝ))) = L := by
    ext y
    rw [hf1 y]
    change (2 * c) * ⟪y, EuclideanSpace.single l (1 : ℝ)⟫_ℝ =
      (2 * c) * ⟪EuclideanSpace.single l (1 : ℝ), y⟫_ℝ
    rw [real_inner_comm]
  rw [hf2, L.hasFDerivAt.fderiv]
  change (2 * c) * ⟪EuclideanSpace.single l (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]
  simp only [starRingEnd_apply, star_one, one_mul]
  by_cases hkl : k = l
  · subst hkl
    simp
  · simp [hkl]

/-- Heterogeneous $3$-agent quadratic objective on $\mathbb{R}^2$ with two strongly convex agents
($\|z\|^2$) and one locally non-convex concave agent ($-\frac{1}{2}\|z\|^2$), demonstrating joint
inhabitation of smoothness, aggregate Hessian positive definiteness, and uniform upper bound. -/
noncomputable def heterogeneousQuadCost : Fin 3 → AgentVec 2 → ℝ
  | 0 => fun z => (1 : ℝ) * ‖z‖ ^ 2
  | 1 => fun z => (1 : ℝ) * ‖z‖ ^ 2
  | 2 => fun z => -(1 / 2 : ℝ) * ‖z‖ ^ 2

theorem heterogeneousQuadCost_isSmoothCost : IsSmoothCost heterogeneousQuadCost := by
  intro i
  fin_cases i <;> exact contDiff_const.mul (contDiff_norm_sq ℝ)

theorem heterogeneousQuadCost_hasAggregatePosDefHessian :
    HasAggregatePosDefHessian heterogeneousQuadCost := by
  intro x
  rw [Fin.sum_univ_three]
  change (hessianMatrix (fun z : AgentVec 2 => (1 : ℝ) * ‖z‖ ^ 2) (x 0) +
      hessianMatrix (fun z : AgentVec 2 => (1 : ℝ) * ‖z‖ ^ 2) (x 1) +
      hessianMatrix (fun z : AgentVec 2 => -(1 / 2 : ℝ) * ‖z‖ ^ 2) (x 2)).PosDef
  rw [hessianMatrix_smul_norm_sq, hessianMatrix_smul_norm_sq, hessianMatrix_smul_norm_sq,
    ← add_smul, ← add_smul]
  have hcoeff : 2 * (1 : ℝ) + 2 * 1 + 2 * -(1 / 2) = 3 := by norm_num
  rw [hcoeff]
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3)

theorem heterogeneousQuadCost_hasUniformHessianUpperBound :
    HasUniformHessianUpperBound heterogeneousQuadCost 2 := by
  refine ⟨by norm_num, fun i z => ?_⟩
  fin_cases i
  · change ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        hessianMatrix (fun y : AgentVec 2 => (1 : ℝ) * ‖y‖ ^ 2) z).PosSemidef
    rw [hessianMatrix_smul_norm_sq]
    have h0 : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 * (1 : ℝ)) • 1 = 0 := by
      rw [← sub_smul]; norm_num
    rw [h0]
    exact Matrix.PosSemidef.zero
  · change ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        hessianMatrix (fun y : AgentVec 2 => (1 : ℝ) * ‖y‖ ^ 2) z).PosSemidef
    rw [hessianMatrix_smul_norm_sq]
    have h0 : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 * (1 : ℝ)) • 1 = 0 := by
      rw [← sub_smul]; norm_num
    rw [h0]
    exact Matrix.PosSemidef.zero
  · change ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        hessianMatrix (fun y : AgentVec 2 => -(1 / 2 : ℝ) * ‖y‖ ^ 2) z).PosSemidef
    rw [hessianMatrix_smul_norm_sq]
    have h3 : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * -(1 / 2 : ℝ)) • 1 = (3 : ℝ) • 1 := by
      rw [← sub_smul]; norm_num
    rw [h3]
    exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 3)

end Papers.arxiv_2410_20345
