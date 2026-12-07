module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilgam Latypov, Yuriy Dorn,
   "$\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation
   Costs in Lipschitz Functions", arXiv:2410.03023, https://arxiv.org/abs/2410.03023v2, DOI:
   https://doi.org/10.1007/s43069-024-00411-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection

import Mathlib.Algebra.Order.Chebyshev
import PaperLib.Dynamics.PiecewiseLinear.MasterStability
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Weighted Graph Laplacian and Algebraic Connectivity $\lambda_2$

Formalization of Section 5.2.2 ("$\lambda_2$ value") of Latypov and Dorn,
*$\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation Costs
in Lipschitz Functions* (`arXiv:2410.03023v2`).

For an undirected finite simple graph $G = (V, E)$ with edge bandwidths
$b : \mathrm{Sym}^2(V) \to \mathbb{R}$, the weighted adjacency matrix $W(b)$ has entries
$W(b)_{ij} = b(\{i, j\})$ if $i \sim j$ and $0$ otherwise, and the weighted Laplacian matrix is
$L_G(b) = \mathrm{diag}(W(b)\mathbf{1}) - W(b) = W(b).\mathrm{outLaplacian}$
(`Matrix.outLaplacian`). We establish:
- symmetry/Hermiticity of $L_G(b)$, kernel property $L_G(b)\mathbf{1} = 0$, the edge-sum quadratic
  form, positive semidefiniteness for nonnegative bandwidths (via `Matrix.outLaplacian` and
  `Matrix.symOutLaplacian`), and the bridge to `WeightedGraph.graphLaplacian` and
  `WeightedGraph.formalLaplacian`;
- nonnegativity of the second smallest eigenvalue $\lambda_2(L_G(b))$
  (`weightedAlgebraicConnectivity`), strict positivity when $G$ is connected with strictly positive
  edge bandwidths, and the Rayleigh lower bound on mean-zero vectors;
- monotonicity and global Lipschitz continuity of $\lambda_2(L_G(b))$ with respect to edge
  bandwidths $b$ in the $\ell^1$, $\ell^2$ (`EuclideanSpace`), and $\ell^\infty$ norms, placing
  $\lambda_2$ within the monotonicity and Lipschitz framework of `CAoLF` (`opt:T3`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_03023

open Finset Matrix

/-! ### 1. Weighted Adjacency and Laplacian Matrices -/

section Definitions

variable {V : Type*}

/-- Weighted symmetric adjacency function `W(b)` for a simple graph `G` with edge
bandwidths `b : Sym2 V → ℝ`. -/
noncomputable def weightedAdj (G : SimpleGraph V) (b : Sym2 V → ℝ) (i j : V) : ℝ := by
  classical exact if G.Adj i j then b s(i, j) else 0

theorem weightedAdj_def (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    weightedAdj G b = fun i j ↦ by classical exact if G.Adj i j then b s(i, j) else 0 := by
  rfl

theorem weightedAdj_eq_ite (G : SimpleGraph V) [DecidableRel G.Adj] (b : Sym2 V → ℝ)
    (i j : V) : weightedAdj G b i j = if G.Adj i j then b s(i, j) else 0 := by
  rw [weightedAdj_def]
  dsimp only
  by_cases h : G.Adj i j <;> simp [h]

@[simp, grind =] theorem weightedAdj_of_adj {G : SimpleGraph V} (b : Sym2 V → ℝ) {i j : V}
    (h : G.Adj i j) : weightedAdj G b i j = b s(i, j) := by
  classical simp [weightedAdj_eq_ite, h]

@[simp, grind =] theorem weightedAdj_of_not_adj {G : SimpleGraph V} (b : Sym2 V → ℝ) {i j : V}
    (h : ¬ G.Adj i j) : weightedAdj G b i j = 0 := by
  classical simp [weightedAdj_eq_ite, h]

@[grind =] theorem weightedAdj_self (G : SimpleGraph V) (b : Sym2 V → ℝ) (i : V) :
    weightedAdj G b i i = 0 :=
  weightedAdj_of_not_adj b (G.loopless.irrefl i)

theorem weightedAdj_symm (G : SimpleGraph V) (b : Sym2 V → ℝ) (i j : V) :
    weightedAdj G b i j = weightedAdj G b j i := by
  classical
  simp only [weightedAdj_eq_ite, G.adj_comm, Sym2.eq_swap]

@[simp, grind =] theorem weightedAdj_zero (G : SimpleGraph V) :
    weightedAdj G (0 : Sym2 V → ℝ) = 0 := by
  classical ext i j; simp [weightedAdj_eq_ite]

theorem weightedAdj_add (G : SimpleGraph V) (b₁ b₂ : Sym2 V → ℝ) :
    weightedAdj G (b₁ + b₂) = weightedAdj G b₁ + weightedAdj G b₂ := by
  classical
  ext i j
  simp only [weightedAdj_eq_ite, Pi.add_apply]
  split_ifs <;> simp

theorem weightedAdj_neg (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    weightedAdj G (-b) = -weightedAdj G b := by
  classical
  ext i j
  simp only [weightedAdj_eq_ite, Pi.neg_apply]
  split_ifs <;> simp

theorem weightedAdj_sub (G : SimpleGraph V) (b₁ b₂ : Sym2 V → ℝ) :
    weightedAdj G (b₁ - b₂) = weightedAdj G b₁ - weightedAdj G b₂ := by
  classical
  ext i j
  simp only [weightedAdj_eq_ite, Pi.sub_apply]
  split_ifs <;> simp

theorem weightedAdj_smul (G : SimpleGraph V) (c : ℝ) (b : Sym2 V → ℝ) :
    weightedAdj G (c • b) = c • weightedAdj G b := by
  classical
  ext i j
  simp only [weightedAdj_eq_ite, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- When `b` is nonnegative on all edges of `G`, `weightedAdj G b` satisfies
`WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_weightedAdj [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : Sym2 V → ℝ) (hb : ∀ e ∈ G.edgeFinset, 0 ≤ b e) :
    WeightedGraph.IsGraphWeight (weightedAdj G b) := by
  rw [WeightedGraph.isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, weightedAdj_symm G b, weightedAdj_self G b⟩
  by_cases hadj : G.Adj i j
  · rw [weightedAdj_of_adj b hadj]
    exact hb s(i, j) (G.mem_edgeFinset.mpr hadj)
  · rw [weightedAdj_of_not_adj b hadj]

/-- When `b` is strictly positive on all edges of `G`, the combinatorial support graph of
`weightedAdj G b` coincides with `G`. -/
theorem supportGraph_weightedAdj [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : Sym2 V → ℝ) (hb : ∀ e ∈ G.edgeFinset, 0 < b e) :
    WeightedGraph.supportGraph (weightedAdj G b)
        (isGraphWeight_weightedAdj G b fun e he ↦ (hb e he).le) = G := by
  ext i j
  rw [WeightedGraph.supportGraph_adj]
  by_cases hadj : G.Adj i j
  · simp [hadj, hb s(i, j) (G.mem_edgeFinset.mpr hadj)]
  · simp [hadj]

section LaplacianMatrix

variable [Fintype V] [DecidableEq V]

/-- Weighted graph Laplacian matrix `L_G(b) = diag(W(b) 1) - W(b)`, realized via
`Matrix.outLaplacian`. -/
noncomputable def weightedLaplacian (G : SimpleGraph V) (b : Sym2 V → ℝ) : Matrix V V ℝ :=
  (Matrix.of (weightedAdj G b)).outLaplacian

theorem weightedLaplacian_def (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    weightedLaplacian G b = (Matrix.of (weightedAdj G b)).outLaplacian := by
  rfl

theorem weightedLaplacian_eq_diagonal_sub (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    weightedLaplacian G b =
      Matrix.diagonal (fun i ↦ ∑ j, weightedAdj G b i j) - Matrix.of (weightedAdj G b) :=
  Matrix.outLaplacian_def (Matrix.of (weightedAdj G b))

@[simp, grind =] theorem weightedLaplacian_apply (G : SimpleGraph V) (b : Sym2 V → ℝ)
    (i j : V) :
    weightedLaplacian G b i j =
      (if i = j then ∑ k, weightedAdj G b i k else 0) - weightedAdj G b i j :=
  Matrix.outLaplacian_apply (Matrix.of (weightedAdj G b)) i j

theorem weightedLaplacian_eq_diagonal_mulVec_ones (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    weightedLaplacian G b =
      Matrix.diagonal (Matrix.of (weightedAdj G b) *ᵥ fun _ ↦ 1) - Matrix.of (weightedAdj G b) := by
  simp [weightedLaplacian_eq_diagonal_sub, Matrix.mulVec, dotProduct]

@[simp, grind =] theorem weightedLaplacian_zero (G : SimpleGraph V) :
    weightedLaplacian G (0 : Sym2 V → ℝ) = 0 := by
  rw [weightedLaplacian_def, weightedAdj_zero]
  exact Matrix.outLaplacian_zero

theorem weightedLaplacian_add (G : SimpleGraph V) (b₁ b₂ : Sym2 V → ℝ) :
    weightedLaplacian G (b₁ + b₂) = weightedLaplacian G b₁ + weightedLaplacian G b₂ := by
  rw [weightedLaplacian_def, weightedAdj_add]
  exact Matrix.outLaplacian_add _ _

theorem weightedLaplacian_smul (G : SimpleGraph V) (c : ℝ) (b : Sym2 V → ℝ) :
    weightedLaplacian G (c • b) = c • weightedLaplacian G b := by
  rw [weightedLaplacian_def, weightedAdj_smul]
  exact Matrix.outLaplacian_smul c _

theorem weightedLaplacian_neg (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    weightedLaplacian G (-b) = -weightedLaplacian G b := by
  rw [← neg_one_smul ℝ b, weightedLaplacian_smul, neg_one_smul]

theorem weightedLaplacian_sub (G : SimpleGraph V) (b₁ b₂ : Sym2 V → ℝ) :
    weightedLaplacian G (b₁ - b₂) = weightedLaplacian G b₁ - weightedLaplacian G b₂ := by
  rw [sub_eq_add_neg, weightedLaplacian_add, weightedLaplacian_neg, sub_eq_add_neg]

theorem weightedLaplacian_mulVec_apply (G : SimpleGraph V) (b : Sym2 V → ℝ) (u : V → ℝ)
    (i : V) :
    (weightedLaplacian G b *ᵥ u) i = ∑ j, weightedAdj G b i j * (u i - u j) :=
  Matrix.outLaplacian_mulVec_apply (Matrix.of (weightedAdj G b)) u i

/-- Bridge to `WeightedGraph.formalLaplacian`: `L_G(b) u = L_{W(b)} u`. -/
theorem weightedLaplacian_mulVec_eq_formalLaplacian (G : SimpleGraph V) (b : Sym2 V → ℝ)
    (u : V → ℝ) :
    weightedLaplacian G b *ᵥ u = WeightedGraph.formalLaplacian (weightedAdj G b) u := by
  ext i
  rw [weightedLaplacian_mulVec_apply, WeightedGraph.formalLaplacian_def, tsum_fintype]

/-- Bridge to `WeightedGraph.graphLaplacian`: since `WeightedGraph.graphLaplacian` uses the
negative-semidefinite PDE sign convention, `L_G(b) u = -Δ_{W(b)} u`. -/
theorem weightedLaplacian_mulVec_eq_neg_graphLaplacian (G : SimpleGraph V) (b : Sym2 V → ℝ)
    (u : V → ℝ) :
    weightedLaplacian G b *ᵥ u = -WeightedGraph.graphLaplacian (weightedAdj G b) u := by
  ext i
  rw [weightedLaplacian_mulVec_apply, Pi.neg_apply, WeightedGraph.graphLaplacian_apply,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end LaplacianMatrix

end Definitions

/-! ### 2. Symmetry, Quadratic Form, and Positive Semidefiniteness -/

section SpectralProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma isSymm_of_weightedAdj (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    (Matrix.of (weightedAdj G b)).IsSymm :=
  Matrix.ext fun i j ↦ weightedAdj_symm G b j i

theorem isSymm_weightedLaplacian (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    (weightedLaplacian G b).IsSymm :=
  (Matrix.isSymm_outLaplacian_iff (Matrix.of (weightedAdj G b))).mpr (isSymm_of_weightedAdj G b)

theorem isHermitian_weightedLaplacian (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    (weightedLaplacian G b).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedLaplacian G b)

theorem weightedLaplacian_mulVec_const (G : SimpleGraph V) (b : Sym2 V → ℝ) (c : ℝ) :
    weightedLaplacian G b *ᵥ (fun _ ↦ c) = 0 :=
  Matrix.outLaplacian_mulVec_const (Matrix.of (weightedAdj G b)) c

@[simp] theorem weightedLaplacian_mulVec_ones (G : SimpleGraph V) (b : Sym2 V → ℝ) :
    weightedLaplacian G b *ᵥ (fun _ ↦ 1) = 0 :=
  weightedLaplacian_mulVec_const G b 1

/-- Quadratic form identity for `weightedLaplacian G b` as a double sum over ordered pairs. -/
theorem dotProduct_weightedLaplacian_mulVec (G : SimpleGraph V) (b : Sym2 V → ℝ) (u : V → ℝ) :
    u ⬝ᵥ (weightedLaplacian G b *ᵥ u) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, weightedAdj G b i j * (u i - u j) ^ 2 := by
  simpa only [weightedLaplacian_def, one_div, Matrix.of_apply] using
    Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet
      (isSymm_of_weightedAdj G b).isWeightBalanced u

/-- Bridge between the quadratic form of `weightedLaplacian G b` and the edge Dirichlet energy
`WeightedGraph.edgeNormSq (WeightedGraph.graphGrad (weightedAdj G b) u)`. -/
theorem dotProduct_weightedLaplacian_mulVec_eq_edgeNormSq (G : SimpleGraph V)
    [Fintype G.edgeSet] (b : Sym2 V → ℝ) (hb : ∀ e ∈ G.edgeFinset, 0 ≤ b e) (u : V → ℝ) :
    u ⬝ᵥ (weightedLaplacian G b *ᵥ u) =
      WeightedGraph.edgeNormSq (WeightedGraph.graphGrad (weightedAdj G b) u) := by
  have hω := isGraphWeight_weightedAdj G b hb
  calc u ⬝ᵥ (weightedLaplacian G b *ᵥ u)
      = ∑ i, u i * (-WeightedGraph.graphLaplacian (weightedAdj G b) u i) := by
          simp only [dotProduct, weightedLaplacian_mulVec_eq_neg_graphLaplacian, Pi.neg_apply]
    _ = -∑ i, u i * WeightedGraph.graphLaplacian (weightedAdj G b) u i := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = WeightedGraph.edgeNormSq (WeightedGraph.graphGrad (weightedAdj G b) u) := by
          rw [WeightedGraph.sum_mul_graphLaplacian_eq_neg_edgeInner hω, neg_neg,
            WeightedGraph.edgeNormSq_def]

omit [DecidableEq V] in
private lemma half_sum_adj_eq_sum_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : Sym2 V → ℝ) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, weightedAdj G f i j = ∑ e ∈ G.edgeFinset, f e := by
  classical
  have hprod : (∑ i : V, ∑ j : V, weightedAdj G f i j) =
      ∑ p : V × V, weightedAdj G f p.1 p.2 :=
    (Fintype.sum_prod_type' (fun i j ↦ weightedAdj G f i j)).symm
  rw [hprod]
  have hfib : (∑ p : V × V, weightedAdj G f p.1 p.2) =
      ∑ e : Sym2 V, ∑ p ∈ (Finset.univ : Finset (V × V)) with s(p.1, p.2) = e,
        weightedAdj G f p.1 p.2 :=
    (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (V × V)))
      (t := (Finset.univ : Finset (Sym2 V)))
      (g := fun p : V × V ↦ s(p.1, p.2))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p : V × V ↦ weightedAdj G f p.1 p.2)).symm
  rw [hfib]
  have he : ∀ e : Sym2 V,
      (∑ p ∈ (Finset.univ : Finset (V × V)) with s(p.1, p.2) = e,
        weightedAdj G f p.1 p.2) =
      if e ∈ G.edgeFinset then 2 * f e else 0 := fun e ↦ by
    by_cases heG : e ∈ G.edgeFinset
    · simp only [heG, ↓reduceIte]
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
        have hne : a ≠ b := hadj.ne
        have hset : ((Finset.univ : Finset (V × V)).filter fun p ↦ s(p.1, p.2) = s(a, b)) =
            {(a, b), (b, a)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Sym2.eq_iff, Prod.ext_iff]
        have hpair_ne : (a, b) ≠ (b, a) := fun h ↦ hne (congrArg Prod.fst h)
        rw [hset, Finset.sum_pair hpair_ne, weightedAdj_of_adj f hadj,
          weightedAdj_of_adj f hadj.symm, Sym2.eq_swap]
        ring
    · simp only [heG, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hnot : ¬ G.Adj p.1 p.2 := fun hadj ↦ heG (hp ▸ G.mem_edgeFinset.mpr hadj)
      exact weightedAdj_of_not_adj f hnot
  have hsum : (∑ e : Sym2 V, ∑ p ∈ (Finset.univ : Finset (V × V)) with s(p.1, p.2) = e,
      weightedAdj G f p.1 p.2) = ∑ e : Sym2 V, if e ∈ G.edgeFinset then 2 * f e else 0 :=
    Finset.sum_congr rfl fun e _ ↦ he e
  rw [hsum, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  ring

/-- Quadratic form identity for `weightedLaplacian G b` summed over `G.edgeFinset`. -/
theorem dotProduct_weightedLaplacian_mulVec_eq_sum_edgeFinset (G : SimpleGraph V)
    [Fintype G.edgeSet] (b : Sym2 V → ℝ) (u : V → ℝ) :
    u ⬝ᵥ (weightedLaplacian G b *ᵥ u) =
      ∑ e ∈ G.edgeFinset, b e * Sym2.lift ⟨fun i j ↦ (u i - u j) ^ 2, fun _ _ ↦ by ring⟩ e := by
  rw [dotProduct_weightedLaplacian_mulVec]
  let g : Sym2 V → ℝ :=
    fun e ↦ b e * Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2, fun _ _ ↦ by ring⟩ e
  have hrew : ∀ i j : V, weightedAdj G b i j * (u i - u j) ^ 2 = weightedAdj G g i j := fun i j ↦ by
    by_cases hadj : G.Adj i j
    · simp [hadj, g]
    · simp [hadj]
  simp_rw [hrew]
  exact half_sum_adj_eq_sum_edgeFinset G g

/-- For nonnegative edge bandwidths `b`, `weightedLaplacian G b` is positive semidefinite. -/
theorem posSemidef_weightedLaplacian (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : Sym2 V → ℝ) (hb : ∀ e ∈ G.edgeFinset, 0 ≤ b e) :
    (weightedLaplacian G b).PosSemidef := by
  have hsymm := isSymm_of_weightedAdj G b
  have hnn : ∀ i j, 0 ≤ Matrix.of (weightedAdj G b) i j := fun i j ↦ by
    by_cases hadj : G.Adj i j
    · rw [Matrix.of_apply, weightedAdj_of_adj b hadj]
      exact hb s(i, j) (G.mem_edgeFinset.mpr hadj)
    · rw [Matrix.of_apply, weightedAdj_of_not_adj b hadj]
  rw [weightedLaplacian_def, ← Matrix.symOutLaplacian_eq_of_isSymm hsymm]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hnn hsymm.isWeightBalanced

theorem posSemidef_weightedLaplacian_sub (G : SimpleGraph V) [Fintype G.edgeSet]
    {b b' : Sym2 V → ℝ} (hb : ∀ e ∈ G.edgeFinset, b e ≤ b' e) :
    (weightedLaplacian G b' - weightedLaplacian G b).PosSemidef := by
  rw [← weightedLaplacian_sub]
  exact posSemidef_weightedLaplacian G (b' - b) fun e he ↦ sub_nonneg.mpr (hb e he)

end SpectralProperties

/-! ### 3. Algebraic Connectivity $\lambda_2$ and Rayleigh Lower Bound -/

section AlgebraicConnectivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Second smallest eigenvalue `λ₂(L_G(b))` (algebraic connectivity) of the weighted
graph Laplacian. -/
noncomputable def weightedAlgebraicConnectivity (G : SimpleGraph V) (b : Sym2 V → ℝ)
    (hcard : 2 ≤ Fintype.card V) : ℝ :=
  Matrix.secondSmallestEigenvalue (isHermitian_weightedLaplacian G b) hcard

theorem weightedAlgebraicConnectivity_def (G : SimpleGraph V) (b : Sym2 V → ℝ)
    (hcard : 2 ≤ Fintype.card V) :
    weightedAlgebraicConnectivity G b hcard =
      Matrix.secondSmallestEigenvalue (isHermitian_weightedLaplacian G b) hcard := by
  rfl

/-- When edge bandwidths are nonnegative, `0 ≤ λ₂(L_G(b))`. -/
theorem weightedAlgebraicConnectivity_nonneg (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : Sym2 V → ℝ) (hb : ∀ e ∈ G.edgeFinset, 0 ≤ b e) (hcard : 2 ≤ Fintype.card V) :
    0 ≤ weightedAlgebraicConnectivity G b hcard :=
  (posSemidef_weightedLaplacian G b hb).eigenvalues₀_nonneg ⟨Fintype.card V - 2, by omega⟩

/-- On a connected graph with strictly positive edge bandwidths, `0 < λ₂(L_G(b))`. -/
theorem weightedAlgebraicConnectivity_pos_of_connected (G : SimpleGraph V) [Fintype G.edgeSet]
    (hconn : G.Connected) (b : Sym2 V → ℝ) (hb : ∀ e ∈ G.edgeFinset, 0 < b e)
    (hcard : 2 ≤ Fintype.card V) :
    0 < weightedAlgebraicConnectivity G b hcard := by
  have : Nonempty V := hconn.nonempty
  have hS := posSemidef_weightedLaplacian G b fun e he ↦ (hb e he).le
  have hS1 := weightedLaplacian_mulVec_ones G b
  have hsupp : (WeightedGraph.supportGraph (weightedAdj G b)
      (isGraphWeight_weightedAdj G b fun e he ↦ (hb e he).le)).Connected := by
    rw [supportGraph_weightedAdj G b hb]
    exact hconn
  have hker : ∀ x, weightedLaplacian G b *ᵥ x = 0 → ∀ i j, x i = x j := by
    intro x hx i j
    have hlap : WeightedGraph.graphLaplacian (weightedAdj G b) x = 0 := by
      simpa [weightedLaplacian_mulVec_eq_neg_graphLaplacian] using hx
    obtain ⟨c, hc⟩ := (WeightedGraph.graphLaplacian_eq_zero_iff_exists_const
      (isGraphWeight_weightedAdj G b fun e he ↦ (hb e he).le) hsupp x).mp hlap
    rw [hc i, hc j]
  exact Matrix.secondSmallestEigenvalue_pos hS hS1 hker hcard

private lemma dotProduct_self_eq_sum_star_eigenvectorUnitary {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (y : V → ℝ) :
    y ⬝ᵥ y = ∑ k, ((star (hM.eigenvectorUnitary : Matrix V V ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (star (hM.eigenvectorUnitary : Matrix V V ℝ))ᵀ = hM.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hM.eigenvectorUnitary : Matrix V V ℝ) *ᵥ y) ⬝ᵥ
      (star (hM.eigenvectorUnitary : Matrix V V ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs, Matrix.mulVec_mulVec,
      ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec]
  simpa [dotProduct, sq] using h1.symm

private lemma dotProduct_mulVec_spectral {M : Matrix V V ℝ} (hM : M.IsHermitian) (y : V → ℝ) :
    y ⬝ᵥ (M *ᵥ y) =
      ∑ k, hM.eigenvalues k * ((star (hM.eigenvectorUnitary : Matrix V V ℝ) *ᵥ y) k) ^ 2 := by
  have hspec : M = (hM.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal hM.eigenvalues *
      star (hM.eigenvectorUnitary : Matrix V V ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hM.spectral_theorem
  have hUs : (hM.eigenvectorUnitary : Matrix V V ℝ)ᵀ =
      star (hM.eigenvectorUnitary : Matrix V V ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hUs]
  simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]

/-- Rayleigh quotient lower bound on mean-zero vectors for any nonnegative edge bandwidths. -/
theorem weightedAlgebraicConnectivity_mul_dotProduct_le_rayleigh (G : SimpleGraph V)
    [Fintype G.edgeSet] (b : Sym2 V → ℝ) (hb : ∀ e ∈ G.edgeFinset, 0 ≤ b e)
    (hcard : 2 ≤ Fintype.card V) {u : V → ℝ} (hu : ∑ i, u i = 0) :
    weightedAlgebraicConnectivity G b hcard * (u ⬝ᵥ u) ≤
      u ⬝ᵥ (weightedLaplacian G b *ᵥ u) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpsd := posSemidef_weightedLaplacian G b hb
  let hL := isHermitian_weightedLaplacian G b
  rcases eq_or_lt_of_le (weightedAlgebraicConnectivity_nonneg G b hb hcard) with hzero | hpos
  · rw [← hzero, zero_mul]
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg u
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    let r : V → ℝ := Matrix.consensusUnitVec V
    let c : (V → ℝ) → V → ℝ := fun y ↦ star (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ y
    have hLr : weightedLaplacian G b *ᵥ r = 0 := by
      simp [r, Matrix.consensusUnitVec_def, Matrix.mulVec_smul]
    have hq_r : ∑ i, hL.eigenvalues i * (c r i) ^ 2 = 0 := by
      rw [← dotProduct_mulVec_spectral hL r, hLr, dotProduct_zero]
    have hterm_r : ∀ i, i ≠ e last → c r i = 0 := fun i hi ↦ by
      have hge := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hpsd.eigenvalues_nonneg j) (sq_nonneg _)).mp hq_r i (Finset.mem_univ i)
      have hne_last : e.symm i ≠ last := fun h ↦ hi (e.symm.injective (by simp [h]))
      have hle_lam : weightedAlgebraicConnectivity G b hcard ≤ hL.eigenvalues i := by
        rw [weightedAlgebraicConnectivity_def, Matrix.secondSmallestEigenvalue_def]
        change hL.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ ≤ hL.eigenvalues₀ (e.symm i)
        have hlt := (e.symm i).isLt
        have hne : (e.symm i).val ≠ Fintype.card V - 1 := fun hval ↦
          hne_last (Fin.ext hval)
        exact hL.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp only; omega))
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hge).resolve_left (hpos.trans_le hle_lam).ne')
    have hcr_sq : (c r (e last)) ^ 2 = 1 := by
      have hsum := dotProduct_self_eq_sum_star_eigenvectorUnitary hL r
      rw [Matrix.consensusUnitVec_dotProduct_self] at hsum
      have hsingle : ∑ i, (c r i) ^ 2 = (c r (e last)) ^ 2 :=
        Finset.sum_eq_single (e last) (fun i _ hi ↦ by simp [hterm_r i hi])
          (fun h ↦ (h (Finset.mem_univ _)).elim)
      linarith
    have hcr_ne : c r (e last) ≠ 0 := fun h ↦ by simp [h] at hcr_sq
    have hr_vec : r = c r (e last) • ⇑(hL.eigenvectorBasis (e last)) := by
      have hc_single : c r = c r (e last) • Pi.single (e last) (1 : ℝ) := by
        ext i
        by_cases hi : i = e last
        · subst hi; simp
        · simp [hterm_r i hi, hi]
      calc r = (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ c r := by
              dsimp only [c]
              rw [Matrix.mulVec_mulVec, ← Unitary.coe_star, Unitary.coe_mul_star_self,
                Matrix.one_mulVec]
        _ = (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ
              (c r (e last) • Pi.single (e last) (1 : ℝ)) := by
              exact congrArg ((hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ ·) hc_single
        _ = c r (e last) • ((hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ
              Pi.single (e last) (1 : ℝ)) := by rw [Matrix.mulVec_smul]
        _ = c r (e last) • ⇑(hL.eigenvectorBasis (e last)) := by
              rw [hL.eigenvectorUnitary_mulVec]
    have hcu_last : c u (e last) = 0 := by
      have hdot_cu : c u (e last) = ⇑(hL.eigenvectorBasis (e last)) ⬝ᵥ u := by
        dsimp only [c]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.star_apply, star_trivial, hL.eigenvectorUnitary_apply]
      have hdot_ru : r ⬝ᵥ u = 0 := by
        rw [Matrix.dotProduct_consensusUnitVec_eq_div, hu, zero_div]
      rw [hr_vec, smul_dotProduct, smul_eq_mul, ← hdot_cu] at hdot_ru
      exact (mul_eq_zero.mp hdot_ru).resolve_left hcr_ne
    rw [dotProduct_self_eq_sum_star_eigenvectorUnitary hL u, dotProduct_mulVec_spectral hL u,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = e last
    · subst hi; simp [c, hcu_last]
    · have hne_last : e.symm i ≠ last := fun h ↦ hi (e.symm.injective (by simp [h]))
      have hle_lam : weightedAlgebraicConnectivity G b hcard ≤ hL.eigenvalues i := by
        rw [weightedAlgebraicConnectivity_def, Matrix.secondSmallestEigenvalue_def]
        change hL.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ ≤ hL.eigenvalues₀ (e.symm i)
        have hlt := (e.symm i).isLt
        have hne : (e.symm i).val ≠ Fintype.card V - 1 := fun hval ↦
          hne_last (Fin.ext hval)
        exact hL.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp only; omega))
      exact mul_le_mul_of_nonneg_right hle_lam (sq_nonneg _)

/-- On unit mean-zero vectors, `λ₂(L_G(b))` lower bounds the Rayleigh quotient. -/
theorem weightedAlgebraicConnectivity_le_rayleigh (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : Sym2 V → ℝ) (hb : ∀ e ∈ G.edgeFinset, 0 ≤ b e) (hcard : 2 ≤ Fintype.card V)
    {u : V → ℝ} (hu : ∑ i, u i = 0) (hu_norm : u ⬝ᵥ u = 1) :
    weightedAlgebraicConnectivity G b hcard ≤ u ⬝ᵥ (weightedLaplacian G b *ᵥ u) := by
  simpa [hu_norm] using
    weightedAlgebraicConnectivity_mul_dotProduct_le_rayleigh G b hb hcard hu

end AlgebraicConnectivity

/-! ### 4. Monotonicity and Lipschitz Continuity in Edge Bandwidths -/

section EdgeCapacityExtension

variable {V : Type*}

/-- Extension of an edge-capacity vector `x : G.edgeFinset → ℝ` by `0` outside `G.edgeFinset`. -/
noncomputable def edgeCapacityExt (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : G.edgeFinset → ℝ) (e : Sym2 V) : ℝ := by
  classical exact if h : e ∈ G.edgeFinset then x ⟨e, h⟩ else 0

theorem edgeCapacityExt_def (G : SimpleGraph V) [Fintype G.edgeSet] (x : G.edgeFinset → ℝ) :
    edgeCapacityExt G x =
      fun e ↦ by classical exact if h : e ∈ G.edgeFinset then x ⟨e, h⟩ else 0 := by
  rfl

@[simp, grind =] theorem edgeCapacityExt_of_mem (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : G.edgeFinset → ℝ) {e : Sym2 V} (h : e ∈ G.edgeFinset) :
    edgeCapacityExt G x e = x ⟨e, h⟩ := by
  classical simp [edgeCapacityExt_def, h]

@[simp, grind =] theorem edgeCapacityExt_of_notMem (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : G.edgeFinset → ℝ) {e : Sym2 V} (h : e ∉ G.edgeFinset) :
    edgeCapacityExt G x e = 0 := by
  classical simp [edgeCapacityExt_def, h]

private lemma sum_edgeFinset_abs_edgeCapacityExt_sub (G : SimpleGraph V) [Fintype G.edgeSet]
    (x y : G.edgeFinset → ℝ) :
    ∑ e ∈ G.edgeFinset, |edgeCapacityExt G x e - edgeCapacityExt G y e| =
      ∑ e : G.edgeFinset, |x e - y e| := by
  rw [← Finset.sum_coe_sort G.edgeFinset]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [edgeCapacityExt_of_mem G x e.2, edgeCapacityExt_of_mem G y e.2]

end EdgeCapacityExtension

section MonotonicityAndLipschitz

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvalues₀_congr {A B : Matrix V V ℝ} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h; rfl

/-- Every sorted eigenvalue of `weightedLaplacian G b` is monotone in the edge bandwidths `b`
on `G.edgeFinset`. -/
theorem eigenvalues₀_weightedLaplacian_mono (G : SimpleGraph V) [Fintype G.edgeSet]
    {b b' : Sym2 V → ℝ} (hb : ∀ e ∈ G.edgeFinset, b e ≤ b' e)
    (k : Fin (Fintype.card V)) :
    (isHermitian_weightedLaplacian G b).eigenvalues₀ k ≤
      (isHermitian_weightedLaplacian G b').eigenvalues₀ k := by
  have hpos : 0 < Fintype.card V := Fin.pos k
  let hA := isHermitian_weightedLaplacian G b
  let hD := isHermitian_weightedLaplacian G (b' - b)
  let hB := isHermitian_weightedLaplacian G b'
  have heq : weightedLaplacian G b + weightedLaplacian G (b' - b) = weightedLaplacian G b' := by
    rw [← weightedLaplacian_add, add_sub_cancel]
  have hpsd : (weightedLaplacian G (b' - b)).PosSemidef :=
    posSemidef_weightedLaplacian G (b' - b) fun e he ↦ sub_nonneg.mpr (hb e he)
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hweyl := hA.le_eigenvalues₀_add hD (i := k) (j := last)
    (by change (k : ℕ) + Fintype.card V ≤ k + (Fintype.card V - 1) + 1; omega)
  have hnn := hpsd.eigenvalues₀_nonneg last
  rw [eigenvalues₀_congr heq (hA.add hD) hB k] at hweyl
  linarith

/-- Monotonicity of `λ₂(L_G(b))` with respect to edge bandwidths `b` on `G.edgeFinset`. -/
theorem weightedAlgebraicConnectivity_mono (G : SimpleGraph V) [Fintype G.edgeSet]
    {b b' : Sym2 V → ℝ} (hb : ∀ e ∈ G.edgeFinset, b e ≤ b' e) (hcard : 2 ≤ Fintype.card V) :
    weightedAlgebraicConnectivity G b hcard ≤ weightedAlgebraicConnectivity G b' hcard :=
  eigenvalues₀_weightedLaplacian_mono G hb ⟨Fintype.card V - 2, by omega⟩

omit [DecidableEq V] in
private lemma sym2_diff_sq_le_two_mul_dotProduct (G : SimpleGraph V) [Fintype G.edgeSet]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) (u : V → ℝ) :
    Sym2.lift ⟨fun i j ↦ (u i - u j) ^ 2, fun _ _ ↦ by ring⟩ e ≤ 2 * (u ⬝ᵥ u) := by
  classical
  have hndiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset he
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hndiag
    have hsq : (u i - u j) ^ 2 ≤ 2 * (u i ^ 2 + u j ^ 2) := by
      nlinarith [sq_nonneg (u i + u j)]
    have hsum : u i ^ 2 + u j ^ 2 ≤ u ⬝ᵥ u := by
      calc u i ^ 2 + u j ^ 2 = ∑ k ∈ ({i, j} : Finset V), u k ^ 2 :=
              (Finset.sum_pair (f := fun k ↦ u k ^ 2) hij).symm
        _ ≤ ∑ k : V, u k ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ sq_nonneg _
        _ = u ⬝ᵥ u := by simp [dotProduct, sq]
    simp only [Sym2.lift_mk]
    linarith

/-- Uniform Rayleigh bound for arbitrary (possibly signed) edge weights `b`. -/
theorem abs_dotProduct_weightedLaplacian_mulVec_le (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : Sym2 V → ℝ) (u : V → ℝ) :
    |u ⬝ᵥ (weightedLaplacian G b *ᵥ u)| ≤ (2 * ∑ e ∈ G.edgeFinset, |b e|) * (u ⬝ᵥ u) := by
  rw [dotProduct_weightedLaplacian_mulVec_eq_sum_edgeFinset]
  have hnn : ∀ e : Sym2 V,
      0 ≤ Sym2.lift ⟨fun i j ↦ (u i - u j) ^ 2, fun _ _ ↦ by ring⟩ e := fun e ↦ by
    induction e using Sym2.inductionOn with
    | _ i j => simp only [Sym2.lift_mk]; exact sq_nonneg _
  calc |∑ e ∈ G.edgeFinset, b e * Sym2.lift ⟨fun i j ↦ (u i - u j) ^ 2,
          fun _ _ ↦ by ring⟩ e|
      ≤ ∑ e ∈ G.edgeFinset, |b e * Sym2.lift ⟨fun i j ↦ (u i - u j) ^ 2,
          fun _ _ ↦ by ring⟩ e| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ e ∈ G.edgeFinset, |b e| * Sym2.lift ⟨fun i j ↦ (u i - u j) ^ 2,
          fun _ _ ↦ by ring⟩ e :=
          Finset.sum_congr rfl fun e _ ↦ by rw [abs_mul, abs_of_nonneg (hnn e)]
    _ ≤ ∑ e ∈ G.edgeFinset, |b e| * (2 * (u ⬝ᵥ u)) :=
          Finset.sum_le_sum fun e he ↦
            mul_le_mul_of_nonneg_left (sym2_diff_sq_le_two_mul_dotProduct G he u) (abs_nonneg _)
    _ = (2 * ∑ e ∈ G.edgeFinset, |b e|) * (u ⬝ᵥ u) := by
          rw [← Finset.sum_mul]; ring

/-- Spectral norm bound on every sorted eigenvalue of `weightedLaplacian G b`. -/
theorem abs_eigenvalues₀_weightedLaplacian_le (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : Sym2 V → ℝ) (k : Fin (Fintype.card V)) :
    |(isHermitian_weightedLaplacian G b).eigenvalues₀ k| ≤ 2 * ∑ e ∈ G.edgeFinset, |b e| := by
  let hL := isHermitian_weightedLaplacian G b
  let i := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) k
  let u : V → ℝ := ⇑(hL.eigenvectorBasis i)
  have hu_norm : u ⬝ᵥ u = 1 := by
    have hnorm : ‖hL.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hL.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at hnorm
    simpa [u, dotProduct, sq] using hnorm
  have heig : hL.eigenvalues₀ k = u ⬝ᵥ (weightedLaplacian G b *ᵥ u) := by
    rw [← hL.eigenvalues_apply_equivOfCardEq k]
    simpa [i, u, star_trivial] using hL.eigenvalues_eq i
  rw [heig]
  simpa [hu_norm] using abs_dotProduct_weightedLaplacian_mulVec_le G b u

/-- Every sorted eigenvalue of `weightedLaplacian G b` is `2`-Lipschitz in the $\ell^1$ edge
norm. -/
theorem abs_eigenvalues₀_weightedLaplacian_sub_le (G : SimpleGraph V) [Fintype G.edgeSet]
    (b b' : Sym2 V → ℝ) (k : Fin (Fintype.card V)) :
    |(isHermitian_weightedLaplacian G b).eigenvalues₀ k -
        (isHermitian_weightedLaplacian G b').eigenvalues₀ k| ≤
      2 * ∑ e ∈ G.edgeFinset, |b e - b' e| := by
  have hpos : 0 < Fintype.card V := Fin.pos k
  let hA := isHermitian_weightedLaplacian G b
  let hD := isHermitian_weightedLaplacian G (b' - b)
  let hB := isHermitian_weightedLaplacian G b'
  have heq : weightedLaplacian G b + weightedLaplacian G (b' - b) = weightedLaplacian G b' := by
    rw [← weightedLaplacian_add, add_sub_cancel]
  let first : Fin (Fintype.card V) := ⟨0, hpos⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hupper := hA.eigenvalues₀_add_le hD (i := k) (j := first) (k := k) (by simp [first])
  have hlower := hA.le_eigenvalues₀_add hD (i := k) (j := last) (k := k)
    (by change (k : ℕ) + Fintype.card V ≤ k + (Fintype.card V - 1) + 1; omega)
  rw [eigenvalues₀_congr heq (hA.add hD) hB k] at hupper hlower
  have hM : ∑ e ∈ G.edgeFinset, |(b' - b) e| = ∑ e ∈ G.edgeFinset, |b e - b' e| :=
    Finset.sum_congr rfl fun e _ ↦ abs_sub_comm _ _
  have hD_first := abs_le.mp (abs_eigenvalues₀_weightedLaplacian_le G (b' - b) first)
  have hD_last := abs_le.mp (abs_eigenvalues₀_weightedLaplacian_le G (b' - b) last)
  rw [hM] at hD_first hD_last
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Global `2`-Lipschitz bound on `λ₂(L_G(b))` with respect to the $\ell^1$ difference of edge
bandwidths. -/
theorem abs_weightedAlgebraicConnectivity_sub_le (G : SimpleGraph V) [Fintype G.edgeSet]
    (b b' : Sym2 V → ℝ) (hcard : 2 ≤ Fintype.card V) :
    |weightedAlgebraicConnectivity G b hcard - weightedAlgebraicConnectivity G b' hcard| ≤
      2 * ∑ e ∈ G.edgeFinset, |b e - b' e| :=
  abs_eigenvalues₀_weightedLaplacian_sub_le G b b' ⟨Fintype.card V - 2, by omega⟩

theorem weightedLaplacian_edgeCapacityExt_restrict (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : Sym2 V → ℝ) :
    weightedLaplacian G (edgeCapacityExt G fun e : G.edgeFinset ↦ b e) = weightedLaplacian G b := by
  have hadj : weightedAdj G (edgeCapacityExt G fun e : G.edgeFinset ↦ b e) = weightedAdj G b := by
    ext i j
    by_cases hij : G.Adj i j
    · have hm : s(i, j) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hij
      simp [hij, hm]
    · simp [hij]
  simp only [weightedLaplacian_def, hadj]

/-- `λ₂` is `2`-Lipschitz on the `ℓ¹` edge-capacity space `PiLp 1 (fun _ : G.edgeFinset ↦ ℝ)`. -/
theorem lipschitzWith_weightedAlgebraicConnectivity_L1 (G : SimpleGraph V) [Fintype G.edgeSet]
    (hcard : 2 ≤ Fintype.card V) :
    LipschitzWith 2
      (fun x : PiLp 1 (fun _ : G.edgeFinset ↦ ℝ) ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_ofNat, PiLp.dist_eq_of_L1]
  calc |weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard -
          weightedAlgebraicConnectivity G (edgeCapacityExt G y) hcard|
      ≤ 2 * ∑ e ∈ G.edgeFinset, |edgeCapacityExt G x e - edgeCapacityExt G y e| :=
        abs_weightedAlgebraicConnectivity_sub_le G _ _ hcard
    _ = 2 * ∑ e : G.edgeFinset, dist (x e) (y e) := by
        rw [sum_edgeFinset_abs_edgeCapacityExt_sub]
        simp [Real.dist_eq]

/-- `λ₂` is `2`-Lipschitz on any subset `s` of `PiLp 1 (fun _ : G.edgeFinset ↦ ℝ)`. -/
theorem lipschitzOnWith_weightedAlgebraicConnectivity_L1 (G : SimpleGraph V) [Fintype G.edgeSet]
    (hcard : 2 ≤ Fintype.card V) (s : Set (PiLp 1 (fun _ : G.edgeFinset ↦ ℝ))) :
    LipschitzOnWith 2
      (fun x : PiLp 1 (fun _ : G.edgeFinset ↦ ℝ) ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) s :=
  (lipschitzWith_weightedAlgebraicConnectivity_L1 G hcard).lipschitzOnWith

/-- `λ₂` is `(2 * √|E|)`-Lipschitz on the Euclidean edge-capacity space
`EuclideanSpace ℝ G.edgeFinset`. -/
theorem lipschitzWith_weightedAlgebraicConnectivity_L2 (G : SimpleGraph V) [Fintype G.edgeSet]
    (hcard : 2 ≤ Fintype.card V) :
    LipschitzWith (⟨2 * Real.sqrt G.edgeFinset.card, by positivity⟩ : NNReal)
      (fun x : EuclideanSpace ℝ G.edgeFinset ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, PiLp.dist_eq_of_L2]
  change |weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard -
      weightedAlgebraicConnectivity G (edgeCapacityExt G y) hcard| ≤
    (2 * Real.sqrt G.edgeFinset.card) * Real.sqrt (∑ e : G.edgeFinset, dist (x e) (y e) ^ 2)
  have hcs : (∑ e : G.edgeFinset, |x e - y e|) ^ 2 ≤
      (G.edgeFinset.card : ℝ) * ∑ e : G.edgeFinset, dist (x e) (y e) ^ 2 := by
    simpa [Real.dist_eq, Fintype.card_coe] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G.edgeFinset))
        (f := fun e ↦ |x e - y e|))
  have hsum_le : ∑ e : G.edgeFinset, |x e - y e| ≤
      Real.sqrt G.edgeFinset.card * Real.sqrt (∑ e : G.edgeFinset, dist (x e) (y e) ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  calc |weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard -
          weightedAlgebraicConnectivity G (edgeCapacityExt G y) hcard|
      ≤ 2 * ∑ e ∈ G.edgeFinset, |edgeCapacityExt G x e - edgeCapacityExt G y e| :=
        abs_weightedAlgebraicConnectivity_sub_le G _ _ hcard
    _ = 2 * ∑ e : G.edgeFinset, |x e - y e| := by
        rw [sum_edgeFinset_abs_edgeCapacityExt_sub]
    _ ≤ 2 * (Real.sqrt G.edgeFinset.card *
          Real.sqrt (∑ e : G.edgeFinset, dist (x e) (y e) ^ 2)) := by
        gcongr
    _ = 2 * Real.sqrt G.edgeFinset.card *
          Real.sqrt (∑ e : G.edgeFinset, dist (x e) (y e) ^ 2) := by ring

/-- `λ₂` is `(2 * √|E|)`-Lipschitz on any subset `s` of `EuclideanSpace ℝ G.edgeFinset`. -/
theorem lipschitzOnWith_weightedAlgebraicConnectivity_L2 (G : SimpleGraph V) [Fintype G.edgeSet]
    (hcard : 2 ≤ Fintype.card V) (s : Set (EuclideanSpace ℝ G.edgeFinset)) :
    LipschitzOnWith (⟨2 * Real.sqrt G.edgeFinset.card, by positivity⟩ : NNReal)
      (fun x : EuclideanSpace ℝ G.edgeFinset ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) s :=
  (lipschitzWith_weightedAlgebraicConnectivity_L2 G hcard).lipschitzOnWith

/-- `λ₂` is `(2 * |E|)`-Lipschitz on the `ℓ^∞` edge-capacity space
`PiLp ⊤ (fun _ : G.edgeFinset ↦ ℝ)`. -/
theorem lipschitzWith_weightedAlgebraicConnectivity_Linf (G : SimpleGraph V) [Fintype G.edgeSet]
    (hcard : 2 ≤ Fintype.card V) :
    LipschitzWith (2 * (G.edgeFinset.card : NNReal))
      (fun x : PiLp ⊤ (fun _ : G.edgeFinset ↦ ℝ) ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, PiLp.dist_eq_iSup]
  have hsum_le : ∑ e : G.edgeFinset, |x e - y e| ≤
      (G.edgeFinset.card : ℝ) * ⨆ e : G.edgeFinset, dist (x e) (y e) := by
    calc ∑ e : G.edgeFinset, |x e - y e|
        ≤ ∑ _e : G.edgeFinset, ⨆ e' : G.edgeFinset, dist (x e') (y e') := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [← Real.dist_eq]
            exact le_ciSup (Finite.bddAbove_range (fun e' : G.edgeFinset ↦ dist (x e') (y e'))) e
      _ = (G.edgeFinset.card : ℝ) * ⨆ e : G.edgeFinset, dist (x e) (y e) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc |weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard -
          weightedAlgebraicConnectivity G (edgeCapacityExt G y) hcard|
      ≤ 2 * ∑ e ∈ G.edgeFinset, |edgeCapacityExt G x e - edgeCapacityExt G y e| :=
        abs_weightedAlgebraicConnectivity_sub_le G _ _ hcard
    _ = 2 * ∑ e : G.edgeFinset, |x e - y e| := by
        rw [sum_edgeFinset_abs_edgeCapacityExt_sub]
    _ ≤ 2 * ((G.edgeFinset.card : ℝ) * ⨆ e : G.edgeFinset, dist (x e) (y e)) := by
        gcongr
    _ = 2 * (G.edgeFinset.card : ℝ) * ⨆ e : G.edgeFinset, dist (x e) (y e) := by ring

/-- `λ₂` is `(2 * |E|)`-Lipschitz on any subset `s` of `PiLp ⊤ (fun _ : G.edgeFinset ↦ ℝ)`. -/
theorem lipschitzOnWith_weightedAlgebraicConnectivity_Linf (G : SimpleGraph V) [Fintype G.edgeSet]
    (hcard : 2 ≤ Fintype.card V) (s : Set (PiLp ⊤ (fun _ : G.edgeFinset ↦ ℝ))) :
    LipschitzOnWith (2 * (G.edgeFinset.card : NNReal))
      (fun x : PiLp ⊤ (fun _ : G.edgeFinset ↦ ℝ) ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) s :=
  (lipschitzWith_weightedAlgebraicConnectivity_Linf G hcard).lipschitzOnWith

end MonotonicityAndLipschitz

end Papers.arxiv_2410_03023
