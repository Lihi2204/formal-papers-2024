module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Macgregor, He Sun, "Spectral Toolkit
   of Algorithms for Graphs: Technical Report (2)", arXiv:2407.07096,
   https://arxiv.org/abs/2407.07096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2407_07096.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Similarity Graphs, Normalized Laplacians, and MS Edge Sampling (`arXiv:2407.07096`, §4)

This module formalizes Section 4 of Peter Macgregor and
He Sun, *Spectral Toolkit of Algorithms for Graphs: Technical Report (2)* (`arXiv:2407.07096`),
building on `CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian`,
`CslibFrontier.Probability.Product`, `CslibFrontier.Probability.PMF.Coin`, and
`Mathlib.Analysis.Matrix.{Spectrum, PosDef}`.

## Main definitions

* `SimilarityGraph`: symmetric nonnegative loopless weighted graph on a vertex type `V`, with
  `supportGraph`, `weightMatrix`, `weightedDegree`, `combLaplacian` (via `Matrix.laplacian`),
  `normLaplacian`, and kernel construction `SimilarityGraph.ofKernel` (`main.tex:616-617`).
* `fullKernelMatrix`, `fullKernelDegree`: the full `V × V` kernel matrix
  `W_F(i, j) = k(‖x_i - x_j‖)` and degree `deg_F(i) = ∑ j, k(‖x_i - x_j‖)` (`main.tex:636`).
* `msEdgeSamplingScore`, `weightedEdgeSamplingScore`: the MS edge-sampling probabilities
  `w_F(i, j) / deg_F(i) + w_F(i, j) / deg_F(j)` from Equation (1) (`main.tex:632`).
* `edgeSparsifierPMF`, `sampledSimilarityGraph`, `sampledEdgeCount`: independent Bernoulli edge
  sparsification and reweighted graph construction (`main.tex:630-638`).

## Main results

* `laplacian_fullKernelMatrix_eq_combLaplacian`: `Matrix.laplacian` of the full kernel matrix
  equals `combLaplacian` of the loopless similarity graph (self-loops cancel identically).
* `fullKernelDegree_eq_card_mul_kernelDensity`, `ofKernel_weightedDegree_add_self`: exact
  proportionality `deg_F(i) = n * K(x_i)` between graph degrees and kernel density
  (`main.tex:636, 639`).
* `sum_msEdgeSamplingScore`, `sum_weightedEdgeSamplingScore`,
  `sum_edgeFinset_weightedEdgeSamplingScore`: the MS scores sum to `2 * n` over ordered pairs and
  exactly `n` over undirected support edges (`main.tex:631-638`).
* `pmfExpect_sampledEdgeCount_le`: sampling edges with probabilities `q_e ≤ C * score(e)` yields
  at most `C * n` expected edges (`main.tex:638`).
* `pmfExpect_sampledSimilarityGraph_weight`, `pmfExpect_sampledSimilarityGraph_weightedDegree`,
  `pmfExpect_sampledSimilarityGraph_laplacian_quad`: exact unbiasedness of edge-reweighted
  sparsification for all edge weights, vertex degrees, and Laplacian quadratic forms.
* `dotProduct_combLaplacian_mulVec`, `posSemidef_combLaplacian`, `dotProduct_normLaplacian_mulVec`,
  `posSemidef_normLaplacian`, `normLaplacian_eigenvalues_mem_Icc`: Dirichlet quadratic-form
  identities, positive semidefiniteness, and `[0, 2]` spectral range (`main.tex:612`).
* `combLaplacian_mulVec_eq_zero_iff`, `normLaplacian_mulVec_eq_zero_iff`,
  `normLaplacian_mulVec_clusterIndicator`: kernel characterization and exact zero-eigenvectors for
  connected clusters.
* `gaussianSimilarityGraph_supportGraph_eq_top`, `gaussianSimilarityGraph_connected`,
  `spectralClustering_witness_fin2`: connectedness of the Gaussian similarity graph and a
  non-degenerate concrete witness on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace Papers.arxiv_2407_07096

open Cslib.Probability Matrix
open scoped ENNReal NNReal unitInterval

/-! ### Weighted Similarity Graphs and Laplacians (`main.tex:611-617, 629-637`) -/

/-- A symmetric nonnegative loopless weighted graph on vertex set `V`. -/
@[ext]
structure SimilarityGraph (V : Type*) where
  /-- Edge weight function `w(u, v)`. -/
  weight : V → V → ℝ
  /-- All edge weights are nonnegative. -/
  weight_nonneg : ∀ u v : V, 0 ≤ weight u v
  /-- Edge weights are symmetric: `w(u, v) = w(v, u)`. -/
  weight_symm : ∀ u v : V, weight u v = weight v u
  /-- Zero self-loop weight: `w(v, v) = 0`. -/
  weight_self : ∀ v : V, weight v v = 0

namespace SimilarityGraph

variable {V : Type*}

/-- Underlying simple support graph with edges where `0 < G.weight u v`. -/
def supportGraph (G : SimilarityGraph V) : SimpleGraph V where
  Adj u v := 0 < G.weight u v
  symm := ⟨fun u v h ↦ by rwa [G.weight_symm]⟩
  loopless := ⟨fun u h ↦ by linarith [G.weight_self u]⟩

/-- Adjacency characterization for `supportGraph`. -/
theorem supportGraph_adj (G : SimilarityGraph V) (u v : V) :
    G.supportGraph.Adj u v ↔ 0 < G.weight u v := by
  rfl

/-- Non-adjacent vertex pairs have zero weight. -/
theorem weight_eq_zero_of_not_adj (G : SimilarityGraph V) {u v : V}
    (h : ¬ G.supportGraph.Adj u v) : G.weight u v = 0 :=
  le_antisymm (not_lt.mp h) (G.weight_nonneg u v)

/-- Symmetric weight matrix `W_G(u, v) = G.weight u v`. -/
def weightMatrix (G : SimilarityGraph V) : Matrix V V ℝ :=
  Matrix.of G.weight

/-- Entrywise formula for `weightMatrix`. -/
@[simp]
theorem weightMatrix_apply (G : SimilarityGraph V) (u v : V) :
    G.weightMatrix u v = G.weight u v := by
  rfl

/-- `G.weightMatrix` is symmetric. -/
theorem isSymm_weightMatrix (G : SimilarityGraph V) : G.weightMatrix.IsSymm := by
  ext u v
  exact G.weight_symm v u

/-- Weighted degree `deg_G(u) = ∑ v, w(u, v)` of vertex `u`. -/
def weightedDegree [Fintype V] (G : SimilarityGraph V) (u : V) : ℝ :=
  ∑ v : V, G.weight u v

/-- Formula for `weightedDegree`. -/
theorem weightedDegree_eq [Fintype V] (G : SimilarityGraph V) (u : V) :
    G.weightedDegree u = ∑ v : V, G.weight u v := by
  rfl

/-- Every weighted degree is nonnegative. -/
theorem weightedDegree_nonneg [Fintype V] (G : SimilarityGraph V) (u : V) :
    0 ≤ G.weightedDegree u :=
  Finset.sum_nonneg fun v _ ↦ G.weight_nonneg u v

/-- Combinatorial weighted Laplacian `L_G = D_G - W_G`, instantiated directly from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian`. -/
def combLaplacian [Fintype V] [DecidableEq V] (G : SimilarityGraph V) : Matrix V V ℝ :=
  G.weightMatrix.laplacian

/-- Entrywise formula for `combLaplacian`. -/
theorem combLaplacian_apply [Fintype V] [DecidableEq V] (G : SimilarityGraph V) (u v : V) :
    G.combLaplacian u v = (if u = v then G.weightedDegree u else 0) - G.weight u v := by
  rw [combLaplacian, Matrix.laplacian_apply]
  rfl

/-- `G.combLaplacian` is symmetric. -/
theorem isSymm_combLaplacian [Fintype V] [DecidableEq V] (G : SimilarityGraph V) :
    G.combLaplacian.IsSymm := by
  ext u v
  rw [Matrix.transpose_apply, combLaplacian_apply, combLaplacian_apply, G.weight_symm v u]
  by_cases huv : v = u
  · subst huv; simp
  · have hvu : u ≠ v := Ne.symm huv
    simp [huv, hvu]

/-- `G.combLaplacian` is Hermitian. -/
theorem isHermitian_combLaplacian [Fintype V] [DecidableEq V] (G : SimilarityGraph V) :
    G.combLaplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_combLaplacian

/-- Matrix-vector product `(L_G f)_u = ∑ v, w(u, v) * (f u - f v)`. -/
theorem combLaplacian_mulVec_apply [Fintype V] [DecidableEq V] (G : SimilarityGraph V)
    (f : V → ℝ) (u : V) :
    (G.combLaplacian *ᵥ f) u = ∑ v : V, G.weight u v * (f u - f v) := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [combLaplacian_apply, sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, weightedDegree_eq, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← mul_sub]

/-- **Dirichlet quadratic-form identity for `combLaplacian`**:
`fᵀ L_G f = (1 / 2) * ∑ u, ∑ v, w(u, v) * (f u - f v)^2`. -/
theorem dotProduct_combLaplacian_mulVec [Fintype V] [DecidableEq V] (G : SimilarityGraph V)
    (f : V → ℝ) :
    f ⬝ᵥ (G.combLaplacian *ᵥ f) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (f u - f v) ^ 2 := by
  have h1 : f ⬝ᵥ (G.combLaplacian *ᵥ f) =
      ∑ u : V, ∑ v : V, G.weight u v * (f u * (f u - f v)) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [combLaplacian_mulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have h2 : f ⬝ᵥ (G.combLaplacian *ᵥ f) =
      ∑ u : V, ∑ v : V, G.weight u v * (f v * (f v - f u)) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.weight_symm v u]
  have hadd : 2 * (f ⬝ᵥ (G.combLaplacian *ᵥ f)) =
      ∑ u : V, ∑ v : V, G.weight u v * (f u - f v) ^ 2 := by
    calc 2 * (f ⬝ᵥ (G.combLaplacian *ᵥ f))
        = (∑ u : V, ∑ v : V, G.weight u v * (f u * (f u - f v))) +
            (∑ u : V, ∑ v : V, G.weight u v * (f v * (f v - f u))) := by linarith [h1, h2]
      _ = ∑ u : V, ∑ v : V,
            (G.weight u v * (f u * (f u - f v)) + G.weight u v * (f v * (f v - f u))) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = ∑ u : V, ∑ v : V, G.weight u v * (f u - f v) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

/-- `G.combLaplacian` is positive semidefinite. -/
theorem posSemidef_combLaplacian [Fintype V] [DecidableEq V] (G : SimilarityGraph V) :
    G.combLaplacian.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.isHermitian_combLaplacian, fun f ↦ ?_⟩
  simp only [star_trivial, dotProduct_combLaplacian_mulVec]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (G.weight_nonneg u v) (sq_nonneg _))

/-- Kernel characterization of `combLaplacian`: `L_G f = 0` iff `f` is constant across every edge
of `G.supportGraph`. -/
theorem combLaplacian_mulVec_eq_zero_iff [Fintype V] [DecidableEq V] (G : SimilarityGraph V)
    (f : V → ℝ) :
    G.combLaplacian *ᵥ f = 0 ↔ ∀ u v : V, G.supportGraph.Adj u v → f u = f v := by
  constructor
  · intro hf u v huv
    have hq : f ⬝ᵥ (G.combLaplacian *ᵥ f) = 0 := by simp [hf]
    rw [dotProduct_combLaplacian_mulVec] at hq
    have hsum0 : ∑ a : V, ∑ b : V, G.weight a b * (f a - f b) ^ 2 = 0 := by linarith
    have hu0 : ∑ b : V, G.weight u b * (f u - f b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (G.weight_nonneg a b) (sq_nonneg _)).mp
        hsum0 u (Finset.mem_univ u)
    have huv0 : G.weight u v * (f u - f v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (G.weight_nonneg u b) (sq_nonneg _)).mp hu0 v (Finset.mem_univ v)
    have hwpos : G.weight u v ≠ 0 := ne_of_gt ((G.supportGraph_adj u v).mp huv)
    have hsq0 : (f u - f v) ^ 2 = 0 := (mul_eq_zero.mp huv0).resolve_left hwpos
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hconst
    ext u
    rw [combLaplacian_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hadj : G.supportGraph.Adj u v
    · rw [hconst u v hadj, sub_self, mul_zero]
    · rw [G.weight_eq_zero_of_not_adj hadj, zero_mul]

/-- Symmetric normalized Laplacian `ℒ_G = D_G^{-1/2} L_G D_G^{-1/2}` (`main.tex:612`). -/
noncomputable def normLaplacian [Fintype V] [DecidableEq V] (G : SimilarityGraph V) :
    Matrix V V ℝ :=
  Matrix.diagonal (fun u ↦ (Real.sqrt (G.weightedDegree u))⁻¹) * G.combLaplacian *
    Matrix.diagonal (fun u ↦ (Real.sqrt (G.weightedDegree u))⁻¹)

/-- Matrix formula for `G.normLaplacian`. -/
theorem normLaplacian_eq [Fintype V] [DecidableEq V] (G : SimilarityGraph V) :
    G.normLaplacian =
      Matrix.diagonal (fun u ↦ (Real.sqrt (G.weightedDegree u))⁻¹) * G.combLaplacian *
        Matrix.diagonal (fun u ↦ (Real.sqrt (G.weightedDegree u))⁻¹) := by
  rfl

/-- `G.normLaplacian` is symmetric. -/
theorem isSymm_normLaplacian [Fintype V] [DecidableEq V] (G : SimilarityGraph V) :
    G.normLaplacian.IsSymm := by
  rw [normLaplacian, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, G.isSymm_combLaplacian.eq, Matrix.mul_assoc]

/-- `G.normLaplacian` is Hermitian. -/
theorem isHermitian_normLaplacian [Fintype V] [DecidableEq V] (G : SimilarityGraph V) :
    G.normLaplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_normLaplacian

/-- Quadratic form of the normalized Laplacian:
`fᵀ ℒ_G f = (1 / 2) * ∑ u, ∑ v, w(u, v) * (f u / √d_u - f v / √d_v)^2`. -/
theorem dotProduct_normLaplacian_mulVec [Fintype V] [DecidableEq V] (G : SimilarityGraph V)
    (f : V → ℝ) :
    f ⬝ᵥ (G.normLaplacian *ᵥ f) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        G.weight u v *
          (f u / Real.sqrt (G.weightedDegree u) - f v / Real.sqrt (G.weightedDegree v)) ^ 2 := by
  let D : Matrix V V ℝ := Matrix.diagonal fun u ↦ (Real.sqrt (G.weightedDegree u))⁻¹
  have hDf (u : V) : (D *ᵥ f) u = f u / Real.sqrt (G.weightedDegree u) := by
    simp [D, Matrix.mulVec_diagonal, div_eq_inv_mul]
  calc f ⬝ᵥ (G.normLaplacian *ᵥ f)
      = f ⬝ᵥ (D *ᵥ (G.combLaplacian *ᵥ (D *ᵥ f))) := by
        rw [normLaplacian, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (Dᵀ *ᵥ f) ⬝ᵥ (G.combLaplacian *ᵥ (D *ᵥ f)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = (D *ᵥ f) ⬝ᵥ (G.combLaplacian *ᵥ (D *ᵥ f)) := by
        simp [D, Matrix.diagonal_transpose]
    _ = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          G.weight u v *
            (f u / Real.sqrt (G.weightedDegree u) - f v / Real.sqrt (G.weightedDegree v)) ^ 2 := by
        rw [dotProduct_combLaplacian_mulVec]
        simp_rw [hDf]

/-- `G.normLaplacian` is positive semidefinite. -/
theorem posSemidef_normLaplacian [Fintype V] [DecidableEq V] (G : SimilarityGraph V) :
    G.normLaplacian.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.isHermitian_normLaplacian, fun f ↦ ?_⟩
  simp only [star_trivial, dotProduct_normLaplacian_mulVec]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (G.weight_nonneg u v) (sq_nonneg _))

/-- Upper Rayleigh bound `fᵀ ℒ_G f ≤ 2 * (f ⬝ᵥ f)` for the normalized Laplacian. -/
theorem dotProduct_normLaplacian_mulVec_le [Fintype V] [DecidableEq V] (G : SimilarityGraph V)
    (f : V → ℝ) :
    f ⬝ᵥ (G.normLaplacian *ᵥ f) ≤ 2 * (f ⬝ᵥ f) := by
  rw [dotProduct_normLaplacian_mulVec]
  have hsq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have h1 :
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          G.weight u v *
            (f u / Real.sqrt (G.weightedDegree u) - f v / Real.sqrt (G.weightedDegree v)) ^ 2 ≤
        ∑ u : V, ∑ v : V,
          G.weight u v *
            ((f u / Real.sqrt (G.weightedDegree u)) ^ 2 +
              (f v / Real.sqrt (G.weightedDegree v)) ^ 2) := by
    have hle := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left
          (hsq (f u / Real.sqrt (G.weightedDegree u)) (f v / Real.sqrt (G.weightedDegree v)))
          (G.weight_nonneg u v)
    have h2 :
        ∑ u : V, ∑ v : V,
            G.weight u v *
              (2 * ((f u / Real.sqrt (G.weightedDegree u)) ^ 2 +
                (f v / Real.sqrt (G.weightedDegree v)) ^ 2)) =
          2 * ∑ u : V, ∑ v : V,
            G.weight u v *
              ((f u / Real.sqrt (G.weightedDegree u)) ^ 2 +
                (f v / Real.sqrt (G.weightedDegree v)) ^ 2) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    linarith
  have hterm (u : V) :
      G.weightedDegree u * (f u / Real.sqrt (G.weightedDegree u)) ^ 2 ≤ f u ^ 2 := by
    by_cases hd : G.weightedDegree u = 0
    · simp [hd, sq_nonneg]
    · have hpos : 0 < G.weightedDegree u := lt_of_le_of_ne (G.weightedDegree_nonneg u) (Ne.symm hd)
      rw [div_pow, Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne']
  have h2 :
      ∑ u : V, ∑ v : V,
          G.weight u v *
            ((f u / Real.sqrt (G.weightedDegree u)) ^ 2 +
              (f v / Real.sqrt (G.weightedDegree v)) ^ 2) =
        2 * ∑ u : V, G.weightedDegree u * (f u / Real.sqrt (G.weightedDegree u)) ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hleft :
        ∑ u : V, ∑ v : V, G.weight u v * (f u / Real.sqrt (G.weightedDegree u)) ^ 2 =
          ∑ u : V, G.weightedDegree u * (f u / Real.sqrt (G.weightedDegree u)) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, weightedDegree_eq]
    have hright :
        ∑ u : V, ∑ v : V, G.weight u v * (f v / Real.sqrt (G.weightedDegree v)) ^ 2 =
          ∑ v : V, G.weightedDegree v * (f v / Real.sqrt (G.weightedDegree v)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_mul, weightedDegree_eq]
      congr 1
      exact Finset.sum_congr rfl fun u _ ↦ G.weight_symm u v
    rw [hleft, hright, two_mul]
  have hdot : ∑ u : V, f u ^ 2 = f ⬝ᵥ f := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ sq (f u)
  calc (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          G.weight u v *
            (f u / Real.sqrt (G.weightedDegree u) - f v / Real.sqrt (G.weightedDegree v)) ^ 2
      ≤ 2 * ∑ u : V, G.weightedDegree u * (f u / Real.sqrt (G.weightedDegree u)) ^ 2 := by
        linarith [h1, h2]
    _ ≤ 2 * ∑ u : V, f u ^ 2 := by
        gcongr
        exact hterm _
    _ = 2 * (f ⬝ᵥ f) := by rw [hdot]

/-- **Spectral range of the normalized Laplacian (`main.tex:612`)**: every eigenvalue of
`G.normLaplacian` lies in `[0, 2]`. -/
theorem normLaplacian_eigenvalues_mem_Icc [Fintype V] [DecidableEq V] (G : SimilarityGraph V)
    (i : V) :
    G.isHermitian_normLaplacian.eigenvalues i ∈ Set.Icc (0 : ℝ) 2 := by
  refine ⟨G.posSemidef_normLaplacian.eigenvalues_nonneg i, ?_⟩
  set v : V → ℝ := ⇑(G.isHermitian_normLaplacian.eigenvectorBasis i)
  have hnorm : v ⬝ᵥ v = 1 := by
    have h1 := G.isHermitian_normLaplacian.eigenvectorBasis.orthonormal.1 i
    have hsq : ‖G.isHermitian_normLaplacian.eigenvectorBasis i‖ ^ 2 = 1 := by simp [h1]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [v, dotProduct, sq] using hsq
  have heig : G.isHermitian_normLaplacian.eigenvalues i = v ⬝ᵥ (G.normLaplacian *ᵥ v) := by
    simpa [v] using G.isHermitian_normLaplacian.eigenvalues_eq i
  have hle := G.dotProduct_normLaplacian_mulVec_le v
  rw [← heig, hnorm, mul_one] at hle
  exact hle

/-- Kernel characterization of `normLaplacian` when all vertices have positive weighted degree:
`ℒ_G f = 0` iff `u ↦ f u / √d_u` is constant across every edge of `G.supportGraph`. -/
theorem normLaplacian_mulVec_eq_zero_iff [Fintype V] [DecidableEq V] (G : SimilarityGraph V)
    (hdeg : ∀ u : V, 0 < G.weightedDegree u) (f : V → ℝ) :
    G.normLaplacian *ᵥ f = 0 ↔
      ∀ u v : V, G.supportGraph.Adj u v →
        f u / Real.sqrt (G.weightedDegree u) = f v / Real.sqrt (G.weightedDegree v) := by
  let D : Matrix V V ℝ := Matrix.diagonal fun u ↦ (Real.sqrt (G.weightedDegree u))⁻¹
  have hDf : D *ᵥ f = fun u ↦ f u / Real.sqrt (G.weightedDegree u) := by
    ext u; simp [D, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hmul : G.normLaplacian *ᵥ f = D *ᵥ (G.combLaplacian *ᵥ (D *ᵥ f)) := by
    rw [normLaplacian, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hD_inj (w : V → ℝ) : D *ᵥ w = 0 ↔ w = 0 := by
    constructor
    · intro hw
      ext u
      have hu := congrFun hw u
      simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero, inv_eq_zero] at hu
      exact hu.resolve_left (Real.sqrt_ne_zero'.mpr (hdeg u))
    · intro hw; simp [hw]
  rw [hmul, hD_inj, G.combLaplacian_mulVec_eq_zero_iff, hDf]

/-- **Cluster zero-eigenvector theorem (`main.tex:612, 629`)**: if a vertex subset `C` has no edges
to its complement in `G.supportGraph`, then the degree-weighted cluster indicator
`v ↦ if v ∈ C then √(deg_G(v)) else 0` lies in the kernel of `G.normLaplacian`. -/
theorem normLaplacian_mulVec_clusterIndicator [Fintype V] [DecidableEq V] (G : SimilarityGraph V)
    (hdeg : ∀ u : V, 0 < G.weightedDegree u) {C : Finset V}
    (hisol : ∀ u ∈ C, ∀ v ∉ C, ¬ G.supportGraph.Adj u v) :
    G.normLaplacian *ᵥ (fun v ↦ if v ∈ C then Real.sqrt (G.weightedDegree v) else 0) = 0 := by
  rw [G.normLaplacian_mulVec_eq_zero_iff hdeg]
  intro u v huv
  have hsu : Real.sqrt (G.weightedDegree u) ≠ 0 := Real.sqrt_ne_zero'.mpr (hdeg u)
  have hsv : Real.sqrt (G.weightedDegree v) ≠ 0 := Real.sqrt_ne_zero'.mpr (hdeg v)
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · simp [hu, hv, div_self hsu, div_self hsv]
  · exact absurd huv (hisol u hu v hv)
  · exact absurd huv.symm (hisol v hv u hu)
  · simp [hu, hv]

/-- The loopless kernel similarity graph constructed from data points `x : V → E` and a kernel
function `k` (`main.tex:616-617`). -/
noncomputable def ofKernel {E : Type*} [SeminormedAddCommGroup E] (k : ℝ → ℝ)
    (hk : IsKernelFunction k) (x : V → E) : SimilarityGraph V where
  weight u v :=
    let _ := Classical.decEq V
    if u = v then 0 else k ‖x u - x v‖
  weight_nonneg u v := by
    classical
    split_ifs
    · exact le_rfl
    · exact hk.nonneg _
  weight_symm u v := by
    classical
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp [huv, hvu, norm_sub_rev]
  weight_self v := by
    classical
    simp

/-- Off-diagonal weights of `ofKernel` equal `k ‖x u - x v‖`. -/
theorem ofKernel_weight_of_ne {E : Type*} [SeminormedAddCommGroup E] (k : ℝ → ℝ)
    (hk : IsKernelFunction k) (x : V → E) {u v : V} (huv : u ≠ v) :
    (ofKernel k hk x).weight u v = k ‖x u - x v‖ := by
  classical
  simp [ofKernel, huv]

/-- For the Gaussian kernel (`a ≥ 0`), the similarity graph is fully connected (`supportGraph = ⊤`,
`main.tex:616-617`). -/
theorem gaussianSimilarityGraph_supportGraph_eq_top {E : Type*} [SeminormedAddCommGroup E]
    {a : ℝ} (ha : 0 ≤ a) (x : V → E) :
    (ofKernel (gaussianKernel a) (isKernelFunction_gaussianKernel ha) x).supportGraph = ⊤ := by
  ext u v
  rw [supportGraph_adj, SimpleGraph.top_adj]
  by_cases huv : u = v
  · subst huv
    simp [(ofKernel (gaussianKernel a) (isKernelFunction_gaussianKernel ha) x).weight_self]
  · simp [huv, ofKernel_weight_of_ne, gaussianKernel_pos]

/-- On a nonempty dataset, the Gaussian similarity graph is connected. -/
theorem gaussianSimilarityGraph_connected {E : Type*} [SeminormedAddCommGroup E] [Nonempty V]
    {a : ℝ} (ha : 0 ≤ a) (x : V → E) :
    (ofKernel (gaussianKernel a)
      (isKernelFunction_gaussianKernel ha) x).supportGraph.Connected := by
  rw [gaussianSimilarityGraph_supportGraph_eq_top ha x]
  exact SimpleGraph.connected_top

end SimilarityGraph

/-! ### Full Kernel Matrix, Degree–KDE Proportionality, and MS Sampling (`main.tex:630-643`) -/

/-- The full `V × V` kernel similarity matrix `W_F(i, j) = k(‖x_i - x_j‖)` (`main.tex:617, 636`).
-/
def fullKernelMatrix {V E : Type*} [SeminormedAddCommGroup E] (k : ℝ → ℝ) (x : V → E) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ k ‖x i - x j‖

/-- Entrywise formula for `fullKernelMatrix`. -/
theorem fullKernelMatrix_apply {V E : Type*} [SeminormedAddCommGroup E] (k : ℝ → ℝ) (x : V → E)
    (i j : V) :
    fullKernelMatrix k x i j = k ‖x i - x j‖ := by
  rfl

/-- The full kernel vertex degree `deg_F(i) = ∑ j, k(‖x_i - x_j‖)` including the diagonal term
(`main.tex:636`). -/
def fullKernelDegree {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] (k : ℝ → ℝ)
    (x : V → E) (i : V) : ℝ :=
  ∑ j : V, k ‖x i - x j‖

/-- Formula for `fullKernelDegree` (`main.tex:636`). -/
theorem fullKernelDegree_eq {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] (k : ℝ → ℝ)
    (x : V → E) (i : V) :
    fullKernelDegree k x i = ∑ j : V, k ‖x i - x j‖ := by
  rfl

/-- **Laplacian invariance to diagonal self-loops**: `Matrix.laplacian` of `fullKernelMatrix k x`
is identical to `combLaplacian` of the loopless `SimilarityGraph.ofKernel k hk x`. -/
theorem laplacian_fullKernelMatrix_eq_combLaplacian {V E : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup E] (k : ℝ → ℝ) (hk : IsKernelFunction k) (x : V → E) :
    (fullKernelMatrix k x).laplacian = (SimilarityGraph.ofKernel k hk x).combLaplacian := by
  ext u v
  rw [Matrix.laplacian_apply, SimilarityGraph.combLaplacian_apply,
    SimilarityGraph.weightedDegree_eq]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, fullKernelMatrix, Matrix.of_apply,
      (SimilarityGraph.ofKernel k hk x).weight_self, sub_zero]
    rw [← Finset.add_sum_erase Finset.univ (fun w : V ↦ k ‖x u - x w‖) (Finset.mem_univ u),
      add_sub_cancel_left]
    rw [← Finset.add_sum_erase Finset.univ
        (fun w : V ↦ (SimilarityGraph.ofKernel k hk x).weight u w) (Finset.mem_univ u),
      (SimilarityGraph.ofKernel k hk x).weight_self, zero_add]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    exact (SimilarityGraph.ofKernel_weight_of_ne k hk x (Finset.ne_of_mem_erase hw).symm).symm
  · simp [huv, fullKernelMatrix, SimilarityGraph.ofKernel_weight_of_ne k hk x huv]

/-- **Degree–KDE proportionality (`main.tex:636, 639`)**: for every vertex `i`, the full kernel
degree `deg_F(i)` equals `n * K(x_i)`. -/
theorem fullKernelDegree_eq_card_mul_kernelDensity {V E : Type*} [Fintype V] [Nonempty V]
    [SeminormedAddCommGroup E] (k : ℝ → ℝ) (x : V → E) (i : V) :
    fullKernelDegree k x i = (Fintype.card V : ℝ) * kernelDensity k x (x i) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [fullKernelDegree, kernelDensity_eq]
  field_simp [hn]

/-- Relation between the loopless weighted degree of `SimilarityGraph.ofKernel` and `kernelDensity`:
`deg_loopless(i) + k(0) = n * K(x_i)`. -/
theorem ofKernel_weightedDegree_add_self {V E : Type*} [Fintype V] [Nonempty V]
    [SeminormedAddCommGroup E] (k : ℝ → ℝ) (hk : IsKernelFunction k) (x : V → E) (i : V) :
    (SimilarityGraph.ofKernel k hk x).weightedDegree i + k 0 =
      (Fintype.card V : ℝ) * kernelDensity k x (x i) := by
  classical
  rw [← fullKernelDegree_eq_card_mul_kernelDensity k x i, fullKernelDegree,
    SimilarityGraph.weightedDegree_eq,
    ← Finset.add_sum_erase Finset.univ (fun j : V ↦ k ‖x i - x j‖) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ
      (fun j : V ↦ (SimilarityGraph.ofKernel k hk x).weight i j) (Finset.mem_univ i),
    (SimilarityGraph.ofKernel k hk x).weight_self, zero_add, sub_self, norm_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact SimilarityGraph.ofKernel_weight_of_ne k hk x (Finset.ne_of_mem_erase hj).symm

/-- The MS edge-sampling score `w_F(i, j) / deg_F(i) + w_F(i, j) / deg_F(j)` from Equation (1)
(`main.tex:632`) using `fullKernelDegree`. -/
noncomputable def msEdgeSamplingScore {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : V → E) (i j : V) : ℝ :=
  k ‖x i - x j‖ / fullKernelDegree k x i + k ‖x i - x j‖ / fullKernelDegree k x j

/-- Evaluation formula for `msEdgeSamplingScore` (`main.tex:632`). -/
theorem msEdgeSamplingScore_eq {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : V → E) (i j : V) :
    msEdgeSamplingScore k x i j =
      k ‖x i - x j‖ / fullKernelDegree k x i + k ‖x i - x j‖ / fullKernelDegree k x j := by
  rfl

/-- The MS edge-sampling score `w_G(i, j) / deg_G(i) + w_G(i, j) / deg_G(j)` for any loopless
`SimilarityGraph V` (`main.tex:632`). -/
noncomputable def weightedEdgeSamplingScore {V : Type*} [Fintype V]
    (G : SimilarityGraph V) (i j : V) : ℝ :=
  G.weight i j / G.weightedDegree i + G.weight i j / G.weightedDegree j

/-- Evaluation formula for `weightedEdgeSamplingScore` (`main.tex:632`). -/
theorem weightedEdgeSamplingScore_eq {V : Type*} [Fintype V]
    (G : SimilarityGraph V) (i j : V) :
    weightedEdgeSamplingScore G i j =
      G.weight i j / G.weightedDegree i + G.weight i j / G.weightedDegree j := by
  rfl

/-- Symmetry of `weightedEdgeSamplingScore`. -/
theorem weightedEdgeSamplingScore_symm {V : Type*} [Fintype V] (G : SimilarityGraph V)
    (i j : V) :
    weightedEdgeSamplingScore G i j = weightedEdgeSamplingScore G j i := by
  rw [weightedEdgeSamplingScore, weightedEdgeSamplingScore, G.weight_symm i j, add_comm]

/-- **MS edge-sampling score sum (full kernel graph, `main.tex:631-638`)**: summing Equation (1)
over all ordered pairs `(i, j)` yields exactly `2 * n`. -/
theorem sum_msEdgeSamplingScore {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : V → E) (hdeg : ∀ i : V, fullKernelDegree k x i ≠ 0) :
    ∑ i : V, ∑ j : V, msEdgeSamplingScore k x i j = 2 * (Fintype.card V : ℝ) := by
  simp_rw [msEdgeSamplingScore, Finset.sum_add_distrib]
  have hleft : ∑ i : V, ∑ j : V, k ‖x i - x j‖ / fullKernelDegree k x i = (Fintype.card V : ℝ) := by
    have hi (i : V) : ∑ j : V, k ‖x i - x j‖ / fullKernelDegree k x i = 1 := by
      rw [← Finset.sum_div, ← fullKernelDegree, div_self (hdeg i)]
    simp [hi]
  have hright :
      ∑ i : V, ∑ j : V, k ‖x i - x j‖ / fullKernelDegree k x j = (Fintype.card V : ℝ) := by
    rw [Finset.sum_comm]
    have hj (j : V) : ∑ i : V, k ‖x i - x j‖ / fullKernelDegree k x j = 1 := by
      rw [← Finset.sum_div]
      have hsym : ∑ i : V, k ‖x i - x j‖ = fullKernelDegree k x j :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
      rw [hsym, div_self (hdeg j)]
    simp [hj]
  rw [hleft, hright, two_mul]

/-- **MS edge-sampling score sum (loopless similarity graph, ordered pairs, `main.tex:631-638`)**:
summing `w(i, j) / deg(i) + w(i, j) / deg(j)` over all ordered pairs `(i, j)` yields `2 * n`. -/
theorem sum_weightedEdgeSamplingScore {V : Type*} [Fintype V] (G : SimilarityGraph V)
    (hdeg : ∀ i : V, G.weightedDegree i ≠ 0) :
    ∑ i : V, ∑ j : V, weightedEdgeSamplingScore G i j = 2 * (Fintype.card V : ℝ) := by
  simp_rw [weightedEdgeSamplingScore, Finset.sum_add_distrib]
  have hleft : ∑ i : V, ∑ j : V, G.weight i j / G.weightedDegree i = (Fintype.card V : ℝ) := by
    have hi (i : V) : ∑ j : V, G.weight i j / G.weightedDegree i = 1 := by
      rw [← Finset.sum_div, ← SimilarityGraph.weightedDegree_eq, div_self (hdeg i)]
    simp [hi]
  have hright : ∑ i : V, ∑ j : V, G.weight i j / G.weightedDegree j = (Fintype.card V : ℝ) := by
    rw [Finset.sum_comm]
    have hj (j : V) : ∑ i : V, G.weight i j / G.weightedDegree j = 1 := by
      rw [← Finset.sum_div]
      have hsym : ∑ i : V, G.weight i j = G.weightedDegree j :=
        Finset.sum_congr rfl fun i _ ↦ G.weight_symm i j
      rw [hsym, div_self (hdeg j)]
    simp [hj]
  rw [hleft, hright, two_mul]

/-- **Handshaking identity for any symmetric function vanishing off `G.supportGraph`**:
`∑ u, ∑ v, φ u v = 2 * ∑ e ∈ G.supportGraph.edgeFinset, Sym2.lift ⟨φ, hsymm⟩ e`. -/
theorem sum_ordered_eq_two_mul_sum_edgeFinset {V : Type*} [Fintype V]
    (G : SimilarityGraph V) [DecidableRel G.supportGraph.Adj]
    (φ : V → V → ℝ) (hsymm : ∀ u v, φ u v = φ v u)
    (hzero : ∀ u v, ¬ G.supportGraph.Adj u v → φ u v = 0) :
    ∑ u : V, ∑ v : V, φ u v =
      2 * ∑ e ∈ G.supportGraph.edgeFinset, Sym2.lift ⟨φ, hsymm⟩ e := by
  classical
  have h1 : (∑ u : V, ∑ v : V, φ u v) =
      ∑ u : V, ∑ v ∈ G.supportGraph.neighborFinset u, φ u v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro v _ hv
    exact hzero u v (by simpa [SimpleGraph.mem_neighborFinset] using hv)
  rw [h1]
  let f : (Σ u : V, G.supportGraph.neighborFinset u) → Sym2 V := fun p ↦ s(p.1, p.2.1)
  have hsigma : (∑ u : V, ∑ v ∈ G.supportGraph.neighborFinset u, φ u v) =
      ∑ p : (Σ u : V, G.supportGraph.neighborFinset u), φ p.1 p.2.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦
      (Finset.sum_coe_sort (G.supportGraph.neighborFinset u) (fun v ↦ φ u v)).symm
  rw [hsigma]
  have hmap : ∀ p ∈ (Finset.univ : Finset (Σ u : V, G.supportGraph.neighborFinset u)),
      f p ∈ G.supportGraph.edgeFinset := fun p _ ↦ by
    rw [SimpleGraph.mem_edgeFinset]
    exact (SimpleGraph.mem_neighborFinset G.supportGraph p.1 p.2.1).mp p.2.2
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  cases e using Sym2.ind with | _ a b =>
    have hab : G.supportGraph.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    have hne : a ≠ b := hab.ne
    let p₁ : Σ u : V, G.supportGraph.neighborFinset u :=
      ⟨a, ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab⟩⟩
    let p₂ : Σ u : V, G.supportGraph.neighborFinset u :=
      ⟨b, ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab.symm⟩⟩
    have hp12 : p₁ ≠ p₂ := fun h ↦ hne (congrArg Sigma.fst h)
    have hfib : (Finset.univ.filter fun p ↦ f p = s(a, b)) = ({p₁, p₂} : Finset _) := by
      ext ⟨u, ⟨v, hv⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f, Sym2.eq_iff, p₁, p₂, Sigma.mk.inj_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; exact ⟨rfl, HEq.rfl⟩
        · right; exact ⟨rfl, HEq.rfl⟩
      · rintro (⟨rfl, hv'⟩ | ⟨rfl, hv'⟩)
        · left; exact ⟨rfl, by simpa using hv'⟩
        · right; exact ⟨rfl, by simpa using hv'⟩
    rw [hfib, Finset.sum_pair hp12]
    simp only [p₁, p₂, Sym2.lift_mk]
    rw [hsymm b a]
    ring

/-- **MS edge-sampling score sum over undirected support edges (`main.tex:631-638`)**:
`∑ e ∈ E(G), (w(e)/deg(u) + w(e)/deg(v)) = n`. -/
theorem sum_edgeFinset_weightedEdgeSamplingScore {V : Type*} [Fintype V]
    (G : SimilarityGraph V) [DecidableRel G.supportGraph.Adj]
    (hdeg : ∀ i : V, G.weightedDegree i ≠ 0) :
    ∑ e ∈ G.supportGraph.edgeFinset,
        Sym2.lift ⟨weightedEdgeSamplingScore G, weightedEdgeSamplingScore_symm G⟩ e =
      (Fintype.card V : ℝ) := by
  have h2 := sum_ordered_eq_two_mul_sum_edgeFinset G (weightedEdgeSamplingScore G)
    (weightedEdgeSamplingScore_symm G) fun u v hnot ↦ by
      rw [weightedEdgeSamplingScore, G.weight_eq_zero_of_not_adj hnot]
      simp
  rw [sum_weightedEdgeSamplingScore G hdeg] at h2
  linarith

/-! ### Independent Bernoulli Edge Sparsification (`main.tex:630-638`) -/

/-- Independent Bernoulli edge-sampling distribution over unordered vertex pairs `Sym2 V`. -/
noncomputable def edgeSparsifierPMF {V : Type*} [Fintype V] (q : Sym2 V → I) :
    PMF (Sym2 V → Bool) :=
  Cslib.Probability.PMF.pi fun e : Sym2 V ↦ Cslib.Probability.PMF.coin (q e)

/-- Number of edges of `G.supportGraph` retained by a Bernoulli sample `sampled : Sym2 V → Bool`. -/
def sampledEdgeCount {V : Type*} [Fintype V] (G : SimilarityGraph V)
    [DecidableRel G.supportGraph.Adj] (sampled : Sym2 V → Bool) : ℕ :=
  (G.supportGraph.edgeFinset.filter fun e ↦ sampled e).card

/-- Formula for `sampledEdgeCount`. -/
theorem sampledEdgeCount_eq {V : Type*} [Fintype V] (G : SimilarityGraph V)
    [DecidableRel G.supportGraph.Adj] (sampled : Sym2 V → Bool) :
    sampledEdgeCount G sampled = (G.supportGraph.edgeFinset.filter fun e ↦ sampled e).card := by
  rfl

/-- Reweighted sparsified similarity graph: each retained edge `e = s(u, v)` receives weight
`G.weight u v / q e`, while unsampled edges receive weight `0`. -/
noncomputable def sampledSimilarityGraph {V : Type*} (G : SimilarityGraph V) (q : Sym2 V → I)
    (sampled : Sym2 V → Bool) : SimilarityGraph V where
  weight u v := if sampled s(u, v) then G.weight u v / (q s(u, v) : ℝ) else 0
  weight_nonneg u v := by
    split_ifs
    · exact div_nonneg (G.weight_nonneg u v) (q s(u, v)).2.1
    · exact le_rfl
  weight_symm u v := by
    rw [Sym2.eq_swap, G.weight_symm u v]
  weight_self v := by
    simp [G.weight_self v]

/-- Edge weight formula for `sampledSimilarityGraph`. -/
theorem sampledSimilarityGraph_weight {V : Type*} (G : SimilarityGraph V) (q : Sym2 V → I)
    (sampled : Sym2 V → Bool) (u v : V) :
    (sampledSimilarityGraph G q sampled).weight u v =
      if sampled s(u, v) then G.weight u v / (q s(u, v) : ℝ) else 0 := by
  rfl

/-- **Expected sparsity of MS edge sampling (`main.tex:631-638`)**: if every support edge `e` is
sampled independently with probability `q(e) ≤ C * (w(e)/deg(u) + w(e)/deg(v))`, then the expected
number of sampled edges is at most `C * n` (yielding `Õ(n)` edges for `C = Õ(1)`). -/
theorem pmfExpect_sampledEdgeCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimilarityGraph V) [DecidableRel G.supportGraph.Adj]
    (hdeg : ∀ i : V, G.weightedDegree i ≠ 0) (q : Sym2 V → I) {C : ℝ}
    (hq : ∀ e ∈ G.supportGraph.edgeFinset,
      (q e : ℝ) ≤
        C * Sym2.lift ⟨weightedEdgeSamplingScore G, weightedEdgeSamplingScore_symm G⟩ e) :
    pmfExpect (edgeSparsifierPMF q) (fun s ↦ (sampledEdgeCount G s : ℝ)) ≤
      C * (Fintype.card V : ℝ) := by
  have hcount (s : Sym2 V → Bool) :
      (sampledEdgeCount G s : ℝ) = ∑ e : Sym2 V,
        if s e then (if e ∈ G.supportGraph.edgeFinset then (1 : ℝ) else 0) else 0 := by
    rw [sampledEdgeCount, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hswap (e : Sym2 V) :
        (if s e = true then (if e ∈ G.supportGraph.edgeFinset then (1 : ℝ) else 0) else 0) =
        if e ∈ G.supportGraph.edgeFinset then (if s e = true then (1 : ℝ) else 0) else 0 := by
      by_cases hs : s e <;> by_cases he : e ∈ G.supportGraph.edgeFinset <;> simp [hs, he]
    simp_rw [hswap, ← Finset.sum_filter]
    congr 1
    ext e
    simp
  have hfun : (fun s ↦ (sampledEdgeCount G s : ℝ)) =
      fun s ↦ ∑ e : Sym2 V,
        if s e then (if e ∈ G.supportGraph.edgeFinset then (1 : ℝ) else 0) else 0 :=
    funext hcount
  rw [hfun, edgeSparsifierPMF,
    pmfExpect_pi_sum (fun e : Sym2 V ↦ Cslib.Probability.PMF.coin (q e))
      (fun e b ↦ if b then (if e ∈ G.supportGraph.edgeFinset then (1 : ℝ) else 0) else 0)]
  have hterm (e : Sym2 V) :
      pmfExpect (Cslib.Probability.PMF.coin (q e))
          (fun b ↦ if b then (if e ∈ G.supportGraph.edgeFinset then (1 : ℝ) else 0) else 0) =
        if e ∈ G.supportGraph.edgeFinset then (q e : ℝ) else 0 := by
    rw [pmfExpect_coin_ite]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ e ∈ G.supportGraph.edgeFinset) =
      G.supportGraph.edgeFinset := by
    ext e; simp
  rw [hfilt]
  calc ∑ e ∈ G.supportGraph.edgeFinset, (q e : ℝ)
      ≤ ∑ e ∈ G.supportGraph.edgeFinset,
          C * Sym2.lift ⟨weightedEdgeSamplingScore G, weightedEdgeSamplingScore_symm G⟩ e :=
        Finset.sum_le_sum fun e he ↦ hq e he
    _ = C * ∑ e ∈ G.supportGraph.edgeFinset,
          Sym2.lift ⟨weightedEdgeSamplingScore G, weightedEdgeSamplingScore_symm G⟩ e := by
        rw [← Finset.mul_sum]
    _ = C * (Fintype.card V : ℝ) := by rw [sum_edgeFinset_weightedEdgeSamplingScore G hdeg]

/-- **Unbiasedness of edge-reweighted sparsification (edge weights)**: whenever every
positive-weight edge has nonzero sampling probability `0 < q s(u, v)`, the expected weight of
`(u, v)` equals `G.weight u v`. -/
theorem pmfExpect_sampledSimilarityGraph_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimilarityGraph V) (q : Sym2 V → I)
    (hq_pos : ∀ u v : V, 0 < G.weight u v → 0 < (q s(u, v) : ℝ)) (u v : V) :
    pmfExpect (edgeSparsifierPMF q) (fun s ↦ (sampledSimilarityGraph G q s).weight u v) =
      G.weight u v := by
  have hfun : (fun s : Sym2 V → Bool ↦ (sampledSimilarityGraph G q s).weight u v) =
      fun s ↦ (fun b : Bool ↦ if b then G.weight u v / (q s(u, v) : ℝ) else 0) (s s(u, v)) := rfl
  rw [hfun, edgeSparsifierPMF,
    pmfExpect_pi_eval (fun e : Sym2 V ↦ Cslib.Probability.PMF.coin (q e)) s(u, v)
      (fun b ↦ if b then G.weight u v / (q s(u, v) : ℝ) else 0),
    pmfExpect_coin_ite]
  rcases eq_or_lt_of_le (G.weight_nonneg u v) with h0 | hpos
  · simp [← h0]
  · exact mul_div_cancel₀ (G.weight u v) (hq_pos u v hpos).ne'

/-- **Unbiasedness of edge-reweighted sparsification (vertex degrees)**: every vertex preserves
its weighted degree in expectation. -/
theorem pmfExpect_sampledSimilarityGraph_weightedDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimilarityGraph V) (q : Sym2 V → I)
    (hq_pos : ∀ u v : V, 0 < G.weight u v → 0 < (q s(u, v) : ℝ)) (u : V) :
    pmfExpect (edgeSparsifierPMF q) (fun s ↦ (sampledSimilarityGraph G q s).weightedDegree u) =
      G.weightedDegree u := by
  simp_rw [SimilarityGraph.weightedDegree_eq, pmfExpect_sum]
  exact Finset.sum_congr rfl fun v _ ↦ pmfExpect_sampledSimilarityGraph_weight G q hq_pos u v

/-- **Unbiasedness of edge-reweighted sparsification (Laplacian quadratic forms)**: for every
test vector `f : V → ℝ`, `E[fᵀ L_{Ĝ} f] = fᵀ L_G f`. -/
theorem pmfExpect_sampledSimilarityGraph_laplacian_quad {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimilarityGraph V) (q : Sym2 V → I)
    (hq_pos : ∀ u v : V, 0 < G.weight u v → 0 < (q s(u, v) : ℝ)) (f : V → ℝ) :
    pmfExpect (edgeSparsifierPMF q)
        (fun s ↦ f ⬝ᵥ ((sampledSimilarityGraph G q s).combLaplacian *ᵥ f)) =
      f ⬝ᵥ (G.combLaplacian *ᵥ f) := by
  simp_rw [SimilarityGraph.dotProduct_combLaplacian_mulVec, pmfExpect_const_mul, pmfExpect_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hcomm : (fun s : Sym2 V → Bool ↦
        (sampledSimilarityGraph G q s).weight u v * (f u - f v) ^ 2) =
      fun s ↦ (f u - f v) ^ 2 * (sampledSimilarityGraph G q s).weight u v :=
    funext fun s ↦ mul_comm _ _
  rw [hcomm, pmfExpect_const_mul, pmfExpect_sampledSimilarityGraph_weight G q hq_pos u v, mul_comm]

/-! ### Non-Degenerate Concrete Witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Non-degenerate concrete witness on `EuclideanSpace ℝ (Fin 2)` with 3 distinct points under
`gaussianKernel 1`, verifying connectedness of the Gaussian similarity graph, exact degree–KDE
proportionality, exact MS support-edge score sum `3`, positive semidefiniteness of the normalized
Laplacian, and the zero-eigenvector `v ↦ √(deg(v))`. -/
theorem spectralClustering_witness_fin2 :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let k := gaussianKernel 1
    let hk := isKernelFunction_gaussianKernel zero_le_one
    let G := SimilarityGraph.ofKernel k hk x
    G.supportGraph.Connected ∧
      fullKernelDegree k x 0 = 3 * kernelDensity k x (x 0) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, weightedEdgeSamplingScore G i j) = 6 ∧
      G.normLaplacian.PosSemidef ∧
      G.normLaplacian *ᵥ (fun v ↦ Real.sqrt (G.weightedDegree v)) = 0 := by
  intro x k hk G
  have hconn : G.supportGraph.Connected :=
    SimilarityGraph.gaussianSimilarityGraph_connected zero_le_one x
  have hdeg_pos : ∀ i : Fin 3, 0 < G.weightedDegree i := by
    intro i
    rw [SimilarityGraph.weightedDegree_eq]
    have hother : ∃ j : Fin 3, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨j, hji⟩ := hother
    have hpos : 0 < G.weight i j := by
      rw [SimilarityGraph.ofKernel_weight_of_ne k hk x hji.symm]
      exact gaussianKernel_pos 1 _
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun v _ ↦ G.weight_nonneg i v) (Finset.mem_univ j))
  have hkd : fullKernelDegree k x 0 = 3 * kernelDensity k x (x 0) := by
    simpa using fullKernelDegree_eq_card_mul_kernelDensity k x 0
  have hscore : (∑ i : Fin 3, ∑ j : Fin 3, weightedEdgeSamplingScore G i j) = 6 := by
    have h := sum_weightedEdgeSamplingScore G (fun i ↦ (hdeg_pos i).ne')
    norm_num at h
    exact h
  have hker : G.normLaplacian *ᵥ (fun v ↦ Real.sqrt (G.weightedDegree v)) = 0 := by
    have h := G.normLaplacian_mulVec_clusterIndicator hdeg_pos (C := Finset.univ)
      (fun _ _ _ hv ↦ absurd (Finset.mem_univ _) hv)
    simpa using h
  exact ⟨hconn, hkd, hscore, G.posSemidef_normLaplacian, hker⟩

end Papers.arxiv_2407_07096
