module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Discrete Graph Laplacian, Vector Laplace Operator, and Model Resolution Matrix

Formalization of the discrete `L₂²` and `L₁` norms, inverse-distance weighted graph Laplacian,
symmetric normalized graph Laplacian, 2D discrete weighted vector Laplace operator, lead-field
matrix, model resolution matrix, minimum-norm estimator, and electrode difference matrix gauge
structure from Section 3.6 of Koulouri, Brookes, and Rimpilainen (`arXiv:2407.17918v1`).

## Main declarations

* `Papers.arxiv_2407_17918.l2NormSq`, `Papers.arxiv_2407_17918.l1Norm`: discrete `L₂²` and
  `L₁` norms on `Fin k → ℝ` with positivity, convexity, subadditivity, and continuity API.
* `Papers.arxiv_2407_17918.graphAdjA`, `Papers.arxiv_2407_17918.graphDegree`,
  `Papers.arxiv_2407_17918.graphLaplacianH`, `Papers.arxiv_2407_17918.invSqrtDegMat`,
  `Papers.arxiv_2407_17918.normGraphLaplacian`: weighted graph Laplacian `H` and symmetric
  normalized graph Laplacian `Δ = D^{-1/2} H D^{-1/2} = I - D^{-1/2} A D^{-1/2}`.
* `Papers.arxiv_2407_17918.paperLiteralDelta`,
  `Papers.arxiv_2407_17918.paperLiteralDelta_eq_normAdj`,
  `Papers.arxiv_2407_17918.paperLiteralDelta_K2_diag_zero`,
  `Papers.arxiv_2407_17918.paperLiteralDelta_K2_mulVec_ones`,
  `Papers.arxiv_2407_17918.not_posSemidef_paperLiteralDelta_K2`,
  `Papers.arxiv_2407_17918.paperLiteralDelta_K3_counterexample`: characterization and `K₂` /
  `K₃` counterexamples for `I - diag(H)^{-1/2} H diag(H)^{-1/2}`.
* `Papers.arxiv_2407_17918.vecLaplacian`, `Papers.arxiv_2407_17918.weightedVecLaplacian`,
  `Papers.arxiv_2407_17918.leadFieldK`, `Papers.arxiv_2407_17918.resolutionMatrix`,
  `Papers.arxiv_2407_17918.mneEstimate`, `Papers.arxiv_2407_17918.diffMatrix`: 2D discrete
  weighted vector Laplacian, lead-field and orthogonal-projection resolution matrices, minimum-norm
  optimality, potential-difference gauge invariance, and ordinary least-squares optimality.

## Source correspondence

Formalizes Section 3.6 (lines 697–726, accompanying `\label{eq:MinimizationProblem}`) of
`UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`), including
gauge invariance explaining why a reference potential is fixed before forming `(Dᵀ D)⁻¹` (line 723).

## Formalization Notes

* Section 3.6 (`arXiv:2407.17918v1`, lines 710–719): writing
  `Δ = I - diag(H)^{-1/2} H diag(H)^{-1/2}` with `H_{ii} = -∑_{j ≠ i} H_{ij} = d_i` and
  `H_{ij} = -1/d_{ij}` yields the normalized adjacency matrix `D^{-1/2} A D^{-1/2}` rather than
  `D^{-1/2} H D^{-1/2} = I - D^{-1/2} A D^{-1/2}`, has zero diagonal, fixes constant vectors on
  regular graphs, and is not positive semidefinite on `K₂` or `K₃`.
-/

public section

namespace Papers.arxiv_2407_17918

open Matrix BigOperators

/-! ### Euclidean `L₂²` and `L₁` Norms on `Fin k → ℝ` -/

/-- Squared Euclidean `L₂` norm `∑ i, (v i)^2` on `Fin k → ℝ`. -/
def l2NormSq {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ i : Fin k, (v i) ^ 2
/-- Definitional unfolding of `l2NormSq`. -/
lemma l2NormSq_def {k : ℕ} (v : Fin k → ℝ) : l2NormSq v = ∑ i : Fin k, (v i) ^ 2 := by rfl

/-- `L₁` norm `∑ i, |v i|` on `Fin k → ℝ`. -/
def l1Norm {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ i : Fin k, |v i|
/-- Definitional unfolding of `l1Norm`. -/
lemma l1Norm_def {k : ℕ} (v : Fin k → ℝ) : l1Norm v = ∑ i : Fin k, |v i| := by rfl

@[simp] lemma l2NormSq_zero {k : ℕ} : l2NormSq (0 : Fin k → ℝ) = 0 := by simp [l2NormSq]
@[simp] lemma l1Norm_zero {k : ℕ} : l1Norm (0 : Fin k → ℝ) = 0 := by simp [l1Norm]
@[simp] lemma l2NormSq_neg {k : ℕ} (v : Fin k → ℝ) : l2NormSq (-v) = l2NormSq v := by
  simp [l2NormSq]
@[simp] lemma l1Norm_neg {k : ℕ} (v : Fin k → ℝ) : l1Norm (-v) = l1Norm v := by simp [l1Norm]

/-- Nonnegativity of `l2NormSq`. -/
lemma l2NormSq_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Nonnegativity of `l1Norm`. -/
lemma l1Norm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Representation of `l2NormSq v` as the Euclidean dot product `v ⬝ᵥ v`. -/
lemma l2NormSq_eq_dotProduct {k : ℕ} (v : Fin k → ℝ) : l2NormSq v = dotProduct v v := by
  simp [l2NormSq, dotProduct, sq]
/-- Representation of `l2NormSq v` as `‖WithLp.toLp 2 v‖ ^ 2` in `EuclideanSpace ℝ (Fin k)`. -/
lemma l2NormSq_eq_norm_toLp_sq {k : ℕ} (v : Fin k → ℝ) :
    l2NormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; rfl

/-- `l2NormSq v = 0` if and only if `v = 0`. -/
lemma l2NormSq_eq_zero_iff {k : ℕ} {v : Fin k → ℝ} : l2NormSq v = 0 ↔ v = 0 := by
  rw [l2NormSq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun i ↦ sq_eq_zero_iff.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- `l1Norm v = 0` if and only if `v = 0`. -/
lemma l1Norm_eq_zero_iff {k : ℕ} {v : Fin k → ℝ} : l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- Strict positivity of `l1Norm` on nonzero vectors. -/
lemma l1Norm_pos_of_ne_zero {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) : 0 < l1Norm v :=
  lt_of_le_of_ne (l1Norm_nonneg v) (Ne.symm (mt l1Norm_eq_zero_iff.mp hv))
/-- Strict positivity of `l2NormSq` on nonzero vectors. -/
lemma l2NormSq_pos_of_ne_zero {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) : 0 < l2NormSq v :=
  lt_of_le_of_ne (l2NormSq_nonneg v) (Ne.symm (mt l2NormSq_eq_zero_iff.mp hv))

@[simp] lemma l2NormSq_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    l2NormSq (c • v) = c ^ 2 * l2NormSq v := by
  simp only [l2NormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
@[simp] lemma l1Norm_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    l1Norm (c • v) = |c| * l1Norm v := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Subadditivity (triangle inequality) of `l1Norm`. -/
lemma l1Norm_add_le {k : ℕ} (u v : Fin k → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- Strict convexity identity for `l2NormSq` when `a + b = 1`. -/
lemma l2NormSq_convex_identity {k : ℕ} {a b : ℝ} (hab : a + b = 1) (u v : Fin k → ℝ) :
    a * l2NormSq u + b * l2NormSq v - l2NormSq (a • u + b • v) = a * b * l2NormSq (u - v) := by
  simp only [l2NormSq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : a = 1 - b := by linarith
  subst h1; ring

/-- Quadratic lower bound `(1 / 2) ‖u‖₂² - ‖v‖₂² ≤ ‖u - v‖₂²`. -/
lemma l2NormSq_sub_ge {k : ℕ} (u v : Fin k → ℝ) :
    (1 / 2 : ℝ) * l2NormSq u - l2NormSq v ≤ l2NormSq (u - v) := by
  simp only [l2NormSq, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (u i - 2 * v i)]

/-- Continuity of `l2NormSq` on `Fin k → ℝ`. -/
lemma continuous_l2NormSq {k : ℕ} : Continuous (l2NormSq (k := k)) := by unfold l2NormSq; fun_prop
/-- Continuity of `l1Norm` on `Fin k → ℝ`. -/
lemma continuous_l1Norm {k : ℕ} : Continuous (l1Norm (k := k)) := by unfold l1Norm; fun_prop

/-! ### Discrete Weighted Graph Laplacian and Vector Laplace Operator (Section 3.6) -/

section GraphLaplacian

section WeightedGraph

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (dist : Fin N → Fin N → ℝ)

/-- Inverse-distance weighted adjacency matrix `A` of a finite simple graph `G`. -/
noncomputable def graphAdjA : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then (dist i j)⁻¹ else 0
/-- Definitional unfolding of `graphAdjA`. -/
lemma graphAdjA_def : graphAdjA G dist =
    Matrix.of fun i j ↦ if G.Adj i j then (dist i j)⁻¹ else 0 := by rfl

/-- Weighted vertex degree `d_i = ∑_j A_{ij}` for the inverse-distance adjacency matrix. -/
noncomputable def graphDegree (i : Fin N) : ℝ := ∑ j : Fin N, graphAdjA G dist i j
/-- Definitional unfolding of `graphDegree`. -/
lemma graphDegree_def (i : Fin N) :
    graphDegree G dist i = ∑ j : Fin N, graphAdjA G dist i j := by rfl

/-- Unnormalized weighted graph Laplacian `H = diag(d) - A`. -/
noncomputable def graphLaplacianH : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (graphDegree G dist) - graphAdjA G dist
/-- Definitional unfolding of `graphLaplacianH`. -/
lemma graphLaplacianH_def :
    graphLaplacianH G dist = Matrix.diagonal (graphDegree G dist) - graphAdjA G dist := by rfl

/-- Inverse square-root degree diagonal matrix `D^{-1/2} = diag(d_i^{-1/2})`. -/
noncomputable def invSqrtDegMat : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (graphDegree G dist i))⁻¹
/-- Definitional unfolding of `invSqrtDegMat`. -/
lemma invSqrtDegMat_def :
    invSqrtDegMat G dist = Matrix.diagonal fun i ↦ (Real.sqrt (graphDegree G dist i))⁻¹ := by rfl

/-- Symmetric normalized graph Laplacian `Δ = D^{-1/2} H D^{-1/2}`. -/
noncomputable def normGraphLaplacian : Matrix (Fin N) (Fin N) ℝ :=
  invSqrtDegMat G dist * graphLaplacianH G dist * invSqrtDegMat G dist
/-- Definitional unfolding of `normGraphLaplacian`. -/
lemma normGraphLaplacian_def : normGraphLaplacian G dist =
    invSqrtDegMat G dist * graphLaplacianH G dist * invSqrtDegMat G dist := by rfl

/-- Literal matrix `I - diag(H)^{-1/2} H diag(H)^{-1/2}` (equals `D^{-1/2} A D^{-1/2}` when all
vertex degrees are positive). -/
noncomputable def paperLiteralDelta : Matrix (Fin N) (Fin N) ℝ :=
  1 - invSqrtDegMat G dist * graphLaplacianH G dist * invSqrtDegMat G dist
/-- Definitional unfolding of `paperLiteralDelta`. -/
lemma paperLiteralDelta_def : paperLiteralDelta G dist =
    1 - invSqrtDegMat G dist * graphLaplacianH G dist * invSqrtDegMat G dist := by rfl

@[simp] lemma graphAdjA_apply (i j : Fin N) :
    graphAdjA G dist i j = if G.Adj i j then (dist i j)⁻¹ else 0 := by rfl
/-- Diagonal entries of `graphAdjA` vanish (`A_{ii} = 0`). -/
lemma graphAdjA_diag (i : Fin N) : graphAdjA G dist i i = 0 := by simp [graphAdjA]

/-- Nonnegativity of `graphAdjA` entries when edge distances are positive. -/
lemma graphAdjA_nonneg (hpos : ∀ i j, G.Adj i j → 0 < dist i j) (i j : Fin N) :
    0 ≤ graphAdjA G dist i j := by
  by_cases h : G.Adj i j <;> simp [graphAdjA, h, le_of_lt, inv_pos, hpos]
/-- Symmetry of `graphAdjA` when `dist` is symmetric. -/
lemma graphAdjA_transpose (hsym : ∀ i j, dist i j = dist j i) :
    (graphAdjA G dist)ᵀ = graphAdjA G dist := by
  ext i j; simp only [transpose_apply, graphAdjA_apply, G.adj_comm, hsym j i]

/-- Off-diagonal entries of `H`: for `i ≠ j`, `H_{ij} = -(dist i j)⁻¹` if `G.Adj i j` else `0`. -/
lemma graphLaplacianH_apply_ne {i j : Fin N} (hij : i ≠ j) :
    graphLaplacianH G dist i j = if G.Adj i j then -(dist i j)⁻¹ else 0 := by
  unfold graphLaplacianH
  rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, graphAdjA_apply, zero_sub]
  split_ifs <;> simp
/-- Diagonal entries of `H`: `H_{ii} = -∑_{j ≠ i} H_{ij}`. -/
lemma graphLaplacianH_apply_diag (i : Fin N) :
    graphLaplacianH G dist i i = -∑ j ∈ Finset.univ.erase i, graphLaplacianH G dist i j := by
  have hdiag : graphLaplacianH G dist i i = graphDegree G dist i := by simp [graphLaplacianH]
  rw [hdiag, graphDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), graphAdjA_diag,
    zero_add, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp [graphLaplacianH, Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm]

/-- Each diagonal entry of `H` equals the weighted vertex degree `d_i`. -/
lemma graphLaplacianH_diag_eq_degree (i : Fin N) :
    graphLaplacianH G dist i i = graphDegree G dist i := by simp [graphLaplacianH]
/-- Symmetry of the unnormalized graph Laplacian `H` when edge distances are symmetric. -/
theorem graphLaplacianH_transpose (hsym : ∀ i j, dist i j = dist j i) :
    (graphLaplacianH G dist)ᵀ = graphLaplacianH G dist := by
  simp only [graphLaplacianH, transpose_sub, diagonal_transpose, graphAdjA_transpose G dist hsym]

/-- Dirichlet energy identity: `xᵀ H x = (1 / 2) ∑_{i, j} A_{ij} (x_i - x_j)²`. -/
theorem graphLaplacianH_quadForm (hsym : ∀ i j, dist i j = dist j i) (x : Fin N → ℝ) :
    dotProduct x ((graphLaplacianH G dist).mulVec x) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (x i - x j) ^ 2 := by
  have hA : ∀ i j, graphAdjA G dist j i = graphAdjA G dist i j := fun i j ↦ by
    simpa [transpose_apply] using congr_fun (congr_fun (graphAdjA_transpose G dist hsym) i) j
  have h1 : dotProduct x ((graphLaplacianH G dist).mulVec x) =
      ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (x i ^ 2 - x i * x j) := by
    have hdiag_sum : dotProduct x ((Matrix.diagonal (graphDegree G dist)).mulVec x) =
        ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * x i ^ 2 := by
      have hdv : (Matrix.diagonal (graphDegree G dist)).mulVec x =
          fun i ↦ graphDegree G dist i * x i :=
        funext fun i ↦ Matrix.mulVec_diagonal (graphDegree G dist) x i
      rw [hdv, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [graphDegree, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hadj_sum : dotProduct x ((graphAdjA G dist).mulVec x) =
        ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (x i * x j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    unfold graphLaplacianH
    rw [Matrix.sub_mulVec, dotProduct_sub, hdiag_sum, hadj_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (x j ^ 2 - x i * x j) =
      ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (x i ^ 2 - x i * x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA i j]; ring
  have h3 : ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (x i - x j) ^ 2 =
      (∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (x i ^ 2 - x i * x j)) +
        ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (x j ^ 2 - x i * x j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h3, h2, h1]; ring

/-- The unnormalized weighted graph Laplacian `H` is positive semidefinite for symmetric positive
edge distances. -/
theorem graphLaplacianH_posSemidef (hsym : ∀ i j, dist i j = dist j i)
    (hpos : ∀ i j, G.Adj i j → 0 < dist i j) : (graphLaplacianH G dist).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; exact graphLaplacianH_transpose G dist hsym
  · simp only [star_trivial]; rw [graphLaplacianH_quadForm G dist hsym x]
    exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (graphAdjA_nonneg G dist hpos i j) (sq_nonneg _)

/-- Every constant vector lies in the kernel of `H`: `H *ᵥ (fun _ ↦ c) = 0`. -/
theorem graphLaplacianH_mulVec_const (c : ℝ) :
    (graphLaplacianH G dist).mulVec (fun _ ↦ c) = 0 := by
  unfold graphLaplacianH; rw [Matrix.sub_mulVec]; ext i
  rw [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_diagonal]
  simp only [mulVec, dotProduct, graphDegree, Finset.sum_mul, sub_self]

private lemma invSqrtDegMat_mul_diag_mul_invSqrtDegMat (hdeg : ∀ i, 0 < graphDegree G dist i) :
    invSqrtDegMat G dist * Matrix.diagonal (graphDegree G dist) * invSqrtDegMat G dist = 1 := by
  ext i j; rw [Matrix.one_apply]
  simp only [invSqrtDegMat, diagonal_mul_diagonal, diagonal_apply]
  split_ifs with h
  · subst h
    have hd : 0 < graphDegree G dist i := hdeg i
    have hsq : Real.sqrt (graphDegree G dist i) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hmul := Real.mul_self_sqrt hd.le
    field_simp [hsq]; linarith
  · rfl

/-- Standard identity `Δ = D^{-1/2} H D^{-1/2} = I - D^{-1/2} A D^{-1/2}` for positive degrees. -/
theorem normGraphLaplacian_eq_one_sub_adj (hdeg : ∀ i, 0 < graphDegree G dist i) :
    normGraphLaplacian G dist =
      1 - invSqrtDegMat G dist * graphAdjA G dist * invSqrtDegMat G dist := by
  unfold normGraphLaplacian graphLaplacianH
  rw [mul_sub, sub_mul, invSqrtDegMat_mul_diag_mul_invSqrtDegMat G dist hdeg]

/-- Symmetry of the normalized graph Laplacian `Δ`. -/
theorem normGraphLaplacian_transpose (hsym : ∀ i j, dist i j = dist j i) :
    (normGraphLaplacian G dist)ᵀ = normGraphLaplacian G dist := by
  simp only [normGraphLaplacian, transpose_mul, invSqrtDegMat, diagonal_transpose,
    graphLaplacianH_transpose G dist hsym, Matrix.mul_assoc]

/-- Diagonal entries of `Δ` equal `1` when all vertex degrees are strictly positive. -/
theorem normGraphLaplacian_diag (hdeg : ∀ i, 0 < graphDegree G dist i) (i : Fin N) :
    normGraphLaplacian G dist i i = 1 := by
  rw [normGraphLaplacian_eq_one_sub_adj G dist hdeg]
  simp [invSqrtDegMat, diagonal_mul, mul_diagonal]

/-- The symmetric normalized graph Laplacian `Δ` is positive semidefinite by congruence with `H`. -/
theorem normGraphLaplacian_posSemidef (hsym : ∀ i j, dist i j = dist j i)
    (hpos : ∀ i j, G.Adj i j → 0 < dist i j) : (normGraphLaplacian G dist).PosSemidef := by
  have hpsd := (graphLaplacianH_posSemidef G dist hsym hpos).conjTranspose_mul_mul_same
    (invSqrtDegMat G dist)
  have hD : (invSqrtDegMat G dist)ᴴ = invSqrtDegMat G dist := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; simp [invSqrtDegMat]
  rwa [hD] at hpsd

/-- The vector `i ↦ √d_i` lies in the kernel of the normalized graph Laplacian `Δ`. -/
theorem normGraphLaplacian_mulVec_sqrt_deg (hdeg : ∀ i, 0 < graphDegree G dist i) :
    (normGraphLaplacian G dist).mulVec (fun i ↦ Real.sqrt (graphDegree G dist i)) = 0 := by
  unfold normGraphLaplacian; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have h1 : (invSqrtDegMat G dist).mulVec (fun i ↦ Real.sqrt (graphDegree G dist i)) =
      fun _ ↦ (1 : ℝ) := by
    ext i; unfold invSqrtDegMat; rw [Matrix.mulVec_diagonal]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hdeg i)).ne'
  rw [h1, graphLaplacianH_mulVec_const G dist 1, mulVec_zero]

/-- Spectral upper bound: `xᵀ Δ x ≤ 2 ‖x‖₂²` for every `x : Fin N → ℝ`. -/
theorem normGraphLaplacian_quadForm_le_two (hsym : ∀ i j, dist i j = dist j i)
    (hpos : ∀ i j, G.Adj i j → 0 < dist i j) (hdeg : ∀ i, 0 < graphDegree G dist i)
    (x : Fin N → ℝ) : dotProduct x ((normGraphLaplacian G dist).mulVec x) ≤ 2 * l2NormSq x := by
  set y : Fin N → ℝ := (invSqrtDegMat G dist).mulVec x
  have hy : ∀ i, y i = (Real.sqrt (graphDegree G dist i))⁻¹ * x i := fun i ↦ by
    change ((invSqrtDegMat G dist).mulVec x) i = _
    unfold invSqrtDegMat; rw [Matrix.mulVec_diagonal]
  have hD_sym : (invSqrtDegMat G dist)ᵀ = invSqrtDegMat G dist := by simp [invSqrtDegMat]
  have hquad : dotProduct x ((normGraphLaplacian G dist).mulVec x) =
      dotProduct y ((graphLaplacianH G dist).mulVec y) := by
    unfold normGraphLaplacian
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hD_sym,
      ← mulVec_mulVec]
  rw [hquad, graphLaplacianH_quadForm G dist hsym y]
  have hA_sym : ∀ i j, graphAdjA G dist j i = graphAdjA G dist i j := fun i j ↦ by
    simpa [transpose_apply] using congr_fun (congr_fun (graphAdjA_transpose G dist hsym) i) j
  have hstep :
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (y i - y j) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          graphAdjA G dist i j * (2 * (y i ^ 2 + y j ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y i + y j)])
      (graphAdjA_nonneg G dist hpos i j)
  have hsum_eq :
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (2 * (y i ^ 2 + y j ^ 2)) =
        2 * ∑ i : Fin N, graphDegree G dist i * y i ^ 2 := by
    have hsplit : ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * (2 * (y i ^ 2 + y j ^ 2)) =
        2 * (∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * y i ^ 2) +
          2 * (∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * y j ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap : ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * y j ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * y i ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA_sym i j]
    have hdeg_sum : ∑ i : Fin N, ∑ j : Fin N, graphAdjA G dist i j * y i ^ 2 =
        ∑ i : Fin N, graphDegree G dist i * y i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [graphDegree, Finset.sum_mul]
    rw [hsplit, hswap, hdeg_sum]; ring
  have hnorm : ∑ i : Fin N, graphDegree G dist i * y i ^ 2 = l2NormSq x := by
    rw [l2NormSq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy i, mul_pow, inv_pow, Real.sq_sqrt (hdeg i).le]
    have hd : graphDegree G dist i ≠ 0 := (hdeg i).ne'
    field_simp [hd]
  linarith [hstep, hsum_eq, hnorm]

/-- When all vertex degrees are strictly positive, `paperLiteralDelta G dist` equals the
normalized adjacency matrix `D^{-1/2} A D^{-1/2}` rather than the normalized Laplacian. -/
theorem paperLiteralDelta_eq_normAdj (hdeg : ∀ i, 0 < graphDegree G dist i) :
    paperLiteralDelta G dist =
      invSqrtDegMat G dist * graphAdjA G dist * invSqrtDegMat G dist := by
  have h := normGraphLaplacian_eq_one_sub_adj G dist hdeg
  unfold paperLiteralDelta; unfold normGraphLaplacian at h; rw [h, sub_sub_cancel]

end WeightedGraph

private lemma paperLiteralDelta_K2_eq :
    paperLiteralDelta (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ)) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1 := by
  have hdeg : ∀ i : Fin 2, graphDegree (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ)) i = 1 := by
    intro i; fin_cases i <;> simp [graphDegree, Fin.sum_univ_two, graphAdjA]
  have hpos : ∀ i : Fin 2, 0 < graphDegree (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ)) i := by
    intro i; rw [hdeg i]; norm_num
  rw [paperLiteralDelta_eq_normAdj _ _ hpos]
  ext i j; fin_cases i <;> fin_cases j <;> simp [invSqrtDegMat, graphAdjA, hdeg]

/-- On `K₂` with unit edge distance, `paperLiteralDelta` has diagonal entry `0` instead of `1`. -/
theorem paperLiteralDelta_K2_diag_zero :
    paperLiteralDelta (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ)) 0 0 = 0 := by
  rw [paperLiteralDelta_K2_eq]; simp
/-- On `K₂` with unit edge distance, `paperLiteralDelta` maps the constant vector `1` to `1 ≠ 0`. -/
theorem paperLiteralDelta_K2_mulVec_ones :
    (paperLiteralDelta (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ))).mulVec (fun _ ↦ 1) =
      (fun _ ↦ 1) := by
  rw [paperLiteralDelta_K2_eq]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
/-- On `K₂` with unit edge distance, `paperLiteralDelta` is not positive semidefinite. -/
theorem not_posSemidef_paperLiteralDelta_K2 :
    ¬ (paperLiteralDelta (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ))).PosSemidef := by
  intro hpsd; have hnn := hpsd.dotProduct_mulVec_nonneg ![1, -1]
  rw [paperLiteralDelta_K2_eq] at hnn
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hnn
  norm_num at hnn

private lemma paperLiteralDelta_K3_eq :
    paperLiteralDelta (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ (1 : ℝ)) =
      Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : ℝ) else 1 / 2 := by
  have hdeg : ∀ i : Fin 3, graphDegree (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ (1 : ℝ)) i = 2 := by
    intro i; fin_cases i <;> simp [graphDegree, Fin.sum_univ_three, graphAdjA] <;> norm_num
  have hpos : ∀ i : Fin 3, 0 < graphDegree (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ (1 : ℝ)) i := by
    intro i; rw [hdeg i]; norm_num
  have hinv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [paperLiteralDelta_eq_normAdj _ _ hpos]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [invSqrtDegMat, graphAdjA, diagonal_mul, mul_diagonal, hdeg, hinv_sq]

/-- Triangle mesh counterexample on `K₃` (`⊤ : SimpleGraph (Fin 3)`) with unit edge distances:
all vertex degrees equal `2 > 0`, while `paperLiteralDelta` has zero diagonal, maps `1` to `1 ≠ 0`,
achieves `![1, -1, 0]ᵀ Δ_lit ![1, -1, 0] = -1 < 0`, and is not positive semidefinite. -/
theorem paperLiteralDelta_K3_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let dist : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let Δ_lit := paperLiteralDelta G dist
    (∀ i : Fin 3, graphDegree G dist i = 2 ∧ 0 < graphDegree G dist i) ∧
      (∀ i : Fin 3, Δ_lit i i = 0) ∧ Δ_lit.mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 ∧
      dotProduct ![1, -1, 0] (Δ_lit.mulVec ![1, -1, 0]) = -1 ∧ ¬ Δ_lit.PosSemidef := by
  intro G dist Δ_lit
  have hdeg : ∀ i : Fin 3, graphDegree G dist i = 2 ∧ 0 < graphDegree G dist i := fun i ↦ by
    have hi : graphDegree G dist i = 2 := by
      fin_cases i <;> simp [G, dist, graphDegree, Fin.sum_univ_three, graphAdjA] <;> norm_num
    exact ⟨hi, by rw [hi]; norm_num⟩
  have hdiag : ∀ i : Fin 3, Δ_lit i i = 0 := fun i ↦ by
    dsimp only [Δ_lit, G, dist]; rw [paperLiteralDelta_K3_eq]; simp
  have hones : Δ_lit.mulVec (fun _ ↦ 1) = (fun _ ↦ 1) := by
    dsimp only [Δ_lit, G, dist]; rw [paperLiteralDelta_K3_eq]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hne : (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  have hquad : dotProduct ![1, -1, 0] (Δ_lit.mulVec ![1, -1, 0]) = -1 := by
    dsimp only [Δ_lit, G, dist]; rw [paperLiteralDelta_K3_eq]
    simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num
  refine ⟨hdeg, hdiag, hones, hne, hquad, fun hpsd ↦ ?_⟩
  have hnn := hpsd.dotProduct_mulVec_nonneg ![1, -1, 0]
  simp only [star_trivial] at hnn; linarith

/-- 2D discrete vector Laplace operator `Δ ⊗ I^{2×2}`. -/
def vecLaplacian {N : ℕ} (Δ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  Matrix.kroneckerMap (· * ·) Δ (1 : Matrix (Fin 2) (Fin 2) ℝ)
/-- Definitional unfolding of `vecLaplacian`. -/
lemma vecLaplacian_def {N : ℕ} (Δ : Matrix (Fin N) (Fin N) ℝ) :
    vecLaplacian Δ = Matrix.kroneckerMap (· * ·) Δ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Weighted 2D discrete vector Laplace operator `W = diag(w) (Δ ⊗ I^{2×2})`. -/
def weightedVecLaplacian {N : ℕ} (w : Fin N × Fin 2 → ℝ) (Δ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := Matrix.diagonal w * vecLaplacian Δ
/-- Definitional unfolding of `weightedVecLaplacian`. -/
lemma weightedVecLaplacian_def {N : ℕ} (w : Fin N × Fin 2 → ℝ) (Δ : Matrix (Fin N) (Fin N) ℝ) :
    weightedVecLaplacian w Δ = Matrix.diagonal w * vecLaplacian Δ := by rfl

@[simp] lemma vecLaplacian_apply {N : ℕ} (Δ : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N × Fin 2) :
    vecLaplacian Δ p q = if p.2 = q.2 then Δ p.1 q.1 else 0 := by
  unfold vecLaplacian; rw [kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Symmetry of `vecLaplacian Δ` whenever `Δ` is symmetric. -/
theorem vecLaplacian_transpose {N : ℕ} {Δ : Matrix (Fin N) (Fin N) ℝ} (hΔ : Δᵀ = Δ) :
    (vecLaplacian Δ)ᵀ = vecLaplacian Δ := by
  unfold vecLaplacian; rw [← kroneckerMap_transpose, hΔ, transpose_one]

/-- Decoupled action of `Δ ⊗ I₂` on the `x`- and `y`-components of a 2D nodal vector field. -/
theorem vecLaplacian_mulVec_apply {N : ℕ} (Δ : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N × Fin 2 → ℝ) (i : Fin N) (c : Fin 2) :
    (vecLaplacian Δ).mulVec v (i, c) = Δ.mulVec (fun j ↦ v (j, c)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, vecLaplacian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'; simp [Ne.symm hc']
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Positive semidefiniteness of `vecLaplacian Δ` whenever `Δ` is positive semidefinite. -/
theorem vecLaplacian_posSemidef {N : ℕ} {Δ : Matrix (Fin N) (Fin N) ℝ} (hΔ : Δ.PosSemidef) :
    (vecLaplacian Δ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact vecLaplacian_transpose (Matrix.isHermitian_iff_isSymm.mp hΔ.isHermitian)
  · simp only [star_trivial, dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun c _ ↦ ?_
    have hcomp : ∑ i : Fin N, v (i, c) * (vecLaplacian Δ).mulVec v (i, c) =
        dotProduct (fun i ↦ v (i, c)) (Δ.mulVec (fun i ↦ v (i, c))) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [vecLaplacian_mulVec_apply]
    rw [hcomp]; simpa [star_trivial] using hΔ.dotProduct_mulVec_nonneg (fun i ↦ v (i, c))

end GraphLaplacian

/-! ### Resolution Matrix, Minimum-Norm Estimate, and Difference Matrix Gauge -/

section ResolutionMatrix

variable {m n d : ℕ}

/-- Lead-field matrix `K = (Dᵀ D)⁻¹ Dᵀ R‖` relating nodal field vectors to boundary potentials. -/
noncomputable def leadFieldK (D : Matrix (Fin m) (Fin n) ℝ)
    (R_par : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ := (Dᵀ * D)⁻¹ * Dᵀ * R_par
/-- Definitional unfolding of `leadFieldK`. -/
lemma leadFieldK_def (D : Matrix (Fin m) (Fin n) ℝ) (R_par : Matrix (Fin m) (Fin d) ℝ) :
    leadFieldK D R_par = (Dᵀ * D)⁻¹ * Dᵀ * R_par := by rfl

/-- Model resolution matrix `Γ = Kᵀ (K Kᵀ)⁻¹ K`. -/
noncomputable def resolutionMatrix (K : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Kᵀ * (K * Kᵀ)⁻¹ * K
/-- Definitional unfolding of `resolutionMatrix`. -/
lemma resolutionMatrix_def (K : Matrix (Fin n) (Fin d) ℝ) :
    resolutionMatrix K = Kᵀ * (K * Kᵀ)⁻¹ * K := by rfl

/-- Minimum-norm estimate `e_MNE = Kᵀ (K Kᵀ)⁻¹ (K e)` associated with `K` and field `e`. -/
noncomputable def mneEstimate (K : Matrix (Fin n) (Fin d) ℝ) (e : Fin d → ℝ) : Fin d → ℝ :=
  Kᵀ.mulVec ((K * Kᵀ)⁻¹.mulVec (K.mulVec e))
/-- Definitional unfolding of `mneEstimate`. -/
lemma mneEstimate_def (K : Matrix (Fin n) (Fin d) ℝ) (e : Fin d → ℝ) :
    mneEstimate K e = Kᵀ.mulVec ((K * Kᵀ)⁻¹.mulVec (K.mulVec e)) := by rfl

/-- Symmetry of the resolution matrix `Γ = Kᵀ (K Kᵀ)⁻¹ K`. -/
theorem resolutionMatrix_transpose (K : Matrix (Fin n) (Fin d) ℝ) :
    (resolutionMatrix K)ᵀ = resolutionMatrix K := by
  simp only [resolutionMatrix, transpose_mul, transpose_nonsing_inv, transpose_transpose,
    Matrix.mul_assoc]

/-- Idempotency of the resolution matrix `Γ * Γ = Γ` when `K Kᵀ` is nonsingular. -/
theorem resolutionMatrix_mul_self {K : Matrix (Fin n) (Fin d) ℝ} (hK : IsUnit (K * Kᵀ).det) :
    resolutionMatrix K * resolutionMatrix K = resolutionMatrix K := by
  unfold resolutionMatrix
  have h1 : Kᵀ * (K * Kᵀ)⁻¹ * K * (Kᵀ * (K * Kᵀ)⁻¹ * K) =
      Kᵀ * (K * Kᵀ)⁻¹ * ((K * Kᵀ) * (K * Kᵀ)⁻¹) * K := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_nonsing_inv _ hK, Matrix.mul_one]

/-- Positive semidefiniteness of the resolution matrix `Γ`. -/
theorem resolutionMatrix_posSemidef (K : Matrix (Fin n) (Fin d) ℝ) :
    (resolutionMatrix K).PosSemidef := by
  have hKK : (K * Kᵀ).PosSemidef := by
    have h0 := Matrix.posSemidef_self_mul_conjTranspose K
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h0
  have hpsd := hKK.inv.conjTranspose_mul_mul_same K
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd

/-- For nonsingular `K Kᵀ`, the complementary projector `I - Γ` is positive semidefinite. -/
theorem one_sub_resolutionMatrix_posSemidef {K : Matrix (Fin n) (Fin d) ℝ}
    (hK : IsUnit (K * Kᵀ).det) : (1 - resolutionMatrix K).PosSemidef := by
  set P : Matrix (Fin d) (Fin d) ℝ := 1 - resolutionMatrix K
  have hPsym : Pᵀ = P := by simp [P, resolutionMatrix_transpose]
  have hPsq : Pᵀ * P = P := by
    rw [hPsym]
    simp only [P, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, resolutionMatrix_mul_self hK]
    abel
  have hpsd : (Pᴴ * P).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hPsq] at hpsd

/-- Every diagonal entry of `Γ` lies in `[0, 1]` when `K Kᵀ` is nonsingular. -/
theorem resolutionMatrix_diag_mem_Icc {K : Matrix (Fin n) (Fin d) ℝ}
    (hK : IsUnit (K * Kᵀ).det) (i : Fin d) :
    0 ≤ resolutionMatrix K i i ∧ resolutionMatrix K i i ≤ 1 := by
  refine ⟨(resolutionMatrix_posSemidef K).diag_nonneg, ?_⟩
  have h1 : 0 ≤ (1 - resolutionMatrix K) i i :=
    (one_sub_resolutionMatrix_posSemidef hK).diag_nonneg
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at h1; linarith

/-- Relationship `e_MNE = Γ e` and data-consistency `K e_MNE = K e`. -/
theorem mne_eq_resolutionMatrix_mulVec {K : Matrix (Fin n) (Fin d) ℝ}
    (hK : IsUnit (K * Kᵀ).det) (e : Fin d → ℝ) :
    mneEstimate K e = (resolutionMatrix K).mulVec e ∧ K.mulVec (mneEstimate K e) = K.mulVec e := by
  refine ⟨by simp only [mneEstimate, resolutionMatrix, mulVec_mulVec, Matrix.mul_assoc], ?_⟩
  unfold mneEstimate; rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, one_mulVec]

/-- Minimum-norm optimality of `e_MNE` over all `e'` satisfying `K e' = K e`. -/
theorem mne_min_l2NormSq {K : Matrix (Fin n) (Fin d) ℝ} (hK : IsUnit (K * Kᵀ).det)
    (e e' : Fin d → ℝ) (hfit : K.mulVec e' = K.mulVec e) :
    l2NormSq (mneEstimate K e) ≤ l2NormSq e' := by
  set eM := mneEstimate K e
  have hker : K.mulVec (e' - eM) = 0 := by
    rw [mulVec_sub, hfit, (mne_eq_resolutionMatrix_mulVec hK e).2, sub_self]
  have horth : dotProduct eM (e' - eM) = 0 := by
    change dotProduct (Kᵀ.mulVec ((K * Kᵀ)⁻¹.mulVec (K.mulVec e))) (e' - eM) = 0
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hker, zero_dotProduct]
  have hpyth : l2NormSq e' = l2NormSq eM + l2NormSq (e' - eM) := by
    have hsplit : e' = eM + (e' - eM) := by abel
    rw [l2NormSq_eq_dotProduct, l2NormSq_eq_dotProduct, l2NormSq_eq_dotProduct]
    conv_lhs => rw [hsplit]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (e' - eM) eM, horth]; ring
  linarith [l2NormSq_nonneg (e' - eM)]

/-- Electrode potential difference matrix `D` with `(D *ᵥ u) k = u (pairs k).1 - u (pairs k).2`. -/
def diffMatrix (pairs : Fin m → Fin n × Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k j ↦
    (if j = (pairs k).1 then (1 : ℝ) else 0) - (if j = (pairs k).2 then (1 : ℝ) else 0)
/-- Definitional unfolding of `diffMatrix`. -/
lemma diffMatrix_def (pairs : Fin m → Fin n × Fin n) :
    diffMatrix pairs = Matrix.of fun k j ↦ (if j = (pairs k).1 then (1 : ℝ) else 0) -
      (if j = (pairs k).2 then (1 : ℝ) else 0) := by rfl

@[simp] lemma diffMatrix_mulVec_apply (pairs : Fin m → Fin n × Fin n) (u : Fin n → ℝ) (k : Fin m) :
    (diffMatrix pairs).mulVec u k = u (pairs k).1 - u (pairs k).2 := by
  simp [diffMatrix, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Gauge invariance of potential differences: every constant potential vector lies in `ker D`. -/
theorem diffMatrix_mulVec_const (pairs : Fin m → Fin n × Fin n) (c : ℝ) :
    (diffMatrix pairs).mulVec (fun _ ↦ c) = 0 := by ext k; simp
/-- Constant potential vectors lie in the kernel of `Dᵀ * D`. -/
theorem diffMatrix_transpose_mul_self_mulVec_ones (pairs : Fin m → Fin n × Fin n) :
    ((diffMatrix pairs)ᵀ * diffMatrix pairs).mulVec (fun _ ↦ 1) = 0 := by
  rw [← mulVec_mulVec, diffMatrix_mulVec_const, mulVec_zero]

/-- Gauge invariance of raw electrode potential differences: for `0 < n` electrodes,
`((diffMatrix pairs)ᵀ * diffMatrix pairs).det = 0`, explaining why a reference-potential or
zero-mean gauge is fixed before forming `(Dᵀ D)⁻¹`. -/
theorem diffMatrix_transpose_mul_self_det_eq_zero (pairs : Fin m → Fin n × Fin n) (hn : 0 < n) :
    ((diffMatrix pairs)ᵀ * diffMatrix pairs).det = 0 := by
  by_contra hdet
  have hunit : IsUnit ((diffMatrix pairs)ᵀ * diffMatrix pairs).det := isUnit_iff_ne_zero.mpr hdet
  have h1 : (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
    have := congrArg (((diffMatrix pairs)ᵀ * diffMatrix pairs)⁻¹).mulVec
      (diffMatrix_transpose_mul_self_mulVec_ones pairs)
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec, mulVec_zero] at this
  exact one_ne_zero (congrFun h1 ⟨0, hn⟩)

/-- Ordinary least-squares optimality of `u_hat = (Dᵀ D)⁻¹ Dᵀ y` when `Dᵀ D` is nonsingular. -/
theorem leastSquares_min_l2NormSq {D : Matrix (Fin m) (Fin n) ℝ}
    (hD : IsUnit (Dᵀ * D).det) (y : Fin m → ℝ) (u : Fin n → ℝ) :
    l2NormSq (D.mulVec ((Dᵀ * D)⁻¹.mulVec (Dᵀ.mulVec y)) - y) ≤ l2NormSq (D.mulVec u - y) := by
  set uHat : Fin n → ℝ := (Dᵀ * D)⁻¹.mulVec (Dᵀ.mulVec y)
  have hnormal : Dᵀ.mulVec (D.mulVec uHat - y) = 0 := by
    rw [mulVec_sub, mulVec_mulVec]; simp only [uHat, mulVec_mulVec]
    rw [← Matrix.mul_assoc (Dᵀ * D) (Dᵀ * D)⁻¹, Matrix.mul_nonsing_inv _ hD,
      Matrix.one_mul, sub_self]
  have horth : dotProduct (D.mulVec uHat - y) (D.mulVec (u - uHat)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hnormal, zero_dotProduct]
  have hsplit : D.mulVec u - y = (D.mulVec uHat - y) + D.mulVec (u - uHat) := by
    rw [mulVec_sub]; abel
  have hpyth : l2NormSq (D.mulVec u - y) =
      l2NormSq (D.mulVec uHat - y) + l2NormSq (D.mulVec (u - uHat)) := by
    rw [l2NormSq_eq_dotProduct, l2NormSq_eq_dotProduct, l2NormSq_eq_dotProduct, hsplit,
      dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_comm (D.mulVec (u - uHat)) (D.mulVec uHat - y), horth]; ring
  linarith [l2NormSq_nonneg (D.mulVec (u - uHat))]

end ResolutionMatrix

/-! ### Non-Vacuity Witnesses on Concrete Graphs and Matrices -/

section NonVacuity

/-- Non-vacuity witness for `normGraphLaplacian` on the 3-node triangle mesh `K₃` with unit edge
distances. -/
theorem normGraphLaplacian_K3_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let dist : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let Δ := normGraphLaplacian G dist
    Δᵀ = Δ ∧ Δ.PosSemidef ∧ (∀ i, Δ i i = 1) ∧ Δ.mulVec (fun _ ↦ Real.sqrt 2) = 0 := by
  intro G dist Δ
  have hsym : ∀ i j : Fin 3, dist i j = dist j i := fun _ _ ↦ rfl
  have hpos : ∀ i j : Fin 3, G.Adj i j → 0 < dist i j := fun _ _ _ ↦ zero_lt_one
  have hdeg_eq : ∀ i : Fin 3, graphDegree G dist i = 2 := by
    intro i; fin_cases i <;> simp [G, dist, graphDegree, graphAdjA, Fin.sum_univ_three] <;> norm_num
  have hdeg : ∀ i : Fin 3, 0 < graphDegree G dist i := by intro i; rw [hdeg_eq i]; norm_num
  refine ⟨normGraphLaplacian_transpose G dist hsym,
    normGraphLaplacian_posSemidef G dist hsym hpos, normGraphLaplacian_diag G dist hdeg, ?_⟩
  have hfun : (fun _ : Fin 3 ↦ Real.sqrt 2) = (fun i : Fin 3 ↦ Real.sqrt (graphDegree G dist i)) :=
    funext fun i ↦ (hdeg_eq i).symm ▸ rfl
  rw [hfun]; exact normGraphLaplacian_mulVec_sqrt_deg G dist hdeg

/-- Full-row-rank `1 × 2` lead-field matrix `K = [1, 1]`. -/
def witnessLeadFieldK : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
/-- Definitional unfolding of `witnessLeadFieldK`. -/
lemma witnessLeadFieldK_def : witnessLeadFieldK = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

/-- Non-vacuity witness for `resolutionMatrix` on the `1 × 2` lead-field matrix `K = [1, 1]`. -/
theorem resolutionMatrix_witness :
    IsUnit (witnessLeadFieldK * witnessLeadFieldKᵀ).det ∧
      (resolutionMatrix witnessLeadFieldK)ᵀ = resolutionMatrix witnessLeadFieldK ∧
      resolutionMatrix witnessLeadFieldK * resolutionMatrix witnessLeadFieldK =
        resolutionMatrix witnessLeadFieldK ∧
      (resolutionMatrix witnessLeadFieldK).PosSemidef ∧
      ∀ i, 0 ≤ resolutionMatrix witnessLeadFieldK i i ∧
        resolutionMatrix witnessLeadFieldK i i ≤ 1 := by
  have hdet : (witnessLeadFieldK * witnessLeadFieldKᵀ).det = 2 := by
    rw [Matrix.det_fin_one]
    simp only [witnessLeadFieldK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    norm_num
  have hunit : IsUnit (witnessLeadFieldK * witnessLeadFieldKᵀ).det := by
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact ⟨hunit, resolutionMatrix_transpose witnessLeadFieldK, resolutionMatrix_mul_self hunit,
    resolutionMatrix_posSemidef witnessLeadFieldK, resolutionMatrix_diag_mem_Icc hunit⟩

end NonVacuity

end Papers.arxiv_2407_17918
