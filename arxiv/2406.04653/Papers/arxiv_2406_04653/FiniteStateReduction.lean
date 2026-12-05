module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher E. Miles, Robert J. Webber,
   "Variational Markov chain mixtures with automatic component selection", arXiv:2406.04653
   (v1), https://arxiv.org/abs/2406.04653, DOI: https://doi.org/10.1007/s11222-026-10842-8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-State Reduction, Voronoi Discretization, and Spectral Clustering

This module formalizes Section 2.1 and Algorithm 1 of `arXiv:2406.04653v1`:
1. **Distance-based Voronoi cells and $k$-means clustering** (`\label{sec:finite_state}`,
   lines 164–179): Voronoi cells $\mathcal{X}_i$ (`distanceVoronoiCell`), state-space covering
   $\mathcal{X} = \mathcal{X}_1 \cup \dots \cup \mathcal{X}_s$
   (`iUnion_distanceVoronoiCell_eq_univ`), trajectory discretization (`discretizeTrajectory`)
   satisfying $X_t \in \mathcal{X}_{Y_t}$ (`discretizeTrajectory_mem_distanceVoronoiCell`), and
   the $k$-means sum-of-squared-distances objective (`kMeansObjective`) bridged to
   `ProbabilityTheory.genVoronoiCellSet` and `ProbabilityTheory.indexedGenCVTEnergy`.
2. **Spectral clustering** (`\label{alg:spectral}`, lines 181–216): Gaussian similarity kernel
   (`gaussianKernel`), kernel matrix $K$ (`kernelMatrix`), degree vector and diagonal degree
   matrix $D$ (`kernelDegreeVec`, `kernelDegreeMatrix`), normalized kernel matrix
   $D^{-1/2} K D^{-1/2}$ (`normalizedKernelMatrix`), out-of-sample spectral embedding
   $f(x) = \sum_{m=1}^M \alpha(\cdot, m) k(x_m, x)$ (`spectralEmbedding`), the exact training-point
   interpolation identity $f(x_i) = V(i, \cdot)^{\mathsf{T}}$ when $K \alpha^{\mathsf{T}} = V$
   (`spectralEmbedding_eval_eq_row`), and embedded Euclidean Voronoi clusters (`spectralCluster`).

## Main declarations

- `Papers.arxiv_2406_04653.distanceVoronoiCell`,
  `Papers.arxiv_2406_04653.iUnion_distanceVoronoiCell_eq_univ`,
  `Papers.arxiv_2406_04653.discretizeTrajectory`,
  `Papers.arxiv_2406_04653.discretizeTrajectory_mem_distanceVoronoiCell`,
  `Papers.arxiv_2406_04653.kMeansObjective`,
  `Papers.arxiv_2406_04653.kMeansObjective_eq_indexedGenCVTEnergy`: distance Voronoi cells,
  trajectory discretization, and $k$-means objective.
- `Papers.arxiv_2406_04653.gaussianKernel`, `Papers.arxiv_2406_04653.kernelMatrix`,
  `Papers.arxiv_2406_04653.kernelDegreeVec`, `Papers.arxiv_2406_04653.kernelDegreeMatrix`,
  `Papers.arxiv_2406_04653.normalizedKernelMatrix`,
  `Papers.arxiv_2406_04653.spectralEmbedding`,
  `Papers.arxiv_2406_04653.spectralEmbedding_eval_eq_row`,
  `Papers.arxiv_2406_04653.spectralCluster`,
  `Papers.arxiv_2406_04653.iUnion_spectralCluster_eq_univ`: spectral clustering matrices,
  embedding, training interpolation identity, and cluster partition.

## Source correspondence

- `main.tex` (`arXiv:2406.04653v1`):
  - `\label{sec:finite_state}` (lines 154–186): `distanceVoronoiCell`,
    `distanceVoronoiCell_eq_genVoronoiCellSet`, `iUnion_distanceVoronoiCell_eq_univ`,
    `discretizeTrajectory`, `discretizeTrajectory_mem_distanceVoronoiCell`, `kMeansObjective`,
    `kMeansObjective_nonneg`, `kMeansObjective_eq_indexedGenCVTEnergy`, `gaussianKernel`,
    `gaussianKernel_symm`, `gaussianKernel_pos`, `gaussianKernel_self`.
  - `\label{alg:spectral}` (lines 194–216): `kernelMatrix`, `isSymm_kernelMatrix`,
    `kernelDegreeVec`, `kernelDegreeMatrix`, `normalizedKernelMatrix`,
    `isSymm_normalizedKernelMatrix`, `degreeInvSqrtMatrix`, `spectralRescaledEigenvectors`,
    `kernelMatrix_mulVec_degreeInvSqrt_eq`, `spectralEmbedding`, `spectralEmbedding_eval_eq_row`,
    `spectralCluster`, `spectralCluster_eq_genVoronoiCellSet`, `iUnion_spectralCluster_eq_univ`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2406_04653

variable {X : Type*} {s M D r T : ℕ}

/-- Distance-based Voronoi cell
$\mathcal{X}_i = \{x \in \mathcal{X} : d(x, c_i) \le d(x, c_j) \text{ for } j \ne i\}$
associated with center $c_i$ (`\label{sec:finite_state}`, lines 166–169). -/
def distanceVoronoiCell (d : X → X → ℝ) (c : Fin s → X) (i : Fin s) : Set X :=
  {x : X | ∀ j : Fin s, j ≠ i → d x (c i) ≤ d x (c j)}

lemma distanceVoronoiCell_def (d : X → X → ℝ) (c : Fin s → X) (i : Fin s) :
    distanceVoronoiCell d c i = {x : X | ∀ j : Fin s, j ≠ i → d x (c i) ≤ d x (c j)} := rfl

@[simp, grind =]
lemma mem_distanceVoronoiCell_iff (d : X → X → ℝ) (c : Fin s → X) (i : Fin s) (x : X) :
    x ∈ distanceVoronoiCell d c i ↔ ∀ j : Fin s, j ≠ i → d x (c i) ≤ d x (c j) := Iff.rfl

/-- Bridge identifying `distanceVoronoiCell` with `ProbabilityTheory.genVoronoiCellSet`. -/
theorem distanceVoronoiCell_eq_genVoronoiCellSet (d : X → X → ℝ) (c : Fin s → X) (i : Fin s) :
    distanceVoronoiCell d c i = genVoronoiCellSet d c i := by
  ext x
  rw [mem_distanceVoronoiCell_iff, mem_genVoronoiCellSet_iff, isInGenVoronoiCell_iff_forall_ne]

/-- The distance-based Voronoi cells $\mathcal{X}_1, \dots, \mathcal{X}_s$ cover the state space
$\mathcal{X} = \mathcal{X}_1 \cup \dots \cup \mathcal{X}_s$ (`\label{sec:finite_state}`,
line 167). -/
theorem iUnion_distanceVoronoiCell_eq_univ [NeZero s] (d : X → X → ℝ) (c : Fin s → X) :
    (⋃ i : Fin s, distanceVoronoiCell d c i) = Set.univ := by
  simp_rw [distanceVoronoiCell_eq_genVoronoiCellSet]
  exact iUnion_genVoronoiCellSet d c

/-- Discretized trajectory $Y_t = i \in \mathrm{Fin}\,s$ obtained by assigning each state $X_t$ of a
trajectory on $\mathcal{X}$ to its nearest center $c_i$ with canonical tie-breaking at cell
boundaries (`\label{sec:finite_state}`, lines 170–171). -/
noncomputable def discretizeTrajectory [NeZero s] (d : X → X → ℝ) (c : Fin s → X)
    (X_traj : Fin (T + 1) → X) : Fin (T + 1) → Fin s :=
  fun t ↦ genVoronoiAssign d c (X_traj t)

lemma discretizeTrajectory_def [NeZero s] (d : X → X → ℝ) (c : Fin s → X)
    (X_traj : Fin (T + 1) → X) :
    discretizeTrajectory d c X_traj = fun t ↦ genVoronoiAssign d c (X_traj t) := rfl

@[simp, grind =]
lemma discretizeTrajectory_apply [NeZero s] (d : X → X → ℝ) (c : Fin s → X)
    (X_traj : Fin (T + 1) → X) (t : Fin (T + 1)) :
    discretizeTrajectory d c X_traj t = genVoronoiAssign d c (X_traj t) := rfl

/-- At every time step $t$, the original state $X_t$ lies in the Voronoi cell
$\mathcal{X}_{Y_t}$ of its assigned discrete state $Y_t$ (`\label{sec:finite_state}`, line 170). -/
theorem discretizeTrajectory_mem_distanceVoronoiCell [NeZero s] (d : X → X → ℝ) (c : Fin s → X)
    (X_traj : Fin (T + 1) → X) (t : Fin (T + 1)) :
    X_traj t ∈ distanceVoronoiCell d c (discretizeTrajectory d c X_traj t) := by
  rw [distanceVoronoiCell_eq_genVoronoiCellSet, mem_genVoronoiCellSet_iff,
    discretizeTrajectory_apply]
  exact isInGenVoronoiCell_genVoronoiAssign d c (X_traj t)

/-- The $k$-means sum-of-squared-distances objective
$\sum_{i=1}^M \min_{1 \le j \le s} d(x_i, c_j)^2$ (`\label{sec:finite_state}`, lines 174–178). -/
noncomputable def kMeansObjective [NeZero s] (d : X → X → ℝ) (x : Fin M → X) (c : Fin s → X) : ℝ :=
  ∑ i : Fin M, univ.inf' univ_nonempty (fun j : Fin s ↦ d (x i) (c j) ^ 2)

lemma kMeansObjective_def [NeZero s] (d : X → X → ℝ) (x : Fin M → X) (c : Fin s → X) :
    kMeansObjective d x c =
      ∑ i : Fin M, univ.inf' univ_nonempty (fun j : Fin s ↦ d (x i) (c j) ^ 2) := rfl

/-- The $k$-means sum of squared distances is always nonnegative. -/
theorem kMeansObjective_nonneg [NeZero s] (d : X → X → ℝ) (x : Fin M → X) (c : Fin s → X) :
    0 ≤ kMeansObjective d x c := by
  refine sum_nonneg fun i _ ↦ ?_
  rw [le_inf'_iff]
  intro j _
  exact sq_nonneg (d (x i) (c j))

/-- Bridge identifying `kMeansObjective` with `ProbabilityTheory.indexedGenCVTEnergy` under the
canonical Voronoi assignment for squared distance loss $(u, v) \mapsto d(u, v)^2$. -/
theorem kMeansObjective_eq_indexedGenCVTEnergy [NeZero s] (d : X → X → ℝ) (x : Fin M → X)
    (c : Fin s → X) :
    kMeansObjective d x c =
      indexedGenCVTEnergy (fun u v ↦ d u v ^ 2) x
        (fun i ↦ genVoronoiAssign (fun u v ↦ d u v ^ 2) c (x i)) c := by
  rw [indexedGenCVTEnergy_eq_sum_assign, kMeansObjective_def]
  refine sum_congr rfl fun i _ ↦ ?_
  exact (loss_genVoronoiAssign_eq_inf' (fun u v ↦ d u v ^ 2) c (x i)).symm

/-- Gaussian similarity kernel
$k(x, y) = \exp\bigl(-\frac{1}{2\sigma^2} \lVert x - y \rVert^2\bigr)$ on $\mathbb{R}^D$
(`\label{sec:finite_state}`, line 184). -/
noncomputable def gaussianKernel (σ : ℝ) (x y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

lemma gaussianKernel_def (σ : ℝ) :
    gaussianKernel (D := D) σ = fun x y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := rfl

@[simp, grind =]
lemma gaussianKernel_apply (σ : ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- The Gaussian similarity kernel is symmetric: $k(x, y) = k(y, x)$. -/
theorem gaussianKernel_symm (σ : ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    gaussianKernel σ x y = gaussianKernel σ y x := by
  simp only [gaussianKernel_apply, norm_sub_rev]

/-- The Gaussian similarity kernel is strictly positive everywhere. -/
theorem gaussianKernel_pos (σ : ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    0 < gaussianKernel σ x y :=
  Real.exp_pos _

/-- On the diagonal $x = y$, the Gaussian similarity kernel evaluates to $1$. -/
theorem gaussianKernel_self (σ : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    gaussianKernel σ x x = 1 := by
  simp [gaussianKernel_apply]

/-- Kernel matrix $K \in \mathbb{R}^{M \times M}$ with entries $K(i, j) = k(x_i, x_j)$
(`\label{alg:spectral}`, line 199). -/
def kernelMatrix (k : X → X → ℝ) (x : Fin M → X) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ k (x i) (x j)

lemma kernelMatrix_def (k : X → X → ℝ) (x : Fin M → X) :
    kernelMatrix k x = Matrix.of fun i j ↦ k (x i) (x j) := rfl

@[simp, grind =]
lemma kernelMatrix_apply (k : X → X → ℝ) (x : Fin M → X) (i j : Fin M) :
    kernelMatrix k x i j = k (x i) (x j) := rfl

/-- When the kernel $k$ is symmetric, the kernel matrix $K$ is symmetric. -/
theorem isSymm_kernelMatrix {k : X → X → ℝ} (hk : ∀ u v, k u v = k v u) (x : Fin M → X) :
    (kernelMatrix k x).IsSymm := by
  ext i j
  simp [hk]

/-- Diagonal degree vector $D(i, i) = \sum_{j=1}^M K(i, j)$ of the kernel matrix
(`\label{alg:spectral}`, line 200). -/
def kernelDegreeVec (k : X → X → ℝ) (x : Fin M → X) (i : Fin M) : ℝ :=
  ∑ j : Fin M, kernelMatrix k x i j

lemma kernelDegreeVec_def (k : X → X → ℝ) (x : Fin M → X) :
    kernelDegreeVec k x = fun i ↦ ∑ j : Fin M, kernelMatrix k x i j := rfl

@[simp, grind =]
lemma kernelDegreeVec_apply (k : X → X → ℝ) (x : Fin M → X) (i : Fin M) :
    kernelDegreeVec k x i = ∑ j : Fin M, k (x i) (x j) := rfl

/-- Diagonal degree matrix $D \in \mathbb{R}^{M \times M}$ with diagonal entries
$D(i, i) = \sum_{j=1}^M K(i, j)$ (`\label{alg:spectral}`, line 200). -/
def kernelDegreeMatrix (k : X → X → ℝ) (x : Fin M → X) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (kernelDegreeVec k x)

lemma kernelDegreeMatrix_def (k : X → X → ℝ) (x : Fin M → X) :
    kernelDegreeMatrix k x = Matrix.diagonal (kernelDegreeVec k x) := rfl

@[simp, grind =]
lemma kernelDegreeMatrix_apply_self (k : X → X → ℝ) (x : Fin M → X) (i : Fin M) :
    kernelDegreeMatrix k x i i = ∑ j : Fin M, k (x i) (x j) := by
  simp [kernelDegreeMatrix_def]

/-- Normalized kernel matrix $D^{-1/2} K D^{-1/2} \in \mathbb{R}^{M \times M}$
(`\label{alg:spectral}`, line 201). -/
noncomputable def normalizedKernelMatrix (k : X → X → ℝ) (x : Fin M → X) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (kernelDegreeVec k x i))⁻¹) *
    kernelMatrix k x *
    Matrix.diagonal (fun i ↦ (Real.sqrt (kernelDegreeVec k x i))⁻¹)

lemma normalizedKernelMatrix_def (k : X → X → ℝ) (x : Fin M → X) :
    normalizedKernelMatrix k x =
      Matrix.diagonal (fun i ↦ (Real.sqrt (kernelDegreeVec k x i))⁻¹) *
        kernelMatrix k x *
        Matrix.diagonal (fun i ↦ (Real.sqrt (kernelDegreeVec k x i))⁻¹) := rfl

@[simp, grind =]
lemma normalizedKernelMatrix_apply (k : X → X → ℝ) (x : Fin M → X) (i j : Fin M) :
    normalizedKernelMatrix k x i j =
      (Real.sqrt (kernelDegreeVec k x i))⁻¹ * k (x i) (x j) *
        (Real.sqrt (kernelDegreeVec k x j))⁻¹ := by
  simp [normalizedKernelMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- When the kernel $k$ is symmetric, the normalized kernel matrix $D^{-1/2} K D^{-1/2}$ is
symmetric. -/
theorem isSymm_normalizedKernelMatrix {k : X → X → ℝ} (hk : ∀ u v, k u v = k v u)
    (x : Fin M → X) : (normalizedKernelMatrix k x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, normalizedKernelMatrix_apply, hk (x j) (x i)]
  ring

/-- Inverse square-root degree matrix $D^{-1/2} \in \mathbb{R}^{M \times M}$ used in Algorithm 1
Steps 3–4 (`\label{alg:spectral}`, lines 201–202). -/
noncomputable def degreeInvSqrtMatrix (k : X → X → ℝ) (x : Fin M → X) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (kernelDegreeVec k x i))⁻¹

lemma degreeInvSqrtMatrix_def (k : X → X → ℝ) (x : Fin M → X) :
    degreeInvSqrtMatrix k x = Matrix.diagonal fun i ↦ (Real.sqrt (kernelDegreeVec k x i))⁻¹ := rfl

/-- Degree-rescaled eigenvector matrix $D^{-1/2} V \in \mathbb{R}^{M \times r}$ from Algorithm 1
Step 4 (`\label{alg:spectral}`, line 202). -/
noncomputable def spectralRescaledEigenvectors (k : X → X → ℝ) (x : Fin M → X)
    (V : Matrix (Fin M) (Fin r) ℝ) : Matrix (Fin M) (Fin r) ℝ :=
  degreeInvSqrtMatrix k x * V

lemma spectralRescaledEigenvectors_def (k : X → X → ℝ) (x : Fin M → X)
    (V : Matrix (Fin M) (Fin r) ℝ) :
    spectralRescaledEigenvectors k x V = degreeInvSqrtMatrix k x * V := rfl

@[simp, grind =]
lemma spectralRescaledEigenvectors_apply (k : X → X → ℝ) (x : Fin M → X)
    (V : Matrix (Fin M) (Fin r) ℝ) (i : Fin M) (l : Fin r) :
    spectralRescaledEigenvectors k x V i l = (Real.sqrt (kernelDegreeVec k x i))⁻¹ * V i l := by
  simp [spectralRescaledEigenvectors_def, degreeInvSqrtMatrix_def, Matrix.diagonal_mul]

/-- Generalized eigenvector equivalence for Algorithm 1 Steps 3–4 (`\label{alg:spectral}`,
lines 201–202): whenever every degree $D(i, i) > 0$ and $v$ is an eigenvector of the normalized
kernel matrix $(D^{-1/2} K D^{-1/2}) v = \lambda v$, the rescaled vector $u = D^{-1/2} v$
satisfies the generalized eigenvalue equation $K u = \lambda D u$. -/
theorem kernelMatrix_mulVec_degreeInvSqrt_eq {k : X → X → ℝ} {x : Fin M → X}
    (hdeg : ∀ i : Fin M, 0 < kernelDegreeVec k x i)
    {v : Fin M → ℝ} {lam : ℝ} (hv : normalizedKernelMatrix k x *ᵥ v = lam • v) :
    kernelMatrix k x *ᵥ (degreeInvSqrtMatrix k x *ᵥ v) =
      lam • (kernelDegreeMatrix k x *ᵥ (degreeInvSqrtMatrix k x *ᵥ v)) := by
  ext i
  have hsq_pos : 0 < Real.sqrt (kernelDegreeVec k x i) := Real.sqrt_pos.mpr (hdeg i)
  have hvi := congrFun hv i
  rw [normalizedKernelMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hvi
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hvi
  have hmul : (kernelMatrix k x *ᵥ (degreeInvSqrtMatrix k x *ᵥ v)) i =
      Real.sqrt (kernelDegreeVec k x i) * (lam * v i) := by
    have h1 := congrArg (Real.sqrt (kernelDegreeVec k x i) * ·) hvi
    simp only [degreeInvSqrtMatrix_def]
    rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at h1
    simpa [Matrix.mulVec_diagonal] using h1
  simp only [Pi.smul_apply, smul_eq_mul, kernelDegreeMatrix_def, Matrix.mulVec_diagonal]
  rw [hmul, degreeInvSqrtMatrix_def, Matrix.mulVec_diagonal]
  have hsq : Real.sqrt (kernelDegreeVec k x i) * Real.sqrt (kernelDegreeVec k x i) =
      kernelDegreeVec k x i := Real.mul_self_sqrt (hdeg i).le
  set s := Real.sqrt (kernelDegreeVec k x i)
  have hs : s ≠ 0 := hsq_pos.ne'
  rw [← hsq]
  field_simp [hs]

/-- Out-of-sample spectral clustering embedding $f : \mathcal{X} \to \mathbb{R}^r$ defined by
$f(z)_l = \sum_{m=1}^M \alpha(l, m) k(x_m, z)$ (`\label{alg:spectral}`, lines 203–206). -/
noncomputable def spectralEmbedding (k : X → X → ℝ) (x : Fin M → X) (α : Matrix (Fin r) (Fin M) ℝ)
    (z : X) : EuclideanSpace ℝ (Fin r) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm fun l ↦ ∑ m : Fin M, α l m * k (x m) z

lemma spectralEmbedding_def (k : X → X → ℝ) (x : Fin M → X) (α : Matrix (Fin r) (Fin M) ℝ) :
    spectralEmbedding k x α =
      fun z ↦ (EuclideanSpace.equiv (Fin r) ℝ).symm fun l ↦ ∑ m : Fin M, α l m * k (x m) z := rfl

@[simp, grind =]
lemma spectralEmbedding_apply (k : X → X → ℝ) (x : Fin M → X) (α : Matrix (Fin r) (Fin M) ℝ)
    (z : X) (l : Fin r) :
    spectralEmbedding k x α z l = ∑ m : Fin M, α l m * k (x m) z := rfl

/-- Exact training-point interpolation identity (`\label{alg:spectral}`, lines 207–208): when the
kernel $k$ is symmetric and $\alpha \in \mathbb{R}^{r \times M}$ solves $K \alpha^{\mathsf{T}} = V$,
the embedded training points satisfy $f(x_i) = V(i, \cdot)^{\mathsf{T}}$ for every
$1 \le i \le M$. -/
theorem spectralEmbedding_eval_eq_row {k : X → X → ℝ} (hk : ∀ u v, k u v = k v u) (x : Fin M → X)
    (α : Matrix (Fin r) (Fin M) ℝ) (V : Matrix (Fin M) (Fin r) ℝ)
    (hα : kernelMatrix k x * αᵀ = V) (i : Fin M) (l : Fin r) :
    spectralEmbedding k x α (x i) l = V i l := by
  rw [← hα, spectralEmbedding_apply, Matrix.mul_apply]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [kernelMatrix_apply, Matrix.transpose_apply, hk (x m) (x i), mul_comm]

/-- Spectral cluster
$\mathcal{X}_i = \{z \in \mathcal{X} : \lVert f(z) - c_i \rVert \le \lVert f(z) - c_j \rVert
\text{ for } j \ne i\}$ in the embedded Euclidean space $\mathbb{R}^r$ (`\label{alg:spectral}`,
lines 211–214). -/
def spectralCluster (f : X → EuclideanSpace ℝ (Fin r)) (c : Fin s → EuclideanSpace ℝ (Fin r))
    (i : Fin s) : Set X :=
  {z : X | ∀ j : Fin s, j ≠ i → ‖f z - c i‖ ≤ ‖f z - c j‖}

lemma spectralCluster_def (f : X → EuclideanSpace ℝ (Fin r)) (c : Fin s → EuclideanSpace ℝ (Fin r))
    (i : Fin s) :
    spectralCluster f c i = {z : X | ∀ j : Fin s, j ≠ i → ‖f z - c i‖ ≤ ‖f z - c j‖} := rfl

@[simp, grind =]
lemma mem_spectralCluster_iff (f : X → EuclideanSpace ℝ (Fin r))
    (c : Fin s → EuclideanSpace ℝ (Fin r)) (i : Fin s) (z : X) :
    z ∈ spectralCluster f c i ↔ ∀ j : Fin s, j ≠ i → ‖f z - c i‖ ≤ ‖f z - c j‖ := Iff.rfl

/-- Bridge identifying `spectralCluster` with `ProbabilityTheory.genVoronoiCellSet` for the embedded
Euclidean distance loss $(z, w) \mapsto \lVert f(z) - w \rVert$. -/
theorem spectralCluster_eq_genVoronoiCellSet (f : X → EuclideanSpace ℝ (Fin r))
    (c : Fin s → EuclideanSpace ℝ (Fin r)) (i : Fin s) :
    spectralCluster f c i = genVoronoiCellSet (fun z w ↦ ‖f z - w‖) c i := by
  ext z
  rw [mem_spectralCluster_iff, mem_genVoronoiCellSet_iff, isInGenVoronoiCell_iff_forall_ne]

/-- The spectral clusters $\mathcal{X}_1, \dots, \mathcal{X}_s$ cover the entire state space
$\mathcal{X} = \mathcal{X}_1 \cup \dots \cup \mathcal{X}_s$ (`\label{alg:spectral}`, line 198). -/
theorem iUnion_spectralCluster_eq_univ [NeZero s] (f : X → EuclideanSpace ℝ (Fin r))
    (c : Fin s → EuclideanSpace ℝ (Fin r)) :
    (⋃ i : Fin s, spectralCluster f c i) = Set.univ := by
  simp_rw [spectralCluster_eq_genVoronoiCellSet]
  exact iUnion_genVoronoiCellSet (fun z w ↦ ‖f z - w‖) c

end Papers.arxiv_2406_04653
