module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ryner, Jan Kronqvist, Johan
   Karlsson, "A cutting plane algorithm for globally solving low dimensional k-means clustering
   problems", arXiv:2402.13595 (v1), https://arxiv.org/abs/2402.13595v1. Original paper
   copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2402_13595.Formulation

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accelerating Cutting Planes, Branching, and MINLP Reformulation for Global k-Means

This module formalizes the valid equality, symmetry-breaking, spatial hyperplane branching,
centroid bounding-box, and integer cardinality cuts that accelerate low-dimensional global
$k$-means cutting-plane optimization, together with the mixed-integer nonlinear programming (MINLP)
restatement and the counterexample for the omitted assignment constraints in the displayed MINLP
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_13595.marginalCutMatrix`, `Papers.arxiv_2402_13595.marginalCutRhs`,
  `Papers.arxiv_2402_13595.marginalZeroSubspace`, `Papers.arxiv_2402_13595.marginalAffineFlat`,
  `Papers.arxiv_2402_13595.lifted_mulVec_one_eq`,
  `Papers.arxiv_2402_13595.frobInner_marginalCutMatrix_eq`,
  `Papers.arxiv_2402_13595.finrank_marginalZeroSubspace`
- `Papers.arxiv_2402_13595.permCols`, `Papers.arxiv_2402_13595.symmetryBrokenSet`,
  `Papers.arxiv_2402_13595.adjacentSymmetryBrokenSet`,
  `Papers.arxiv_2402_13595.adjacentSymmetryBrokenSet_eq_symmetryBrokenSet`,
  `Papers.arxiv_2402_13595.exists_perm_mem_symmetryBrokenSet`,
  `Papers.arxiv_2402_13595.exists_binary_min_symmetryBroken`,
  `Papers.arxiv_2402_13595.sInf_symmetryBroken_eq_kMeansOptVal`
- `Papers.arxiv_2402_13595.branchLeft`, `Papers.arxiv_2402_13595.branchRight`,
  `Papers.arxiv_2402_13595.vertexMean`, `Papers.arxiv_2402_13595.branchLeft_union_branchRight`,
  `Papers.arxiv_2402_13595.exists_branch_min_of_isCompact`,
  `Papers.arxiv_2402_13595.sInf_eq_min_sInf_branch`
- `Papers.arxiv_2402_13595.optimalCentroid_mem_convexHull_dataPoints`,
  `Papers.arxiv_2402_13595.dataCoordMin`, `Papers.arxiv_2402_13595.dataCoordMax`,
  `Papers.arxiv_2402_13595.centroidBoxSet`,
  `Papers.arxiv_2402_13595.projectedFeasibleSet_subset_centroidBoxSet`
- `Papers.arxiv_2402_13595.exists_nat_clusterCard_bounds_of_mem_assignmentSet`,
  `Papers.arxiv_2402_13595.roundedCountBoxSet`,
  `Papers.arxiv_2402_13595.mem_roundedCountBoxSet_of_mem_convexHull_assignment`
- `Papers.arxiv_2402_13595.maxPairwiseDistSq`, `Papers.arxiv_2402_13595.IsMinlpDisplayFeasible`,
  `Papers.arxiv_2402_13595.IsMinlpFeasible`,
  `Papers.arxiv_2402_13595.exists_minlp_min_eq_kMeansOptVal`,
  `Papers.arxiv_2402_13595.sInf_minlp_eq_kMeansOptVal`,
  `Papers.arxiv_2402_13595.erratum_minlp_omitted_assignment_counterexample`

## Source correspondence

Formalizes `k-means.tex` (`arXiv:2402.13595v1`):
- Section 4.1 (One fixed marginal constraint): `marginalCutMatrix`, `marginalCutRhs`,
  `marginalZeroSubspace`, `marginalAffineFlat`, `lifted_mulVec_one_eq`,
  `frobInner_marginalCutMatrix_eq`, `projectedFeasibleSet_subset_marginalAffineFlat`,
  `finrank_marginalZeroSubspace`.
- Section 4.2 (`\label{sec:symmetrybreak}`, Symmetry breaking): `permCols`, `symmetryBrokenSet`,
  `adjacentSymmetryBrokenSet`, `adjacentSymmetryBrokenSet_eq_symmetryBrokenSet`,
  `exists_perm_mem_symmetryBrokenSet`, `exists_binary_min_symmetryBroken`,
  `sInf_symmetryBroken_eq_kMeansOptVal`, `exists_binary_min_symmetryBroken_ones`,
  `sInf_symmetryBroken_ones_eq_kMeansOptVal`.
- Section 4.3 (Branching): `branchLeft`, `branchRight`, `vertexMean`,
  `branchLeft_union_branchRight`, `exists_branch_min_of_isCompact`, `sInf_eq_min_sInf_branch`,
  `sInf_liftedObjective_eq_min_branch`.
- Section 4.4 (`\label{sec:Convhull}`, Constrained centroid positioning):
  `optimalCentroid_mem_convexHull_dataPoints`, `dataCoordMin`, `dataCoordMax`, `centroidBoxSet`,
  `projectedFeasibleSet_subset_centroidBoxSet`.
- Section 4.5 (Integer constraints): `exists_nat_clusterCard_bounds_of_mem_assignmentSet`,
  `roundedCountBoxSet`, `mem_roundedCountBoxSet_of_mem_convexHull_assignment`.
- Section 5 (Performance of accelerating methods, MINLP restatement): `maxPairwiseDistSq`,
  `IsMinlpDisplayFeasible`, `IsMinlpFeasible`, `exists_minlp_min_eq_kMeansOptVal`,
  `sInf_minlp_eq_kMeansOptVal`, `erratum_minlp_omitted_assignment_counterexample`.

## Formalization Notes

- Section 5 (MINLP display): the displayed problem writes $\Gamma \in \{0, 1\}^{n \times k}$
  (`IsMinlpDisplayFeasible`) without the assignment marginal constraints $\Gamma \mathbf{1} =
  \mathbf{1}$ and $\Gamma^T \mathbf{1} \ge \mathbf{1}$ (`Γ ∈ assignmentSet n k`). Under
  $\Gamma \in \{0, 1\}^{n \times k}$ alone, $\Gamma = 0$ is feasible with objective value $0$ on any
  nonempty dataset, strictly below the positive $k$-means optimum whenever the dataset has more than
  $k$ distinct points (`erratum_minlp_omitted_assignment_counterexample`). Restoring
  `Γ ∈ assignmentSet n k` (`IsMinlpFeasible`) recovers `kMeansOptVal X k`
  (`exists_minlp_min_eq_kMeansOptVal`, `sInf_minlp_eq_kMeansOptVal`), with the centroid box and
  pairwise-distance upper bound on $\alpha$ remaining valid via convex-hull containment of optimal
  centroids (`convexHull_dataPoints_bounds`).
- Section 4.1 writes the inline prose expression $A_j - e_j \mathbf{1}^T$ where the equality
  constraint $\langle A_j, Z \rangle = (\mathcal{X}\mathbf{1})_j$ specifies $A_j = e_j \mathbf{1}^T$
  (`marginalCutMatrix`).
-/

@[expose] public section

namespace Papers.arxiv_2402_13595

open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Fixed marginal equality constraints and affine dimension reduction -/

section FixedMarginal

/-- Rank-one marginal cut matrix $A_s = e_s \mathbf{1}_k^T \in \mathbb{R}^{(d+1)\times k}$ selecting
row `s`. -/
def marginalCutMatrix (d k : ℕ) (s : Fin (d + 1)) : Matrix (Fin (d + 1)) (Fin k) ℝ :=
  Matrix.of fun r _ ↦ if r = s then 1 else 0
lemma marginalCutMatrix_def (d k : ℕ) (s : Fin (d + 1)) :
    marginalCutMatrix d k s = Matrix.of fun r _ ↦ if r = s then 1 else 0 := rfl
@[simp, grind =] lemma marginalCutMatrix_apply (d k : ℕ) (s r : Fin (d + 1)) (j : Fin k) :
    marginalCutMatrix d k s r j = if r = s then 1 else 0 := rfl

/-- Right-hand side $b_s = (\mathcal{X}\mathbf{1}_n)_s$ of the row-`s` marginal equality cut. -/
def marginalCutRhs {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (s : Fin (d + 1)) : ℝ :=
  (liftedData X *ᵥ 1) s
lemma marginalCutRhs_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (s : Fin (d + 1)) :
    marginalCutRhs X s = (liftedData X *ᵥ 1) s := rfl
@[simp, grind =]
lemma marginalCutRhs_castSucc {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) :
    marginalCutRhs X r.castSucc = ∑ i : Fin n, X r i := by
  simp [marginalCutRhs, Matrix.mulVec, dotProduct]
@[simp, grind =] lemma marginalCutRhs_last {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    marginalCutRhs X (Fin.last d) = (n : ℝ) := by
  simp [marginalCutRhs, Matrix.mulVec, dotProduct]

/-- Frobenius inner product of `marginalCutMatrix d k s` with `Z` equals `(Z *ᵥ 1) s`. -/
theorem frobInner_marginalCutMatrix {d k : ℕ} (s : Fin (d + 1))
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    frobInner (marginalCutMatrix d k s) Z = (Z *ᵥ 1) s := by
  simp only [frobInner_def, marginalCutMatrix_apply, Matrix.mulVec, dotProduct, Pi.one_apply,
    mul_one]
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hrs; simp [hrs]
  · intro hs; exact False.elim (hs (Finset.mem_univ s))

/-- Every lifted matrix `Z ∈ projectedFeasibleSet X k` satisfies the marginal identity
`Z *ᵥ 1 = liftedData X *ᵥ 1`. -/
theorem lifted_mulVec_one_eq {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : Z ∈ projectedFeasibleSet X k) :
    Z *ᵥ 1 = liftedData X *ᵥ 1 := by
  rcases hZ with ⟨Γ, hΓ, rfl⟩
  rw [← Matrix.mulVec_mulVec, forall_rowSum_eq_one_iff.mp hΓ.2.1]

/-- Every `Z ∈ projectedFeasibleSet X k` satisfies the `d + 1` linear marginal equalities
`frobInner (marginalCutMatrix d k s) Z = marginalCutRhs X s`. -/
theorem frobInner_marginalCutMatrix_eq {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : Z ∈ projectedFeasibleSet X k) (s : Fin (d + 1)) :
    frobInner (marginalCutMatrix d k s) Z = marginalCutRhs X s := by
  rw [frobInner_marginalCutMatrix, lifted_mulVec_one_eq hZ, marginalCutRhs]

/-- Linear subspace of matrices in $\mathbb{R}^{(d+1)\times k}$ with zero row sums on all `d + 1`
rows, forming the direction subspace of `marginalAffineFlat`. -/
def marginalZeroSubspace (d k : ℕ) : Submodule ℝ (Matrix (Fin (d + 1)) (Fin k) ℝ) where
  carrier := {W | ∀ s : Fin (d + 1), frobInner (marginalCutMatrix d k s) W = 0}
  zero_mem' s := by simp
  add_mem' {W₁ W₂} h₁ h₂ s := by rw [frobInner_add_right, h₁ s, h₂ s, add_zero]
  smul_mem' c {W} hW s := by rw [frobInner_smul_right, hW s, mul_zero]
lemma marginalZeroSubspace_def (d k : ℕ) :
    (marginalZeroSubspace d k : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)) =
      {W | ∀ s : Fin (d + 1), frobInner (marginalCutMatrix d k s) W = 0} := rfl
@[simp, grind =] lemma mem_marginalZeroSubspace_iff {d k : ℕ}
    {W : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    W ∈ marginalZeroSubspace d k ↔
      ∀ s : Fin (d + 1), frobInner (marginalCutMatrix d k s) W = 0 := Iff.rfl

/-- Affine flat in $\mathbb{R}^{(d+1)\times k}$ cut out by the `d + 1` marginal equalities
$\langle A_s, Z \rangle = (\mathcal{X}\mathbf{1}_n)_s$. -/
def marginalAffineFlat {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  {Z | ∀ s : Fin (d + 1), frobInner (marginalCutMatrix d k s) Z = marginalCutRhs X s}
lemma marginalAffineFlat_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    marginalAffineFlat X k =
      {Z | ∀ s : Fin (d + 1), frobInner (marginalCutMatrix d k s) Z = marginalCutRhs X s} := rfl
@[simp, grind =] lemma mem_marginalAffineFlat_iff {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ marginalAffineFlat X k ↔
      ∀ s : Fin (d + 1), frobInner (marginalCutMatrix d k s) Z = marginalCutRhs X s := Iff.rfl

/-- `projectedFeasibleSet X k` is contained in `marginalAffineFlat X k`. -/
theorem projectedFeasibleSet_subset_marginalAffineFlat {d n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    projectedFeasibleSet X k ⊆ marginalAffineFlat X k :=
  fun _ hZ s ↦ frobInner_marginalCutMatrix_eq hZ s

/-- Relative to any basepoint `Z₀ ∈ marginalAffineFlat X k`, membership in `marginalAffineFlat X k`
is equivalent to `Z - Z₀ ∈ marginalZeroSubspace d k`. -/
theorem mem_marginalAffineFlat_iff_sub_mem_zeroSubspace {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z₀ Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ₀ : Z₀ ∈ marginalAffineFlat X k) :
    Z ∈ marginalAffineFlat X k ↔ Z - Z₀ ∈ marginalZeroSubspace d k := by
  simp only [mem_marginalAffineFlat_iff, mem_marginalZeroSubspace_iff, frobInner_sub_right]
  exact ⟨fun h s ↦ by rw [h s, hZ₀ s, sub_self], fun h s ↦ by linarith [h s, hZ₀ s]⟩

/-- Linear isomorphism identifying `marginalZeroSubspace d (m + 1)` with unconstrained matrices of
size `(d + 1) × m` by eliminating the last column via the zero-row-sum equations. -/
private def marginalZeroSuccEquiv (d m : ℕ) :
    marginalZeroSubspace d (m + 1) ≃ₗ[ℝ] Matrix (Fin (d + 1)) (Fin m) ℝ where
  toFun W := Matrix.of fun s j ↦ W.1 s j.castSucc
  map_add' _ _ := by ext s j; rfl
  map_smul' _ _ := by ext s j; rfl
  invFun M :=
    ⟨Matrix.of fun s ↦ Fin.lastCases (-∑ j : Fin m, M s j) (fun j ↦ M s j), fun s ↦ by
      rw [frobInner_marginalCutMatrix]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]⟩
  left_inv W := by
    ext s j
    refine Fin.lastCases ?_ (fun r ↦ by simp) j
    have hW := W.2 s
    rw [frobInner_marginalCutMatrix] at hW
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Fin.sum_univ_castSucc] at hW
    simp only [Matrix.of_apply, Fin.lastCases_last]
    linarith
  right_inv M := by ext s j; simp

/-- Dimension-reduction formula: for `1 ≤ k`, the `d + 1` marginal equalities reduce the ambient
`(d + 1) * k`-dimensional matrix space to a subspace of dimension `(d + 1) * k - (d + 1)`. -/
theorem finrank_marginalZeroSubspace (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (marginalZeroSubspace d k) = (d + 1) * k - (d + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [(marginalZeroSuccEquiv d m).finrank_eq, Module.finrank_matrix]
  simp only [Fintype.card_fin, Module.finrank_self, mul_one, mul_add]
  omega

/-- Equivalent factored form `(d + 1) * (k - 1)` of `finrank_marginalZeroSubspace`. -/
theorem finrank_marginalZeroSubspace_eq_mul_sub_one (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (marginalZeroSubspace d k) = (d + 1) * (k - 1) := by
  rw [finrank_marginalZeroSubspace d hk, Nat.mul_sub_left_distrib, mul_one]

end FixedMarginal

/-! ### Cluster-ordering symmetry breaking and global-optimum preservation -/

section SymmetryBreaking

/-- Reorders the `k` cluster columns of `M` by a permutation `σ : Equiv.Perm (Fin k)`. -/
def permCols {m k : ℕ} (σ : Equiv.Perm (Fin k)) (M : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ M i (σ j)
lemma permCols_def {m k : ℕ} (σ : Equiv.Perm (Fin k)) (M : Matrix (Fin m) (Fin k) ℝ) :
    permCols σ M = Matrix.of fun i j ↦ M i (σ j) := rfl
@[simp, grind =] lemma permCols_apply {m k : ℕ} (σ : Equiv.Perm (Fin k))
    (M : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    permCols σ M i j = M i (σ j) := rfl
@[simp, grind =] lemma permCols_refl {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    permCols (Equiv.refl (Fin k)) M = M := by ext i j; rfl
@[simp, grind =] lemma permCols_symm_permCols {m k : ℕ} (σ : Equiv.Perm (Fin k))
    (M : Matrix (Fin m) (Fin k) ℝ) :
    permCols σ.symm (permCols σ M) = M := by ext i j; simp
@[simp, grind =] lemma permCols_permCols_symm {m k : ℕ} (σ : Equiv.Perm (Fin k))
    (M : Matrix (Fin m) (Fin k) ℝ) :
    permCols σ (permCols σ.symm M) = M := by ext i j; simp

@[simp, grind =] lemma rowSum_permCols {n k : ℕ} (σ : Equiv.Perm (Fin k))
    (Γ : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    rowSum (permCols σ Γ) i = rowSum Γ i :=
  Equiv.sum_comp σ (fun j ↦ Γ i j)

@[simp, grind =] lemma colSum_permCols {n k : ℕ} (σ : Equiv.Perm (Fin k))
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    colSum (permCols σ Γ) j = colSum Γ (σ j) := rfl

@[simp, grind =] lemma colWeightedSum_permCols {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin k)) (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    colWeightedSum X (permCols σ Γ) j = colWeightedSum X Γ (σ j) := by
  ext r; simp [Matrix.mul_apply]

@[simp, grind =] lemma zCol_permCols {d k : ℕ} (σ : Equiv.Perm (Fin k))
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    zCol (permCols σ Z) j = zCol Z (σ j) := rfl

/-- `minSizeAssignmentSet n k n₀` is invariant under arbitrary column permutations. -/
theorem permCols_mem_minSizeAssignmentSet_iff {n k n₀ : ℕ} (σ : Equiv.Perm (Fin k))
    {Γ : Matrix (Fin n) (Fin k) ℝ} :
    permCols σ Γ ∈ minSizeAssignmentSet n k n₀ ↔ Γ ∈ minSizeAssignmentSet n k n₀ := by
  have hdir : ∀ (τ : Equiv.Perm (Fin k)) {M : Matrix (Fin n) (Fin k) ℝ},
      M ∈ minSizeAssignmentSet n k n₀ → permCols τ M ∈ minSizeAssignmentSet n k n₀ :=
    fun τ {_} ⟨hbin, hrow, hcol⟩ ↦ ⟨fun i j ↦ hbin i (τ j), fun i ↦ by simp [hrow i],
      fun j ↦ hcol (τ j)⟩
  exact ⟨fun h ↦ by simpa using hdir σ.symm h, hdir σ⟩

/-- `assignmentSet n k` is invariant under arbitrary column permutations. -/
theorem permCols_mem_assignmentSet_iff {n k : ℕ} (σ : Equiv.Perm (Fin k))
    {Γ : Matrix (Fin n) (Fin k) ℝ} :
    permCols σ Γ ∈ assignmentSet n k ↔ Γ ∈ assignmentSet n k :=
  permCols_mem_minSizeAssignmentSet_iff σ

/-- `relaxedMinSizeAssignmentSet n k n₀` is invariant under arbitrary column permutations. -/
theorem permCols_mem_relaxedMinSizeAssignmentSet_iff {n k n₀ : ℕ} (σ : Equiv.Perm (Fin k))
    {Γ : Matrix (Fin n) (Fin k) ℝ} :
    permCols σ Γ ∈ relaxedMinSizeAssignmentSet n k n₀ ↔ Γ ∈ relaxedMinSizeAssignmentSet n k n₀ := by
  have hdir : ∀ (τ : Equiv.Perm (Fin k)) {M : Matrix (Fin n) (Fin k) ℝ},
      M ∈ relaxedMinSizeAssignmentSet n k n₀ →
        permCols τ M ∈ relaxedMinSizeAssignmentSet n k n₀ :=
    fun τ {_} ⟨hIcc, hrow, hcol⟩ ↦ ⟨fun i j ↦ hIcc i (τ j), fun i ↦ by simp [hrow i],
      fun j ↦ hcol (τ j)⟩
  exact ⟨fun h ↦ by simpa using hdir σ.symm h, hdir σ⟩

/-- `relaxedAssignmentSet n k` is invariant under arbitrary column permutations. -/
theorem permCols_mem_relaxedAssignmentSet_iff {n k : ℕ} (σ : Equiv.Perm (Fin k))
    {Γ : Matrix (Fin n) (Fin k) ℝ} :
    permCols σ Γ ∈ relaxedAssignmentSet n k ↔ Γ ∈ relaxedAssignmentSet n k :=
  permCols_mem_relaxedMinSizeAssignmentSet_iff σ

/-- Left multiplication by `liftedData X` commutes with `permCols σ`. -/
theorem liftedData_mul_permCols {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin k)) (Γ : Matrix (Fin n) (Fin k) ℝ) :
    liftedData X * permCols σ Γ = permCols σ (liftedData X * Γ) := by
  ext s j; simp [Matrix.mul_apply]

/-- `projectedFeasibleSet X k` is invariant under arbitrary column permutations. -/
theorem permCols_mem_projectedFeasibleSet_iff {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin k)) {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    permCols σ Z ∈ projectedFeasibleSet X k ↔ Z ∈ projectedFeasibleSet X k := by
  constructor
  · rintro ⟨Γ, hΓ, heq⟩
    refine ⟨permCols σ.symm Γ, (permCols_mem_relaxedAssignmentSet_iff σ.symm).mpr hΓ, ?_⟩
    dsimp only at heq ⊢
    rw [liftedData_mul_permCols, heq, permCols_symm_permCols]
  · rintro ⟨Γ, hΓ, rfl⟩
    exact ⟨permCols σ Γ, (permCols_mem_relaxedAssignmentSet_iff σ).mpr hΓ,
      liftedData_mul_permCols X σ Γ⟩

/-- `concaveAssignObj X` is invariant under arbitrary column permutations. -/
theorem concaveAssignObj_permCols {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin k)) (Γ : Matrix (Fin n) (Fin k) ℝ) :
    concaveAssignObj X (permCols σ Γ) = concaveAssignObj X Γ := by
  rw [concaveAssignObj_def, concaveAssignObj_def]
  simp only [colWeightedSum_permCols, colSum_permCols]
  rw [Equiv.sum_comp σ (fun j ↦ ‖colWeightedSum X Γ j‖ ^ 2 / colSum Γ j)]

/-- `liftedObjective X` is invariant under arbitrary column permutations. -/
theorem liftedObjective_permCols {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin k)) (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    liftedObjective X (permCols σ Z) = liftedObjective X Z := by
  rw [liftedObjective_def, liftedObjective_def]
  simp only [zCol_permCols]
  rw [Equiv.sum_comp σ (fun j ↦ colTerm (zCol Z j))]

/-- Symmetry-breaking cone ordering the columns of `Z` monotonically by `a ⬝ᵥ zCol Z j`. -/
def symmetryBrokenSet {d k : ℕ} (a : Fin (d + 1) → ℝ) :
    Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  {Z | Monotone (fun j : Fin k ↦ dotProduct a (zCol Z j))}
lemma symmetryBrokenSet_def {d k : ℕ} (a : Fin (d + 1) → ℝ) :
    symmetryBrokenSet (k := k) a =
      {Z : Matrix (Fin (d + 1)) (Fin k) ℝ | Monotone (fun j : Fin k ↦ dotProduct a (zCol Z j))} :=
  rfl
@[simp, grind =] lemma mem_symmetryBrokenSet_iff {d k : ℕ} {a : Fin (d + 1) → ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ symmetryBrokenSet a ↔ Monotone (fun j : Fin k ↦ dotProduct a (zCol Z j)) := Iff.rfl

/-- Formulation of `symmetryBrokenSet a` via the `k - 1` adjacent-column linear inequalities
$a^T z_j \le a^T z_{j+1}$. -/
def adjacentSymmetryBrokenSet {d k : ℕ} (a : Fin (d + 1) → ℝ) :
    Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  {Z | ∀ j : Fin (k - 1),
    dotProduct a (zCol Z ⟨j.1, by omega⟩) ≤ dotProduct a (zCol Z ⟨j.1 + 1, by omega⟩)}
lemma adjacentSymmetryBrokenSet_def {d k : ℕ} (a : Fin (d + 1) → ℝ) :
    adjacentSymmetryBrokenSet (k := k) a =
      {Z : Matrix (Fin (d + 1)) (Fin k) ℝ | ∀ j : Fin (k - 1),
        dotProduct a (zCol Z ⟨j.1, by omega⟩) ≤ dotProduct a (zCol Z ⟨j.1 + 1, by omega⟩)} := rfl
@[simp, grind =] lemma mem_adjacentSymmetryBrokenSet_iff {d k : ℕ} {a : Fin (d + 1) → ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ adjacentSymmetryBrokenSet a ↔
      ∀ j : Fin (k - 1),
        dotProduct a (zCol Z ⟨j.1, by omega⟩) ≤ dotProduct a (zCol Z ⟨j.1 + 1, by omega⟩) :=
  Iff.rfl

/-- The `k - 1` adjacent-column inequalities cut out the exact monotone `symmetryBrokenSet a`. -/
theorem adjacentSymmetryBrokenSet_eq_symmetryBrokenSet {d k : ℕ} (a : Fin (d + 1) → ℝ) :
    adjacentSymmetryBrokenSet (k := k) a = symmetryBrokenSet (k := k) a := by
  ext Z; simp only [mem_adjacentSymmetryBrokenSet_iff, mem_symmetryBrokenSet_iff]
  constructor
  · intro hadj i j hij
    have hstep : ∀ m : ℕ, (hm : m < k) → i.1 ≤ m →
        dotProduct a (zCol Z i) ≤ dotProduct a (zCol Z ⟨m, hm⟩) := by
      intro m hm him
      induction m, him using Nat.le_induction with
      | base => exact le_rfl
      | succ r hir ih =>
        exact (ih (Nat.lt_of_succ_lt hm)).trans (hadj ⟨r, by omega⟩)
    exact hstep j.1 j.isLt hij
  · intro hmono j
    exact hmono (Nat.le_succ j.1)

/-- `symmetryBrokenSet a` is convex. -/
theorem convex_symmetryBrokenSet {d k : ℕ} (a : Fin (d + 1) → ℝ) :
    Convex ℝ (symmetryBrokenSet (k := k) a) := by
  intro Z₁ h₁ Z₂ h₂ c₁ c₂ hc₁ hc₂ _ i j hij
  change dotProduct a (zCol (c₁ • Z₁ + c₂ • Z₂) i) ≤ dotProduct a (zCol (c₁ • Z₁ + c₂ • Z₂) j)
  have hlin (q : Fin k) :
      dotProduct a (zCol (c₁ • Z₁ + c₂ • Z₂) q) =
        c₁ * dotProduct a (zCol Z₁ q) + c₂ * dotProduct a (zCol Z₂ q) := by
    change dotProduct a (c₁ • zCol Z₁ q + c₂ • zCol Z₂ q) = _
    simp [dotProduct_add, dotProduct_smul]
  rw [hlin i, hlin j]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ hij) hc₁)
    (mul_le_mul_of_nonneg_left (h₂ hij) hc₂)

/-- `symmetryBrokenSet a` is closed. -/
theorem isClosed_symmetryBrokenSet {d k : ℕ} (a : Fin (d + 1) → ℝ) :
    IsClosed (symmetryBrokenSet (k := k) a) := by
  have heq : symmetryBrokenSet (k := k) a =
      ⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j),
        {Z : Matrix (Fin (d + 1)) (Fin k) ℝ |
          dotProduct a (zCol Z i) ≤ dotProduct a (zCol Z j)} := by
    ext Z; simp [Monotone]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (by simp only [dotProduct, zCol_apply]; fun_prop)
      (by simp only [dotProduct, zCol_apply]; fun_prop)

/-- For every ordering vector `a` and matrix `Z`, sorting the columns of `Z` by `a ⬝ᵥ zCol Z j`
produces a column permutation `σ` with `permCols σ Z ∈ symmetryBrokenSet a`. -/
theorem exists_perm_mem_symmetryBrokenSet {d k : ℕ} (a : Fin (d + 1) → ℝ)
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    ∃ σ : Equiv.Perm (Fin k), permCols σ Z ∈ symmetryBrokenSet a :=
  ⟨Tuple.sort (fun j : Fin k ↦ dotProduct a (zCol Z j)),
    Tuple.monotone_sort (fun j : Fin k ↦ dotProduct a (zCol Z j))⟩

/-- Symmetry-breaking exactness: for any `1 ≤ k ≤ n`, data matrix `X`, and linear ordering vector
`a`, there exists a binary optimal assignment `Γstar ∈ assignmentSet n k` whose lifted matrix lies
in `symmetryBrokenSet a` and minimizes `concaveAssignObj X` over `relaxedAssignmentSet n k` and
`liftedObjective X` over `projectedFeasibleSet X k ∩ symmetryBrokenSet a`. -/
theorem exists_binary_min_symmetryBroken {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) (a : Fin (d + 1) → ℝ) :
    ∃ Γstar ∈ assignmentSet n k,
      liftedData X * Γstar ∈ symmetryBrokenSet a ∧
      IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) Γstar ∧
      IsMinOn (concaveAssignObj X) (assignmentSet n k) Γstar ∧
      IsMinOn (liftedObjective X)
        (projectedFeasibleSet X k ∩ symmetryBrokenSet a) (liftedData X * Γstar) ∧
      concaveAssignObj X Γstar = kMeansOptVal X k := by
  obtain ⟨Γ₀, hΓ₀, hmin_rel₀, hmin_bin₀, -, -, -, hopt₀⟩ :=
    exists_binary_min_kMeans_and_relaxed hk hkn X
  obtain ⟨σ, hσ⟩ := exists_perm_mem_symmetryBrokenSet a (liftedData X * Γ₀)
  refine ⟨permCols σ Γ₀, (permCols_mem_assignmentSet_iff σ).mpr hΓ₀,
    by rwa [liftedData_mul_permCols], ?_, ?_, ?_, by rw [concaveAssignObj_permCols, hopt₀]⟩
  · intro Γ hΓ; change concaveAssignObj X (permCols σ Γ₀) ≤ concaveAssignObj X Γ
    rw [concaveAssignObj_permCols]; exact hmin_rel₀ hΓ
  · intro Γ hΓ; change concaveAssignObj X (permCols σ Γ₀) ≤ concaveAssignObj X Γ
    rw [concaveAssignObj_permCols]; exact hmin_bin₀ hΓ
  · rintro _ ⟨⟨Γ, hΓ, rfl⟩, -⟩
    change liftedObjective X (liftedData X * permCols σ Γ₀) ≤
      liftedObjective X (liftedData X * Γ)
    rw [liftedObjective_mul_eq, liftedObjective_mul_eq, concaveAssignObj_permCols]
    exact hmin_rel₀ hΓ

/-- Intersecting `projectedFeasibleSet X k` with `symmetryBrokenSet a` for any `a` preserves the
global $k$-means optimal value `kMeansOptVal X k` (`1 ≤ k ≤ n`). -/
theorem sInf_symmetryBroken_eq_kMeansOptVal {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) (a : Fin (d + 1) → ℝ) :
    sInf (liftedObjective X '' (projectedFeasibleSet X k ∩ symmetryBrokenSet a)) =
      kMeansOptVal X k := by
  obtain ⟨Γstar, hΓstar, hsym, -, -, hmin_lifted, hopt⟩ :=
    exists_binary_min_symmetryBroken hk hkn X a
  have hmem : liftedData X * Γstar ∈ projectedFeasibleSet X k ∩ symmetryBrokenSet a :=
    ⟨⟨Γstar, assignmentSet_subset_relaxed hΓstar, rfl⟩, hsym⟩
  refine IsLeast.csInf_eq ⟨⟨liftedData X * Γstar, hmem, ?_⟩, ?_⟩
  · rw [liftedObjective_mul_eq, hopt]
  · rintro _ ⟨Z, hZ, rfl⟩
    rw [← hopt, ← liftedObjective_mul_eq]
    exact hmin_lifted hZ

/-- All-ones symmetry-breaking specialization ($a = \mathbf{1}$): a binary optimal assignment
exists satisfying $\mathbf{1}^T z_1 \le \cdots \le \mathbf{1}^T z_k$. -/
theorem exists_binary_min_symmetryBroken_ones {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ∃ Γstar ∈ assignmentSet n k,
      liftedData X * Γstar ∈ symmetryBrokenSet (1 : Fin (d + 1) → ℝ) ∧
      IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) Γstar ∧
      concaveAssignObj X Γstar = kMeansOptVal X k := by
  obtain ⟨Γstar, hΓstar, hsym, hmin_rel, -, -, hopt⟩ :=
    exists_binary_min_symmetryBroken hk hkn X 1
  exact ⟨Γstar, hΓstar, hsym, hmin_rel, hopt⟩

/-- All-ones symmetry-breaking specialization ($a = \mathbf{1}$) preserves `kMeansOptVal X k`. -/
theorem sInf_symmetryBroken_ones_eq_kMeansOptVal {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    sInf (liftedObjective X ''
        (projectedFeasibleSet X k ∩ symmetryBrokenSet (1 : Fin (d + 1) → ℝ))) =
      kMeansOptVal X k :=
  sInf_symmetryBroken_eq_kMeansOptVal hk hkn X 1

end SymmetryBreaking

/-! ### Spatial hyperplane branching with overlap parameter -/

section SpatialBranching

/-- Left child region $\{Z \in P \mid \langle B, Z \rangle \le \tau + \beta\}$ of spatial
hyperplane branching with direction `B`, threshold `τ`, and overlap `β`. -/
def branchLeft {d k : ℕ} (P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ))
    (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ β : ℝ) :
    Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  {Z ∈ P | frobInner B Z ≤ τ + β}
lemma branchLeft_def {d k : ℕ} (P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ))
    (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ β : ℝ) :
    branchLeft P B τ β = {Z ∈ P | frobInner B Z ≤ τ + β} := rfl
@[simp, grind =] lemma mem_branchLeft_iff {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {B : Matrix (Fin (d + 1)) (Fin k) ℝ} {τ β : ℝ} {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ branchLeft P B τ β ↔ Z ∈ P ∧ frobInner B Z ≤ τ + β := Iff.rfl

/-- Right child region $\{Z \in P \mid \tau - \beta \le \langle B, Z \rangle\}$ of spatial
hyperplane branching with direction `B`, threshold `τ`, and overlap `β`. -/
def branchRight {d k : ℕ} (P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ))
    (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ β : ℝ) :
    Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  {Z ∈ P | τ - β ≤ frobInner B Z}
lemma branchRight_def {d k : ℕ} (P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ))
    (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ β : ℝ) :
    branchRight P B τ β = {Z ∈ P | τ - β ≤ frobInner B Z} := rfl
@[simp, grind =] lemma mem_branchRight_iff {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {B : Matrix (Fin (d + 1)) (Fin k) ℝ} {τ β : ℝ} {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ branchRight P B τ β ↔ Z ∈ P ∧ τ - β ≤ frobInner B Z := Iff.rfl

/-- Origin-centered left child specialization (`τ = 0`): `frobInner B Z ≤ β`. -/
theorem mem_branchLeft_zero_iff {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {B : Matrix (Fin (d + 1)) (Fin k) ℝ} {β : ℝ} {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ branchLeft P B 0 β ↔ Z ∈ P ∧ frobInner B Z ≤ β := by simp

/-- Origin-centered right child specialization (`τ = 0`): `-β ≤ frobInner B Z`. -/
theorem mem_branchRight_zero_iff {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {B : Matrix (Fin (d + 1)) (Fin k) ℝ} {β : ℝ} {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ branchRight P B 0 β ↔ Z ∈ P ∧ -β ≤ frobInner B Z := by simp

/-- Arithmetic mean $b = |\iota|^{-1} \sum_{i \in \iota} V_i$ of a finite family of vertices `V` in
$\mathbb{R}^{(d+1)\times k}$, used to center hyperplane splits at $\tau = \langle v, b \rangle$. -/
noncomputable def vertexMean {d k : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → Matrix (Fin (d + 1)) (Fin k) ℝ) : Matrix (Fin (d + 1)) (Fin k) ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, V i
lemma vertexMean_def {d k : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → Matrix (Fin (d + 1)) (Fin k) ℝ) :
    vertexMean V = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, V i := rfl

/-- Vertex-mean centered left child (`τ = frobInner v b`, `β = 0`) reproduces the halfspace cut
`frobInner v Z ≤ frobInner b v`. -/
theorem mem_branchLeft_vertexThreshold_iff {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {v b Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ branchLeft P v (frobInner v b) 0 ↔ Z ∈ P ∧ frobInner v Z ≤ frobInner b v := by
  simp [frobInner_comm]

/-- When `P` is convex and contains all vertices `V i` (`Nonempty ι`), `vertexMean V` lies in both
`branchLeft` and `branchRight` at threshold `τ = frobInner v (vertexMean V)` for any `0 ≤ β`. -/
theorem vertexMean_mem_branchLeft_inter_branchRight {d k : ℕ} {ι : Type*} [Fintype ι]
    (hne : Nonempty ι) {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} (hP : Convex ℝ P)
    {V : ι → Matrix (Fin (d + 1)) (Fin k) ℝ} (hV : ∀ i, V i ∈ P)
    (v : Matrix (Fin (d + 1)) (Fin k) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    vertexMean V ∈
      branchLeft P v (frobInner v (vertexMean V)) β ∩
        branchRight P v (frobInner v (vertexMean V)) β := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hmeanP : vertexMean V ∈ P := by
    have hsum_w : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hmem := hP.sum_mem (t := Finset.univ)
      (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le) hsum_w (fun i _ ↦ hV i)
    simpa [vertexMean, Finset.smul_sum] using hmem
  exact ⟨⟨hmeanP, by linarith⟩, ⟨hmeanP, by linarith⟩⟩

/-- `branchLeft P B τ β` is a subset of `P`. -/
theorem branchLeft_subset {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {B : Matrix (Fin (d + 1)) (Fin k) ℝ} {τ β : ℝ} :
    branchLeft P B τ β ⊆ P := fun _ h ↦ h.1

/-- `branchRight P B τ β` is a subset of `P`. -/
theorem branchRight_subset {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {B : Matrix (Fin (d + 1)) (Fin k) ℝ} {τ β : ℝ} :
    branchRight P B τ β ⊆ P := fun _ h ↦ h.1

/-- Exhaustive cover: whenever `0 ≤ β`, the two child branches cover `P`. -/
theorem branchLeft_union_branchRight {d k : ℕ} (P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ))
    (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    branchLeft P B τ β ∪ branchRight P B τ β = P := by
  refine Set.Subset.antisymm (Set.union_subset branchLeft_subset branchRight_subset) fun Z hZ ↦ ?_
  by_cases hle : frobInner B Z ≤ τ + β
  · exact Or.inl ⟨hZ, hle⟩
  · exact Or.inr ⟨hZ, by linarith⟩

/-- Convexity of `P` transfers to `branchLeft P B τ β`. -/
theorem convex_branchLeft {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    (hP : Convex ℝ P) (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ β : ℝ) :
    Convex ℝ (branchLeft P B τ β) := by
  intro Z₁ h₁ Z₂ h₂ a b ha hb hab
  refine ⟨hP h₁.1 h₂.1 ha hb hab, ?_⟩
  rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right]
  calc
    a * frobInner B Z₁ + b * frobInner B Z₂
        ≤ a * (τ + β) + b * (τ + β) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
    _ = τ + β := by rw [← add_mul, hab, one_mul]

/-- Convexity of `P` transfers to `branchRight P B τ β`. -/
theorem convex_branchRight {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    (hP : Convex ℝ P) (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ β : ℝ) :
    Convex ℝ (branchRight P B τ β) := by
  intro Z₁ h₁ Z₂ h₂ a b ha hb hab
  refine ⟨hP h₁.1 h₂.1 ha hb hab, ?_⟩
  rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right]
  calc
    τ - β = a * (τ - β) + b * (τ - β) := by rw [← add_mul, hab, one_mul]
    _ ≤ a * frobInner B Z₁ + b * frobInner B Z₂ :=
      add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)

/-- Compactness of `P` transfers to `branchLeft P B τ β`. -/
theorem isCompact_branchLeft {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    (hP : IsCompact P) (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ β : ℝ) :
    IsCompact (branchLeft P B τ β) :=
  hP.inter_right (isClosed_le (frobInnerCLM B).continuous continuous_const)

/-- Compactness of `P` transfers to `branchRight P B τ β`. -/
theorem isCompact_branchRight {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    (hP : IsCompact P) (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ β : ℝ) :
    IsCompact (branchRight P B τ β) :=
  hP.inter_right (isClosed_le continuous_const (frobInnerCLM B).continuous)

/-- Spatial branch attainment: for `0 ≤ β`, any continuous objective `F` on a nonempty
compact region `P` attains its global minimum on `P` at a point `Zstar` that simultaneously lies in
and minimizes `F` over at least one of `branchLeft P B τ β` or `branchRight P B τ β`. -/
theorem exists_branch_min_of_isCompact {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    (hP_comp : IsCompact P) (hP_ne : P.Nonempty)
    {F : Matrix (Fin (d + 1)) (Fin k) ℝ → ℝ} (hF : ContinuousOn F P)
    (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ Zstar ∈ P, IsMinOn F P Zstar ∧
      ((Zstar ∈ branchLeft P B τ β ∧ IsMinOn F (branchLeft P B τ β) Zstar) ∨
        (Zstar ∈ branchRight P B τ β ∧ IsMinOn F (branchRight P B τ β) Zstar)) := by
  obtain ⟨Zstar, hZstar_P, hmin⟩ := hP_comp.exists_isMinOn hP_ne hF
  have hunion : Zstar ∈ branchLeft P B τ β ∪ branchRight P B τ β := by
    rwa [branchLeft_union_branchRight P B τ hβ]
  rcases hunion with hL | hR
  · exact ⟨Zstar, hZstar_P, hmin, Or.inl ⟨hL, hmin.of_subset branchLeft_subset⟩⟩
  · exact ⟨Zstar, hZstar_P, hmin, Or.inr ⟨hR, hmin.of_subset branchRight_subset⟩⟩

/-- Optimal-value decomposition across spatial branches: when `0 ≤ β`, `P` is compact, `F` is
continuous on `P`, and both child branches are nonempty, `sInf (F '' P)` equals the minimum of the
two child optimal values. -/
theorem sInf_eq_min_sInf_branch {d k : ℕ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    (hP_comp : IsCompact P) {F : Matrix (Fin (d + 1)) (Fin k) ℝ → ℝ} (hF : ContinuousOn F P)
    (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hL_ne : (branchLeft P B τ β).Nonempty) (hR_ne : (branchRight P B τ β).Nonempty) :
    sInf (F '' P) =
      min (sInf (F '' branchLeft P B τ β)) (sInf (F '' branchRight P B τ β)) := by
  have hP_ne : P.Nonempty := hL_ne.mono branchLeft_subset
  obtain ⟨Z_P, hZ_P, hmin_P⟩ := hP_comp.exists_isMinOn hP_ne hF
  obtain ⟨Z_L, hZ_L, hmin_L⟩ :=
    (isCompact_branchLeft hP_comp B τ β).exists_isMinOn hL_ne (hF.mono branchLeft_subset)
  obtain ⟨Z_R, hZ_R, hmin_R⟩ :=
    (isCompact_branchRight hP_comp B τ β).exists_isMinOn hR_ne (hF.mono branchRight_subset)
  have hsP : sInf (F '' P) = F Z_P :=
    IsLeast.csInf_eq ⟨⟨Z_P, hZ_P, rfl⟩, by rintro _ ⟨Z, hZ, rfl⟩; exact hmin_P hZ⟩
  have hsL : sInf (F '' branchLeft P B τ β) = F Z_L :=
    IsLeast.csInf_eq ⟨⟨Z_L, hZ_L, rfl⟩, by rintro _ ⟨Z, hZ, rfl⟩; exact hmin_L hZ⟩
  have hsR : sInf (F '' branchRight P B τ β) = F Z_R :=
    IsLeast.csInf_eq ⟨⟨Z_R, hZ_R, rfl⟩, by rintro _ ⟨Z, hZ, rfl⟩; exact hmin_R hZ⟩
  rw [hsP, hsL, hsR]
  refine le_antisymm (le_min (hmin_P (branchLeft_subset hZ_L)) (hmin_P (branchRight_subset hZ_R)))
    ?_
  have hunion : Z_P ∈ branchLeft P B τ β ∪ branchRight P B τ β := by
    rwa [branchLeft_union_branchRight P B τ hβ]
  rcases hunion with hPL | hPR
  · exact (min_le_left _ _).trans (hmin_L hPL)
  · exact (min_le_right _ _).trans (hmin_R hPR)

/-- Specialization of `sInf_eq_min_sInf_branch` to `liftedObjective X` on any compact region `P`
where all cluster counts are strictly positive. -/
theorem sInf_liftedObjective_eq_min_branch {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} (hP_comp : IsCompact P)
    (hP_pos : ∀ Z ∈ P, ∀ j : Fin k, 0 < countPart Z j)
    (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hL_ne : (branchLeft P B τ β).Nonempty) (hR_ne : (branchRight P B τ β).Nonempty) :
    sInf (liftedObjective X '' P) =
      min (sInf (liftedObjective X '' branchLeft P B τ β))
        (sInf (liftedObjective X '' branchRight P B τ β)) :=
  sInf_eq_min_sInf_branch hP_comp
    ((continuousOn_liftedObjective X).mono fun Z hZ ↦ hP_pos Z hZ) B τ hβ hL_ne hR_ne

/-- Specialization of `exists_branch_min_of_isCompact` to `liftedObjective X` on any nonempty
compact region `P` where all cluster counts are strictly positive. -/
theorem exists_liftedObjective_branch_min_of_isCompact {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} (hP_comp : IsCompact P) (hP_ne : P.Nonempty)
    (hP_pos : ∀ Z ∈ P, ∀ j : Fin k, 0 < countPart Z j)
    (B : Matrix (Fin (d + 1)) (Fin k) ℝ) (τ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ Zstar ∈ P, IsMinOn (liftedObjective X) P Zstar ∧
      ((Zstar ∈ branchLeft P B τ β ∧
          IsMinOn (liftedObjective X) (branchLeft P B τ β) Zstar) ∨
        (Zstar ∈ branchRight P B τ β ∧
          IsMinOn (liftedObjective X) (branchRight P B τ β) Zstar)) :=
  exists_branch_min_of_isCompact hP_comp hP_ne
    ((continuousOn_liftedObjective X).mono fun Z hZ ↦ hP_pos Z hZ) B τ hβ

end SpatialBranching

/-! ### Constrained centroid positioning in the convex hull and coordinate bounding box -/

section CentroidPositioning

/-- For any relaxed assignment `Γ ∈ relaxedAssignmentSet n k` and cluster `j`, the optimal centroid
`optimalCentroid X Γ j` is a convex combination of the data points and therefore belongs to
`convexHull ℝ (Set.range (dataPoint X))`. -/
theorem optimalCentroid_mem_convexHull_dataPoints {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin k) ℝ} (hΓ : Γ ∈ relaxedAssignmentSet n k) (j : Fin k) :
    optimalCentroid X Γ j ∈ convexHull ℝ (Set.range (dataPoint X)) := by
  obtain ⟨hIcc, -, hcol1⟩ := mem_relaxedAssignmentSet_iff.mp hΓ
  have hcol_pos : 0 < colSum Γ j := zero_lt_one.trans_le (hcol1 j)
  let w : Fin n → ℝ := fun i ↦ (colSum Γ j)⁻¹ * Γ i j
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i :=
    fun i _ ↦ mul_nonneg (inv_nonneg.mpr hcol_pos.le) (hIcc i j).1
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by
    change ∑ i : Fin n, (colSum Γ j)⁻¹ * Γ i j = 1
    rw [← Finset.mul_sum, ← colSum_def, inv_mul_cancel₀ hcol_pos.ne']
  have hmem := (convex_convexHull ℝ (Set.range (dataPoint X))).sum_mem hw_nonneg hw_sum
    (fun i _ ↦ subset_convexHull ℝ (Set.range (dataPoint X)) ⟨i, rfl⟩)
  have heq : ∑ i : Fin n, w i • dataPoint X i = optimalCentroid X Γ j := by
    simp only [w, mul_smul, ← Finset.smul_sum, ← colWeightedSum_eq_sum_smul, optimalCentroid_def]
  rwa [heq] at hmem

/-- Minimum value $s_r = \min_{1 \le i \le n} X_{r,i}$ of data coordinate `r` (`1 ≤ n`). -/
noncomputable def dataCoordMin {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ X r i)
lemma dataCoordMin_def {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) :
    dataCoordMin hn X r =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ X r i) := rfl

/-- Maximum value $S_r = \max_{1 \le i \le n} X_{r,i}$ of data coordinate `r` (`1 ≤ n`). -/
noncomputable def dataCoordMax {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ X r i)
lemma dataCoordMax_def {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) :
    dataCoordMax hn X r =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ X r i) := rfl

/-- `dataCoordMin hn X r` lower-bounds every data entry `X r i` in row `r`. -/
theorem dataCoordMin_le_entry {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) (i : Fin n) : dataCoordMin hn X r ≤ X r i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- `dataCoordMax hn X r` upper-bounds every data entry `X r i` in row `r`. -/
theorem entry_le_dataCoordMax {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) (i : Fin n) : X r i ≤ dataCoordMax hn X r :=
  Finset.le_sup' (fun i' ↦ X r i') (Finset.mem_univ i)

/-- `dataCoordMin hn X r ≤ dataCoordMax hn X r` for every coordinate `r`. -/
theorem dataCoordMin_le_dataCoordMax {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) : dataCoordMin hn X r ≤ dataCoordMax hn X r :=
  (dataCoordMin_le_entry hn X r ⟨0, hn⟩).trans (entry_le_dataCoordMax hn X r ⟨0, hn⟩)

/-- Every point `u` in the convex hull of the data columns lies coordinatewise in the bounding
interval `[dataCoordMin hn X r, dataCoordMax hn X r]`. -/
theorem ofLp_mem_Icc_of_mem_convexHull_dataPoints {d n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ convexHull ℝ (Set.range (dataPoint X))) (r : Fin d) :
    u.ofLp r ∈ Set.Icc (dataCoordMin hn X r) (dataCoordMax hn X r) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | v.ofLp r ∈ Set.Icc (dataCoordMin hn X r) (dataCoordMax hn X r)}
  have hsub : Set.range (dataPoint X) ⊆ B := by
    rintro _ ⟨i, rfl⟩
    exact ⟨dataCoordMin_le_entry hn X r i, entry_le_dataCoordMax hn X r i⟩
  have hconv : Convex ℝ B := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    exact convex_Icc (dataCoordMin hn X r) (dataCoordMax hn X r) hv₁ hv₂ ha hb hab
  exact convexHull_min hsub hconv hu

/-- Linear lifted bounding-box outer-approximation cuts
$(D z_j) s_r \le (z_j)_r \le (D z_j) S_r$ for all coordinates `r : Fin d` and clusters `j : Fin k`.
-/
def centroidBoxSet {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  {Z | ∀ (r : Fin d) (j : Fin k),
    countPart Z j * dataCoordMin hn X r ≤ Z r.castSucc j ∧
      Z r.castSucc j ≤ countPart Z j * dataCoordMax hn X r}
lemma centroidBoxSet_def {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    centroidBoxSet hn X k =
      {Z | ∀ (r : Fin d) (j : Fin k),
        countPart Z j * dataCoordMin hn X r ≤ Z r.castSucc j ∧
          Z r.castSucc j ≤ countPart Z j * dataCoordMax hn X r} := rfl
@[simp, grind =] lemma mem_centroidBoxSet_iff {d n k : ℕ} {hn : 1 ≤ n}
    {X : Matrix (Fin d) (Fin n) ℝ} {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ centroidBoxSet hn X k ↔
      ∀ (r : Fin d) (j : Fin k),
        countPart Z j * dataCoordMin hn X r ≤ Z r.castSucc j ∧
          Z r.castSucc j ≤ countPart Z j * dataCoordMax hn X r := Iff.rfl

/-- `centroidBoxSet hn X k` is convex. -/
theorem convex_centroidBoxSet {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Convex ℝ (centroidBoxSet hn X k) := by
  intro Z₁ h₁ Z₂ h₂ a b ha hb _ r j
  simp only [countPart_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨hlo₁, hhi₁⟩ := h₁ r j
  obtain ⟨hlo₂, hhi₂⟩ := h₂ r j
  simp only [countPart_apply] at hlo₁ hhi₁ hlo₂ hhi₂
  constructor
  · calc
      (a * Z₁ (Fin.last d) j + b * Z₂ (Fin.last d) j) * dataCoordMin hn X r
          = a * (Z₁ (Fin.last d) j * dataCoordMin hn X r) +
              b * (Z₂ (Fin.last d) j * dataCoordMin hn X r) := by ring
      _ ≤ a * Z₁ r.castSucc j + b * Z₂ r.castSucc j :=
        add_le_add (mul_le_mul_of_nonneg_left hlo₁ ha) (mul_le_mul_of_nonneg_left hlo₂ hb)
  · calc
      a * Z₁ r.castSucc j + b * Z₂ r.castSucc j
          ≤ a * (Z₁ (Fin.last d) j * dataCoordMax hn X r) +
              b * (Z₂ (Fin.last d) j * dataCoordMax hn X r) :=
        add_le_add (mul_le_mul_of_nonneg_left hhi₁ ha) (mul_le_mul_of_nonneg_left hhi₂ hb)
      _ = (a * Z₁ (Fin.last d) j + b * Z₂ (Fin.last d) j) * dataCoordMax hn X r := by ring

/-- Every feasible lifted point `Z ∈ projectedFeasibleSet X k` satisfies the linear centroid
bounding-box cuts `centroidBoxSet hn X k`. -/
theorem projectedFeasibleSet_subset_centroidBoxSet {d n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    projectedFeasibleSet X k ⊆ centroidBoxSet hn X k := by
  rintro _ ⟨Γ, hΓ, rfl⟩ r j
  have hIcc := ofLp_mem_Icc_of_mem_convexHull_dataPoints hn X
    (optimalCentroid_mem_convexHull_dataPoints X hΓ j) r
  have hcol_pos : 0 < colSum Γ j :=
    zero_lt_one.trans_le ((mem_relaxedAssignmentSet_iff.mp hΓ).2.2 j)
  have heval : (optimalCentroid X Γ j).ofLp r = (colSum Γ j)⁻¹ * (X * Γ) r j := rfl
  rw [Set.mem_Icc, heval] at hIcc
  dsimp only
  rw [countPart_liftedData_mul, liftedData_mul_castSucc]
  constructor
  · have h := mul_le_mul_of_nonneg_left hIcc.1 hcol_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcol_pos.ne', one_mul] at h
  · have h := mul_le_mul_of_nonneg_left hIcc.2 hcol_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcol_pos.ne', one_mul] at h

/-- Intersecting `projectedFeasibleSet X k` with `centroidBoxSet hn X k` preserves both the
feasible set and `kMeansOptVal X k`. -/
theorem sInf_centroidBoxSet_inter_eq_kMeansOptVal {d n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    sInf (liftedObjective X '' (projectedFeasibleSet X k ∩ centroidBoxSet hn X k)) =
      kMeansOptVal X k := by
  rw [Set.inter_eq_self_of_subset_left (projectedFeasibleSet_subset_centroidBoxSet hn X k),
    sInf_liftedObjective_projectedFeasibleSet_eq_kMeansOptVal]

end CentroidPositioning

/-! ### Integer cluster-cardinality bounds and rounded extreme-point cuts -/

section IntegerConstraints

/-- For every binary assignment `Γ ∈ assignmentSet n k` and cluster `j`, the cluster cardinality
`(z_j)_{d+1} = countPart (liftedData X * Γ) j` is a natural number `m` satisfying
`1 ≤ m ≤ n - (k - 1)`. -/
theorem exists_nat_clusterCard_bounds_of_mem_assignmentSet {d n k : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : Γ ∈ assignmentSet n k) (j : Fin k) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n - (k - 1) ∧ countPart (liftedData X * Γ) j = (m : ℝ) := by
  classical
  obtain ⟨hbin, hrow, hcol⟩ := mem_assignmentSet_iff.mp hΓ
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ Γ i j = 1)
  have hcol_eq : colSum Γ j = (S.card : ℝ) := calc
    colSum Γ j = ∑ i : Fin n, if Γ i j = 1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rcases hbin i j with h | h <;> simp [h]
    _ = (S.card : ℝ) := by simp [S]
  have hm_ge : 1 ≤ S.card := by
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := hcol_eq ▸ hcol j
    exact_mod_cast h1
  have hsum_all : ∑ j' : Fin k, colSum Γ j' = (n : ℝ) := by
    rw [sum_colSum_eq_sum_rowSum]
    simp [hrow]
  have herase_eq :=
    Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun j' ↦ colSum Γ j') (Finset.mem_univ j)
  have herase_card : ((Finset.univ : Finset (Fin k)).erase j).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have herase_lb : ((k - 1 : ℕ) : ℝ) ≤
      ∑ j' ∈ (Finset.univ : Finset (Fin k)).erase j, colSum Γ j' := by
    calc
      ((k - 1 : ℕ) : ℝ) = ∑ _j' ∈ (Finset.univ : Finset (Fin k)).erase j, (1 : ℝ) := by
        simp [herase_card]
      _ ≤ ∑ j' ∈ (Finset.univ : Finset (Fin k)).erase j, colSum Γ j' :=
        Finset.sum_le_sum fun j' _ ↦ hcol j'
  have hm_add_le : S.card + (k - 1) ≤ n := by
    have hreal : ((S.card + (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      linarith [hcol_eq, herase_eq, hsum_all, herase_lb]
    exact_mod_cast hreal
  exact ⟨S.card, hm_ge, by omega, by rw [countPart_liftedData_mul, hcol_eq]⟩

/-- Integer-rounded cluster-cardinality box cuts
$\lceil \min_i (\bar{z}_{i,j})_{d+1} \rceil \le (z_j)_{d+1} \le
\lfloor \max_i (\bar{z}_{i,j})_{d+1} \rfloor$ derived from the extreme points `Zbar` of a branch
polytope. -/
noncomputable def roundedCountBoxSet {d k : ℕ} {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    (Zbar : ι → Matrix (Fin (d + 1)) (Fin k) ℝ) : Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  {Z | ∀ j : Fin k,
    (⌈Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) (fun i ↦ countPart (Zbar i) j)⌉ : ℝ) ≤
        countPart Z j ∧
      countPart Z j ≤
        (⌊Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) (fun i ↦ countPart (Zbar i) j)⌋ : ℝ)}
lemma roundedCountBoxSet_def {d k : ℕ} {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    (Zbar : ι → Matrix (Fin (d + 1)) (Fin k) ℝ) :
    roundedCountBoxSet hne Zbar =
      {Z | ∀ j : Fin k,
        (⌈Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne)
            (fun i ↦ countPart (Zbar i) j)⌉ : ℝ) ≤ countPart Z j ∧
          countPart Z j ≤
            (⌊Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne)
                (fun i ↦ countPart (Zbar i) j)⌋ : ℝ)} := rfl
@[simp, grind =] lemma mem_roundedCountBoxSet_iff {d k : ℕ} {ι : Type*} [Fintype ι]
    {hne : Nonempty ι} {Zbar : ι → Matrix (Fin (d + 1)) (Fin k) ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ roundedCountBoxSet hne Zbar ↔
      ∀ j : Fin k,
        (⌈Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne)
            (fun i ↦ countPart (Zbar i) j)⌉ : ℝ) ≤ countPart Z j ∧
          countPart Z j ≤
            (⌊Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne)
                (fun i ↦ countPart (Zbar i) j)⌋ : ℝ) := Iff.rfl

/-- Validity of integer-rounded extreme-point cuts: every lifted binary assignment
`liftedData X * Γ` (`Γ ∈ assignmentSet n k`) lying in `convexHull ℝ (Set.range Zbar)` belongs to
`roundedCountBoxSet hne Zbar`. -/
theorem mem_roundedCountBoxSet_of_mem_convexHull_assignment {d n k : ℕ} {ι : Type*} [Fintype ι]
    (hne : Nonempty ι) (X : Matrix (Fin d) (Fin n) ℝ)
    (Zbar : ι → Matrix (Fin (d + 1)) (Fin k) ℝ) {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : Γ ∈ assignmentSet n k)
    (hconv : liftedData X * Γ ∈ convexHull ℝ (Set.range Zbar)) :
    liftedData X * Γ ∈ roundedCountBoxSet hne Zbar := by
  intro j
  let huniv := Finset.univ_nonempty_iff.mpr hne
  let lo := Finset.univ.inf' huniv (fun i ↦ countPart (Zbar i) j)
  let hi := Finset.univ.sup' huniv (fun i ↦ countPart (Zbar i) j)
  let B : Set (Matrix (Fin (d + 1)) (Fin k) ℝ) := {W | countPart W j ∈ Set.Icc lo hi}
  have hsub : Set.range Zbar ⊆ B := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Finset.inf'_le _ (Finset.mem_univ i),
      Finset.le_sup' (fun i' ↦ countPart (Zbar i') j) (Finset.mem_univ i)⟩
  have hB_conv : Convex ℝ B := by
    intro W₁ h₁ W₂ h₂ a b ha hb hab
    have hlin : countPart (a • W₁ + b • W₂) j = a * countPart W₁ j + b * countPart W₂ j := by
      simp
    rw [Set.mem_ofPred_eq, hlin]
    exact convex_Icc lo hi h₁ h₂ ha hb hab
  have hbounds : lo ≤ countPart (liftedData X * Γ) j ∧ countPart (liftedData X * Γ) j ≤ hi :=
    convexHull_min hsub hB_conv hconv
  obtain ⟨m, -, -, hm_eq⟩ := exists_nat_clusterCard_bounds_of_mem_assignmentSet X hΓ j
  have hcast : (m : ℝ) = ((m : ℤ) : ℝ) := by norm_cast
  rw [hm_eq, hcast] at hbounds ⊢
  exact ⟨by exact_mod_cast Int.ceil_le.mpr hbounds.1,
    by exact_mod_cast Int.le_floor.mpr hbounds.2⟩

end IntegerConstraints

/-! ### MINLP reformulation, convex-hull bound validity, and omitted-marginal counterexample -/

section MinlpReformulation

/-- Maximum squared pairwise Euclidean distance $\max_{1 \le p, q \le n} \Vert x_p - x_q\Vert^2$
among the columns of `X` (`1 ≤ n`). -/
noncomputable def maxPairwiseDistSq {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩)
    (fun p : Fin n × Fin n ↦ ‖dataPoint X p.1 - dataPoint X p.2‖ ^ 2)
lemma maxPairwiseDistSq_def {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) :
    maxPairwiseDistSq hn X =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩)
        (fun p : Fin n × Fin n ↦ ‖dataPoint X p.1 - dataPoint X p.2‖ ^ 2) := rfl

/-- `maxPairwiseDistSq hn X` upper-bounds `‖dataPoint X i - dataPoint X l‖ ^ 2` for all `i, l`. -/
theorem norm_dataPoint_sub_sq_le_maxPairwiseDistSq {d n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) (i l : Fin n) :
    ‖dataPoint X i - dataPoint X l‖ ^ 2 ≤ maxPairwiseDistSq hn X :=
  Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖dataPoint X p.1 - dataPoint X p.2‖ ^ 2)
    (Finset.mem_univ (i, l))

/-- `maxPairwiseDistSq hn X` is always nonnegative. -/
theorem maxPairwiseDistSq_nonneg {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ maxPairwiseDistSq hn X :=
  (sq_nonneg _).trans (norm_dataPoint_sub_sq_le_maxPairwiseDistSq hn X ⟨0, hn⟩ ⟨0, hn⟩)

/-- For every `u ∈ convexHull ℝ (Set.range (dataPoint X))` and data index `i`, convexity of
`v ↦ ‖dataPoint X i - v‖ ^ 2` implies `‖dataPoint X i - u‖ ^ 2 ≤ maxPairwiseDistSq hn X`. -/
theorem norm_dataPoint_sub_sq_le_maxPairwiseDistSq_of_mem_convexHull {d n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ convexHull ℝ (Set.range (dataPoint X))) :
    ‖dataPoint X i - u‖ ^ 2 ≤ maxPairwiseDistSq hn X := by
  let M := maxPairwiseDistSq hn X
  let B : Set (EuclideanSpace ℝ (Fin d)) := {v | ‖dataPoint X i - v‖ ^ 2 ≤ M}
  have hsub : Set.range (dataPoint X) ⊆ B := by
    rintro _ ⟨l, rfl⟩
    exact norm_dataPoint_sub_sq_le_maxPairwiseDistSq hn X i l
  have hconv : Convex ℝ B := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change ‖dataPoint X i - (a • v₁ + b • v₂)‖ ^ 2 ≤ M
    have hlin : dataPoint X i - (a • v₁ + b • v₂) =
        a • (dataPoint X i - v₁) + b • (dataPoint X i - v₂) := by
      calc
        dataPoint X i - (a • v₁ + b • v₂)
            = (a + b) • dataPoint X i - (a • v₁ + b • v₂) := by rw [hab, one_smul]
        _ = a • (dataPoint X i - v₁) + b • (dataPoint X i - v₂) := by
          rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖a • (dataPoint X i - v₁) + b • (dataPoint X i - v₂)‖ ≤
        a * ‖dataPoint X i - v₁‖ + b * ‖dataPoint X i - v₂‖ := by
      calc
        ‖a • (dataPoint X i - v₁) + b • (dataPoint X i - v₂)‖
            ≤ ‖a • (dataPoint X i - v₁)‖ + ‖b • (dataPoint X i - v₂)‖ := norm_add_le _ _
        _ = a * ‖dataPoint X i - v₁‖ + b * ‖dataPoint X i - v₂‖ := by
          rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
    have hsq1 : ‖a • (dataPoint X i - v₁) + b • (dataPoint X i - v₂)‖ ^ 2 ≤
        (a * ‖dataPoint X i - v₁‖ + b * ‖dataPoint X i - v₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖dataPoint X i - v₁‖ + b * ‖dataPoint X i - v₂‖) ^ 2 ≤
        a * ‖dataPoint X i - v₁‖ ^ 2 + b * ‖dataPoint X i - v₂‖ ^ 2 := by
      have hdiff :
          (a + b) * (a * ‖dataPoint X i - v₁‖ ^ 2 + b * ‖dataPoint X i - v₂‖ ^ 2) -
            (a * ‖dataPoint X i - v₁‖ + b * ‖dataPoint X i - v₂‖) ^ 2 =
          a * b * (‖dataPoint X i - v₁‖ - ‖dataPoint X i - v₂‖) ^ 2 := by ring
      have hnonneg : 0 ≤ a * b * (‖dataPoint X i - v₁‖ - ‖dataPoint X i - v₂‖) ^ 2 := by
        positivity
      rw [hab, one_mul] at hdiff
      linarith
    rw [hlin]
    calc
      ‖a • (dataPoint X i - v₁) + b • (dataPoint X i - v₂)‖ ^ 2
          ≤ a * ‖dataPoint X i - v₁‖ ^ 2 + b * ‖dataPoint X i - v₂‖ ^ 2 := hsq1.trans hsq2
      _ ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left hv₁ ha) (mul_le_mul_of_nonneg_left hv₂ hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  exact convexHull_min hsub hconv hu

/-- Combined geometric bound for any point `u ∈ convexHull ℝ (Set.range (dataPoint X))`: both the
coordinate bounding-box bounds and the `maxPairwiseDistSq` distance upper bound hold. -/
theorem convexHull_dataPoints_bounds {d n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ convexHull ℝ (Set.range (dataPoint X))) :
    (∀ r : Fin d, u.ofLp r ∈ Set.Icc (dataCoordMin hn X r) (dataCoordMax hn X r)) ∧
      (∀ i : Fin n, ‖dataPoint X i - u‖ ^ 2 ≤ maxPairwiseDistSq hn X) :=
  ⟨ofLp_mem_Icc_of_mem_convexHull_dataPoints hn X hu,
    fun i ↦ norm_dataPoint_sub_sq_le_maxPairwiseDistSq_of_mem_convexHull hn X i hu⟩

/-- Verbatim feasibility predicate of the displayed MINLP formulation, constraining
$\Gamma \in \{0, 1\}^{n \times k}$ without the assignment marginal constraints. -/
def IsMinlpDisplayFeasible {d n k : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ α : Matrix (Fin n) (Fin k) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i j, ‖dataPoint X i - y j‖ ^ 2 ≤ α i j) ∧
  (∀ i j, Γ i j = 0 ∨ Γ i j = 1) ∧
  (∀ i j, α i j ∈ Set.Icc 0 (maxPairwiseDistSq hn X)) ∧
  (∀ (j : Fin k) (r : Fin d), (y j).ofLp r ∈ Set.Icc (dataCoordMin hn X r) (dataCoordMax hn X r))
lemma isMinlpDisplayFeasible_def {d n k : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ α : Matrix (Fin n) (Fin k) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsMinlpDisplayFeasible hn X Γ α y ↔
      (∀ i j, ‖dataPoint X i - y j‖ ^ 2 ≤ α i j) ∧
      (∀ i j, Γ i j = 0 ∨ Γ i j = 1) ∧
      (∀ i j, α i j ∈ Set.Icc 0 (maxPairwiseDistSq hn X)) ∧
      (∀ (j : Fin k) (r : Fin d),
        (y j).ofLp r ∈ Set.Icc (dataCoordMin hn X r) (dataCoordMax hn X r)) := Iff.rfl

/-- Repaired MINLP feasibility predicate incorporating the binary assignment constraint
`Γ ∈ assignmentSet n k` alongside the distance epigraph, `α` box, and centroid box bounds. -/
def IsMinlpFeasible {d n k : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ α : Matrix (Fin n) (Fin k) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i j, ‖dataPoint X i - y j‖ ^ 2 ≤ α i j) ∧
  Γ ∈ assignmentSet n k ∧
  (∀ i j, α i j ∈ Set.Icc 0 (maxPairwiseDistSq hn X)) ∧
  (∀ (j : Fin k) (r : Fin d), (y j).ofLp r ∈ Set.Icc (dataCoordMin hn X r) (dataCoordMax hn X r))
lemma isMinlpFeasible_def {d n k : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ α : Matrix (Fin n) (Fin k) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsMinlpFeasible hn X Γ α y ↔
      (∀ i j, ‖dataPoint X i - y j‖ ^ 2 ≤ α i j) ∧
      Γ ∈ assignmentSet n k ∧
      (∀ i j, α i j ∈ Set.Icc 0 (maxPairwiseDistSq hn X)) ∧
      (∀ (j : Fin k) (r : Fin d),
        (y j).ofLp r ∈ Set.Icc (dataCoordMin hn X r) (dataCoordMax hn X r)) := Iff.rfl

/-- Every repaired-MINLP feasible tuple `(Γ, α, y)` satisfies `IsMinlpDisplayFeasible`. -/
theorem IsMinlpFeasible.toDisplay {d n k : ℕ} {hn : 1 ≤ n} {X : Matrix (Fin d) (Fin n) ℝ}
    {Γ α : Matrix (Fin n) (Fin k) ℝ} {y : Fin k → EuclideanSpace ℝ (Fin d)}
    (h : IsMinlpFeasible hn X Γ α y) : IsMinlpDisplayFeasible hn X Γ α y :=
  ⟨h.1, h.2.1.1, h.2.2.1, h.2.2.2⟩

/-- Exactness and attainment of the repaired MINLP formulation: for `1 ≤ k ≤ n`, `frobInner α Γ`
attains its minimum over `IsMinlpFeasible (hk.trans hkn) X Γ α y` at an optimal binary assignment
with minimum value equal to `kMeansOptVal X k`. -/
theorem exists_minlp_min_eq_kMeansOptVal {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ∃ (Γstar αstar : Matrix (Fin n) (Fin k) ℝ) (ystar : Fin k → EuclideanSpace ℝ (Fin d)),
      IsMinlpFeasible (hk.trans hkn) X Γstar αstar ystar ∧
      frobInner αstar Γstar = kMeansOptVal X k ∧
      ∀ (Γ α : Matrix (Fin n) (Fin k) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)),
        IsMinlpFeasible (hk.trans hkn) X Γ α y → frobInner αstar Γstar ≤ frobInner α Γ := by
  let hn : 1 ≤ n := hk.trans hkn
  obtain ⟨Γstar, hΓstar, -, -, hjoint_min, -, -, hopt⟩ :=
    exists_binary_min_kMeans_and_relaxed hk hkn X
  let ystar : Fin k → EuclideanSpace ℝ (Fin d) := optimalCentroid X Γstar
  let αstar : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ ‖dataPoint X i - ystar j‖ ^ 2
  have hΓstar_rel := assignmentSet_subset_relaxed hΓstar
  have hy_hull : ∀ j : Fin k, ystar j ∈ convexHull ℝ (Set.range (dataPoint X)) :=
    fun j ↦ optimalCentroid_mem_convexHull_dataPoints X hΓstar_rel j
  have hfeas : IsMinlpFeasible hn X Γstar αstar ystar :=
    ⟨fun i j ↦ le_rfl, hΓstar,
      fun i j ↦ ⟨sq_nonneg _, (convexHull_dataPoints_bounds hn X (hy_hull j)).2 i⟩,
      fun j r ↦ (convexHull_dataPoints_bounds hn X (hy_hull j)).1 r⟩
  have hval : frobInner αstar Γstar = kMeansOptVal X k := by
    change kMeansJointObj X ystar Γstar = kMeansOptVal X k
    obtain ⟨-, hrow_star, hcol1_star⟩ := mem_relaxedAssignmentSet_iff.mp hΓstar_rel
    rw [kMeansJointObj_optimalCentroid_eq_concaveAssignObj X hrow_star
      (fun j ↦ zero_lt_one.trans_le (hcol1_star j)), hopt]
  refine ⟨Γstar, αstar, ystar, hfeas, hval, fun Γ α y h ↦ ?_⟩
  have hΓ_nonneg : ∀ i j, 0 ≤ Γ i j := fun i j ↦ (assignmentSet_subset_relaxed h.2.1).1 i j |>.1
  have hle_frob : kMeansJointObj X y Γ ≤ frobInner α Γ :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (h.1 i j) (hΓ_nonneg i j)
  have hjoint_eq : kMeansJointObj X ystar Γstar = frobInner αstar Γstar := rfl
  exact (hjoint_eq ▸ hjoint_min y Γ h.2.1).trans hle_frob

/-- The optimal value of the repaired MINLP problem equals `kMeansOptVal X k` (`1 ≤ k ≤ n`). -/
theorem sInf_minlp_eq_kMeansOptVal {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    sInf {v : ℝ | ∃ (Γ α : Matrix (Fin n) (Fin k) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)),
      IsMinlpFeasible (hk.trans hkn) X Γ α y ∧ v = frobInner α Γ} =
      kMeansOptVal X k := by
  obtain ⟨Γstar, αstar, ystar, hfeas, hval, hmin⟩ := exists_minlp_min_eq_kMeansOptVal hk hkn X
  refine IsLeast.csInf_eq ⟨⟨Γstar, αstar, ystar, hfeas, hval.symm⟩, ?_⟩
  rintro _ ⟨Γ, α, y, h, rfl⟩
  exact hval ▸ hmin Γ α y h

/-- Three distinct 1D data points $0, 1, 3$ used for non-vacuity and the MINLP erratum witness. -/
private def exData : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3

private lemma exData_injective : Function.Injective (dataPoint exData) := by
  intro i₁ i₂ heq
  have h0 : (dataPoint exData i₁).ofLp 0 = (dataPoint exData i₂).ofLp 0 :=
    congrArg (fun v ↦ v.ofLp 0) heq
  fin_cases i₁ <;> fin_cases i₂ <;> simp [exData] at h0 ⊢

private lemma exData_kMeansOptVal : kMeansOptVal exData 2 = 1 / 2 := by
  have hk : 1 ≤ 2 := by decide
  have hkn : 2 ≤ 3 := by decide
  let Γ₀ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0
  have hΓ₀_mem : Γ₀ ∈ assignmentSet 3 2 := by
    refine mem_assignmentSet_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Γ₀]
    · fin_cases i <;> simp [Γ₀, rowSum_def, Fin.sum_univ_two]
    · fin_cases j <;> simp [Γ₀, colSum_def, Fin.sum_univ_three]
  have hΓ₀_val : concaveAssignObj exData Γ₀ = 1 / 2 := by
    rw [concaveAssignObj_def, dataNormSqSum_eq_sum_sq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
    have hw0 : ‖colWeightedSum exData Γ₀ 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Matrix.mul_apply, Fin.sum_univ_three, exData, Γ₀]
    have hw1 : ‖colWeightedSum exData Γ₀ 1‖ ^ 2 = 9 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Matrix.mul_apply, Fin.sum_univ_three, exData, Γ₀]
      norm_num
    have hc0 : colSum Γ₀ 0 = 2 := by simp [colSum_def, Fin.sum_univ_three, Γ₀]; norm_num
    have hc1 : colSum Γ₀ 1 = 1 := by simp [colSum_def, Fin.sum_univ_three, Γ₀]
    rw [hw0, hw1, hc0, hc1]
    norm_num [exData]
  obtain ⟨Γstar, hΓstar, hmin_rel, -, -, hmin_cent, hcent_eq, hopt⟩ :=
    exists_binary_min_kMeans_and_relaxed hk hkn exData
  have hub : kMeansOptVal exData 2 ≤ 1 / 2 := by
    rw [← hopt, ← hΓ₀_val]
    exact hmin_rel (assignmentSet_subset_relaxed hΓ₀_mem)
  have hlb_cent : ∀ y : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (1 / 2 : ℝ) ≤ kMeansCentroidObj hk exData y := by
    intro y
    let hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_inf' hne (fun j ↦ ‖dataPoint exData 0 - y j‖ ^ 2)
    obtain ⟨j₁, -, hj₁⟩ :=
      Finset.exists_mem_eq_inf' hne (fun j ↦ ‖dataPoint exData 1 - y j‖ ^ 2)
    obtain ⟨j₂, -, hj₂⟩ :=
      Finset.exists_mem_eq_inf' hne (fun j ↦ ‖dataPoint exData 2 - y j‖ ^ 2)
    have hsum : kMeansCentroidObj hk exData y =
        ‖dataPoint exData 0 - y j₀‖ ^ 2 + ‖dataPoint exData 1 - y j₁‖ ^ 2 +
          ‖dataPoint exData 2 - y j₂‖ ^ 2 := by
      rw [kMeansCentroidObj_def, Fin.sum_univ_three, ← hj₀, ← hj₁, ← hj₂]
    have hnorm (i : Fin 3) (j : Fin 2) :
        ‖dataPoint exData i - y j‖ ^ 2 = (exData 0 i - (y j).ofLp 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
    rw [hsum, hnorm, hnorm, hnorm]
    have hx0 : exData 0 0 = 0 := rfl
    have hx1 : exData 0 1 = 1 := rfl
    have hx2 : exData 0 2 = 3 := rfl
    rw [hx0, hx1, hx2]
    fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg ((y 0).ofLp 0 - 1 / 2), sq_nonneg ((y 1).ofLp 0 - 1 / 2),
        sq_nonneg ((y 0).ofLp 0 - 3 / 2), sq_nonneg ((y 1).ofLp 0 - 3 / 2),
        sq_nonneg ((y 0).ofLp 0 - 2), sq_nonneg ((y 1).ofLp 0 - 2)]
  have hlb : (1 / 2 : ℝ) ≤ kMeansOptVal exData 2 := by
    rw [← hopt, ← hcent_eq]
    exact hlb_cent (optimalCentroid exData Γstar)
  exact le_antisymm hub hlb

/-- Counterexample for the omitted assignment constraint in the displayed MINLP formulation: on a
dataset `X : Matrix (Fin 1) (Fin 3) ℝ` of three pairwise distinct points (`0, 1, 3`) with `k = 2`
clusters, `kMeansOptVal X 2 = 1 / 2 > 0`, whereas `IsMinlpDisplayFeasible` admits `Γ = 0` with
objective `frobInner α 0 = 0` and minimum value `0 < kMeansOptVal X 2`. -/
theorem erratum_minlp_omitted_assignment_counterexample :
    ∃ (X : Matrix (Fin 1) (Fin 3) ℝ) (α : Matrix (Fin 3) (Fin 2) ℝ)
      (y : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      Function.Injective (dataPoint X) ∧
      kMeansOptVal X 2 = 1 / 2 ∧
      0 < kMeansOptVal X 2 ∧
      IsMinlpDisplayFeasible (by decide : 1 ≤ 3) X 0 α y ∧
      frobInner α 0 = 0 ∧
      sInf {v : ℝ | ∃ (Γ' α' : Matrix (Fin 3) (Fin 2) ℝ) (y' : Fin 2 → EuclideanSpace ℝ (Fin 1)),
        IsMinlpDisplayFeasible (by decide : 1 ≤ 3) X Γ' α' y' ∧ v = frobInner α' Γ'} = 0 ∧
      sInf {v : ℝ | ∃ (Γ' α' : Matrix (Fin 3) (Fin 2) ℝ) (y' : Fin 2 → EuclideanSpace ℝ (Fin 1)),
        IsMinlpDisplayFeasible (by decide : 1 ≤ 3) X Γ' α' y' ∧ v = frobInner α' Γ'} <
        kMeansOptVal X 2 := by
  let hn : 1 ≤ 3 := by decide
  let y₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ dataPoint exData 0
  let α₀ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i _ ↦ ‖dataPoint exData i - dataPoint exData 0‖ ^ 2
  have hdisp : IsMinlpDisplayFeasible hn exData 0 α₀ y₀ :=
    ⟨fun i j ↦ le_rfl, fun _ _ ↦ Or.inl rfl,
      fun i _ ↦ ⟨sq_nonneg _, norm_dataPoint_sub_sq_le_maxPairwiseDistSq hn exData i 0⟩,
      fun _ r ↦ ⟨dataCoordMin_le_entry hn exData r 0, entry_le_dataCoordMax hn exData r 0⟩⟩
  have hsInf_zero :
      sInf {v : ℝ | ∃ (Γ' α' : Matrix (Fin 3) (Fin 2) ℝ) (y' : Fin 2 → EuclideanSpace ℝ (Fin 1)),
        IsMinlpDisplayFeasible hn exData Γ' α' y' ∧ v = frobInner α' Γ'} = 0 := by
    refine IsLeast.csInf_eq ⟨⟨0, α₀, y₀, hdisp, (frobInner_zero_right α₀).symm⟩, ?_⟩
    rintro _ ⟨Γ', α', y', h', rfl⟩
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (h'.2.2.1 i j).1 ?_
    rcases h'.2.1 i j with h0 | h1 <;> linarith
  have hpos : 0 < kMeansOptVal exData 2 := by rw [exData_kMeansOptVal]; norm_num
  exact ⟨exData, α₀, y₀, exData_injective, exData_kMeansOptVal, hpos, hdisp,
    frobInner_zero_right α₀, hsInf_zero, hsInf_zero ▸ hpos⟩

/-- Joint intended-domain non-vacuity witness on three distinct points in `ℝ¹` (`d = 1, n = 3,
k = 2`): an optimal binary assignment simultaneously satisfies the marginal affine flat, adjacent
symmetry-breaking, centroid bounding-box, and integer cardinality cuts alongside repaired MINLP
optimality with optimal value `1 / 2`. -/
theorem exists_acceleratingCuts_and_minlp_witness :
    ∃ (X : Matrix (Fin 1) (Fin 3) ℝ) (Γstar αstar : Matrix (Fin 3) (Fin 2) ℝ)
      (ystar : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      Function.Injective (dataPoint X) ∧
      Γstar ∈ assignmentSet 3 2 ∧
      liftedData X * Γstar ∈ projectedFeasibleSet X 2 ∧
      liftedData X * Γstar ∈ marginalAffineFlat X 2 ∧
      liftedData X * Γstar ∈ adjacentSymmetryBrokenSet (1 : Fin 2 → ℝ) ∧
      liftedData X * Γstar ∈ centroidBoxSet (by decide : 1 ≤ 3) X 2 ∧
      IsMinlpFeasible (by decide : 1 ≤ 3) X Γstar αstar ystar ∧
      liftedObjective X (liftedData X * Γstar) = 1 / 2 ∧
      frobInner αstar Γstar = 1 / 2 := by
  have hk : 1 ≤ 2 := by decide
  have hkn : 2 ≤ 3 := by decide
  have hn : 1 ≤ 3 := by decide
  obtain ⟨Γstar, hΓstar, hsym, -, -, -, hopt⟩ :=
    exists_binary_min_symmetryBroken hk hkn exData 1
  have hΓstar_rel := assignmentSet_subset_relaxed hΓstar
  have hZ : liftedData exData * Γstar ∈ projectedFeasibleSet exData 2 :=
    ⟨Γstar, hΓstar_rel, rfl⟩
  let ystar : Fin 2 → EuclideanSpace ℝ (Fin 1) := optimalCentroid exData Γstar
  let αstar : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ ‖dataPoint exData i - ystar j‖ ^ 2
  have hy_hull : ∀ j : Fin 2, ystar j ∈ convexHull ℝ (Set.range (dataPoint exData)) :=
    fun j ↦ optimalCentroid_mem_convexHull_dataPoints exData hΓstar_rel j
  have hfeas : IsMinlpFeasible hn exData Γstar αstar ystar :=
    ⟨fun _ _ ↦ le_rfl, hΓstar,
      fun i j ↦ ⟨sq_nonneg _, (convexHull_dataPoints_bounds hn exData (hy_hull j)).2 i⟩,
      fun j r ↦ (convexHull_dataPoints_bounds hn exData (hy_hull j)).1 r⟩
  have hfrob : frobInner αstar Γstar = 1 / 2 := by
    change kMeansJointObj exData ystar Γstar = 1 / 2
    obtain ⟨-, hrow_star, hcol1_star⟩ := mem_relaxedAssignmentSet_iff.mp hΓstar_rel
    rw [kMeansJointObj_optimalCentroid_eq_concaveAssignObj exData hrow_star
      (fun j ↦ zero_lt_one.trans_le (hcol1_star j)), hopt, exData_kMeansOptVal]
  refine ⟨exData, Γstar, αstar, ystar, exData_injective, hΓstar, hZ,
    projectedFeasibleSet_subset_marginalAffineFlat exData 2 hZ,
    (adjacentSymmetryBrokenSet_eq_symmetryBrokenSet (k := 2) (1 : Fin 2 → ℝ)).symm ▸ hsym,
    projectedFeasibleSet_subset_centroidBoxSet hn exData 2 hZ, hfeas, ?_, hfrob⟩
  rw [liftedObjective_mul_eq, hopt, exData_kMeansOptVal]

end MinlpReformulation

end Papers.arxiv_2402_13595
