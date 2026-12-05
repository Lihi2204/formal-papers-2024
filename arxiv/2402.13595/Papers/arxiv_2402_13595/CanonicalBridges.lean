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

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2402_13595.CuttingPlane
public import Papers.arxiv_2402_13595.SensitivityAndLeastSquares
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Ring

/-!
# Canonical Carrier Bridges for the Low-Dimensional Cutting-Plane k-Means Formalization

This module bridges the definitions and theorems of `Papers.arxiv_2402_13595` directly to the
repository's canonical upstream carriers:

1. **Frobenius inner product and norm** (`TauCeti.Analysis.Matrix.Frobenius`): identifies
   `frobInner`, `frobNorm`, and `frobInnerCLM` with the canonical `Matrix.Norms.Frobenius`
   inner-product space `⟪A, B⟫`, trace pairing `(Aᵀ * B).trace`, matrix norm `‖A‖`, and
   `innerSL ℝ`, lifting the Fréchet derivative (via `toEuclideanMat`), Bregman identity, gradient
   cuts, least-squares projection characterization, and projection-distance convergence onto those
   canonical symbols.
2. **Cluster partitions, centroids, and WCSS** (`PaperLib.Statistics.Clustering.KMeans`):
   constructs explicit round-trip maps (`labelToAssignMat`, `assignClusters`,
   `partitionToAssignMat`) between assignment matrices (`assignmentSet n k`) and finite cluster
   partitions (`ProbabilityTheory.IsClusterPartition`), identifies `optimalCentroid` with
   `Finset.centroid ℝ (dataPoint X)`, equates `kMeansJointObj` and `concaveAssignObj` with
   `ProbabilityTheory.partitionWCSS`, proves equality of `kMeansOptVal X k` and the WCSS infimum,
   and lifts Algorithm 1's finite eventual optimality (`eventually_algBestAssign_optimal`) to
   global `partitionWCSS` optimality.

All results are proved under standard Lean axioms.

## Main declarations

- Frobenius carrier bridges: `Papers.arxiv_2402_13595.frobInner_eq_inner`,
  `Papers.arxiv_2402_13595.inner_eq_trace_transpose_mul`,
  `Papers.arxiv_2402_13595.frobNorm_eq_norm`,
  `Papers.arxiv_2402_13595.toEuclideanMatIsometry`,
  `Papers.arxiv_2402_13595.frobInnerCLM_apply_eq_innerSL`,
  `Papers.arxiv_2402_13595.hasFDerivAt_liftedObjective_euclidean_innerSL`,
  `Papers.arxiv_2402_13595.liftedObjective_bregman_inner_eq`,
  `Papers.arxiv_2402_13595.liftedObjective_le_add_inner_localGradient`,
  `Papers.arxiv_2402_13595.satisfiesGradientCut_iff_inner`,
  `Papers.arxiv_2402_13595.isLeastSquaresProj_iff_norm_sq_le`,
  `Papers.arxiv_2402_13595.isLeastSquaresProj_iff_inner_le_zero`,
  `Papers.arxiv_2402_13595.satisfiesLeastSquaresCut_iff_inner`,
  `Papers.arxiv_2402_13595.tendsto_leastSquares_projDist_norm_zero`
- Clustering and WCSS bridges: `Papers.arxiv_2402_13595.labelToAssignMat`,
  `Papers.arxiv_2402_13595.assignClusters`,
  `Papers.arxiv_2402_13595.partitionToAssignMat`,
  `Papers.arxiv_2402_13595.isClusterPartition_assignClusters`,
  `Papers.arxiv_2402_13595.existsUnique_label_eq_labelToAssignMat`,
  `Papers.arxiv_2402_13595.optimalCentroid_labelToAssignMat`,
  `Papers.arxiv_2402_13595.optimalCentroid_eq_centroid_assignClusters`,
  `Papers.arxiv_2402_13595.kMeansJointObj_labelToAssignMat_eq_partitionWCSS`,
  `Papers.arxiv_2402_13595.concaveAssignObj_labelToAssignMat_eq_partitionWCSS`,
  `Papers.arxiv_2402_13595.kMeansJointObj_eq_partitionWCSS_assignClusters`,
  `Papers.arxiv_2402_13595.concaveAssignObj_eq_partitionWCSS_assignClusters`,
  `Papers.arxiv_2402_13595.partitionToAssignMat_mem_assignmentSet_iff`,
  `Papers.arxiv_2402_13595.kMeansOptVal_eq_sInf_partitionWCSS`,
  `Papers.arxiv_2402_13595.kMeansOptVal_eq_sInf_partitionWCSS_centroid`,
  `Papers.arxiv_2402_13595.eventually_algBestAssign_partitionWCSS_optimal`

## Source correspondence

Bridges the paper's Euclidean/Frobenius matrix inner-product notation and Section 1.1 / Section 2.1
$k$-means clustering objective (`k-means.tex`, `arXiv:2402.13595v1`)
with `TauCeti.Analysis.Matrix.Frobenius` and `PaperLib.Statistics.Clustering.KMeans`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13595

open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Bridges to `TauCeti.Analysis.Matrix.Frobenius` -/

section FrobeniusBridges

/-- `frobInner A B` coincides with the canonical `Matrix.Norms.Frobenius` real inner product
`⟪A, B⟫`. -/
theorem frobInner_eq_inner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = ⟪A, B⟫ :=
  (Matrix.frobenius_real_inner_eq_sum_mul A B).symm

/-- Over `ℝ`, the `Matrix.Norms.Frobenius` inner product `⟪A, B⟫` equals `(Aᵀ * B).trace`. -/
theorem inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

/-- `frobNorm A` coincides with the canonical `Matrix.Norms.Frobenius` norm `‖A‖`. -/
theorem frobNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = ‖A‖ :=
  (norm_matrix_eq_frobNorm A).symm

/-- `toEuclideanMat` is an `Isometry` from `Matrix m n ℝ` (with the Frobenius norm) into
`EuclideanSpace ℝ (m × n)`. -/
theorem toEuclideanMatIsometry {m n : Type*} [Fintype m] [Fintype n] :
    Isometry (toEuclideanMat (m := m) (n := n)) :=
  Isometry.of_dist_eq fun A₁ A₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_toEuclideanMat, norm_matrix_eq_frobNorm]

/-- Pointwise, `frobInnerCLM M H` coincides with the canonical inner-product continuous linear
functional `innerSL ℝ M H` on `Matrix m n ℝ` equipped with `Matrix.Norms.Frobenius`. -/
theorem frobInnerCLM_apply_eq_innerSL {m n : Type*} [Fintype m] [Fintype n]
    (M H : Matrix m n ℝ) :
    frobInnerCLM M H = innerSL ℝ M H := by
  rw [frobInnerCLM_apply, frobInner_eq_inner, innerSL_apply_apply]

/-- Fréchet derivative of `liftedObjective X ∘ toEuclideanMat.symm` on `EuclideanSpace` expressed
directly via the canonical `innerSL ℝ (toEuclideanMat (localGradient Z))`. -/
theorem hasFDerivAt_liftedObjective_euclidean_innerSL {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : ∀ j : Fin k, 0 < countPart Z j) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (d + 1) × Fin k) ↦
        liftedObjective X (toEuclideanMat.symm v))
      (innerSL ℝ (toEuclideanMat (localGradient Z))) (toEuclideanMat Z) := by
  let invCLM : EuclideanSpace ℝ (Fin (d + 1) × Fin k) →L[ℝ] Matrix (Fin (d + 1)) (Fin k) ℝ :=
    { toLinearMap := toEuclideanMat.symm.toLinearMap
      cont := continuous_matrix fun r j ↦ by
        simpa [toEuclideanMat_symm_apply] using
          PiLp.continuous_apply 2 (fun _ : Fin (d + 1) × Fin k ↦ ℝ) (r, j) }
  have hZ' : invCLM (toEuclideanMat Z) = Z := toEuclideanMat.left_inv Z
  have hderivZ : HasFDerivAt (liftedObjective X) (frobInnerCLM (localGradient Z))
      (invCLM (toEuclideanMat Z)) := hZ'.symm ▸ hasFDerivAt_liftedObjective X hZ
  have hcomp := HasFDerivAt.comp (toEuclideanMat Z) hderivZ
    (invCLM.hasFDerivAt (x := toEuclideanMat Z))
  have heq : (frobInnerCLM (localGradient Z)).comp invCLM =
      innerSL ℝ (toEuclideanMat (localGradient Z)) := by
    ext v
    change frobInner (localGradient Z) (toEuclideanMat.symm v) =
      ⟪toEuclideanMat (localGradient Z), v⟫
    rw [← inner_toEuclideanMat, toEuclideanMat.apply_symm_apply]
  exact heq ▸ hcomp

/-- Bregman divergence identity for `liftedObjective` stated in terms of `⟪·, ·⟫`. -/
theorem liftedObjective_bregman_inner_eq {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z Z' : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hZ : ∀ j : Fin k, 0 < countPart Z j) (hZ' : ∀ j : Fin k, 0 < countPart Z' j) :
    liftedObjective X Z + ⟪localGradient Z, Z' - Z⟫ - liftedObjective X Z' =
      ∑ j : Fin k, countPart Z' j *
        ‖(countPart Z' j)⁻¹ • coordPart Z' j - (countPart Z j)⁻¹ • coordPart Z j‖ ^ 2 := by
  rw [← frobInner_eq_inner]
  exact liftedObjective_bregman_eq X hZ hZ'

/-- Global first-order concave overestimator inequality stated in terms of `⟪·, ·⟫`. -/
theorem liftedObjective_le_add_inner_localGradient {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z Z' : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hZ : ∀ j : Fin k, 0 < countPart Z j) (hZ' : ∀ j : Fin k, 0 < countPart Z' j) :
    liftedObjective X Z' ≤ liftedObjective X Z + ⟪localGradient Z, Z' - Z⟫ := by
  rw [← frobInner_eq_inner]
  exact liftedObjective_le_add_frobInner_localGradient X hZ hZ'

/-- `SatisfiesGradientCut` restated using the canonical `Matrix.Norms.Frobenius` inner product. -/
theorem satisfiesGradientCut_iff_inner {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ) (Γ_N : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    SatisfiesGradientCut X Z_N Γ_N Z ↔
      0 ≤ ⟪localGradient Z_N, Z - liftedData X * Γ_N⟫ := by
  rw [satisfiesGradientCut_def, frobInner_eq_inner]

/-- Norm-squared restatement of `IsLeastSquaresProj` using the canonical Frobenius norm `‖·‖`. -/
theorem isLeastSquaresProj_iff_norm_sq_le {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    IsLeastSquaresProj X ZN Zhat ↔ Zhat ∈ projectedFeasibleSet X k ∧
      ∀ Z ∈ projectedFeasibleSet X k, ‖Zhat - ZN‖ ^ 2 ≤ ‖Z - ZN‖ ^ 2 := by
  simp only [isLeastSquaresProj_iff, ← frobNorm_eq_norm]

/-- Variational characterization of `IsLeastSquaresProj` via `⟪ZN - Zhat, Z - Zhat⟫ ≤ 0`. -/
theorem isLeastSquaresProj_iff_inner_le_zero {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    IsLeastSquaresProj X ZN Zhat ↔ Zhat ∈ projectedFeasibleSet X k ∧
      ∀ Z ∈ projectedFeasibleSet X k, ⟪ZN - Zhat, Z - Zhat⟫ ≤ 0 := by
  rw [isLeastSquaresProj_iff_frobInner_le_zero]
  simp only [frobInner_eq_inner]

/-- `SatisfiesLeastSquaresCut` restated using the canonical `Matrix.Norms.Frobenius` inner product.
-/
theorem satisfiesLeastSquaresCut_iff_inner {d k : ℕ}
    (ZN Zhat Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    SatisfiesLeastSquaresCut ZN Zhat Z ↔ ⟪ZN - Zhat, Z - Zhat⟫ ≤ 0 := by
  rw [satisfiesLeastSquaresCut_iff, frobInner_eq_inner]

/-- Canonical Frobenius-norm convergence `‖Zhat N - ZN N‖ → 0` for iterative least-squares
cutting planes. -/
theorem tendsto_leastSquares_projDist_norm_zero {d k : ℕ}
    {B : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} (hB : IsCompact B)
    {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} {ZN Zhat : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hP0 : P 0 ⊆ B) (hZN : ∀ N, ZN N ∈ P N)
    (hPstep : ∀ N, P (N + 1) ⊆ {Z ∈ P N | SatisfiesLeastSquaresCut (ZN N) (Zhat N) Z}) :
    Filter.Tendsto (fun N ↦ ‖Zhat N - ZN N‖) Filter.atTop (𝓝 0) := by
  simpa only [norm_matrix_eq_frobNorm] using
    tendsto_leastSquares_projDist_zero hB hP0 hZN hPstep

end FrobeniusBridges

/-! ### Bridges to `PaperLib.Statistics.Clustering.KMeans` -/

section ClusteringBridges

/-- Binary assignment matrix `Γ ∈ {0, 1}^{n × k}` induced by a cluster label map
`f : Fin n → Fin k`. -/
def labelToAssignMat {n k : ℕ} (f : Fin n → Fin k) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if j = f i then 1 else 0

lemma labelToAssignMat_def {n k : ℕ} (f : Fin n → Fin k) :
    labelToAssignMat f = Matrix.of fun i j ↦ if j = f i then 1 else 0 := rfl

@[simp, grind =] lemma labelToAssignMat_apply {n k : ℕ} (f : Fin n → Fin k) (i : Fin n)
    (j : Fin k) : labelToAssignMat f i j = if j = f i then 1 else 0 := rfl

/-- Every row of `labelToAssignMat f` sums to `1`. -/
theorem rowSum_labelToAssignMat {n k : ℕ} (f : Fin n → Fin k) (i : Fin n) :
    rowSum (labelToAssignMat f) i = 1 := by
  simp [rowSum_def]

/-- Column sum of `labelToAssignMat f` at `j` equals the cardinality of
`ProbabilityTheory.voronoiCluster Finset.univ f j`. -/
theorem colSum_labelToAssignMat_eq_voronoiCluster_card {n k : ℕ} (f : Fin n → Fin k) (j : Fin k) :
    colSum (labelToAssignMat f) j =
      ((ProbabilityTheory.voronoiCluster Finset.univ f j).card : ℝ) := by
  rw [colSum_def, ProbabilityTheory.voronoiCluster_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : j = f i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- `labelToAssignMat f` belongs to `assignmentSet n k` if and only if `f` is surjective. -/
theorem labelToAssignMat_mem_assignmentSet_iff {n k : ℕ} (f : Fin n → Fin k) :
    labelToAssignMat f ∈ assignmentSet n k ↔ Function.Surjective f := by
  rw [mem_assignmentSet_iff]
  refine ⟨fun ⟨_, _, hcol⟩ j ↦ ?_, fun hsurj ↦ ⟨fun i j ↦ ?_, rowSum_labelToAssignMat f, ?_⟩⟩
  · have hpos : 0 < (ProbabilityTheory.voronoiCluster Finset.univ f j).card := by
      have h1 := hcol j
      rw [colSum_labelToAssignMat_eq_voronoiCluster_card] at h1
      exact_mod_cast zero_lt_one.trans_le h1
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (ProbabilityTheory.mem_voronoiCluster_iff _ f j i).mp hi |>.2⟩
  · by_cases hij : j = f i <;> simp [hij]
  · intro j
    obtain ⟨i, rfl⟩ := hsurj j
    rw [colSum_labelToAssignMat_eq_voronoiCluster_card]
    have hmem : i ∈ ProbabilityTheory.voronoiCluster Finset.univ f (f i) :=
      (ProbabilityTheory.mem_voronoiCluster_iff _ f (f i) i).mpr ⟨Finset.mem_univ i, rfl⟩
    exact_mod_cast Finset.card_pos.mpr ⟨i, hmem⟩

/-- Extracts the cluster `Finset (Fin n)` of points assigned to cluster `j` by a binary
assignment matrix `Γ`. -/
noncomputable def assignClusters {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ Γ i j = 1

lemma assignClusters_def {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    assignClusters Γ j = Finset.univ.filter fun i ↦ Γ i j = 1 := rfl

@[simp, grind =] lemma mem_assignClusters_iff {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k)
    (i : Fin n) : i ∈ assignClusters Γ j ↔ Γ i j = 1 := by
  simp [assignClusters]

/-- The clusters extracted from `labelToAssignMat f` coincide with
`ProbabilityTheory.voronoiCluster Finset.univ f`. -/
@[simp, grind =] theorem assignClusters_labelToAssignMat {n k : ℕ} (f : Fin n → Fin k) (j : Fin k) :
    assignClusters (labelToAssignMat f) j = ProbabilityTheory.voronoiCluster Finset.univ f j := by
  ext i
  simp [eq_comm]

/-- Binary assignment matrix induced by an arbitrary cluster family `K : Fin k → Finset (Fin n)`.
-/
noncomputable def partitionToAssignMat {n k : ℕ} (K : Fin k → Finset (Fin n)) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i ∈ K j then 1 else 0

lemma partitionToAssignMat_def {n k : ℕ} (K : Fin k → Finset (Fin n)) :
    partitionToAssignMat K = Matrix.of fun i j ↦ if i ∈ K j then 1 else 0 := rfl

@[simp, grind =] lemma partitionToAssignMat_apply {n k : ℕ} (K : Fin k → Finset (Fin n))
    (i : Fin n) (j : Fin k) :
    partitionToAssignMat K i j = if i ∈ K j then 1 else 0 := rfl

/-- Extracting clusters from `partitionToAssignMat K` recovers `K`. -/
@[simp, grind =] theorem assignClusters_partitionToAssignMat {n k : ℕ}
    (K : Fin k → Finset (Fin n)) : assignClusters (partitionToAssignMat K) = K := by
  ext j i
  simp

/-- Column sum of `partitionToAssignMat K` at `j` equals `(K j).card`. -/
theorem colSum_partitionToAssignMat_eq_card {n k : ℕ} (K : Fin k → Finset (Fin n)) (j : Fin k) :
    colSum (partitionToAssignMat K) j = ((K j).card : ℝ) := by
  rw [colSum_def]
  have heq : (∑ i : Fin n, if i ∈ K j then (1 : ℝ) else 0) = ∑ _i ∈ K j, (1 : ℝ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  simp [heq]

/-- Every binary assignment matrix in `minSizeAssignmentSet n k n₀` assigns each point `i` to a
unique cluster `j`. -/
theorem existsUnique_col_eq_one_of_mem_minSizeAssignmentSet {n k n₀ : ℕ}
    {Γ : Matrix (Fin n) (Fin k) ℝ} (hΓ : Γ ∈ minSizeAssignmentSet n k n₀) (i : Fin n) :
    ∃! j : Fin k, Γ i j = 1 := by
  obtain ⟨hbin, hrow, _⟩ := mem_minSizeAssignmentSet_iff.mp hΓ
  have hex : ∃ j : Fin k, Γ i j = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ j : Fin k, Γ i j = 0 := fun j ↦ (hbin i j).resolve_right (hnone j)
    have hsum : rowSum Γ i = 0 := by simp [rowSum_def, hzero]
    linarith [hrow i]
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hj₀, fun j₁ hj₁ ↦ ?_⟩
  by_contra hne
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ Γ i j := fun j _ ↦ by
    rcases hbin i j with h | h <;> norm_num [h]
  have hne' : j₀ ≠ j₁ := fun h ↦ hne h.symm
  have hsub : ({j₀, j₁} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : Γ i j₀ + Γ i j₁ ≤ rowSum Γ i := by
    rw [rowSum_def, ← Finset.sum_pair hne']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hnonneg j hj
  linarith [hrow i]

/-- Every matrix `Γ ∈ minSizeAssignmentSet n k n₀` yields a canonical `IsClusterPartition` via
`assignClusters Γ`. -/
theorem isClusterPartition_assignClusters {n k n₀ : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : Γ ∈ minSizeAssignmentSet n k n₀) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin k)) (assignClusters Γ) := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨Finset.ext fun i ↦ ?_, fun j₁ _ j₂ _ hne ↦ ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, mem_assignClusters_iff, true_and, iff_true]
    exact (existsUnique_col_eq_one_of_mem_minSizeAssignmentSet hΓ i).exists
  · dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne ((existsUnique_col_eq_one_of_mem_minSizeAssignmentSet hΓ i).unique
      ((mem_assignClusters_iff Γ j₁ i).mp hi₁) ((mem_assignClusters_iff Γ j₂ i).mp hi₂))

/-- Every cluster extracted from `Γ ∈ assignmentSet n k` is nonempty. -/
theorem nonempty_assignClusters {n k : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : Γ ∈ assignmentSet n k) (j : Fin k) :
    (assignClusters Γ j).Nonempty := by
  obtain ⟨hbin, _, hcol⟩ := mem_assignmentSet_iff.mp hΓ
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ i : Fin n, Γ i j = 0 := fun i ↦ by
    have hnot : i ∉ assignClusters Γ j := by rw [hemp]; simp
    exact (hbin i j).resolve_right (by simpa using hnot)
  have hsum : colSum Γ j = 0 := by simp [colSum_def, hzero]
  linarith [hcol j]

/-- Round-trip identity: `partitionToAssignMat (assignClusters Γ) = Γ` for any
`Γ ∈ minSizeAssignmentSet n k n₀`. -/
theorem partitionToAssignMat_assignClusters {n k n₀ : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : Γ ∈ minSizeAssignmentSet n k n₀) :
    partitionToAssignMat (assignClusters Γ) = Γ := by
  ext i j
  simp only [partitionToAssignMat_apply, mem_assignClusters_iff]
  rcases (mem_minSizeAssignmentSet_iff.mp hΓ).1 i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For any `IsClusterPartition Finset.univ Finset.univ K`, every row of `partitionToAssignMat K`
sums to `1`. -/
theorem rowSum_partitionToAssignMat_of_isClusterPartition {n k : ℕ}
    {K : Fin k → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin k)) K) (i : Fin n) :
    rowSum (partitionToAssignMat K) i = 1 := by
  obtain ⟨j₀, ⟨_, hij₀⟩, hj₀_uniq⟩ := hK.existsUnique_mem_of_mem (Finset.mem_univ i)
  rw [rowSum_def, Finset.sum_eq_single j₀]
  · simp [hij₀]
  · intro j _ hne
    have hnot : i ∉ K j := fun hij ↦ hne (hj₀_uniq j ⟨Finset.mem_univ j, hij⟩)
    simp [hnot]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))

/-- For any `IsClusterPartition Finset.univ Finset.univ K`, `partitionToAssignMat K` lies in
`minSizeAssignmentSet n k n₀` iff every cluster has cardinality at least `n₀`. -/
theorem partitionToAssignMat_mem_minSizeAssignmentSet_iff {n k n₀ : ℕ}
    {K : Fin k → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin k)) K) :
    partitionToAssignMat K ∈ minSizeAssignmentSet n k n₀ ↔ ∀ j : Fin k, n₀ ≤ (K j).card := by
  rw [mem_minSizeAssignmentSet_iff]
  refine ⟨fun ⟨_, _, hcol⟩ j ↦ by exact_mod_cast (colSum_partitionToAssignMat_eq_card K j) ▸ hcol j,
    fun hcard ↦ ⟨fun i j ↦ ?_, rowSum_partitionToAssignMat_of_isClusterPartition hK, fun j ↦ ?_⟩⟩
  · by_cases hij : i ∈ K j <;> simp [hij]
  · rw [colSum_partitionToAssignMat_eq_card]; exact_mod_cast hcard j

/-- For any `IsClusterPartition Finset.univ Finset.univ K`, `partitionToAssignMat K` lies in
`assignmentSet n k` iff every cluster `K j` is nonempty. -/
theorem partitionToAssignMat_mem_assignmentSet_iff {n k : ℕ} {K : Fin k → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin k)) K) :
    partitionToAssignMat K ∈ assignmentSet n k ↔ ∀ j : Fin k, (K j).Nonempty := by
  rw [assignmentSet_def, partitionToAssignMat_mem_minSizeAssignmentSet_iff hK]
  exact forall_congr' fun j ↦ Finset.card_pos

/-- Every `Γ ∈ assignmentSet n k` is represented by a unique surjective label map
`f : Fin n → Fin k` via `labelToAssignMat f = Γ`. -/
theorem existsUnique_label_eq_labelToAssignMat {n k : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : Γ ∈ assignmentSet n k) :
    ∃! f : Fin n → Fin k, labelToAssignMat f = Γ ∧ Function.Surjective f := by
  choose f hf using fun i ↦ existsUnique_col_eq_one_of_mem_minSizeAssignmentSet hΓ i
  have heq : labelToAssignMat f = Γ := by
    ext i j
    by_cases hij : j = f i
    · subst hij; simp [(hf i).1]
    · simp only [labelToAssignMat_apply, hij, ↓reduceIte]
      rcases (mem_assignmentSet_iff.mp hΓ).1 i j with h0 | h1
      · exact h0.symm
      · exact False.elim (hij ((hf i).2 j h1))
  refine ⟨f, ⟨heq, (labelToAssignMat_mem_assignmentSet_iff f).mp (heq ▸ hΓ)⟩, ?_⟩
  rintro g ⟨hg_eq, _⟩
  funext i
  have h1 : labelToAssignMat g i (g i) = 1 := by simp
  rw [hg_eq] at h1
  exact (hf i).2 (g i) h1

/-- For any nonempty finite cluster `s : Finset (Fin n)`, its affine centroid `s.centroid ℝ p`
equals `(#s : ℝ)⁻¹ • ∑ i ∈ s, p i`. -/
private theorem finset_centroid_eq_inv_card_smul_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) (p : Fin n → E) :
    s.centroid ℝ p = (s.card : ℝ)⁻¹ • ∑ i ∈ s, p i := by
  simpa only [vsub_eq_sub, sub_zero] using s.centroid_vsub_eq_smul_sum_vsub ℝ hs (p := p) 0

/-- On any nonempty cluster of `K`, `optimalCentroid X (partitionToAssignMat K) j` equals the
canonical `Finset.centroid` `(K j).centroid ℝ (dataPoint X)`. -/
theorem optimalCentroid_partitionToAssignMat {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (K : Fin k → Finset (Fin n)) {j : Fin k} (hj : (K j).Nonempty) :
    optimalCentroid X (partitionToAssignMat K) j = (K j).centroid ℝ (dataPoint X) := by
  rw [optimalCentroid_def, colSum_partitionToAssignMat_eq_card, colWeightedSum_eq_sum_smul,
    finset_centroid_eq_inv_card_smul_sum hj]
  congr 1
  calc
    ∑ i : Fin n, partitionToAssignMat K i j • dataPoint X i
        = ∑ i : Fin n, if i ∈ K j then dataPoint X i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ K j <;> simp [hi]
    _ = ∑ i ∈ Finset.univ.filter (· ∈ K j), dataPoint X i := (Finset.sum_filter _ _).symm
    _ = ∑ i ∈ K j, dataPoint X i := by congr 1; ext i; simp

/-- On any nonempty Voronoi cluster `voronoiCluster Finset.univ f j`,
`optimalCentroid X (labelToAssignMat f) j` equals its `Finset.centroid`. -/
theorem optimalCentroid_labelToAssignMat {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (f : Fin n → Fin k) {j : Fin k}
    (hj : (ProbabilityTheory.voronoiCluster Finset.univ f j).Nonempty) :
    optimalCentroid X (labelToAssignMat f) j =
      (ProbabilityTheory.voronoiCluster Finset.univ f j).centroid ℝ (dataPoint X) := by
  have hmat : labelToAssignMat f =
      partitionToAssignMat (ProbabilityTheory.voronoiCluster Finset.univ f) := by
    ext i j'
    simp [eq_comm]
  rw [hmat]
  exact optimalCentroid_partitionToAssignMat X (ProbabilityTheory.voronoiCluster Finset.univ f) hj

/-- For every `Γ ∈ assignmentSet n k`, `optimalCentroid X Γ j` coincides with the `Finset.centroid`
of `assignClusters Γ j`. -/
theorem optimalCentroid_eq_centroid_assignClusters {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin k) ℝ} (hΓ : Γ ∈ assignmentSet n k) (j : Fin k) :
    optimalCentroid X Γ j = (assignClusters Γ j).centroid ℝ (dataPoint X) := by
  have heq := partitionToAssignMat_assignClusters hΓ
  conv_lhs => rw [← heq]
  exact optimalCentroid_partitionToAssignMat X (assignClusters Γ) (nonempty_assignClusters hΓ j)

/-- Exact equality between `kMeansJointObj X y (partitionToAssignMat K)` and
`ProbabilityTheory.partitionWCSS Finset.univ K (dataPoint X) y`. -/
theorem kMeansJointObj_partitionToAssignMat_eq_partitionWCSS {d n k : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d))
    (K : Fin k → Finset (Fin n)) :
    kMeansJointObj X y (partitionToAssignMat K) =
      ProbabilityTheory.partitionWCSS Finset.univ K (dataPoint X) y := by
  rw [kMeansJointObj_def, Finset.sum_comm, ProbabilityTheory.partitionWCSS_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.clusterWCSS_apply]
  calc
    ∑ i : Fin n, ‖dataPoint X i - y j‖ ^ 2 * partitionToAssignMat K i j
        = ∑ i : Fin n, if i ∈ K j then ‖dataPoint X i - y j‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ K j <;> simp [hi]
    _ = ∑ i ∈ Finset.univ.filter (· ∈ K j), ‖dataPoint X i - y j‖ ^ 2 :=
          (Finset.sum_filter _ _).symm
    _ = ∑ i ∈ K j, ‖dataPoint X i - y j‖ ^ 2 := by congr 1; ext i; simp

/-- Exact equality between `kMeansJointObj X y (labelToAssignMat f)` and `partitionWCSS` over
`ProbabilityTheory.voronoiCluster Finset.univ f`. -/
theorem kMeansJointObj_labelToAssignMat_eq_partitionWCSS {d n k : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)) (f : Fin n → Fin k) :
    kMeansJointObj X y (labelToAssignMat f) =
      ProbabilityTheory.partitionWCSS Finset.univ
        (ProbabilityTheory.voronoiCluster Finset.univ f) (dataPoint X) y := by
  have hmat : labelToAssignMat f =
      partitionToAssignMat (ProbabilityTheory.voronoiCluster Finset.univ f) := by
    ext i j
    simp [eq_comm]
  rw [hmat]
  exact kMeansJointObj_partitionToAssignMat_eq_partitionWCSS X y
    (ProbabilityTheory.voronoiCluster Finset.univ f)

/-- For every `Γ ∈ minSizeAssignmentSet n k n₀`, `kMeansJointObj X y Γ` equals
`ProbabilityTheory.partitionWCSS Finset.univ (assignClusters Γ) (dataPoint X) y`. -/
theorem kMeansJointObj_eq_partitionWCSS_assignClusters {d n k n₀ : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d))
    {Γ : Matrix (Fin n) (Fin k) ℝ} (hΓ : Γ ∈ minSizeAssignmentSet n k n₀) :
    kMeansJointObj X y Γ =
      ProbabilityTheory.partitionWCSS Finset.univ (assignClusters Γ) (dataPoint X) y := by
  conv_lhs => rw [← partitionToAssignMat_assignClusters hΓ]
  exact kMeansJointObj_partitionToAssignMat_eq_partitionWCSS X y (assignClusters Γ)

/-- For every `Γ ∈ assignmentSet n k`, the concave assignment objective `concaveAssignObj X Γ`
equals `ProbabilityTheory.partitionWCSS` evaluated at the empirical `Finset.centroid`s of
`assignClusters Γ`. -/
theorem concaveAssignObj_eq_partitionWCSS_assignClusters {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin k) ℝ} (hΓ : Γ ∈ assignmentSet n k) :
    concaveAssignObj X Γ =
      ProbabilityTheory.partitionWCSS Finset.univ (assignClusters Γ) (dataPoint X)
        (fun j ↦ (assignClusters Γ j).centroid ℝ (dataPoint X)) := by
  have hΓ_rel := assignmentSet_subset_relaxed hΓ
  have hcol : ∀ j : Fin k, 0 < colSum Γ j := fun j ↦
    zero_lt_one.trans_le (by simpa using hΓ_rel.2.2 j)
  rw [← kMeansJointObj_optimalCentroid_eq_concaveAssignObj X hΓ_rel.2.1 hcol]
  have hy : optimalCentroid X Γ = fun j ↦ (assignClusters Γ j).centroid ℝ (dataPoint X) :=
    funext (optimalCentroid_eq_centroid_assignClusters X hΓ)
  rw [hy]
  exact kMeansJointObj_eq_partitionWCSS_assignClusters X _ hΓ

/-- For any surjective label map `f : Fin n → Fin k`, `concaveAssignObj X (labelToAssignMat f)`
equals `ProbabilityTheory.partitionWCSS` over `voronoiCluster Finset.univ f` with its empirical
`Finset.centroid`s. -/
theorem concaveAssignObj_labelToAssignMat_eq_partitionWCSS {d n k : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) {f : Fin n → Fin k} (hf : Function.Surjective f) :
    concaveAssignObj X (labelToAssignMat f) =
      ProbabilityTheory.partitionWCSS Finset.univ
        (ProbabilityTheory.voronoiCluster Finset.univ f) (dataPoint X)
        (fun j ↦ (ProbabilityTheory.voronoiCluster Finset.univ f j).centroid ℝ (dataPoint X)) := by
  have hΓ := (labelToAssignMat_mem_assignmentSet_iff f).mpr hf
  simpa [assignClusters_labelToAssignMat] using
    concaveAssignObj_eq_partitionWCSS_assignClusters X hΓ

/-- Global $k$-means optimal value `kMeansOptVal X k` equals the infimum of
`ProbabilityTheory.partitionWCSS` over all cluster partitions `IsClusterPartition` and centers `y`
when `1 ≤ k ≤ n`. -/
theorem kMeansOptVal_eq_sInf_partitionWCSS {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    kMeansOptVal X k = sInf {v : ℝ |
      ∃ (K : Fin k → Finset (Fin n)) (y : Fin k → EuclideanSpace ℝ (Fin d)),
        ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
          (Finset.univ : Finset (Fin k)) K ∧
          v = ProbabilityTheory.partitionWCSS Finset.univ K (dataPoint X) y} := by
  obtain ⟨Γstar, hΓstar, -, -, -, -, -, hopt⟩ := exists_binary_min_kMeans_and_relaxed hk hkn X
  let Kstar := assignClusters Γstar
  let ystar : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ (Kstar j).centroid ℝ (dataPoint X)
  have hKstar_part : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin k)) Kstar :=
    isClusterPartition_assignClusters hΓstar
  have hKstar_val :
      ProbabilityTheory.partitionWCSS Finset.univ Kstar (dataPoint X) ystar = kMeansOptVal X k := by
    rw [← concaveAssignObj_eq_partitionWCSS_assignClusters X hΓstar, hopt]
  symm
  refine IsLeast.csInf_eq ⟨⟨Kstar, ystar, hKstar_part, hKstar_val.symm⟩, ?_⟩
  rintro _ ⟨K, y, hK, rfl⟩
  rw [← kMeansJointObj_partitionToAssignMat_eq_partitionWCSS]
  have hnonneg : ∀ i j, 0 ≤ partitionToAssignMat K i j := fun i j ↦ by
    by_cases hi : i ∈ K j <;> simp [hi]
  have hcent_opt := sInf_kMeansCentroidObj_eq_kMeansOptVal hk hkn X
  have hle_cent : kMeansOptVal X k ≤ kMeansCentroidObj hk X y := by
    rw [← hcent_opt]
    exact csInf_le ⟨0, by rintro _ ⟨y', rfl⟩; exact kMeansCentroidObj_nonneg hk X y'⟩ ⟨y, rfl⟩
  exact hle_cent.trans (kMeansCentroidObj_le_kMeansJointObj hk X y hnonneg
    (rowSum_partitionToAssignMat_of_isClusterPartition hK))

/-- Global $k$-means optimal value `kMeansOptVal X k` equals the infimum of
`ProbabilityTheory.partitionWCSS` evaluated at empirical `Finset.centroid`s over nonempty
cluster partitions when `1 ≤ k ≤ n`. -/
theorem kMeansOptVal_eq_sInf_partitionWCSS_centroid {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    kMeansOptVal X k = sInf {v : ℝ |
      ∃ K : Fin k → Finset (Fin n),
        ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
          (Finset.univ : Finset (Fin k)) K ∧
          (∀ j : Fin k, (K j).Nonempty) ∧
          v = ProbabilityTheory.partitionWCSS Finset.univ K (dataPoint X)
            (fun j ↦ (K j).centroid ℝ (dataPoint X))} := by
  obtain ⟨Γstar, hΓstar, -, -, -, -, -, hopt⟩ := exists_binary_min_kMeans_and_relaxed hk hkn X
  let Kstar := assignClusters Γstar
  have hKstar_part : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin k)) Kstar :=
    isClusterPartition_assignClusters hΓstar
  have hKstar_ne : ∀ j : Fin k, (Kstar j).Nonempty := nonempty_assignClusters hΓstar
  have hKstar_val :
      ProbabilityTheory.partitionWCSS Finset.univ Kstar (dataPoint X)
        (fun j ↦ (Kstar j).centroid ℝ (dataPoint X)) = kMeansOptVal X k := by
    rw [← concaveAssignObj_eq_partitionWCSS_assignClusters X hΓstar, hopt]
  symm
  refine IsLeast.csInf_eq ⟨⟨Kstar, hKstar_part, hKstar_ne, hKstar_val.symm⟩, ?_⟩
  rintro _ ⟨K, hK, -, rfl⟩
  rw [← kMeansJointObj_partitionToAssignMat_eq_partitionWCSS]
  let yK : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ (K j).centroid ℝ (dataPoint X)
  have hnonneg : ∀ i j, 0 ≤ partitionToAssignMat K i j := fun i j ↦ by
    by_cases hi : i ∈ K j <;> simp [hi]
  have hcent_opt := sInf_kMeansCentroidObj_eq_kMeansOptVal hk hkn X
  have hle_cent : kMeansOptVal X k ≤ kMeansCentroidObj hk X yK := by
    rw [← hcent_opt]
    exact csInf_le ⟨0, by rintro _ ⟨y', rfl⟩; exact kMeansCentroidObj_nonneg hk X y'⟩ ⟨yK, rfl⟩
  exact hle_cent.trans (kMeansCentroidObj_le_kMeansJointObj hk X yK hnonneg
    (rowSum_partitionToAssignMat_of_isClusterPartition hK))

/-- Eventual global optimality of Algorithm 1's incumbent assignment `algBestAssign X hk hkn N`
stated directly in `PaperLib.Statistics.Clustering.KMeans` terms: for all sufficiently large
`N`, the extracted cluster partition `K_N := assignClusters (algBestAssign X hk hkn N)` has nonempty
clusters, achieves `partitionWCSS = kMeansOptVal X k` at its empirical centroids, and cannot be
strictly improved by any cluster partition, centroid update, or Lloyd Voronoi-reassignment step. -/
theorem eventually_algBestAssign_partitionWCSS_optimal {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let K_N := assignClusters (algBestAssign X hk hkn N)
      let y_N : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ (K_N j).centroid ℝ (dataPoint X)
      ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
        (Finset.univ : Finset (Fin k)) K_N ∧
      (∀ j : Fin k, (K_N j).Nonempty) ∧
      ProbabilityTheory.partitionWCSS Finset.univ K_N (dataPoint X) y_N = kMeansOptVal X k ∧
      (∀ (K : Fin k → Finset (Fin n)) (y : Fin k → EuclideanSpace ℝ (Fin d)),
        ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
          (Finset.univ : Finset (Fin k)) K →
          ProbabilityTheory.partitionWCSS Finset.univ K_N (dataPoint X) y_N ≤
            ProbabilityTheory.partitionWCSS Finset.univ K (dataPoint X) y) ∧
      (∀ (assign : Fin n → Fin k),
        (∀ i : Fin n, ∀ j : Fin k,
          ‖dataPoint X i - y_N (assign i)‖ ≤ ‖dataPoint X i - y_N j‖) →
        ProbabilityTheory.partitionWCSS Finset.univ
          (ProbabilityTheory.voronoiCluster Finset.univ assign) (dataPoint X)
          (fun j ↦ (ProbabilityTheory.voronoiCluster Finset.univ assign j).centroid ℝ
            (dataPoint X)) =
          ProbabilityTheory.partitionWCSS Finset.univ K_N (dataPoint X) y_N) := by
  obtain ⟨N₀, hN₀⟩ := eventually_algBestAssign_optimal X hk hkn
  refine ⟨N₀, fun N hN ↦ ?_⟩
  dsimp only
  obtain ⟨hUB_eq, hbin, -⟩ := hN₀ N hN
  have hK_part := isClusterPartition_assignClusters hbin
  have hK_ne := nonempty_assignClusters hbin
  have hval :
      ProbabilityTheory.partitionWCSS Finset.univ (assignClusters (algBestAssign X hk hkn N))
        (dataPoint X)
        (fun j ↦ (assignClusters (algBestAssign X hk hkn N) j).centroid ℝ (dataPoint X)) =
        kMeansOptVal X k := by
    rw [← concaveAssignObj_eq_partitionWCSS_assignClusters X hbin,
      show algBestAssign X hk hkn N = runBestAssign X (algAssignSol X hk hkn) N from rfl,
      concaveAssignObj_runBestAssign]
    exact hUB_eq
  have hmin : ∀ (K : Fin k → Finset (Fin n)) (y : Fin k → EuclideanSpace ℝ (Fin d)),
      ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
        (Finset.univ : Finset (Fin k)) K →
      ProbabilityTheory.partitionWCSS Finset.univ (assignClusters (algBestAssign X hk hkn N))
        (dataPoint X)
        (fun j ↦ (assignClusters (algBestAssign X hk hkn N) j).centroid ℝ (dataPoint X)) ≤
        ProbabilityTheory.partitionWCSS Finset.univ K (dataPoint X) y := by
    intro K y hK
    rw [hval, kMeansOptVal_eq_sInf_partitionWCSS hk hkn X]
    exact csInf_le ⟨0, by
      rintro _ ⟨K', y', -, rfl⟩
      exact ProbabilityTheory.partitionWCSS_nonneg _ _ _ _⟩ ⟨K, y, hK, rfl⟩
  refine ⟨hK_part, hK_ne, hval, hmin, fun assign hvor ↦ le_antisymm ?_ ?_⟩
  · exact ProbabilityTheory.partitionWCSS_lloydStep_le hK_part (fun _ _ ↦ Finset.mem_univ _)
      (dataPoint X) _ (fun i _ j _ ↦ hvor i j)
  · exact hmin _ _ (ProbabilityTheory.isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _)

end ClusteringBridges

end Papers.arxiv_2402_13595
