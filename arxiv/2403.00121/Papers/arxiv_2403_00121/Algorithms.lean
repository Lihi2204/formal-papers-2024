module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Emelianenko, Guy B. Oldaker IV, "On the
   Optimality of CVOD-based Column Selection", arXiv:2403.00121v2,
   https://arxiv.org/abs/2403.00121v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
import Papers.arxiv_2403_00121.FrobeniusSVD
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# CVOD, Adaptive CVOD, and Partitioned CSSP Algorithms

Formalization of the column-partitioning and column-subset selection algorithms of Section 3 of
`arXiv:2403.00121`:

- Column partitions `part : Fin n → Fin k`, block submatrices `blockMatrix A part i`, and
  Frobenius norm additivity across partitions (`frobenius_norm_sq_partition`,
  `frobenius_norm_mul_sq_partition`).
- The CVOD energy functional `cvodEnergy` (`\mathcal{G}_1`) and its equivalence with the sum of
  block projection residuals (`cvodEnergy_eq_sum_frobenius_norm_sq`).
- `findVoronoiSets` (`\mathsf{FindVoronoiSets}`) with smallest-index tie breaking and monotone
  energy descent (`cvodEnergy_findVoronoiSets_le`).
- `updateCentroidsFixed` (`\mathsf{UpdateCentroidsFixed}`) via top-$d_i$ left singular bases and
  monotone energy descent (`cvodEnergy_updateCentroidsFixed_le`), together with `cvodStep` and
  `cvodIter` (`\mathsf{CVOD}`).
- `blockDiagPartition` ($\mathrm{diag}(V_i)$), `adaptCvodGlobalEnergy_eq_cvodEnergy`,
  `rank_le_totalBlockSVSlots`, `updateCentroidsAdapt` (`\mathsf{UpdateCentroidsAdapt}`),
  and `adaptCvodStep` (`\mathsf{adaptCVOD}`).
- `IsValidCSSPSelector`, constructive selector `greedyCSSP` (`greedyCSSP_isValid`), and
  sequential QR-orthogonalized `partitionedCSSP` (`\mathsf{PartitionedCSSP}`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2403_00121

/-! ### Column Partitions and Block Submatrices -/

section Partitions

open scoped Matrix.Norms.Frobenius

/-- Column index subtype for the `i`-th cluster `{j : Fin n // part j = i}` of a column
partition `part : Fin n → Fin k`. -/
abbrev BlockCols {n k : ℕ} (part : Fin n → Fin k) (i : Fin k) : Type :=
  {j : Fin n // part j = i}

/-- The `m × n_i` matrix `V_i` whose columns are the columns of `A` assigned to cluster `i`. -/
def blockMatrix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (i : Fin k) : Matrix (Fin m) (BlockCols part i) ℝ :=
  A.submatrix id Subtype.val

/-- Definitional expansion of `blockMatrix`. -/
theorem blockMatrix_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (i : Fin k) : blockMatrix A part i = A.submatrix id Subtype.val := by rfl

@[simp, grind =]
theorem blockMatrix_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (i : Fin k) (r : Fin m) (c : BlockCols part i) :
    blockMatrix A part i r c = A r c.1 := by rfl

/-- Left matrix multiplication commutes with extracting a partition block `blockMatrix`. -/
theorem mul_blockMatrix {p m n k : ℕ} (M : Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k) (i : Fin k) :
    M * blockMatrix A part i = blockMatrix (M * A) part i := by
  ext r c
  simp [Matrix.mul_apply]

/-- Squared Frobenius norm of `A` decomposes additively across any column partition `part`. -/
theorem frobenius_norm_sq_partition {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) :
    ‖A‖ ^ 2 = ∑ i : Fin k, ‖blockMatrix A part i‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_col]
  simp_rw [frobenius_norm_sq_eq_sum_col, blockMatrix_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := part) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  refine Finset.sum_bij (fun (c : BlockCols part i) _ ↦ c.1)
    (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Squared Frobenius norm of `M * A` decomposes additively across any column partition `part`. -/
theorem frobenius_norm_mul_sq_partition {p m n k : ℕ} (M : Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k) :
    ‖M * A‖ ^ 2 = ∑ i : Fin k, ‖M * blockMatrix A part i‖ ^ 2 := by
  rw [frobenius_norm_sq_partition (M * A) part]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_blockMatrix]

end Partitions

/-! ### CVOD Energy Functional, Voronoi Assignment, and Fixed-Rank Centroid Update -/

section CVOD

open scoped Matrix.Norms.Frobenius

/-- Squared Euclidean projection residual `‖(I_m - U Uᵀ) x‖₂²` of a column vector `x : Fin m → ℝ`
onto the column space of `U : Matrix (Fin m) (Fin d) ℝ`. -/
noncomputable def colResidualSq {m d : ℕ} (U : Matrix (Fin m) (Fin d) ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ r : Fin m, ((1 - U * Uᵀ) *ᵥ x) r ^ 2

/-- Definitional expansion of `colResidualSq`. -/
theorem colResidualSq_def {m d : ℕ} (U : Matrix (Fin m) (Fin d) ℝ) (x : Fin m → ℝ) :
    colResidualSq U x = ∑ r : Fin m, ((1 - U * Uᵀ) *ᵥ x) r ^ 2 := by rfl

/-- `colResidualSq` is always nonnegative. -/
theorem colResidualSq_nonneg {m d : ℕ} (U : Matrix (Fin m) (Fin d) ℝ) (x : Fin m → ℝ) :
    0 ≤ colResidualSq U x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The CVOD energy functional
`\mathcal{G}_1 = \sum_{i=1}^k \sum_{x \in V_i} ‖(I_m - U_i U_iᵀ) x‖₂²`. -/
noncomputable def cvodEnergy {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : BlockCols part i, colResidualSq (U i) (fun r ↦ A r j.1)

/-- Definitional expansion of `cvodEnergy`. -/
theorem cvodEnergy_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) :
    cvodEnergy A part d U =
      ∑ i : Fin k, ∑ j : BlockCols part i, colResidualSq (U i) (fun r ↦ A r j.1) := by rfl

/-- `cvodEnergy` is always nonnegative. -/
theorem cvodEnergy_nonneg {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) :
    0 ≤ cvodEnergy A part d U :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ colResidualSq_nonneg _ _

/-- Equivalence between `cvodEnergy` and the sum of squared Frobenius residuals
`∑ i, ‖(I_m - U_i U_iᵀ) V_i‖_F²`. -/
theorem cvodEnergy_eq_sum_frobenius_norm_sq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) :
    cvodEnergy A part d U =
      ∑ i : Fin k, ‖(1 - U i * (U i)ᵀ) * blockMatrix A part i‖ ^ 2 := by
  rw [cvodEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum_col]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colResidualSq_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, blockMatrix_apply]

/-- Subroutine `\mathsf{FindVoronoiSets}`: assigns each column `j` of `A` to the centroid `U_i`
minimizing `‖(I_m - U_i U_iᵀ) x_j‖₂²`, breaking ties in favor of the smallest index `i`. -/
noncomputable def findVoronoiSets {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) : Fin n → Fin k :=
  fun j ↦
    let cost : Fin k → ℝ := fun i ↦ colResidualSq (U i) (fun r ↦ A r j)
    let mval : ℝ := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ cost
    have hex : ∃ idx : ℕ, ∃ h : idx < k, cost ⟨idx, h⟩ = mval := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ cost
      exact ⟨i.1, i.2, hi.symm⟩
    ⟨Nat.find hex, (Nat.find_spec hex).1⟩

/-- Definitional expansion of `findVoronoiSets`. -/
theorem findVoronoiSets_def {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) (j : Fin n) :
    findVoronoiSets hk A U j =
      let cost : Fin k → ℝ := fun i ↦ colResidualSq (U i) (fun r ↦ A r j)
      let mval : ℝ := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ cost
      have hex : ∃ idx : ℕ, ∃ h : idx < k, cost ⟨idx, h⟩ = mval := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ cost
        exact ⟨i.1, i.2, hi.symm⟩
      ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by rfl

/-- Optimality and smallest-index tie-breaking of `findVoronoiSets`. -/
theorem findVoronoiSets_spec {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) (j : Fin n) :
    (∀ i : Fin k, colResidualSq (U (findVoronoiSets hk A U j)) (fun r ↦ A r j) ≤
      colResidualSq (U i) (fun r ↦ A r j)) ∧
    (∀ i : Fin k, i < findVoronoiSets hk A U j →
      colResidualSq (U (findVoronoiSets hk A U j)) (fun r ↦ A r j) <
        colResidualSq (U i) (fun r ↦ A r j)) := by
  dsimp only [findVoronoiSets]
  set cost : Fin k → ℝ := fun i ↦ colResidualSq (U i) (fun r ↦ A r j)
  set mval : ℝ := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ cost
  have hex : ∃ idx : ℕ, ∃ h : idx < k, cost ⟨idx, h⟩ = mval := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ cost
    exact ⟨i.1, i.2, hi.symm⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ i : Fin k, mval ≤ cost i := fun i ↦ Finset.inf'_le cost (Finset.mem_univ i)
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · exact hspec.2.le.trans (hmin i)
  · refine lt_of_le_of_ne (hspec.2.le.trans (hmin i)) ?_
    intro heq
    have hlt_nat : i.1 < Nat.find hex := hi
    refine Nat.find_min hex hlt_nat ⟨i.2, ?_⟩
    change colResidualSq (U i) (fun r ↦ A r j) = mval
    rw [← heq]
    exact hspec.2

/-- Reassigning Voronoi sets via `findVoronoiSets` never increases `cvodEnergy`. -/
theorem cvodEnergy_findVoronoiSets_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {d : Fin k → ℕ}
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) :
    cvodEnergy A (findVoronoiSets hk A U) d U ≤ cvodEnergy A part d U := by
  rw [cvodEnergy_def, cvodEnergy_def]
  have hsum : ∀ p : Fin n → Fin k,
      (∑ i : Fin k, ∑ j : BlockCols p i, colResidualSq (U i) (fun r ↦ A r j.1)) =
        ∑ j : Fin n, colResidualSq (U (p j)) (fun r ↦ A r j) := by
    intro p
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := p) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_bij (fun (c : BlockCols p i) _ ↦ c.1)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun c _ ↦ by rw [c.2])
  rw [hsum (findVoronoiSets hk A U), hsum part]
  exact Finset.sum_le_sum fun j _ ↦ (findVoronoiSets_spec hk A U j).1 (part j)

/-- Constructive top-`d` left singular basis matrix `U : Matrix m (Fin d) ℝ` of `M` for any
`d ≤ Fintype.card m`. -/
noncomputable def topLeftSingularBasis {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (M : Matrix m p ℝ)
    {d : ℕ} (hd : d ≤ Fintype.card m) : Matrix m (Fin d) ℝ :=
  Classical.choose (Matrix.exists_isTopLeftSingularBasis M hd)

/-- Definitional expansion of `topLeftSingularBasis`. -/
theorem topLeftSingularBasis_def {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (M : Matrix m p ℝ)
    {d : ℕ} (hd : d ≤ Fintype.card m) :
    topLeftSingularBasis M hd =
      Classical.choose (Matrix.exists_isTopLeftSingularBasis M hd) := by rfl

/-- `topLeftSingularBasis M hd` satisfies `Matrix.IsTopLeftSingularBasis M d`. -/
theorem topLeftSingularBasis_spec {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (M : Matrix m p ℝ)
    {d : ℕ} (hd : d ≤ Fintype.card m) :
    Matrix.IsTopLeftSingularBasis M d (topLeftSingularBasis M hd) :=
  Classical.choose_spec (Matrix.exists_isTopLeftSingularBasis M hd)

/-- Subroutine `\mathsf{UpdateCentroidsFixed}`: updates each centroid `U_i` to the top-`d_i` left
singular basis of the `i`-th block `blockMatrix A part i`. -/
noncomputable def updateCentroidsFixed {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) :
    (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ :=
  fun i ↦ topLeftSingularBasis (blockMatrix A part i) (by simpa using hd i)

/-- Definitional expansion of `updateCentroidsFixed`. -/
theorem updateCentroidsFixed_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) :
    updateCentroidsFixed A part hd =
      fun i ↦ topLeftSingularBasis (blockMatrix A part i) (by simpa using hd i) := by rfl

@[simp, grind =]
theorem updateCentroidsFixed_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (i : Fin k) :
    updateCentroidsFixed A part hd i =
      topLeftSingularBasis (blockMatrix A part i) (by simpa using hd i) := by rfl

/-- Each centroid returned by `updateCentroidsFixed` is a top-`d i` left singular basis of
`blockMatrix A part i`. -/
theorem updateCentroidsFixed_isTopLeftSingularBasis {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (i : Fin k) :
    Matrix.IsTopLeftSingularBasis (blockMatrix A part i) (d i)
      (updateCentroidsFixed A part hd i) :=
  topLeftSingularBasis_spec (blockMatrix A part i) (by simpa using hd i)

/-- Updating centroids via `updateCentroidsFixed` minimizes `cvodEnergy` among all
orthonormal-column centroid families `(W_i)` with `W_i : Matrix (Fin m) (Fin (d i)) ℝ`. -/
theorem cvodEnergy_updateCentroidsFixed_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m)
    (W : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (hW : ∀ i, (W i).IsOrthonormalCols) :
    cvodEnergy A part d (updateCentroidsFixed A part hd) ≤ cvodEnergy A part d W := by
  rw [cvodEnergy_eq_sum_frobenius_norm_sq, cvodEnergy_eq_sum_frobenius_norm_sq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set V := blockMatrix A part i
  have hU_spec := topLeftSingularBasis_spec V (by simpa using hd i)
  dsimp only [updateCentroidsFixed]
  rw [frobenius_norm_one_sub_isTopLeftSingularBasis_sq V (by simpa using hd i) hU_spec]
  have hWi_rank : (W i)ᵀ.rank ≤ d i := by
    rw [Matrix.rank_transpose]
    exact (W i).rank_le_card_width.trans_eq (Fintype.card_fin (d i))
  have hEY := Matrix.frobenius_norm_sub_truncatedSVD_sq_le_mul_nullSpaceProj Vᵀ hWi_rank
  have hWpinv : (W i)ᵀ.pinv = W i := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff.mp (hW i), Matrix.one_mul]
    · rw [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp (hW i), Matrix.mul_one]
    · rw [Matrix.isOrthonormalCols_iff.mp (hW i)]
      exact Matrix.isHermitian_one
    · rw [Matrix.IsHermitian]
      ext a b
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have hW_pinv : (W i)ᵀ.pinv * (W i)ᵀ = W i * (W i)ᵀ := by rw [hWpinv]
  have hnull : (Vᵀ * (W i)ᵀ.nullSpaceProj)ᵀ = (1 - W i * (W i)ᵀ) * V := by
    rw [Matrix.nullSpaceProj_def, hW_pinv, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  rw [← Matrix.frobenius_norm_transpose (Vᵀ * _), hnull,
    frobenius_norm_transpose_sub_truncatedSVD_sq] at hEY
  exact hEY

/-- One alternating-minimization step of `\mathsf{CVOD}`: update centroids via
`updateCentroidsFixed`, then reassign Voronoi sets via `findVoronoiSets`. -/
noncomputable def cvodStep {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part : Fin n → Fin k) : Fin n → Fin k :=
  findVoronoiSets hk A (updateCentroidsFixed A part hd)

/-- Definitional expansion of `cvodStep`. -/
theorem cvodStep_def {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part : Fin n → Fin k) :
    cvodStep hk A hd part = findVoronoiSets hk A (updateCentroidsFixed A part hd) := by rfl

/-- `iter` iterations of `\mathsf{CVOD}` starting from initial column partition `part₀`. -/
noncomputable def cvodIter {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k) (iter : ℕ) : Fin n → Fin k :=
  (cvodStep hk A hd)^[iter] part₀

/-- Definitional expansion of `cvodIter`. -/
theorem cvodIter_def {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k) (iter : ℕ) :
    cvodIter hk A hd part₀ iter = (cvodStep hk A hd)^[iter] part₀ := by rfl

@[simp]
theorem cvodIter_zero {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k) :
    cvodIter hk A hd part₀ 0 = part₀ := by rfl

@[simp]
theorem cvodIter_succ {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k) (iter : ℕ) :
    cvodIter hk A hd part₀ (iter + 1) =
      cvodStep hk A hd (cvodIter hk A hd part₀ iter) :=
  Function.iterate_succ_apply' (cvodStep hk A hd) iter part₀

/-- One step of `\mathsf{CVOD}` monotonically decreases (never increases) `cvodEnergy`. -/
theorem cvodEnergy_cvodStep_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) :
    cvodEnergy A (cvodStep hk A hd part) d
        (updateCentroidsFixed A (cvodStep hk A hd part) hd) ≤
      cvodEnergy A part d (updateCentroidsFixed A part hd) := by
  let U := updateCentroidsFixed A part hd
  have hU_orth : ∀ i, (U i).IsOrthonormalCols :=
    fun i ↦ (updateCentroidsFixed_isTopLeftSingularBasis A part hd i).1
  calc cvodEnergy A (cvodStep hk A hd part) d
          (updateCentroidsFixed A (cvodStep hk A hd part) hd)
      ≤ cvodEnergy A (cvodStep hk A hd part) d U :=
        cvodEnergy_updateCentroidsFixed_le A (cvodStep hk A hd part) hd U hU_orth
    _ ≤ cvodEnergy A part d U :=
        cvodEnergy_findVoronoiSets_le hk A part U

/-- Along `cvodIter`, the CVOD energy sequence is antitone in the iteration index. -/
theorem cvodEnergy_cvodIter_antitone {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k) :
    Antitone (fun iter ↦
      cvodEnergy A (cvodIter hk A hd part₀ iter) d
        (updateCentroidsFixed A (cvodIter hk A hd part₀ iter) hd)) :=
  antitone_nat_of_succ_le fun iter ↦ by
    simpa [cvodIter, Function.iterate_succ_apply'] using
      cvodEnergy_cvodStep_le hk A (cvodIter hk A hd part₀ iter) hd

/-- Energy `\mathcal{G}^{t+1}` recorded at iteration `t + 1` (`j = t + 1` in `\mathsf{CVOD}`)
immediately after `UpdateCentroidsFixed` and `FindVoronoiSets`. -/
noncomputable def cvodIterEnergy {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k) (t : ℕ) : ℝ :=
  let part_prev := cvodIter hk A hd part₀ t
  let U := updateCentroidsFixed A part_prev hd
  cvodEnergy A (findVoronoiSets hk A U) d U

/-- `cvodIterEnergy` is always nonnegative. -/
theorem cvodIterEnergy_nonneg {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k) (t : ℕ) :
    0 ≤ cvodIterEnergy hk A hd part₀ t :=
  cvodEnergy_nonneg _ _ _ _

/-- `cvodIterEnergy` is antitone across `\mathsf{CVOD}` iterations. -/
theorem cvodIterEnergy_antitone {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k) :
    Antitone (cvodIterEnergy hk A hd part₀) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  let p₁ := cvodIter hk A hd part₀ (t + 1)
  let U₁ := updateCentroidsFixed A (cvodIter hk A hd part₀ t) hd
  let U₂ := updateCentroidsFixed A p₁ hd
  have hU₁ : ∀ i, (U₁ i).IsOrthonormalCols :=
    fun i ↦ (updateCentroidsFixed_isTopLeftSingularBasis A _ hd i).1
  have hp₁ : findVoronoiSets hk A U₁ = p₁ := by
    simp [p₁, U₁, cvodIter_succ, cvodStep]
  calc cvodIterEnergy hk A hd part₀ (t + 1)
      = cvodEnergy A (findVoronoiSets hk A U₂) d U₂ := rfl
    _ ≤ cvodEnergy A p₁ d U₂ := cvodEnergy_findVoronoiSets_le hk A p₁ U₂
    _ ≤ cvodEnergy A p₁ d U₁ := cvodEnergy_updateCentroidsFixed_le A p₁ hd U₁ hU₁
    _ = cvodIterEnergy hk A hd part₀ t := by simp [cvodIterEnergy, hp₁, U₁]

private lemma exists_tol_of_nonneg {E : ℕ → ℝ} (hE : ∀ t, 0 ≤ E t) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, E t - E (t + 1) ≤ ε := by
  by_contra hno
  push Not at hno
  have hbound : ∀ t : ℕ, E t ≤ E 0 - (t : ℝ) * ε := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => have ht := hno t; push_cast; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (E 0 / ε)
  have hlt : E 0 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  exact not_lt_of_ge (hE N) ((hbound N).trans_lt (sub_lt_zero.mpr hlt))

/-- For every `ε > 0`, the `\mathsf{CVOD}` while-loop stopping condition `\Delta^{j-1} ≤ ε` is
satisfied in finitely many steps. -/
theorem cvod_exists_tol {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, cvodIterEnergy hk A hd part₀ t - cvodIterEnergy hk A hd part₀ (t + 1) ≤ ε :=
  exists_tol_of_nonneg (cvodIterEnergy_nonneg hk A hd part₀) hε

/-- Stopping iteration count of `\mathsf{CVOD}` under tolerance `ε > 0` (at least `2` iterations
since `\Delta^1 = \Delta^0 = ε + 1 > ε`). -/
noncomputable def cvodStopIter {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k)
    {ε : ℝ} (hε : 0 < ε) : ℕ :=
  Nat.find (cvod_exists_tol hk A hd part₀ hε) + 2

/-- Full `\mathsf{CVOD}` algorithm with `\Delta^{j-1} > ε` while-loop termination. -/
@[expose] noncomputable def cvod {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k)
    {ε : ℝ} (hε : 0 < ε) : Fin n → Fin k :=
  cvodIter hk A hd part₀ (cvodStopIter hk A hd part₀ hε)

/-- Stopping specification of `cvod`: at least `2` iterations are executed, every prior step has
energy drop `> ε`, and the final energy drop satisfies `≤ ε`. -/
theorem cvod_tol_spec {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (part₀ : Fin n → Fin k)
    {ε : ℝ} (hε : 0 < ε) :
    2 ≤ cvodStopIter hk A hd part₀ hε ∧
    (∀ t < cvodStopIter hk A hd part₀ hε - 2,
      ε < cvodIterEnergy hk A hd part₀ t - cvodIterEnergy hk A hd part₀ (t + 1)) ∧
    cvodIterEnergy hk A hd part₀ (cvodStopIter hk A hd part₀ hε - 2) -
      cvodIterEnergy hk A hd part₀ (cvodStopIter hk A hd part₀ hε - 1) ≤ ε := by
  let N := Nat.find (cvod_exists_tol hk A hd part₀ hε)
  refine ⟨Nat.le_add_left 2 N, fun t ht ↦ ?_, ?_⟩
  · exact not_le.mp
      (Nat.find_min (cvod_exists_tol hk A hd part₀ hε) (by simpa [cvodStopIter] using ht))
  · simpa [cvodStopIter, Nat.add_sub_cancel] using
      Nat.find_spec (cvod_exists_tol hk A hd part₀ hε)

end CVOD

/-! ### Adaptive CVOD (`adaptCVOD`) -/

section AdaptCVOD

open scoped Matrix.Norms.Frobenius

/-- Block-diagonal matrix `\mathrm{diag}(V_1, \dots, V_k)` of size `(k m) × n` induced by column
partition `part : Fin n → Fin k`. -/
def blockDiagPartition {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) : Matrix (Fin k × Fin m) (Fin n) ℝ :=
  Matrix.of fun (i, r) j ↦ if part j = i then A r j else 0

/-- Definitional expansion of `blockDiagPartition`. -/
theorem blockDiagPartition_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) :
    blockDiagPartition A part =
      Matrix.of fun (i, r) j ↦ if part j = i then A r j else 0 := by rfl

@[simp, grind =]
theorem blockDiagPartition_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (i : Fin k) (r : Fin m) (j : Fin n) :
    blockDiagPartition A part (i, r) j = if part j = i then A r j else 0 := by rfl

/-- Squared Frobenius norm of `\mathrm{diag}(V_1, \dots, V_k)` equals `‖A‖_F²`. -/
theorem frobenius_norm_blockDiagPartition_sq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) :
    ‖blockDiagPartition A part‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (part j)]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block-diagonal centroid matrix `\Phi_U = \mathrm{diag}(U_1, \dots, U_k)`. -/
def blockDiagCentroids {m k : ℕ} (d : Fin k → ℕ)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) :
    Matrix (Fin k × Fin m) (Σ i : Fin k, Fin (d i)) ℝ :=
  Matrix.of fun (i₁, r) ⟨i₂, c⟩ ↦ if h : i₁ = i₂ then U i₁ r (h ▸ c) else 0

/-- Definitional expansion of `blockDiagCentroids`. -/
theorem blockDiagCentroids_def {m k : ℕ} (d : Fin k → ℕ)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) :
    blockDiagCentroids d U =
      Matrix.of fun (i₁, r) ⟨i₂, c⟩ ↦ if h : i₁ = i₂ then U i₁ r (h ▸ c) else 0 := by rfl

@[simp, grind =]
theorem blockDiagCentroids_apply {m k : ℕ} (d : Fin k → ℕ)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (i₁ : Fin k) (r : Fin m) (i₂ : Fin k) (c : Fin (d i₂)) :
    blockDiagCentroids d U (i₁, r) ⟨i₂, c⟩ =
      if h : i₁ = i₂ then U i₁ r (h ▸ c) else 0 := by rfl

/-- The global `\mathsf{adaptCVOD}` objective `‖\mathrm{diag}(V_i) - \Phi \mathrm{diag}(V_i)‖_F²`
for `\Phi = \mathrm{diag}(U_i U_iᵀ)` equals `cvodEnergy A part d U`. -/
theorem adaptCvodGlobalEnergy_eq_cvodEnergy {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) :
    ‖(1 - blockDiagCentroids d U * (blockDiagCentroids d U)ᵀ) * blockDiagPartition A part‖ ^ 2 =
      cvodEnergy A part d U := by
  rw [cvodEnergy_eq_sum_frobenius_norm_sq, frobenius_norm_sq_eq_sum_col]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := part) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum_col]
  symm
  refine Finset.sum_bij (fun (c : BlockCols part i) _ ↦ c.1)
    (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun c _ ↦ ?_)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 2) ?_
    rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, true_and,
        blockDiagPartition_apply, c.2, ↓reduceIte, blockMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * A j c.1) (congrArg _ ?_)
      symm
      rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp [blockDiagCentroids, Matrix.mul_apply]
      · intro i' _ hi'
        simp [blockDiagCentroids, hi'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : ¬ (part c.1 = x) := by rw [c.2]; exact hx.symm
      simp [blockDiagPartition_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun r _ ↦ sq_eq_zero_iff.mpr ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_zero]
    intro x _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hx : x = i
    · subst hx
      have hzero_left :
          ((1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ) -
            blockDiagCentroids d U * (blockDiagCentroids d U)ᵀ) (i', r) (x, j) = 0 := by
        simp only [Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, hi', false_and, ↓reduceIte,
          Matrix.mul_apply, Fintype.sum_sigma, blockDiagCentroids, Matrix.transpose_apply,
          Matrix.of_apply, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun i'' _ ↦ Finset.sum_eq_zero fun c'' _ ↦ ?_
        by_cases h1 : i' = i''
        · subst h1
          simp [hi'.symm]
        · simp [h1]
      rw [hzero_left, zero_mul]
    · have hne : ¬ (part c.1 = x) := by rw [c.2]; exact Ne.symm hx
      simp [blockDiagPartition_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Index type for singular values of `\mathrm{diag}(V_1, \dots, V_k)` across `i : Fin k`. -/
abbrev BlockSVIdx (m : ℕ) {n k : ℕ} (part : Fin n → Fin k) : Type :=
  Σ i : Fin k, Fin (min m (Fintype.card (BlockCols part i)))

/-- Total number of block singular value slots `∑ i, min m n_i`. -/
@[expose] def totalBlockSVSlots (m : ℕ) {n k : ℕ} (part : Fin n → Fin k) : ℕ :=
  Fintype.card (BlockSVIdx m part)

/-- Definitional expansion of `totalBlockSVSlots`. -/
theorem totalBlockSVSlots_def (m : ℕ) {n k : ℕ} (part : Fin n → Fin k) :
    totalBlockSVSlots m part = Fintype.card (BlockSVIdx m part) := by rfl

private lemma finrank_sup_le_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (p q : Submodule ℝ E) :
    Module.finrank ℝ ↥(p ⊔ q) ≤ Module.finrank ℝ p + Module.finrank ℝ q := by
  let φ : (p × q) →ₗ[ℝ] E := p.subtype.coprod q.subtype
  have hrange : LinearMap.range φ = p ⊔ q := le_antisymm
    (by rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
        exact Submodule.add_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy))
    (sup_le (fun x hx ↦ ⟨(⟨x, hx⟩, 0), by simp [φ]⟩) (fun y hy ↦ ⟨(0, ⟨y, hy⟩), by simp [φ]⟩))
  calc Module.finrank ℝ ↥(p ⊔ q) = Module.finrank ℝ (LinearMap.range φ) := by rw [hrange]
    _ ≤ Module.finrank ℝ (p × q) := LinearMap.finrank_range_le φ
    _ = Module.finrank ℝ p + Module.finrank ℝ q := Module.finrank_prod

private lemma finrank_iSup_fin_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (S : Fin k → Submodule ℝ E) :
    Module.finrank ℝ ↥(⨆ i : Fin k, S i) ≤ ∑ i : Fin k, Module.finrank ℝ (S i) := by
  classical
  have hsup : (⨆ i : Fin k, S i) = Finset.univ.sup S :=
    le_antisymm (iSup_le fun i ↦ Finset.le_sup (Finset.mem_univ i))
      (Finset.sup_le fun _ _ ↦ le_iSup S _)
  rw [hsup]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => have hbot : (∅ : Finset (Fin k)).sup S = ⊥ := rfl; simp [hbot]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (finrank_sup_le_add (S a) (s.sup S)).trans (Nat.add_le_add_left ih _)

/-- Rank of `A` is bounded above by `totalBlockSVSlots m part`. -/
theorem rank_le_totalBlockSVSlots {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) :
    A.rank ≤ totalBlockSVSlots m part := by
  have hsub : LinearMap.range A.toEuclideanLin ≤
      ⨆ i : Fin k, LinearMap.range (blockMatrix A part i).toEuclideanLin := by
    rintro _ ⟨x, rfl⟩
    have hx : A.toEuclideanLin x = ∑ i : Fin k, (blockMatrix A part i).toEuclideanLin
        (WithLp.toLp 2 fun c : BlockCols part i ↦ x.ofLp c.1) := by
      ext r
      have hsum_ofLp : ∀ (s : Finset (Fin k)) (g : Fin k → EuclideanSpace ℝ (Fin m)),
          (∑ i ∈ s, g i).ofLp r = ∑ i ∈ s, (g i).ofLp r := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum_ofLp]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hfib : (∑ y : Fin k, ∑ j ∈ Finset.univ.filter (fun j ↦ part j = y),
          A r j * x.ofLp j) = ∑ j : Fin n, A r j * x.ofLp j :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      rw [← hfib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      symm
      refine Finset.sum_bij (fun (c : BlockCols part i) _ ↦ c.1)
        (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem (ι := Fin k) i ⟨_, rfl⟩
  calc A.rank = Module.finrank ℝ (LinearMap.range A.toEuclideanLin) :=
        Matrix.rank_eq_finrank_range_toEuclideanLin A
    _ ≤ Module.finrank ℝ
          ↥(⨆ i : Fin k, LinearMap.range (blockMatrix A part i).toEuclideanLin) :=
        Submodule.finrank_mono hsub
    _ ≤ ∑ i : Fin k, Module.finrank ℝ (LinearMap.range (blockMatrix A part i).toEuclideanLin) :=
        finrank_iSup_fin_le _
    _ = ∑ i : Fin k, (blockMatrix A part i).rank := by
        refine Finset.sum_congr rfl fun i _ ↦
          (Matrix.rank_eq_finrank_range_toEuclideanLin _).symm
    _ ≤ ∑ i : Fin k, min m (Fintype.card (BlockCols part i)) := by
        refine Finset.sum_le_sum fun i _ ↦ le_min ?_ ?_
        · simpa using (blockMatrix A part i).rank_le_card_height
        · exact (blockMatrix A part i).rank_le_card_width
    _ = totalBlockSVSlots m part := by
        simp [totalBlockSVSlots]

/-- Adaptive centroid dimensions `d_i` computed by `\mathsf{UpdateCentroidsAdapt}` from the top `r`
singular values of `\mathrm{diag}(V_1, \dots, V_k)`. -/
noncomputable def adaptClusterDims {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part) : Fin k → ℕ :=
  let N := totalBlockSVSlots m part
  let e : Fin N ≃ BlockSVIdx m part := (Fintype.equivFin (BlockSVIdx m part)).symm
  let sv : Fin N → ℝ := fun p ↦ (blockMatrix A part (e p).1).singularValue (e p).2
  let perm : Equiv.Perm (Fin N) := Tuple.sortDesc sv
  fun i ↦ (Finset.univ.filter fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1 = i).card

/-- Definitional expansion of `adaptClusterDims`. -/
theorem adaptClusterDims_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part) :
    adaptClusterDims A part hr =
      let N := totalBlockSVSlots m part
      let e : Fin N ≃ BlockSVIdx m part := (Fintype.equivFin (BlockSVIdx m part)).symm
      let sv : Fin N → ℝ := fun p ↦ (blockMatrix A part (e p).1).singularValue (e p).2
      let perm : Equiv.Perm (Fin N) := Tuple.sortDesc sv
      fun i ↦ (Finset.univ.filter fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1 = i).card := by
  rfl

/-- `adaptClusterDims` sums to `r` and satisfies `adaptClusterDims A part hr i ≤ m` and
`adaptClusterDims A part hr i ≤ Fintype.card (BlockCols part i)` for every `i`. -/
theorem adaptClusterDims_spec {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part) :
    (∑ i : Fin k, adaptClusterDims A part hr i = r) ∧
    (∀ i : Fin k, adaptClusterDims A part hr i ≤ m) ∧
    (∀ i : Fin k, adaptClusterDims A part hr i ≤ Fintype.card (BlockCols part i)) := by
  dsimp only [adaptClusterDims]
  set N := totalBlockSVSlots m part
  set e : Fin N ≃ BlockSVIdx m part := (Fintype.equivFin (BlockSVIdx m part)).symm
  set sv : Fin N → ℝ := fun p ↦ (blockMatrix A part (e p).1).singularValue (e p).2
  set perm : Equiv.Perm (Fin N) := Tuple.sortDesc sv
  have hcard_le : ∀ i : Fin k,
      (Finset.univ.filter fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1 = i).card ≤
        min m (Fintype.card (BlockCols part i)) := by
    intro i
    let inj : {t : Fin r // (e (perm (Fin.castLE hr t))).1 = i} →
        Fin (min m (Fintype.card (BlockCols part i))) :=
      fun t ↦ (e (perm (Fin.castLE hr t.1))).2.cast
        (congrArg (fun j ↦ min m (Fintype.card (BlockCols part j))) t.2)
    have hinj : Function.Injective inj := by
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
      have hval : (e (perm (Fin.castLE hr t₁))).2.1 = (e (perm (Fin.castLE hr t₂))).2.1 :=
        congrArg Fin.val heq
      have he12 : e (perm (Fin.castLE hr t₁)) = e (perm (Fin.castLE hr t₂)) := by
        refine Sigma.ext (ht₁.trans ht₂.symm) ?_
        exact (Fin.heq_ext_iff (congrArg (fun j ↦ min m (Fintype.card (BlockCols part j)))
          (ht₁.trans ht₂.symm))).mpr hval
      have ht_eq : t₁ = t₂ :=
        Fin.castLE_injective hr (perm.injective (e.injective he12))
      exact Subtype.ext ht_eq
    calc (Finset.univ.filter fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1 = i).card
        = Fintype.card {t : Fin r // (e (perm (Fin.castLE hr t))).1 = i} := by
          rw [Fintype.card_subtype]
      _ ≤ Fintype.card (Fin (min m (Fintype.card (BlockCols part i)))) :=
          Fintype.card_le_of_injective inj hinj
      _ = min m (Fintype.card (BlockCols part i)) := Fintype.card_fin _
  refine ⟨?_, fun i ↦ (hcard_le i).trans (Nat.min_le_left _ _),
    fun i ↦ (hcard_le i).trans (Nat.min_le_right _ _)⟩
  have hsum := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))
  simpa [← Finset.card_eq_sum_ones] using hsum

/-- Subroutine `\mathsf{UpdateCentroidsAdapt}`: returns the active cluster indices `i : Fin k`
with `0 < adaptClusterDims A part hr i`, their dimensions `d_tilde`, and their top-`d_tilde`
left singular bases. -/
noncomputable def updateCentroidsAdapt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part) :
    Σ (k_tilde : ℕ), (Fin k_tilde → Fin k) ×
      Σ (d_tilde : Fin k_tilde → ℕ), (s : Fin k_tilde) → Matrix (Fin m) (Fin (d_tilde s)) ℝ :=
  let d := adaptClusterDims A part hr
  let S := {i : Fin k // 0 < d i}
  let k_tilde := Fintype.card S
  let e : Fin k_tilde ≃ S := (Fintype.equivFin S).symm
  let active : Fin k_tilde → Fin k := fun s ↦ (e s).1
  let d_tilde : Fin k_tilde → ℕ := fun s ↦ d (active s)
  let U : (s : Fin k_tilde) → Matrix (Fin m) (Fin (d_tilde s)) ℝ :=
    fun s ↦ topLeftSingularBasis (blockMatrix A part (active s))
      (by simpa using (adaptClusterDims_spec A part hr).2.1 (active s))
  ⟨k_tilde, ⟨active, d_tilde, U⟩⟩

/-- Definitional expansion of `updateCentroidsAdapt`. -/
theorem updateCentroidsAdapt_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part) :
    updateCentroidsAdapt A part hr =
      let d := adaptClusterDims A part hr
      let S := {i : Fin k // 0 < d i}
      let k_tilde := Fintype.card S
      let e : Fin k_tilde ≃ S := (Fintype.equivFin S).symm
      let active : Fin k_tilde → Fin k := fun s ↦ (e s).1
      let d_tilde : Fin k_tilde → ℕ := fun s ↦ d (active s)
      let U : (s : Fin k_tilde) → Matrix (Fin m) (Fin (d_tilde s)) ℝ :=
        fun s ↦ topLeftSingularBasis (blockMatrix A part (active s))
          (by simpa using (adaptClusterDims_spec A part hr).2.1 (active s))
      ⟨k_tilde, ⟨active, d_tilde, U⟩⟩ := by rfl

/-- Every active cluster dimension returned by `updateCentroidsAdapt` is strictly positive. -/
theorem updateCentroidsAdapt_dim_pos {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part)
    (s : Fin (updateCentroidsAdapt A part hr).1) :
    0 < (updateCentroidsAdapt A part hr).2.2.1 s :=
  ((Fintype.equivFin {i : Fin k // 0 < adaptClusterDims A part hr i}).symm s).2

/-- Every active cluster dimension returned by `updateCentroidsAdapt` is bounded above by `m`. -/
theorem updateCentroidsAdapt_dim_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part)
    (s : Fin (updateCentroidsAdapt A part hr).1) :
    (updateCentroidsAdapt A part hr).2.2.1 s ≤ m :=
  (adaptClusterDims_spec A part hr).2.1 ((updateCentroidsAdapt A part hr).2.1 s)

/-- Every active cluster dimension returned by `updateCentroidsAdapt` is bounded above by the
number of columns in its active cluster. -/
theorem updateCentroidsAdapt_dim_le_card {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part)
    (s : Fin (updateCentroidsAdapt A part hr).1) :
    (updateCentroidsAdapt A part hr).2.2.1 s ≤
      Fintype.card (BlockCols part ((updateCentroidsAdapt A part hr).2.1 s)) :=
  (adaptClusterDims_spec A part hr).2.2 ((updateCentroidsAdapt A part hr).2.1 s)

/-- `updateCentroidsAdapt` always produces at least one active cluster when `0 < r`. -/
theorem updateCentroidsAdapt_pos {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr_pos : 0 < r) (hr : r ≤ totalBlockSVSlots m part) :
    0 < (updateCentroidsAdapt A part hr).1 := by
  by_contra hk0
  have hk_zero : (updateCentroidsAdapt A part hr).1 = 0 := Nat.eq_zero_of_not_pos hk0
  have hempty : IsEmpty {i : Fin k // 0 < adaptClusterDims A part hr i} :=
    Fintype.card_eq_zero_iff.mp hk_zero
  have hzero : ∀ i : Fin k, adaptClusterDims A part hr i = 0 := fun i ↦
    Nat.eq_zero_of_not_pos fun hpos ↦ hempty.false ⟨i, hpos⟩
  have hsum := (adaptClusterDims_spec A part hr).1
  have h0 : (∑ i : Fin k, adaptClusterDims A part hr i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hzero i
  omega

/-- Each centroid returned by `updateCentroidsAdapt` is a top-`d_tilde s` left singular basis
of its active cluster block. -/
theorem updateCentroidsAdapt_isTopLeftSingularBasis {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part)
    (s : Fin (updateCentroidsAdapt A part hr).1) :
    Matrix.IsTopLeftSingularBasis (blockMatrix A part ((updateCentroidsAdapt A part hr).2.1 s))
      ((updateCentroidsAdapt A part hr).2.2.1 s)
      ((updateCentroidsAdapt A part hr).2.2.2 s) :=
  topLeftSingularBasis_spec _ (by simpa using updateCentroidsAdapt_dim_le A part hr s)

/-- One step of `\mathsf{adaptCVOD}`: runs `updateCentroidsAdapt` and reassigns all columns of `A`
to the surviving active centroids via `findVoronoiSets`. -/
@[expose] noncomputable def adaptCvodStep {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr_pos : 0 < r) (hr : r ≤ totalBlockSVSlots m part) :
    Σ (k_tilde : ℕ), (Fin n → Fin k_tilde) × (Fin k_tilde → ℕ) :=
  let res := updateCentroidsAdapt A part hr
  let k_tilde := res.1
  let d_tilde := res.2.2.1
  let U := res.2.2.2
  have hk_pos : 0 < k_tilde := updateCentroidsAdapt_pos A part hr_pos hr
  ⟨k_tilde, findVoronoiSets hk_pos A U, d_tilde⟩

/-- Definitional expansion of `adaptCvodStep`. -/
theorem adaptCvodStep_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr_pos : 0 < r) (hr : r ≤ totalBlockSVSlots m part) :
    adaptCvodStep A part hr_pos hr =
      let res := updateCentroidsAdapt A part hr
      let k_tilde := res.1
      let d_tilde := res.2.2.1
      let U := res.2.2.2
      have hk_pos : 0 < k_tilde := updateCentroidsAdapt_pos A part hr_pos hr
      ⟨k_tilde, findVoronoiSets hk_pos A U, d_tilde⟩ := by rfl

/-- Single state transition for multi-step `\mathsf{adaptCVOD}` on variable-cluster partitions. -/
noncomputable def adaptCvodNext {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (s : Σ k : ℕ, Fin n → Fin k) :
    Σ k : ℕ, Fin n → Fin k :=
  let step := adaptCvodStep A s.2 hr_pos (le_trans hrA (rank_le_totalBlockSVSlots A s.2))
  ⟨step.1, step.2.1⟩

/-- `iter` iterations of `\mathsf{adaptCVOD}` starting from initial partition `part₀`. -/
noncomputable def adaptCvodIter {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (iter : ℕ) :
    Σ k : ℕ, Fin n → Fin k :=
  (adaptCvodNext A hr_pos hrA)^[iter] ⟨k₀, part₀⟩

@[simp]
theorem adaptCvodIter_zero {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) :
    adaptCvodIter A hr_pos hrA part₀ 0 = ⟨k₀, part₀⟩ := by rfl

@[simp]
theorem adaptCvodIter_succ {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (iter : ℕ) :
    adaptCvodIter A hr_pos hrA part₀ (iter + 1) =
      adaptCvodNext A hr_pos hrA (adaptCvodIter A hr_pos hrA part₀ iter) :=
  Function.iterate_succ_apply' (adaptCvodNext A hr_pos hrA) iter ⟨k₀, part₀⟩

/-- Active cluster count, partition, and adaptive centroid dimensions after `iter + 1` steps of
`\mathsf{adaptCVOD}` starting from `part₀`. -/
noncomputable def adaptCvodResult {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (iter : ℕ) :
    Σ (k_tilde : ℕ), (Fin n → Fin k_tilde) × (Fin k_tilde → ℕ) :=
  let prev := adaptCvodIter A hr_pos hrA part₀ iter
  adaptCvodStep A prev.2 hr_pos (le_trans hrA (rank_le_totalBlockSVSlots A prev.2))

theorem adaptCvodResult_pos {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (iter : ℕ) :
    0 < (adaptCvodResult A hr_pos hrA part₀ iter).1 :=
  let prev := adaptCvodIter A hr_pos hrA part₀ iter
  updateCentroidsAdapt_pos A prev.2 hr_pos (le_trans hrA (rank_le_totalBlockSVSlots A prev.2))

theorem adaptCvodResult_dim_pos {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (iter : ℕ)
    (s : Fin (adaptCvodResult A hr_pos hrA part₀ iter).1) :
    0 < (adaptCvodResult A hr_pos hrA part₀ iter).2.2 s :=
  let prev := adaptCvodIter A hr_pos hrA part₀ iter
  updateCentroidsAdapt_dim_pos A prev.2 (le_trans hrA (rank_le_totalBlockSVSlots A prev.2)) s

theorem adaptCvodResult_dim_le {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (iter : ℕ)
    (s : Fin (adaptCvodResult A hr_pos hrA part₀ iter).1) :
    (adaptCvodResult A hr_pos hrA part₀ iter).2.2 s ≤ m :=
  let prev := adaptCvodIter A hr_pos hrA part₀ iter
  updateCentroidsAdapt_dim_le A prev.2 (le_trans hrA (rank_le_totalBlockSVSlots A prev.2)) s

theorem adaptCvodResult_dim_sum {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (iter : ℕ) :
    ∑ s : Fin (adaptCvodResult A hr_pos hrA part₀ iter).1,
      (adaptCvodResult A hr_pos hrA part₀ iter).2.2 s = r := by
  classical
  let part := (adaptCvodIter A hr_pos hrA part₀ iter).2
  let hr_slots := le_trans hrA (rank_le_totalBlockSVSlots A part)
  let d := adaptClusterDims A part hr_slots
  let e := (Fintype.equivFin {i // 0 < d i}).symm
  have h1 : (∑ s : Fin (Fintype.card {i // 0 < d i}), d (e s).1) =
      ∑ i : {i // 0 < d i}, d i.1 :=
    Equiv.sum_comp e (fun i : {i // 0 < d i} ↦ d i.1)
  have h2 : (∑ i : {i // 0 < d i}, d i.1) = ∑ i, d i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < d i) d]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < d i), d i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2
    rw [hzero, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun i ↦ 0 < d i)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun _ ↦ rfl
  exact h1.trans (h2.trans (adaptClusterDims_spec A part hr_slots).1)

/-- One-step energy functional `\mathcal{G}_1` evaluated on an arbitrary `(k, part)` state of
`\mathsf{adaptCVOD}`. -/
noncomputable def adaptCvodStateEnergy {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (state : Σ k : ℕ, Fin n → Fin k) : ℝ :=
  let hr_slots := le_trans hrA (rank_le_totalBlockSVSlots A state.2)
  let res := updateCentroidsAdapt A state.2 hr_slots
  let hk_pos : 0 < res.1 := updateCentroidsAdapt_pos A state.2 hr_pos hr_slots
  cvodEnergy A (findVoronoiSets hk_pos A res.2.2.2) res.2.2.1 res.2.2.2

/-- Energy `\mathcal{G}^{t+1}` recorded at iteration `t + 1` of `\mathsf{adaptCVOD}`. -/
noncomputable def adaptCvodIterEnergy {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (t : ℕ) : ℝ :=
  adaptCvodStateEnergy A hr_pos hrA (adaptCvodIter A hr_pos hrA part₀ t)

theorem adaptCvodIterEnergy_nonneg {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (t : ℕ) :
    0 ≤ adaptCvodIterEnergy A hr_pos hrA part₀ t :=
  cvodEnergy_nonneg _ _ _ _

private lemma colResidualSq_congr_index {m k : ℕ} {d : Fin k → ℕ}
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) {i j : Fin k} (h : i = j)
    (x : Fin m → ℝ) : colResidualSq (U i) x = colResidualSq (U j) x := by subst h; rfl

private lemma colResidualSq_le_sum_sq {m c : ℕ} {W : Matrix (Fin m) (Fin c) ℝ}
    (hW : W.IsOrthonormalCols) (x : Fin m → ℝ) :
    colResidualSq W x ≤ ∑ row : Fin m, (x row) ^ 2 := by
  open Matrix.Norms.Frobenius in
  let M : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun row _ ↦ x row
  have hpy := frobenius_norm_sq_pythagoras_of_isOrthonormalCols hW M
  have h1 : ‖(1 - W * Wᵀ) * M‖ ^ 2 = colResidualSq W x := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp [colResidualSq, M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h2 : ‖M‖ ^ 2 = ∑ row : Fin m, (x row) ^ 2 := by rw [frobenius_norm_sq_eq_sum_sq]; simp [M]
  linarith [sq_nonneg ‖W * Wᵀ * M‖]

/-- `\mathsf{UpdateCentroidsAdapt}` minimizes `cvodEnergy` over all centroid dimension
allocations summing to `r` and all orthonormal-column centroid families. -/
theorem cvodEnergy_updateCentroidsAdapt_le {m n k r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (hr : r ≤ totalBlockSVSlots m part)
    (d : Fin k → ℕ) (hd_sum : ∑ i : Fin k, d i = r)
    (W : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) (hW : ∀ i, (W i).IsOrthonormalCols) :
    let d' := adaptClusterDims A part hr
    let U' : (i : Fin k) → Matrix (Fin m) (Fin (d' i)) ℝ :=
      fun i ↦ topLeftSingularBasis (blockMatrix A part i)
        (by simpa using (adaptClusterDims_spec A part hr).2.1 i)
    cvodEnergy A part d' U' ≤ cvodEnergy A part d W := by
  classical
  intro d' U'
  have henergy : ∀ (d₀ : Fin k → ℕ) (W₀ : (i : Fin k) → Matrix (Fin m) (Fin (d₀ i)) ℝ),
      (∀ i, (W₀ i).IsOrthonormalCols) →
      cvodEnergy A part d₀ W₀ =
        ∑ i : Fin k, ‖blockMatrix A part i‖ ^ 2 -
          ∑ i : Fin k, ‖(W₀ i)ᵀ * blockMatrix A part i‖ ^ 2 := by
    intro d₀ W₀ hW₀
    rw [cvodEnergy_eq_sum_frobenius_norm_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpy := frobenius_norm_sq_pythagoras_of_isOrthonormalCols (hW₀ i) (blockMatrix A part i)
    have hmul : ‖W₀ i * (W₀ i)ᵀ * blockMatrix A part i‖ = ‖(W₀ i)ᵀ * blockMatrix A part i‖ := by
      rw [Matrix.mul_assoc]; exact (hW₀ i).frobenius_norm_mul_left_eq _
    rw [hmul] at hpy; linarith
  rw [henergy d' U' (fun i ↦ (topLeftSingularBasis_spec _ _).1), henergy d W hW]
  let N := totalBlockSVSlots m part
  let e : Fin N ≃ BlockSVIdx m part := (Fintype.equivFin (BlockSVIdx m part)).symm
  let sv : Fin N → ℝ := fun q ↦ (blockMatrix A part (e q).1).singularValue (e q).2
  let perm : Equiv.Perm (Fin N) := Tuple.sortDesc sv
  have hle := block_orthonormal_proj_energy_le_top_sv (blockMatrix A part) e perm
    (Tuple.antitone_sortDesc sv) hr d hd_sum W hW d' (fun _ ↦ rfl)
    (fun i ↦ le_min ((adaptClusterDims_spec A part hr).2.1 i)
      ((adaptClusterDims_spec A part hr).2.2 i))
    U' (fun i ↦ topLeftSingularBasis_spec _ _)
  linarith

private lemma cvodEnergy_adaptStep_part_le {m n k r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (hr_pos : 0 < r) (hr : r ≤ totalBlockSVSlots m part) :
    let res := updateCentroidsAdapt A part hr
    let hk : 0 < res.1 := updateCentroidsAdapt_pos A part hr_pos hr
    let d_all := adaptClusterDims A part hr
    let U_all : (i : Fin k) → Matrix (Fin m) (Fin (d_all i)) ℝ := fun i ↦
      topLeftSingularBasis (blockMatrix A part i)
        (by simpa using (adaptClusterDims_spec A part hr).2.1 i)
    cvodEnergy A (findVoronoiSets hk A res.2.2.2) res.2.2.1 res.2.2.2 ≤
      cvodEnergy A part d_all U_all := by
  classical
  intro res hk d_all U_all
  have hsum_eq : ∀ {k' : ℕ} (part' : Fin n → Fin k') (d' : Fin k' → ℕ)
      (U' : (s : Fin k') → Matrix (Fin m) (Fin (d' s)) ℝ),
      cvodEnergy A part' d' U' =
        ∑ j : Fin n, colResidualSq (U' (part' j)) (fun row ↦ A row j) := by
    intro k' part' d' U'
    rw [cvodEnergy_def, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := part') (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_bij (fun (c : BlockCols part' s) _ ↦ c.1)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun c _ ↦ by rw [c.2])
  rw [hsum_eq, hsum_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hpos : 0 < d_all (part j)
  · let e := Fintype.equivFin {i : Fin k // 0 < d_all i}
    let s₀ : Fin res.1 := e ⟨part j, hpos⟩
    have hs₀ : (e.symm s₀).1 = part j := congrArg Subtype.val (Equiv.symm_apply_apply e _)
    have hUeq : colResidualSq (res.2.2.2 s₀) (fun row ↦ A row j) =
        colResidualSq (U_all (part j)) (fun row ↦ A row j) :=
      colResidualSq_congr_index U_all hs₀ _
    exact ((findVoronoiSets_spec hk A res.2.2.2 j).1 s₀).trans_eq hUeq
  · have h0 : d_all (part j) = 0 := Nat.eq_zero_of_not_pos hpos
    let s₀ : Fin res.1 := ⟨0, hk⟩
    have hle_x := colResidualSq_le_sum_sq
      (updateCentroidsAdapt_isTopLeftSingularBasis A part hr s₀).1 (fun row ↦ A row j)
    have heq_0 : colResidualSq (U_all (part j)) (fun row ↦ A row j) =
        ∑ row : Fin m, (A row j) ^ 2 := by
      simp only [colResidualSq]
      refine Finset.sum_congr rfl fun row _ ↦ ?_
      have hmul0 : (U_all (part j) * (U_all (part j))ᵀ) = 0 := by
        ext a b; simp [Matrix.mul_apply, h0]
      simp [hmul0]
    exact ((findVoronoiSets_spec hk A res.2.2.2 j).1 s₀).trans (hle_x.trans_eq heq_0.symm)

/-- One iteration of `\mathsf{adaptCVOD}` never increases `adaptCvodIterEnergy`. -/
theorem cvodEnergy_adaptCvodStep_le {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) (t : ℕ) :
    adaptCvodIterEnergy A hr_pos hrA part₀ (t + 1) ≤
      adaptCvodIterEnergy A hr_pos hrA part₀ t := by
  let prev := adaptCvodIter A hr_pos hrA part₀ t
  let hr_s0 := le_trans hrA (rank_le_totalBlockSVSlots A prev.2)
  let res0 := updateCentroidsAdapt A prev.2 hr_s0
  let hk0 : 0 < res0.1 := updateCentroidsAdapt_pos A prev.2 hr_pos hr_s0
  let p₁ := findVoronoiSets hk0 A res0.2.2.2
  let hr_s1 := le_trans hrA (rank_le_totalBlockSVSlots A p₁)
  have hU0 : ∀ i, (res0.2.2.2 i).IsOrthonormalCols := fun i ↦
    (updateCentroidsAdapt_isTopLeftSingularBasis A prev.2 hr_s0 i).1
  have hsum0 : ∑ i : Fin res0.1, res0.2.2.1 i = r :=
    adaptCvodResult_dim_sum A hr_pos hrA part₀ t
  have hopt := cvodEnergy_updateCentroidsAdapt_le A p₁ hr_s1 res0.2.2.1 hsum0 res0.2.2.2 hU0
  have hvor := cvodEnergy_adaptStep_part_le A p₁ hr_pos hr_s1
  have hnext : adaptCvodIter A hr_pos hrA part₀ (t + 1) = ⟨res0.1, p₁⟩ :=
    adaptCvodIter_succ A hr_pos hrA part₀ t
  have he_succ : adaptCvodIterEnergy A hr_pos hrA part₀ (t + 1) =
      adaptCvodStateEnergy A hr_pos hrA ⟨res0.1, p₁⟩ :=
    congrArg (adaptCvodStateEnergy A hr_pos hrA) hnext
  exact he_succ.trans_le (hvor.trans hopt)

/-- Along `adaptCvodIter`, the energy sequence is antitone in the iteration index. -/
theorem adaptCvodIterEnergy_antitone {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀) :
    Antitone (adaptCvodIterEnergy A hr_pos hrA part₀) :=
  antitone_nat_of_succ_le (cvodEnergy_adaptCvodStep_le A hr_pos hrA part₀)

/-- For every `ε > 0`, the `\mathsf{adaptCVOD}` while-loop stopping condition `\Delta^{j-1} ≤ ε`
is satisfied in finitely many steps. -/
theorem adaptCvod_exists_tol {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, adaptCvodIterEnergy A hr_pos hrA part₀ t -
      adaptCvodIterEnergy A hr_pos hrA part₀ (t + 1) ≤ ε :=
  exists_tol_of_nonneg (adaptCvodIterEnergy_nonneg A hr_pos hrA part₀) hε

/-- Stopping iteration count of `\mathsf{adaptCVOD}` under tolerance `ε > 0` (at least `2`
iterations since `\Delta^1 = \Delta^0 = ε + 1 > ε`). -/
noncomputable def adaptCvodStopIter {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀)
    {ε : ℝ} (hε : 0 < ε) : ℕ :=
  Nat.find (adaptCvod_exists_tol A hr_pos hrA part₀ hε) + 2

/-- Full `\mathsf{adaptCVOD}` algorithm with `\Delta^{j-1} > ε` while-loop termination. -/
@[expose] noncomputable def adaptCvod {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀)
    {ε : ℝ} (hε : 0 < ε) :
    Σ (k_tilde : ℕ), (Fin n → Fin k_tilde) × (Fin k_tilde → ℕ) :=
  adaptCvodResult A hr_pos hrA part₀ (adaptCvodStopIter A hr_pos hrA part₀ hε - 1)

/-- Stopping specification of `adaptCvod`: at least `2` iterations are executed, every prior step
has energy drop `> ε`, and the final energy drop satisfies `≤ ε`. -/
theorem adaptCvod_tol_spec {m n r k₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr_pos : 0 < r) (hrA : r ≤ A.rank) (part₀ : Fin n → Fin k₀)
    {ε : ℝ} (hε : 0 < ε) :
    2 ≤ adaptCvodStopIter A hr_pos hrA part₀ hε ∧
    (∀ t < adaptCvodStopIter A hr_pos hrA part₀ hε - 2,
      ε < adaptCvodIterEnergy A hr_pos hrA part₀ t -
        adaptCvodIterEnergy A hr_pos hrA part₀ (t + 1)) ∧
    adaptCvodIterEnergy A hr_pos hrA part₀ (adaptCvodStopIter A hr_pos hrA part₀ hε - 2) -
      adaptCvodIterEnergy A hr_pos hrA part₀ (adaptCvodStopIter A hr_pos hrA part₀ hε - 1) ≤ ε := by
  let N := Nat.find (adaptCvod_exists_tol A hr_pos hrA part₀ hε)
  refine ⟨Nat.le_add_left 2 N, fun t ht ↦ ?_, ?_⟩
  · exact not_le.mp (Nat.find_min (adaptCvod_exists_tol A hr_pos hrA part₀ hε)
      (by simpa [adaptCvodStopIter] using ht))
  · simpa [adaptCvodStopIter, Nat.add_sub_cancel] using
      Nat.find_spec (adaptCvod_exists_tol A hr_pos hrA part₀ hε)

end AdaptCVOD

/-! ### Partitioned CSSP (`PartitionedCSSP`) -/

section PartitionedCSSP

/-- Predicate characterizing a CSSP column-selection algorithm `\mathcal{M}_{\mathsf{CSSP}}`
that returns `d` linearly independent columns whenever `d ≤ B.rank`. -/
def IsValidCSSPSelector
    (cssp : ∀ {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p],
      Matrix m p ℝ → (d : ℕ) → d ≤ Fintype.card p → (Fin d → p)) : Prop :=
  ∀ {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (B : Matrix m p ℝ) {d : ℕ} (hd_card : d ≤ Fintype.card p),
    d ≤ B.rank → (B.submatrix id (cssp B d hd_card)).rank = d

/-- Definitional unfolding of `IsValidCSSPSelector`. -/
theorem isValidCSSPSelector_def
    (cssp : ∀ {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p],
      Matrix m p ℝ → (d : ℕ) → d ≤ Fintype.card p → (Fin d → p)) :
    IsValidCSSPSelector cssp ↔
      ∀ {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
        (B : Matrix m p ℝ) {d : ℕ} (hd_card : d ≤ Fintype.card p),
        d ≤ B.rank → (B.submatrix id (cssp B d hd_card)).rank = d := Iff.rfl

/-- Helper lemma: any `m × p` matrix `B` of rank `≥ d` admits a `d`-column submatrix of rank
`d`. -/
theorem exists_col_submatrix_rank_eq {m p : Type} [Finite m] [Fintype p]
    (B : Matrix m p ℝ) {d : ℕ} (hd : d ≤ B.rank) :
    ∃ f : Fin d → p, (B.submatrix id f).rank = d := by
  classical
  let _instM : Fintype m := Fintype.ofFinite m
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℝ (Set.range Bᵀ.row)
  have hs_fin : s.Finite := hs_indep.finite
  let fs := hs_fin.toFinset
  have hfs_coe : (fs : Set (m → ℝ)) = s := hs_fin.coe_toFinset
  have hcard_ge : d ≤ fs.card := by
    have h1 : B.rank = Module.finrank ℝ (Submodule.span ℝ (Set.range Bᵀ.row)) := by
      rw [← Matrix.rank_transpose B, Matrix.rank_eq_finrank_span_row]
    have h2 : Module.finrank ℝ (Submodule.span ℝ s) = fs.card := by
      have hindep_fs : LinearIndependent ℝ (fun x : fs ↦ (x : m → ℝ)) :=
        hs_indep.comp (fun x : fs ↦ ⟨x.1, hfs_coe ▸ x.2⟩) fun _ _ h ↦
          Subtype.ext (Subtype.mk.inj h)
      have hrange : Set.range (fun x : fs ↦ (x : m → ℝ)) = s := by ext v; simp [← hfs_coe]
      rw [← hrange, finrank_span_eq_card hindep_fs, Fintype.card_coe]
    rw [← hs_span, h2] at h1; omega
  let e : Fin fs.card ≃ fs := (finCongr (Fintype.card_coe fs).symm).trans (Fintype.equivFin fs).symm
  let emb : Fin d → fs := fun t ↦ e (Fin.castLE hcard_ge t)
  have hmem : ∀ t : Fin d, (emb t).1 ∈ Set.range Bᵀ.row := fun t ↦ hs_sub (hfs_coe ▸ (emb t).2)
  let f : Fin d → p := fun t ↦ Classical.choose (hmem t)
  have hf_spec : ∀ t : Fin d, Bᵀ.row (f t) = (emb t).1 := fun t ↦ Classical.choose_spec (hmem t)
  have hindep : LinearIndependent ℝ (fun t : Fin d ↦ (B.submatrix id f)ᵀ.row t) := by
    have hrow : (fun t : Fin d ↦ (B.submatrix id f)ᵀ.row t) =
        fun t : Fin d ↦ ((⟨(emb t).1, hfs_coe ▸ (emb t).2⟩ : s) : m → ℝ) := by
      ext t i; simp [Matrix.row_apply, Matrix.transpose_apply, Matrix.submatrix_apply, ← hf_spec t]
    rw [hrow]
    exact hs_indep.comp (fun t : Fin d ↦ ⟨(emb t).1, hfs_coe ▸ (emb t).2⟩) fun _ _ hab ↦
      Fin.castLE_injective hcard_ge (e.injective (Subtype.ext (Subtype.mk.inj hab)))
  refine ⟨f, ?_⟩
  rw [← Matrix.rank_transpose (B.submatrix id f), Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card hindep, Fintype.card_fin]

/-- Constructive CSSP selector returning `d` linearly independent columns whenever `d ≤ B.rank`. -/
@[nolint unusedArguments]
noncomputable def greedyCSSP :
    ∀ {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p],
      Matrix m p ℝ → (d : ℕ) → d ≤ Fintype.card p → (Fin d → p) :=
  fun {m p} _ _ _ _ B d hd_card ↦
    if h : d ≤ B.rank then Classical.choose (exists_col_submatrix_rank_eq B h)
    else if hd0 : d = 0 then fun i ↦ Fin.elim0 (hd0 ▸ i)
    else
      fun _ ↦ @Classical.arbitrary p (Fintype.card_pos_iff.mp (by omega))

/-- Definitional expansion of `greedyCSSP`. -/
theorem greedyCSSP_def {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (B : Matrix m p ℝ) (d : ℕ) (hd_card : d ≤ Fintype.card p) :
    greedyCSSP B d hd_card =
      if h : d ≤ B.rank then Classical.choose (exists_col_submatrix_rank_eq B h)
      else if hd0 : d = 0 then fun i ↦ Fin.elim0 (hd0 ▸ i)
      else fun _ ↦ @Classical.arbitrary p (Fintype.card_pos_iff.mp (by omega)) := by rfl

/-- `greedyCSSP` satisfies `IsValidCSSPSelector`. -/
theorem greedyCSSP_isValid : IsValidCSSPSelector greedyCSSP := by
  intro m p _ _ _ _ B d _ hd
  simp only [greedyCSSP]
  split_ifs
  exact Classical.choose_spec (exists_col_submatrix_rank_eq B hd)

/-- Permutation sorting cluster indices `Fin k` in ascending order of centroid rank
`(U i).rank`. -/
noncomputable def sortClusterPerm {m k : ℕ} {d : Fin k → ℕ}
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) : Equiv.Perm (Fin k) :=
  Tuple.sort (fun i ↦ (U i).rank)

/-- Definitional expansion of `sortClusterPerm`. -/
theorem sortClusterPerm_def {m k : ℕ} {d : Fin k → ℕ}
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) :
    sortClusterPerm U = Tuple.sort (fun i ↦ (U i).rank) := by rfl

/-- `sortClusterPerm U` orders cluster centroids by nondecreasing rank. -/
theorem monotone_rank_sortClusterPerm {m k : ℕ} {d : Fin k → ℕ}
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) :
    Monotone (fun i ↦ (U (sortClusterPerm U i)).rank) :=
  Tuple.monotone_sort (fun i ↦ (U i).rank)

/-- Inductive step helper selecting columns across the first `s` sorted clusters of
`\mathsf{PartitionedCSSP}`. -/
noncomputable def prefixStepIdx {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i)) :
    (s : ℕ) → (hs : s ≤ k) →
      (Σ t : Fin s, Fin (d (σ ⟨t.1, Nat.lt_of_lt_of_le t.2 hs⟩))) → Fin n
  | 0, _, idx => Fin.elim0 idx.1
  | s + 1, hs, ⟨t, c⟩ =>
    let prev := prefixStepIdx A part d σ cssp hd_card s (Nat.le_of_succ_le hs)
    let C_prev := A.submatrix id prev
    let P_perp : Matrix (Fin m) (Fin m) ℝ := 1 - C_prev * C_prev.pinv
    let i_s : Fin k := σ ⟨s, hs⟩
    let V_tilde := P_perp * blockMatrix A part i_s
    let J_s : Fin (d i_s) → BlockCols part i_s := cssp V_tilde (d i_s) (hd_card i_s)
    if h : t.1 = s then
      (J_s (c.cast (by
        have hidx : (⟨t.1, Nat.lt_of_lt_of_le t.2 hs⟩ : Fin k) = ⟨s, hs⟩ := Fin.ext h
        rw [hidx]))).1
    else
      prev ⟨⟨t.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp t.2) h⟩, c⟩

@[simp]
theorem prefixStepIdx_zero {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (hs : 0 ≤ k) (idx : Σ t : Fin 0, Fin (d (σ ⟨t.1, Nat.lt_of_lt_of_le t.2 hs⟩))) :
    prefixStepIdx A part d σ cssp hd_card 0 hs idx = Fin.elim0 idx.1 := by rfl

@[simp]
theorem prefixStepIdx_succ {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s + 1 ≤ k)
    (t : Fin (s + 1)) (c : Fin (d (σ ⟨t.1, Nat.lt_of_lt_of_le t.2 hs⟩))) :
    prefixStepIdx A part d σ cssp hd_card (s + 1) hs ⟨t, c⟩ =
      let prev := prefixStepIdx A part d σ cssp hd_card s (Nat.le_of_succ_le hs)
      let C_prev := A.submatrix id prev
      let P_perp : Matrix (Fin m) (Fin m) ℝ := 1 - C_prev * C_prev.pinv
      let i_s : Fin k := σ ⟨s, hs⟩
      let V_tilde := P_perp * blockMatrix A part i_s
      let J_s : Fin (d i_s) → BlockCols part i_s := cssp V_tilde (d i_s) (hd_card i_s)
      if h : t.1 = s then
        (J_s (c.cast (by
          have hidx : (⟨t.1, Nat.lt_of_lt_of_le t.2 hs⟩ : Fin k) = ⟨s, hs⟩ := Fin.ext h
          rw [hidx]))).1
      else
        prev ⟨⟨t.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp t.2) h⟩, c⟩ := by rfl

/-- The accumulated column matrix `C_{<s}` after `s` steps of `\mathsf{PartitionedCSSP}`. -/
noncomputable def partitionedCSSPPrevMatrix {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s ≤ k) :
    Matrix (Fin m) (Σ t : Fin s, Fin (d (σ ⟨t.1, Nat.lt_of_lt_of_le t.2 hs⟩))) ℝ :=
  A.submatrix id (prefixStepIdx A part d σ cssp hd_card s hs)

/-- Definitional expansion of `partitionedCSSPPrevMatrix`. -/
theorem partitionedCSSPPrevMatrix_def {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s ≤ k) :
    partitionedCSSPPrevMatrix A part d σ cssp hd_card s hs =
      A.submatrix id (prefixStepIdx A part d σ cssp hd_card s hs) := by rfl

/-- The projected block `\tilde{V}_s = (I_m - C_{<s} C_{<s}⁺) V_{σ(s)}` at step `s < k` of
`\mathsf{PartitionedCSSP}`. -/
noncomputable def partitionedCSSPProjectedBlock {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s < k) :
    Matrix (Fin m) (BlockCols part (σ ⟨s, hs⟩)) ℝ :=
  let C_prev := partitionedCSSPPrevMatrix A part d σ cssp hd_card s (Nat.le_of_succ_le hs)
  (1 - C_prev * C_prev.pinv) * blockMatrix A part (σ ⟨s, hs⟩)

/-- Definitional expansion of `partitionedCSSPProjectedBlock`. -/
theorem partitionedCSSPProjectedBlock_def {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s < k) :
    partitionedCSSPProjectedBlock A part d σ cssp hd_card s hs =
      (1 - partitionedCSSPPrevMatrix A part d σ cssp hd_card s (Nat.le_of_succ_le hs) *
        (partitionedCSSPPrevMatrix A part d σ cssp hd_card s (Nat.le_of_succ_le hs)).pinv) *
        blockMatrix A part (σ ⟨s, hs⟩) := by rfl

/-- Local block column selection `\mathcal{J}_s` at step `s < k` of
`\mathsf{PartitionedCSSP}`. -/
noncomputable def partitionedCSSPLocalIdx {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s < k) :
    Fin (d (σ ⟨s, hs⟩)) → BlockCols part (σ ⟨s, hs⟩) :=
  cssp (partitionedCSSPProjectedBlock A part d σ cssp hd_card s hs) (d (σ ⟨s, hs⟩))
    (hd_card (σ ⟨s, hs⟩))

/-- Definitional expansion of `partitionedCSSPLocalIdx`. -/
theorem partitionedCSSPLocalIdx_def {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s < k) :
    partitionedCSSPLocalIdx A part d σ cssp hd_card s hs =
      cssp (partitionedCSSPProjectedBlock A part d σ cssp hd_card s hs) (d (σ ⟨s, hs⟩))
        (hd_card (σ ⟨s, hs⟩)) := by rfl

/-- Local selected submatrix `C_{σ(s)} = V_{σ(s)}(:, \mathcal{J}_s)` at step `s < k`. -/
noncomputable def partitionedCSSPLocalMatrix {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s < k) :
    Matrix (Fin m) (Fin (d (σ ⟨s, hs⟩))) ℝ :=
  (blockMatrix A part (σ ⟨s, hs⟩)).submatrix id
    (partitionedCSSPLocalIdx A part d σ cssp hd_card s hs)

/-- Definitional expansion of `partitionedCSSPLocalMatrix`. -/
theorem partitionedCSSPLocalMatrix_def {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s < k) :
    partitionedCSSPLocalMatrix A part d σ cssp hd_card s hs =
      (blockMatrix A part (σ ⟨s, hs⟩)).submatrix id
        (partitionedCSSPLocalIdx A part d σ cssp hd_card s hs) := by rfl

/-- Prefix entries of `partitionedCSSPPrevMatrix` at step `s + 1` agree with step `s`. -/
theorem partitionedCSSPPrevMatrix_succ_castSucc {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s + 1 ≤ k) (r : Fin m)
    (t' : Fin s)
    (c : Fin (d (σ ⟨t'.castSucc.1, Nat.lt_of_lt_of_le t'.castSucc.2 hs⟩))) :
    partitionedCSSPPrevMatrix A part d σ cssp hd_card (s + 1) hs r ⟨t'.castSucc, c⟩ =
      partitionedCSSPPrevMatrix A part d σ cssp hd_card s (Nat.le_of_succ_le hs) r ⟨t', c⟩ := by
  dsimp only [partitionedCSSPPrevMatrix, Matrix.submatrix_apply, id_eq, prefixStepIdx]
  rw [dite_eq_right (by simp [t'.isLt.ne])]
  rfl

/-- Last-block entries of `partitionedCSSPPrevMatrix` at step `s + 1` agree with
`partitionedCSSPLocalMatrix` at step `s`. -/
theorem partitionedCSSPPrevMatrix_succ_last {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (s : ℕ) (hs : s + 1 ≤ k) (r : Fin m)
    (c : Fin (d (σ ⟨(Fin.last s).1, Nat.lt_of_lt_of_le (Fin.last s).2 hs⟩))) :
    partitionedCSSPPrevMatrix A part d σ cssp hd_card (s + 1) hs r ⟨Fin.last s, c⟩ =
      partitionedCSSPLocalMatrix A part d σ cssp hd_card s hs r c := by
  dsimp only [partitionedCSSPPrevMatrix, partitionedCSSPLocalMatrix, partitionedCSSPLocalIdx,
    partitionedCSSPProjectedBlock, blockMatrix_apply, Matrix.submatrix_apply, id_eq, prefixStepIdx]
  rw [dite_eq_left (Fin.val_last s)]
  rfl

/-- Selected column-index map into `Fin n` returned by `\mathsf{PartitionedCSSP}`. -/
noncomputable def partitionedCSSPIdx {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p')) :
    (Σ s : Fin k, Fin (d (sortClusterPerm U s))) → Fin n :=
  fun ⟨s, c⟩ ↦ prefixStepIdx A part d (sortClusterPerm U) cssp hd_card k le_rfl ⟨s, c⟩

/-- Definitional expansion of `partitionedCSSPIdx`. -/
theorem partitionedCSSPIdx_def {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (idx : Σ s : Fin k, Fin (d (sortClusterPerm U s))) :
    partitionedCSSPIdx A part d hd_card U cssp idx =
      prefixStepIdx A part d (sortClusterPerm U) cssp hd_card k le_rfl idx := by rfl

/-- Algorithm `\mathsf{PartitionedCSSP}`: sorts clusters by `rank(U_i)` and sequentially selects
`d_{σ(s)}` columns from each orthogonalized block `\tilde{V}_s`. -/
noncomputable def partitionedCSSP {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p')) :
    Matrix (Fin m) (Σ s : Fin k, Fin (d (sortClusterPerm U s))) ℝ :=
  A.submatrix id (partitionedCSSPIdx A part d hd_card U cssp)

/-- Definitional expansion of `partitionedCSSP`. -/
theorem partitionedCSSP_def {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p')) :
    partitionedCSSP A part d hd_card U cssp =
      A.submatrix id (partitionedCSSPIdx A part d hd_card U cssp) := by rfl

/-- Full output of `\mathsf{PartitionedCSSP}` coincides with `partitionedCSSPPrevMatrix` after
all `k` steps. -/
theorem partitionedCSSP_eq_prevMatrix {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p')) :
    partitionedCSSP A part d hd_card U cssp =
      partitionedCSSPPrevMatrix A part d (sortClusterPerm U) cssp hd_card k le_rfl := by
  rfl

/-- Each global column index selected by `\mathsf{PartitionedCSSP}` agrees with the corresponding
local block column index at step `s`. -/
theorem partitionedCSSPIdx_eq_localIdx {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (s : Fin k) (c : Fin (d (sortClusterPerm U s))) :
    partitionedCSSPIdx A part d hd_card U cssp ⟨s, c⟩ =
      (partitionedCSSPLocalIdx A part d (sortClusterPerm U) cssp hd_card s.1 s.2 c).1 := by
  revert c; set σ := sortClusterPerm U; intro c
  have hprefix_mono : ∀ {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (hab : a ≤ b)
      (t : Fin a) (c' : Fin (d (σ ⟨t.1, Nat.lt_of_lt_of_le t.2 ha⟩))),
      prefixStepIdx A part d σ cssp hd_card b hb ⟨⟨t.1, Nat.lt_of_lt_of_le t.2 hab⟩, c'⟩ =
        prefixStepIdx A part d σ cssp hd_card a ha ⟨t, c'⟩ := by
    intro a b ha hb hab; induction hab with
    | refl => intro t' c'; rfl
    | @step b' hab' ih =>
      intro t' c'
      have hne : (⟨t'.1, Nat.lt_of_lt_of_le t'.2 (Nat.le_succ_of_le hab')⟩ : Fin (b' + 1)).1 ≠
          b' := by simpa using (Nat.lt_of_lt_of_le t'.2 hab').ne
      simp only [prefixStepIdx, dite_eq_right hne]
      exact ih (Nat.le_of_succ_le hb) t' c'
  have htop : ∀ (s' : ℕ) (hs' : s' < k) (c' : Fin (d (σ ⟨s', hs'⟩))),
      prefixStepIdx A part d σ cssp hd_card (s' + 1) hs' ⟨⟨s', Nat.lt_succ_self s'⟩, c'⟩ =
        (partitionedCSSPLocalIdx A part d σ cssp hd_card s' hs' c').1 := by
    intro s' hs' c'
    simp [prefixStepIdx, partitionedCSSPLocalIdx, partitionedCSSPProjectedBlock,
      partitionedCSSPPrevMatrix]
  exact (hprefix_mono s.2 le_rfl s.2 ⟨s.1, Nat.lt_succ_self s.1⟩ c).trans (htop s.1 s.2 c)

/-- Every local selected matrix `C_{σ(s)}` is a column submatrix of the full output `C` of
`\mathsf{PartitionedCSSP}`. -/
theorem partitionedCSSPLocalMatrix_eq_submatrix {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (s : Fin k) :
    ∃ f : Fin (d (sortClusterPerm U s)) → Σ t : Fin k, Fin (d (sortClusterPerm U t)),
      partitionedCSSPLocalMatrix A part d (sortClusterPerm U) cssp hd_card s.1 s.2 =
        (partitionedCSSP A part d hd_card U cssp).submatrix id f := by
  refine ⟨fun c ↦ ⟨s, c⟩, ?_⟩; ext r c
  simp only [partitionedCSSPLocalMatrix, blockMatrix_apply, Matrix.submatrix_apply, id_eq,
    partitionedCSSP]
  rw [partitionedCSSPIdx_eq_localIdx]

end PartitionedCSSP

end Papers.arxiv_2403_00121
