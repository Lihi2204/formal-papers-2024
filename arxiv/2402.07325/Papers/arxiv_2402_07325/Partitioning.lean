module

/- Source paper attribution (adapted work):
Title: Adaptive Voronoi-based Column Selection Methods for Interpretable
Dimensionality Reduction
Authors: Maria Emelianenko, Guy B. Oldaker IV
Source: arXiv:2402.07325 (publication date 2024-02-11), https://arxiv.org/abs/2402.07325
Copyright: Copyright (c) 2024 Maria Emelianenko, Guy B. Oldaker IV
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.ColumnSamplingSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.Block

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Voronoi Column Partitioning and Fixed-Rank Subspace Clustering

Formalization of Sections 2 and 3 of Emelianenko and Oldaker IV, *Adaptive Voronoi-based Column
Selection Methods for Interpretable Dimensionality Reduction* (`arXiv:2402.07325`, 2024-02-11),
covering CSSP residual objectives, column shifting and block-diagonal cluster notation, orthogonal
projectors, CVOD and VQPCA energy functionals, optimality and uniqueness of sample-mean residual
shifts, exact Voronoi assignment, fixed-rank left-singular-vector
centroid updates, Eckart–Young optimality, and monotone energy
descent and finite stopping for `\label{alg:CVOD}` and VQPCA.

## Main declarations

* `VoronoiDeim.matrixSubCol`, `VoronoiDeim.submatrixCols`, `VoronoiDeim.csspFrobResidual`,
  `VoronoiDeim.csspL2Residual`: CSSP residuals and Section 2.1 matrix column shifting.
* `VoronoiDeim.IsOrthProj`, `VoronoiDeim.exists_isOrthonormalCols_of_isOrthProj`,
  `VoronoiDeim.rank_blockDiagonal'`, `VoronoiDeim.frobenius_norm_blockDiagonal'_sq`,
  `VoronoiDeim.frobenius_norm_sub_blockDiagonal'_mul_sq`: orthogonal projectors, orthonormal factor
  extraction, and block-diagonal energy splitting.
* `VoronoiDeim.clusterMatrix`, `VoronoiDeim.clusterMean`, `VoronoiDeim.cvodEnergy`,
  `VoronoiDeim.vqpcaEnergy`, `VoronoiDeim.vqpcaEnergy_optimalShift_le`,
  `VoronoiDeim.vqpcaEnergy_eq_min_iff_of_nonempty`: cluster partition objectives and global
  optimality (and uniqueness on nonempty clusters) of `(I - Θᵢ) x̄ᵢ`.
* `VoronoiDeim.findVoronoiSets`, `VoronoiDeim.topLeftSingularCols`,
  `VoronoiDeim.topLeftSingularCols_optimal_orthProj`, `VoronoiDeim.updateCentroidsFixed`,
  `VoronoiDeim.cvodStep`, `VoronoiDeim.vqpcaStep`, `VoronoiDeim.cvodEnergy_cvodStep_le`,
  `VoronoiDeim.vqpcaEnergy_vqpcaStep_le`, `VoronoiDeim.exists_cvod_delta_le`,
  `VoronoiDeim.exists_vqpca_delta_le`: exact Voronoi assignment with smallest-index tie-breaking,
  Eckart–Young optimality of left singular vectors, monotone descent, and stopping guarantees.

## Source correspondence

* Section 2 (CSSP, lines 106–129): `VoronoiDeim.csspFrobResidual`, `VoronoiDeim.csspL2Residual`,
  `VoronoiDeim.matrixSubCol`, `VoronoiDeim.submatrixCols`.
* Section 3.1 (`\label{alg:CVOD}`, lines 138–199): `VoronoiDeim.IsOrthProj`,
  `VoronoiDeim.cvodEnergy`, `VoronoiDeim.cvodStep`, `VoronoiDeim.cvodEnergy_cvodStep_le`,
  `VoronoiDeim.exists_cvod_delta_le`.
* Section 3.2 (VQPCA, lines 244–262) & `\label{alg:findvoronoisets}` (lines 300–333):
  `VoronoiDeim.clusterMean`, `VoronoiDeim.vqpcaEnergy`, `VoronoiDeim.vqpcaEnergy_optimalShift_le`,
  `VoronoiDeim.vqpcaEnergy_eq_min_iff_of_nonempty`, `VoronoiDeim.findVoronoiSets`,
  `VoronoiDeim.voronoiDist_findVoronoiSets_le`, `VoronoiDeim.findVoronoiSets_le_of_eq`,
  `VoronoiDeim.vqpcaStep`, `VoronoiDeim.vqpcaEnergy_vqpcaStep_le`,
  `VoronoiDeim.exists_vqpca_delta_le`.
* Subroutine `\label{updatecentroidsfixed}` (lines 357–381): `VoronoiDeim.topLeftSingularCols`,
  `VoronoiDeim.topLeftSingularCols_optimal_orthProj`, `VoronoiDeim.updateCentroidsFixed`.

## Formalization Notes

None in Sections 2–3 (beyond minor typographical typos such as norm subscript `s` for `2` on
line 141); substantive statement discrepancies in Sections 5 and 7 are documented in
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2402_07325

/-! ### 1. Matrix Column Shifting, Submatrices, and CSSP Objectives -/

section BasicNotation

/-- Shift every column of `B : Matrix m n ℝ` by subtracting `x : m → ℝ`, matching `B - x` in
Section 2.1. -/
def matrixSubCol {m n : Type*} (B : Matrix m n ℝ) (x : m → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ B i j - x i

/-- Definitional formula for `VoronoiDeim.matrixSubCol`. -/
theorem matrixSubCol_def {m n : Type*} (B : Matrix m n ℝ) (x : m → ℝ) :
    matrixSubCol B x = Matrix.of fun i j ↦ B i j - x i := rfl

@[simp, grind =]
theorem matrixSubCol_apply {m n : Type*} (B : Matrix m n ℝ) (x : m → ℝ) (i : m) (j : n) :
    matrixSubCol B x i j = B i j - x i := rfl

@[simp, grind =]
theorem matrixSubCol_zero {m n : Type*} (B : Matrix m n ℝ) :
    matrixSubCol B (0 : m → ℝ) = B := by
  ext i j; simp

/-- Column-selection submatrix `A.submatrix id idx` selecting `r` columns from `A`. -/
def submatrixCols {m n : Type*} (A : Matrix m n ℝ) {r : ℕ} (idx : Fin r → n) :
    Matrix m (Fin r) ℝ :=
  A.submatrix id idx

/-- Definitional formula for `Papers.arxiv_2402_07325.submatrixCols`. -/
theorem submatrixCols_def {m n : Type*} (A : Matrix m n ℝ) {r : ℕ} (idx : Fin r → n) :
    submatrixCols A idx = A.submatrix id idx := rfl

@[simp, grind =]
theorem submatrixCols_apply {m n : Type*} (A : Matrix m n ℝ) {r : ℕ} (idx : Fin r → n)
    (i : m) (j : Fin r) : submatrixCols A idx i j = A i (idx j) := rfl

section
open scoped Matrix.Norms.Frobenius

/-- CSSP Frobenius objective `‖(1 - C * C.pinv) * A‖_F` from Section 2. -/
noncomputable def csspFrobResidual {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    [DecidableEq m] (A : Matrix m n ℝ) (C : Matrix m c ℝ) : ℝ :=
  ‖(1 - C * C.pinv) * A‖

/-- Definitional formula for `Papers.arxiv_2402_07325.csspFrobResidual`. -/
theorem csspFrobResidual_def {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    [DecidableEq m] (A : Matrix m n ℝ) (C : Matrix m c ℝ) :
    csspFrobResidual A C = ‖(1 - C * C.pinv) * A‖ := rfl

end

section
open scoped Matrix.Norms.L2Operator

/-- CSSP Euclidean spectral objective `‖(1 - C * C.pinv) * A‖_2` from Section 2. -/
noncomputable def csspL2Residual {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (C : Matrix m c ℝ) : ℝ :=
  ‖(1 - C * C.pinv) * A‖

/-- Definitional formula for `Papers.arxiv_2402_07325.csspL2Residual`. -/
theorem csspL2Residual_def {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (C : Matrix m c ℝ) :
    csspL2Residual A C = ‖(1 - C * C.pinv) * A‖ := rfl

end

end BasicNotation

/-! ### 2. Orthogonal Projectors and Block-Diagonal Matrix Calculus -/

section OrthProj

/-- A square real matrix `Θ` is an *orthogonal projector* if it is symmetric (`Θᵀ = Θ`) and
idempotent (`Θ * Θ = Θ`). -/
def IsOrthProj {ι : Type*} [Fintype ι] (Θ : Matrix ι ι ℝ) : Prop :=
  Θᵀ = Θ ∧ Θ * Θ = Θ

/-- Definitional formula for `Papers.arxiv_2402_07325.IsOrthProj`. -/
theorem isOrthProj_def {ι : Type*} [Fintype ι] (Θ : Matrix ι ι ℝ) :
    IsOrthProj Θ ↔ Θᵀ = Θ ∧ Θ * Θ = Θ := Iff.rfl

@[simp, grind =]
theorem isOrthProj_iff {ι : Type*} [Fintype ι] {Θ : Matrix ι ι ℝ} :
    IsOrthProj Θ ↔ Θᵀ = Θ ∧ Θ * Θ = Θ := Iff.rfl

/-- The zero matrix is an orthogonal projector. -/
theorem isOrthProj_zero {ι : Type*} [Fintype ι] :
    IsOrthProj (0 : Matrix ι ι ℝ) := by
  simp [IsOrthProj]

/-- The identity matrix is an orthogonal projector. -/
theorem isOrthProj_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsOrthProj (1 : Matrix ι ι ℝ) := by
  simp [IsOrthProj]

/-- Any `U * Uᵀ` formed from an orthonormal-column matrix `U` (`Uᵀ * U = 1`) is an orthogonal
projector. -/
theorem isOrthProj_mul_transpose_of_isOrthonormalCols {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] {U : Matrix ι d ℝ} (hU : Uᵀ * U = 1) :
    IsOrthProj (U * Uᵀ) := by
  refine ⟨by simp [Matrix.transpose_mul], ?_⟩
  rw [Matrix.mul_assoc U Uᵀ (U * Uᵀ), ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul]

/-- The range projector `C * C.pinv` of any real matrix `C` is an orthogonal projector. -/
theorem isOrthProj_mul_pinv {m c : Type*} [Fintype m] [Fintype c] (C : Matrix m c ℝ) :
    IsOrthProj (C * C.pinv) := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_pinv C
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.pinv C C.pinv, Matrix.pinv_mul_self_mul_pinv]

/-- For an orthonormal-column matrix `U : Matrix ι (Fin d) ℝ` (`Uᵀ * U = 1`), `U * Uᵀ` has rank
`d`. -/
theorem rank_mul_transpose_of_isOrthonormalCols {ι : Type*} [Fintype ι] {d : ℕ}
    {U : Matrix ι (Fin d) ℝ} (hU : Uᵀ * U = 1) : (U * Uᵀ).rank = d := by
  classical
  refine le_antisymm ((Matrix.rank_mul_le_left U Uᵀ).trans ?_) ?_
  · simpa using U.rank_le_card_width
  · have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).rank = d := by
      rw [Matrix.rank_one, Fintype.card_fin]
    have h2 : (Uᵀ * (U * Uᵀ) * U).rank ≤ (U * Uᵀ).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have h1eq : Uᵀ * (U * Uᵀ) * U = 1 := by
      calc Uᵀ * (U * Uᵀ) * U = (Uᵀ * U) * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU, Matrix.one_mul]
    rw [h1eq, h1] at h2
    exact h2

/-- Spectral decomposition of an orthogonal projector: every `IsOrthProj Θ` factors as `Θ = U * Uᵀ`
for a matrix `U : Matrix ι (Fin Θ.rank) ℝ` with orthonormal columns `Uᵀ * U = 1`. -/
theorem exists_isOrthonormalCols_of_isOrthProj {ι : Type*} [Fintype ι]
    {Θ : Matrix ι ι ℝ} (hΘ : IsOrthProj Θ) :
    ∃ U : Matrix ι (Fin Θ.rank) ℝ, Uᵀ * U = 1 ∧ Θ = U * Uᵀ := by
  classical
  have hS : Θ.toEuclideanLin.IsSymmetric := fun x y ↦ by
    calc ⟪Θ.toEuclideanLin x, y⟫_ℝ
        = ⟪x, LinearMap.adjoint Θ.toEuclideanLin y⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪x, Θᵀ.toEuclideanLin y⟫_ℝ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      _ = ⟪x, Θ.toEuclideanLin y⟫_ℝ := by rw [hΘ.1]
  let hm : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let b := hS.eigenvectorBasis hm
  let ev := hS.eigenvalues hm
  have hev_lin : ∀ j : Fin (Fintype.card ι), Θ.toEuclideanLin (b j) = ev j • b j := fun j ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hS.apply_eigenvectorBasis hm j
  have hev_idem : ∀ j : Fin (Fintype.card ι), ev j = 0 ∨ ev j = 1 := fun j ↦ by
    have he1 := hev_lin j
    have he2 : (Θ * Θ).toEuclideanLin (b j) = (ev j * ev j) • b j := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, he1, map_smul, he1, smul_smul]
    rw [hΘ.2, he1] at he2
    have hmul : ev j = ev j * ev j := by
      have hsub : (ev j - ev j * ev j) • b j = 0 := by rw [sub_smul, he2, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hb0
      · linarith
      · exact absurd hb0 (b.orthonormal.ne_zero j)
    have hfac : ev j * (ev j - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let s1 : Finset (Fin (Fintype.card ι)) := Finset.univ.filter fun j ↦ ev j = 1
  have hspec_sum : ∀ x : EuclideanSpace ℝ ι, Θ.toEuclideanLin x = ∑ j ∈ s1, ⟪b j, x⟫_ℝ • b j := by
    intro x
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    have hterm : ∀ j : Fin (Fintype.card ι),
        Θ.toEuclideanLin (⟪b j, x⟫_ℝ • b j) =
          if ev j = 1 then ⟪b j, x⟫_ℝ • b j else 0 := fun j ↦ by
      rw [map_smul, hev_lin j]
      rcases hev_idem j with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [hterm, ← Finset.sum_filter, s1]
  have hrank : Θ.rank = s1.card := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hrange : LinearMap.range Θ.toEuclideanLin = Submodule.span ℝ (b '' s1) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        rw [hspec_sum x]
        exact Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        refine ⟨b j, ?_⟩
        simpa [(Finset.mem_filter.mp hj).2] using hev_lin j
    rw [hrange]
    have hli : LinearIndependent ℝ (fun j : s1 ↦ b j.1) :=
      b.orthonormal.linearIndependent.comp _ Subtype.coe_injective
    have himg : (b '' (s1 : Set (Fin (Fintype.card ι)))) = Set.range (fun j : s1 ↦ b j.1) := by
      ext y; simp
    rw [himg, finrank_span_eq_card hli, Fintype.card_coe]
  let e : Fin Θ.rank ≃ s1 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrank])).symm
  let U : Matrix ι (Fin Θ.rank) ℝ := Matrix.of fun i t ↦ (b (e t).1).ofLp i
  have hU : Uᵀ * U = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth := orthonormal_iff_ite.mp b.orthonormal (e s).1 (e t).1
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    have heq : ((e s).1 = (e t).1) ↔ s = t := by
      constructor
      · intro h; exact e.injective (Subtype.ext h)
      · intro h; subst h; rfl
    simp only [dotProduct, star_trivial, heq] at horth
    simpa only [Matrix.transpose_apply, U, Matrix.of_apply] using
      (Finset.sum_congr rfl fun i _ ↦ mul_comm ((b (e s).1).ofLp i) ((b (e t).1).ofLp i)).trans
        horth
  refine ⟨U, hU, ?_⟩
  refine Matrix.toEuclideanLin.injective ?_
  ext x row
  rw [hspec_sum x]
  have hUUx : (U * Uᵀ).toEuclideanLin x = ∑ t : Fin Θ.rank, ⟪b (e t).1, x⟫_ℝ • b (e t).1 := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hUUx]
  have hsum_e : ∑ t : Fin Θ.rank, ⟪b (e t).1, x⟫_ℝ • b (e t).1 =
      ∑ j ∈ s1, ⟪b j, x⟫_ℝ • b j := by
    rw [Equiv.sum_comp e (fun j : s1 ↦ ⟪b j.1, x⟫_ℝ • b j.1), Finset.univ_eq_attach,
      Finset.sum_attach s1 (fun j ↦ ⟪b j, x⟫_ℝ • b j)]
  rw [hsum_e]

/-- Block-diagonal matrices preserve `IsOrthProj`. -/
theorem isOrthProj_blockDiagonal' {k : Type*} [Fintype k] [DecidableEq k]
    {m : k → Type*} [∀ i, Fintype (m i)]
    (Θ : ∀ i, Matrix (m i) (m i) ℝ) :
    IsOrthProj (Matrix.blockDiagonal' Θ) ↔ ∀ i, IsOrthProj (Θ i) := by
  classical
  simp only [isOrthProj_iff, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul,
    Matrix.blockDiagonal'_inj, funext_iff, forall_and]

private noncomputable def sigmaFunEquiv {k : Type*} {m : k → Type*} :
    ((Σ i, m i) → ℝ) ≃ₗ[ℝ] (∀ i, m i → ℝ) where
  toFun v i j := v ⟨i, j⟩
  invFun w p := w p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rank of a dependently-typed block-diagonal matrix equals the sum of the block ranks. -/
theorem rank_blockDiagonal' {k : Type*} [Fintype k] [DecidableEq k]
    {m n : k → Type*} [∀ i, Fintype (n i)]
    (M : ∀ i, Matrix (m i) (n i) ℝ) :
    (Matrix.blockDiagonal' M).rank = ∑ i : k, (M i).rank := by
  classical
  let eL : ((Σ i, m i) → ℝ) ≃ₗ[ℝ] (∀ i, m i → ℝ) := sigmaFunEquiv
  let eR : ((Σ i, n i) → ℝ) ≃ₗ[ℝ] (∀ i, n i → ℝ) := sigmaFunEquiv
  let F : (∀ i, n i → ℝ) →ₗ[ℝ] (∀ i, m i → ℝ) := LinearMap.pi fun i ↦
    (M i).mulVecLin.comp (LinearMap.proj i)
  have hcomp :
      eL.toLinearMap ∘ₗ (Matrix.blockDiagonal' M).mulVecLin ∘ₗ eR.symm.toLinearMap = F := by
    refine LinearMap.ext fun w ↦ funext fun i ↦ funext fun row ↦ ?_
    change (∑ p : Σ j, n j, Matrix.blockDiagonal' M ⟨i, row⟩ p * w p.1 p.2) =
      ∑ c : n i, M i row c * w i c
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_eq]
    · intro j _ hij
      exact Finset.sum_eq_zero fun c _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne M _ _ hij.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hrange_M :
      LinearMap.range F = Submodule.pi Set.univ fun i ↦ LinearMap.range (M i).mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_true_left, F]
    constructor
    · rintro ⟨v, rfl⟩ i; exact ⟨v i, rfl⟩
    · intro h; choose v hv using h; exact ⟨v, funext hv⟩
  have hfin : (Matrix.blockDiagonal' M).rank = Module.finrank ℝ (LinearMap.range F) := by
    rw [← hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      LinearEquiv.finrank_map_eq, Matrix.rank]
  let eRange :
      ↥(Submodule.pi Set.univ fun i ↦ LinearMap.range (M i).mulVecLin) ≃ₗ[ℝ]
        ∀ i : k, ↥(LinearMap.range (M i).mulVecLin) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin_block : ∀ i : k, Module.Finite ℝ (LinearMap.range (M i).mulVecLin) :=
    fun i ↦ Module.Finite.range (M i).mulVecLin
  rw [hfin, hrange_M, LinearEquiv.finrank_eq eRange, Module.finrank_pi_fintype]
  rfl

section
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℝ) : ‖X‖ ^ 2 = ∑ a : α, ∑ b : β, X a b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- Squared Frobenius norm of a block-diagonal matrix equals the sum of squared Frobenius norms of
its diagonal blocks. -/
theorem frobenius_norm_blockDiagonal'_sq {k : Type*} [Fintype k] [DecidableEq k]
    {m n : k → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (M : ∀ i, Matrix (m i) (n i) ℝ) :
    ‖Matrix.blockDiagonal' M‖ ^ 2 = ∑ i : k, ‖M i‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hij
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne M _ _ hij.symm, zero_pow two_ne_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Squared Frobenius approximation error of `blockDiagonal' Θ` against `blockDiagonal' Y`
splits additively over the blocks. -/
theorem frobenius_norm_sub_blockDiagonal'_mul_sq {k : Type*} [Fintype k] [DecidableEq k]
    {m n : k → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (Y : ∀ i, Matrix (m i) (n i) ℝ) (Θ : ∀ i, Matrix (m i) (m i) ℝ) :
    ‖Matrix.blockDiagonal' Y - Matrix.blockDiagonal' Θ * Matrix.blockDiagonal' Y‖ ^ 2 =
      ∑ i : k, ‖Y i - Θ i * Y i‖ ^ 2 := by
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub, frobenius_norm_blockDiagonal'_sq]
  simp only [Pi.sub_apply]

end

end OrthProj

/-! ### 3. Cluster Partitions, CVOD and VQPCA Energies, and Optimal Affine Shifts -/

section ClusterEnergies

/-- The cluster submatrix `Vᵢ` consisting of all columns `j` of `A` with `part j = i`. -/
def clusterMatrix {m n k : Type*} (A : Matrix m n ℝ) (part : n → k) (i : k) :
    Matrix m {j : n // part j = i} ℝ :=
  Matrix.of fun row j ↦ A row j.1

/-- Definitional formula for `Papers.arxiv_2402_07325.clusterMatrix`. -/
theorem clusterMatrix_def {m n k : Type*} (A : Matrix m n ℝ) (part : n → k) (i : k) :
    clusterMatrix A part i = Matrix.of fun row j ↦ A row j.1 := rfl

@[simp, grind =]
theorem clusterMatrix_apply {m n k : Type*} (A : Matrix m n ℝ) (part : n → k) (i : k)
    (row : m) (j : {j : n // part j = i}) : clusterMatrix A part i row j = A row j.1 := rfl

/-- Sample mean `x̄ᵢ` of cluster `i`, guarded to `0` when cluster `i` is empty. -/
noncomputable def clusterMean {m n k : Type*} [Fintype n] [DecidableEq k]
    (A : Matrix m n ℝ) (part : n → k) (i : k) : m → ℝ :=
  if 0 < Fintype.card {j : n // part j = i} then
    (Fintype.card {j : n // part j = i} : ℝ)⁻¹ •
      ∑ j : {j : n // part j = i}, fun row ↦ A row j.1
  else 0

/-- Definitional formula for `Papers.arxiv_2402_07325.clusterMean`. -/
theorem clusterMean_def {m n k : Type*} [Fintype n] [DecidableEq k]
    (A : Matrix m n ℝ) (part : n → k) (i : k) :
    clusterMean A part i =
      if 0 < Fintype.card {j : n // part j = i} then
        (Fintype.card {j : n // part j = i} : ℝ)⁻¹ •
          ∑ j : {j : n // part j = i}, fun row ↦ A row j.1
      else 0 := rfl

private lemma sum_sub_clusterMean {m n k : Type*} [Fintype n] [DecidableEq k]
    (A : Matrix m n ℝ) (part : n → k) (i : k) :
    ∑ j : {j : n // part j = i}, ((fun row ↦ A row j.1) - clusterMean A part i) = 0 := by
  by_cases hcard : 0 < Fintype.card {j : n // part j = i}
  · have hne : (Fintype.card {j : n // part j = i} : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
    simp only [clusterMean_def, hcard, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hne, one_smul,
      sub_self]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact absurd (Fintype.card_pos_iff.mpr ⟨j⟩) hcard

private lemma sum_cluster_partition_eq {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (part : n → k) (f : k → n → ℝ) :
    ∑ i : k, ∑ j : {j : n // part j = i}, f i j.1 = ∑ j : n, f (part j) j := by
  let e : (Σ i : k, {j : n // part j = i}) ≃ n := Equiv.sigmaFiberEquiv part
  calc ∑ i : k, ∑ j : {j : n // part j = i}, f i j.1
      = ∑ p : Σ i : k, {j : n // part j = i}, f p.1 p.2.1 :=
        (Fintype.sum_sigma (f := fun p : Σ i : k, {j : n // part j = i} ↦ f p.1 p.2.1)).symm
    _ = ∑ j : n, f (part j) j :=
        Fintype.sum_equiv e _ _ fun ⟨i, j⟩ ↦ by simp [e, j.2]

/-- The CVOD energy functional `𝒢₁ = ∑ j, ‖(I - Θ_{part j}) A_{:, j}‖₂²` from Section 3.1. -/
noncomputable def cvodEnergy {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (part : n → k) (Θ : k → Matrix m m ℝ) : ℝ :=
  ∑ j : n, ‖WithLp.toLp 2 ((1 - Θ (part j)) *ᵥ fun row ↦ A row j)‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2402_07325.cvodEnergy`. -/
theorem cvodEnergy_def {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (part : n → k) (Θ : k → Matrix m m ℝ) :
    cvodEnergy A part Θ =
      ∑ j : n, ‖WithLp.toLp 2 ((1 - Θ (part j)) *ᵥ fun row ↦ A row j)‖ ^ 2 := rfl

/-- Cluster-grouped expansion `∑ i, ∑ x ∈ Vᵢ, ‖(I - Θᵢ) x‖₂²` of `cvodEnergy`. -/
theorem cvodEnergy_eq_sum_clusters {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq k] (A : Matrix m n ℝ) (part : n → k)
    (Θ : k → Matrix m m ℝ) :
    cvodEnergy A part Θ =
      ∑ i : k, ∑ j : {j : n // part j = i},
        ‖WithLp.toLp 2 ((1 - Θ i) *ᵥ fun row ↦ A row j.1)‖ ^ 2 := by
  rw [cvodEnergy_def, ← sum_cluster_partition_eq part
    (fun i j ↦ ‖WithLp.toLp 2 ((1 - Θ i) *ᵥ fun row ↦ A row j)‖ ^ 2)]

section FrobeniusEnergies
open scoped Matrix.Norms.Frobenius

private lemma sum_euclidean_norm_sq_col_eq_frobenius_sq {m c : Type*} [Fintype m] [Fintype c]
    (M : Matrix m c ℝ) :
    (∑ j : c, ‖WithLp.toLp 2 (fun row ↦ M row j)‖ ^ 2) = ‖M‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  simp [sq]

/-- Matrix Frobenius reformulation of `cvodEnergy` from Section 4.1:
`𝒢₁ = ∑ i, ‖(I - Θᵢ) Vᵢ‖_F²`. -/
theorem cvodEnergy_eq_sum_frobenius_sq {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq k] (A : Matrix m n ℝ) (part : n → k)
    (Θ : k → Matrix m m ℝ) :
    cvodEnergy A part Θ =
      ∑ i : k, ‖(1 - Θ i) * clusterMatrix A part i‖ ^ 2 := by
  rw [cvodEnergy_eq_sum_clusters]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let M : Matrix m {j : n // part j = i} ℝ := (1 - Θ i) * clusterMatrix A part i
  have hcol : ∀ j : {j : n // part j = i},
      (1 - Θ i) *ᵥ (fun row ↦ A row j.1) = fun row ↦ M row j := fun j ↦ by
    ext row
    simp only [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, clusterMatrix_apply]
  simp_rw [hcol]
  exact sum_euclidean_norm_sq_col_eq_frobenius_sq M

end FrobeniusEnergies

/-- The VQPCA energy functional `𝒢₂ = ∑ j, ‖β_{part j} - (I - Θ_{part j}) A_{:, j}‖₂²` from
Section 3.2. -/
noncomputable def vqpcaEnergy {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (part : n → k) (Θ : k → Matrix m m ℝ) (β : k → m → ℝ) : ℝ :=
  ∑ j : n, ‖WithLp.toLp 2 (β (part j) - (1 - Θ (part j)) *ᵥ fun row ↦ A row j)‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2402_07325.vqpcaEnergy`. -/
theorem vqpcaEnergy_def {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (part : n → k) (Θ : k → Matrix m m ℝ) (β : k → m → ℝ) :
    vqpcaEnergy A part Θ β =
      ∑ j : n, ‖WithLp.toLp 2 (β (part j) - (1 - Θ (part j)) *ᵥ fun row ↦ A row j)‖ ^ 2 := rfl

/-- Cluster-grouped expansion `∑ i, ∑ x ∈ Vᵢ, ‖βᵢ - (I - Θᵢ) x‖₂²` of `vqpcaEnergy`. -/
theorem vqpcaEnergy_eq_sum_clusters {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq k] (A : Matrix m n ℝ) (part : n → k)
    (Θ : k → Matrix m m ℝ) (β : k → m → ℝ) :
    vqpcaEnergy A part Θ β =
      ∑ i : k, ∑ j : {j : n // part j = i},
        ‖WithLp.toLp 2 (β i - (1 - Θ i) *ᵥ fun row ↦ A row j.1)‖ ^ 2 := by
  rw [vqpcaEnergy_def, ← sum_cluster_partition_eq part
    (fun i j ↦ ‖WithLp.toLp 2 (β i - (1 - Θ i) *ᵥ fun row ↦ A row j)‖ ^ 2)]

section FrobeniusVqpca
open scoped Matrix.Norms.Frobenius

private lemma vqpcaEnergy_cluster_split {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq k]
    [DecidableEq m] (A : Matrix m n ℝ) (part : n → k) (Θ : k → Matrix m m ℝ)
    (β : k → m → ℝ) (i : k) :
    ∑ j : {j : n // part j = i},
        ‖WithLp.toLp 2 (β i - (1 - Θ i) *ᵥ fun row ↦ A row j.1)‖ ^ 2 =
      ‖(1 - Θ i) * matrixSubCol (clusterMatrix A part i) (clusterMean A part i)‖ ^ 2 +
      (Fintype.card {j : n // part j = i} : ℝ) *
        ‖WithLp.toLp 2 (β i - (1 - Θ i) *ᵥ clusterMean A part i)‖ ^ 2 := by
  let xbar := clusterMean A part i
  let P : Matrix m m ℝ := 1 - Θ i
  let M : Matrix m {j : n // part j = i} ℝ := P * matrixSubCol (clusterMatrix A part i) xbar
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 (β i - P *ᵥ xbar)
  let v : {j : n // part j = i} → EuclideanSpace ℝ m := fun j ↦
    WithLp.toLp 2 (P *ᵥ (xbar - fun row ↦ A row j.1))
  have hsum_v : ∑ j : {j : n // part j = i}, v j = 0 := by
    ext row
    have hsum_of : (∑ j : {j : n // part j = i}, v j).ofLp row =
        ∑ j : {j : n // part j = i}, (P *ᵥ (xbar - fun r ↦ A r j.1)) row := by
      simp [v]
    rw [hsum_of, PiLp.zero_apply]
    have hlin : (∑ j : {j : n // part j = i}, P *ᵥ (xbar - fun r ↦ A r j.1)) =
        P *ᵥ ∑ j : {j : n // part j = i}, (xbar - fun r ↦ A r j.1) := by
      ext r
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_comm
    have hzero : ∑ j : {j : n // part j = i}, (xbar - fun r ↦ A r j.1) = 0 := by
      have hs := neg_inj.mpr (sum_sub_clusterMean A part i)
      simpa only [← Finset.sum_neg_distrib, neg_sub, neg_zero] using hs
    have hmul : (∑ j : {j : n // part j = i}, P *ᵥ (xbar - fun r ↦ A r j.1)) row = 0 := by
      rw [hlin, hzero, Matrix.mulVec_zero, Pi.zero_apply]
    simpa [Finset.sum_apply] using hmul
  have hsplit : ∀ j : {j : n // part j = i},
      ‖WithLp.toLp 2 (β i - (1 - Θ i) *ᵥ fun row ↦ A row j.1)‖ ^ 2 = ‖u + v j‖ ^ 2 := fun j ↦ by
    congr 2
    ext row
    simp only [u, v, P, PiLp.add_apply, Pi.sub_apply, Matrix.mulVec_sub]
    ring
  have hexpand : ∑ j : {j : n // part j = i}, ‖u + v j‖ ^ 2 =
      (∑ j : {j : n // part j = i}, ‖v j‖ ^ 2) +
        (Fintype.card {j : n // part j = i} : ℝ) * ‖u‖ ^ 2 := by
    have hterm : ∀ j : {j : n // part j = i},
        ‖u + v j‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v j⟫_ℝ + ‖v j‖ ^ 2 := fun j ↦
      norm_add_sq_real u (v j)
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← inner_sum, hsum_v, inner_zero_right, mul_zero, add_zero]
    ring
  have hfrob : (∑ j : {j : n // part j = i}, ‖v j‖ ^ 2) = ‖M‖ ^ 2 := by
    have hcol : ∀ j : {j : n // part j = i},
        ‖v j‖ ^ 2 = ‖WithLp.toLp 2 (fun row ↦ M row j)‖ ^ 2 := fun j ↦ by
      have hv_eq : -v j = WithLp.toLp 2 (fun row ↦ M row j) := by
        ext row
        simp only [PiLp.neg_apply, v, M, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, matrixSubCol_apply, clusterMatrix_apply, Pi.sub_apply]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [← norm_neg, hv_eq]
    simp_rw [hcol]
    exact sum_euclidean_norm_sq_col_eq_frobenius_sq M
  calc ∑ j : {j : n // part j = i},
        ‖WithLp.toLp 2 (β i - (1 - Θ i) *ᵥ fun row ↦ A row j.1)‖ ^ 2
      = ∑ j : {j : n // part j = i}, ‖u + v j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ hsplit j
    _ = ‖M‖ ^ 2 + (Fintype.card {j : n // part j = i} : ℝ) * ‖u‖ ^ 2 := by
        rw [hexpand, hfrob]

/-- **Exact quadratic variance identity for VQPCA**:
`𝒢₂(β) = ∑ᵢ ‖(I - Θᵢ)(Vᵢ - x̄ᵢ)‖_F² + ∑ᵢ |Vᵢ| · ‖βᵢ - (I - Θᵢ)x̄ᵢ‖₂²`. -/
theorem vqpcaEnergy_eq_add_sq {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq k] (A : Matrix m n ℝ) (part : n → k)
    (Θ : k → Matrix m m ℝ) (β : k → m → ℝ) :
    vqpcaEnergy A part Θ β =
      (∑ i : k, ‖(1 - Θ i) * matrixSubCol (clusterMatrix A part i) (clusterMean A part i)‖ ^ 2) +
      ∑ i : k, (Fintype.card {j : n // part j = i} : ℝ) *
        ‖WithLp.toLp 2 (β i - (1 - Θ i) *ᵥ clusterMean A part i)‖ ^ 2 := by
  rw [vqpcaEnergy_eq_sum_clusters]
  simp_rw [vqpcaEnergy_cluster_split, Finset.sum_add_distrib]

/-- **Global optimality of the sample-mean residual shift `βᵢ = (I - Θᵢ) x̄ᵢ`** for VQPCA
(Section 3.2). -/
theorem vqpcaEnergy_optimalShift_le {m n k : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq k] (A : Matrix m n ℝ) (part : n → k)
    (Θ : k → Matrix m m ℝ) (β : k → m → ℝ) :
    vqpcaEnergy A part Θ (fun i ↦ (1 - Θ i) *ᵥ clusterMean A part i) ≤
      vqpcaEnergy A part Θ β := by
  classical
  let k₀ := Set.range part
  let part₀ : n → k₀ := fun j ↦ ⟨part j, ⟨j, rfl⟩⟩
  let Θ₀ : k₀ → Matrix m m ℝ := fun i ↦ Θ i.1
  let β₀ : k₀ → m → ℝ := fun i ↦ β i.1
  have hmean : ∀ i : k₀, clusterMean A part₀ i = clusterMean A part i.1 := fun i ↦ by
    let e : {j : n // part₀ j = i} ≃ {j : n // part j = i.1} :=
      { toFun := fun j ↦ ⟨j.1, congrArg Subtype.val j.2⟩
        invFun := fun j ↦ ⟨j.1, Subtype.ext j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard : Fintype.card {j : n // part₀ j = i} = Fintype.card {j : n // part j = i.1} :=
      Fintype.card_congr e
    rw [clusterMean_def, clusterMean_def, hcard]
    split_ifs with hpos
    · congr 1
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    · rfl
  change vqpcaEnergy A part₀ Θ₀ (fun i ↦ (1 - Θ₀ i) *ᵥ clusterMean A part i.1) ≤
      vqpcaEnergy A part₀ Θ₀ β₀
  have hshift : (fun i : k₀ ↦ (1 - Θ₀ i) *ᵥ clusterMean A part i.1) =
      fun i : k₀ ↦ (1 - Θ₀ i) *ᵥ clusterMean A part₀ i :=
    funext fun i ↦ by rw [hmean i]
  rw [hshift, vqpcaEnergy_eq_add_sq, vqpcaEnergy_eq_add_sq]
  simp only [sub_self, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- When every cluster is nonempty, `βᵢ = (I - Θᵢ) x̄ᵢ` is the unique global minimizer of
`vqpcaEnergy`. -/
theorem vqpcaEnergy_eq_min_iff_of_nonempty {m n k : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq k] (A : Matrix m n ℝ) (part : n → k)
    (hne : ∀ i : k, Nonempty {j : n // part j = i}) (Θ : k → Matrix m m ℝ) (β : k → m → ℝ) :
    vqpcaEnergy A part Θ β =
        vqpcaEnergy A part Θ (fun i ↦ (1 - Θ i) *ᵥ clusterMean A part i) ↔
      ∀ i : k, β i = (1 - Θ i) *ᵥ clusterMean A part i := by
  have hfin : Finite k := Finite.of_surjective part fun i ↦ let ⟨j, hj⟩ := hne i; ⟨j, hj⟩
  let _ : Fintype k := Fintype.ofFinite k
  rw [vqpcaEnergy_eq_add_sq, vqpcaEnergy_eq_add_sq]
  simp only [sub_self, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)]
  refine forall_congr' fun i ↦ ?_
  have hpos : (0 : ℝ) < (Fintype.card {j : n // part j = i} : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (hne i)
  simp only [Finset.mem_univ, true_imp_iff, mul_eq_zero, or_iff_right hpos.ne', sq_eq_zero_iff,
    norm_eq_zero]
  constructor
  · intro h
    have h' := congrArg WithLp.ofLp h
    exact sub_eq_zero.mp h'
  · intro h
    ext row
    simp [h]

/-- At the optimal shift `βᵢ = (I - Θᵢ) x̄ᵢ`, VQPCA energy equals the centered matrix Frobenius
sum `∑ᵢ ‖(I - Θᵢ)(Vᵢ - x̄ᵢ)‖_F²`. -/
theorem vqpcaEnergy_optimalShift_eq_frobenius {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq k] (A : Matrix m n ℝ) (part : n → k)
    (Θ : k → Matrix m m ℝ) :
    vqpcaEnergy A part Θ (fun i ↦ (1 - Θ i) *ᵥ clusterMean A part i) =
      ∑ i : k, ‖(1 - Θ i) * matrixSubCol (clusterMatrix A part i) (clusterMean A part i)‖ ^ 2 := by
  rw [vqpcaEnergy_eq_add_sq]
  simp

end FrobeniusVqpca

end ClusterEnergies

/-! ### 4. Voronoi Assignment, SVD Centroid Updates, and Monotone Descent -/

section VoronoiAndSVDUpdates

/-- Squared Voronoi subspace-distance distortion `‖(I - U Uᵀ) (x - z)‖₂²`. -/
noncomputable def voronoiDist {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m]
    (U : Matrix m d ℝ) (z x : m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ (x - z))‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2402_07325.voronoiDist`. -/
theorem voronoiDist_def {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m]
    (U : Matrix m d ℝ) (z x : m → ℝ) :
    voronoiDist U z x = ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ (x - z))‖ ^ 2 := rfl

private lemma voronoiDist_eq_optimalShift {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m]
    (U : Matrix m d ℝ) (z x : m → ℝ) :
    voronoiDist U z x = ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ z - (1 - U * Uᵀ) *ᵥ x)‖ ^ 2 := by
  rw [voronoiDist_def, ← norm_neg]
  have hneg : -(WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ (x - z))) =
      WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ z - (1 - U * Uᵀ) *ᵥ x) := by
    ext row
    simp [Matrix.mulVec_sub]
  rw [hneg]

/-- Subroutine `\label{alg:findvoronoisets}`: assigns each column `j` of `A` to the smallest
index `i : Fin k` minimizing `voronoiDist (U i) (z i) (A.col j)`. -/
noncomputable def findVoronoiSets {m n : Type*} {k : ℕ} (hk : 0 < k)
    [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (d : Fin k → ℕ)
    (U : ∀ i : Fin k, Matrix m (Fin (d i)) ℝ) (z : Fin k → m → ℝ) (j : n) : Fin k :=
  let dist : Fin k → ℝ := fun i ↦ voronoiDist (U i) (z i) (fun row ↦ A row j)
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let mval := Finset.inf' Finset.univ Finset.univ_nonempty dist
  let cands := Finset.univ.filter fun i : Fin k ↦ dist i = mval
  cands.min' (by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty dist
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0.symm⟩⟩)

/-- Definitional characterization of `findVoronoiSets`: it achieves the minimum Voronoi
distortion over all `s : Fin k`. -/
theorem voronoiDist_findVoronoiSets_le {m n : Type*} {k : ℕ} (hk : 0 < k)
    [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (d : Fin k → ℕ)
    (U : ∀ i : Fin k, Matrix m (Fin (d i)) ℝ) (z : Fin k → m → ℝ) (j : n) (s : Fin k) :
    voronoiDist (U (findVoronoiSets hk A d U z j)) (z (findVoronoiSets hk A d U z j))
        (fun row ↦ A row j) ≤
      voronoiDist (U s) (z s) (fun row ↦ A row j) := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let dist : Fin k → ℝ := fun i ↦ voronoiDist (U i) (z i) (fun row ↦ A row j)
  let mval := Finset.inf' Finset.univ Finset.univ_nonempty dist
  let cands := Finset.univ.filter fun i : Fin k ↦ dist i = mval
  have hne : cands.Nonempty := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty dist
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0.symm⟩⟩
  have hmem := Finset.min'_mem cands hne
  change dist (findVoronoiSets hk A d U z j) ≤ dist s
  rw [findVoronoiSets]
  change dist (cands.min' _) ≤ dist s
  rw [(Finset.mem_filter.mp hmem).2]
  exact Finset.inf'_le _ (Finset.mem_univ s)

/-- Smallest-index tie-breaking property of `findVoronoiSets` (Section 3.1). -/
theorem findVoronoiSets_le_of_eq {m n : Type*} {k : ℕ} (hk : 0 < k)
    [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (d : Fin k → ℕ)
    (U : ∀ i : Fin k, Matrix m (Fin (d i)) ℝ) (z : Fin k → m → ℝ) (j : n) (s : Fin k)
    (hs : ∀ t : Fin k,
      voronoiDist (U s) (z s) (fun row ↦ A row j) ≤
        voronoiDist (U t) (z t) (fun row ↦ A row j)) :
    findVoronoiSets hk A d U z j ≤ s := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  dsimp only [findVoronoiSets]
  have hmin : voronoiDist (U s) (z s) (fun row ↦ A row j) =
      Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i ↦ voronoiDist (U i) (z i) (fun row ↦ A row j)) := by
    refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ s))
    obtain ⟨t0, _, ht0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ voronoiDist (U i) (z i) (fun row ↦ A row j))
    exact ht0 ▸ hs t0
  exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hmin⟩)

/-- Holding centroids `U` fixed, `findVoronoiSets` with `z = 0` never increases `cvodEnergy`. -/
theorem cvodEnergy_findVoronoiSets_le {m n : Type*} {k : ℕ} (hk : 0 < k)
    [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix m n ℝ) (part : n → Fin k)
    (d : Fin k → ℕ) (U : ∀ i : Fin k, Matrix m (Fin (d i)) ℝ) :
    cvodEnergy A (findVoronoiSets hk A d U 0) (fun i ↦ U i * (U i)ᵀ) ≤
      cvodEnergy A part (fun i ↦ U i * (U i)ᵀ) := by
  rw [cvodEnergy_def, cvodEnergy_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [voronoiDist_def, Pi.zero_apply, sub_zero] using
    voronoiDist_findVoronoiSets_le hk A d U 0 j (part j)

/-- Holding centroids `U` and shifts `z` fixed, `findVoronoiSets` never increases `vqpcaEnergy`
evaluated at `βᵢ = (I - Uᵢ Uᵢᵀ) zᵢ`. -/
theorem vqpcaEnergy_findVoronoiSets_le {m n : Type*} {k : ℕ} (hk : 0 < k)
    [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix m n ℝ) (part : n → Fin k)
    (d : Fin k → ℕ) (U : ∀ i : Fin k, Matrix m (Fin (d i)) ℝ) (z : Fin k → m → ℝ) :
    vqpcaEnergy A (findVoronoiSets hk A d U z) (fun i ↦ U i * (U i)ᵀ)
        (fun i ↦ (1 - U i * (U i)ᵀ) *ᵥ z i) ≤
      vqpcaEnergy A part (fun i ↦ U i * (U i)ᵀ) (fun i ↦ (1 - U i * (U i)ᵀ) *ᵥ z i) := by
  rw [vqpcaEnergy_def, vqpcaEnergy_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle := voronoiDist_findVoronoiSets_le hk A d U z j (part j)
  rwa [voronoiDist_eq_optimalShift, voronoiDist_eq_optimalShift] at hle

/-- Canonical matrix of top `d` left singular vectors of `Y : Matrix (Fin m) c ℝ` (`hd : d ≤ m`),
extracted from the ordered eigenbasis of `Y * Yᵀ`. -/
noncomputable def topLeftSingularCols {m : ℕ} {c : Type*} [Fintype c]
    (Y : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ m) : Matrix (Fin m) (Fin d) ℝ :=
  let : DecidableEq c := Classical.decEq c
  let hS := Y.toEuclideanLin.isSymmetric_self_comp_adjoint
  let hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  let b := hS.eigenvectorBasis hm
  Matrix.of fun row t ↦ (b (Fin.castLE hd t)).ofLp row

/-- `topLeftSingularCols Y hd` has orthonormal columns: `Uᵀ * U = 1`. -/
theorem transpose_topLeftSingularCols_mul_self {m : ℕ} {c : Type*} [Fintype c]
    (Y : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ m) :
    (topLeftSingularCols Y hd)ᵀ * topLeftSingularCols Y hd = 1 := by
  classical
  dsimp only [topLeftSingularCols]
  let hS := Y.toEuclideanLin.isSymmetric_self_comp_adjoint
  let hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  let b := hS.eigenvectorBasis hm
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  have horth := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE hd s) (Fin.castLE hd t)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
  simp only [dotProduct, star_trivial, Fin.castLE_inj] at horth
  simpa only [Matrix.transpose_apply, Matrix.of_apply] using
    (Finset.sum_congr rfl fun i _ ↦
      mul_comm ((b (Fin.castLE hd s)).ofLp i) ((b (Fin.castLE hd t)).ofLp i)).trans horth

/-- Orthogonal projector `U * Uᵀ` formed from `topLeftSingularCols Y hd` is an `IsOrthProj`. -/
theorem isOrthProj_topLeftSingularCols {m : ℕ} {c : Type*} [Fintype c]
    (Y : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ m) :
    IsOrthProj (topLeftSingularCols Y hd * (topLeftSingularCols Y hd)ᵀ) :=
  isOrthProj_mul_transpose_of_isOrthonormalCols (transpose_topLeftSingularCols_mul_self Y hd)

/-- The orthogonal projector formed from `topLeftSingularCols Y hd` has rank `d`. -/
theorem rank_topLeftSingularCols_proj {m : ℕ} {c : Type*} [Fintype c]
    (Y : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ m) :
    (topLeftSingularCols Y hd * (topLeftSingularCols Y hd)ᵀ).rank = d :=
  rank_mul_transpose_of_isOrthonormalCols (transpose_topLeftSingularCols_mul_self Y hd)

/-- Squared-singular-value eigenvector characterization for columns of `topLeftSingularCols Y hd`:
`(Y * Yᵀ) * U = U * diagonal (fun t ↦ σ_t(Y) ^ 2)`. -/
theorem mul_transpose_mul_topLeftSingularCols {m : ℕ} {c : Type*} [Fintype c] [DecidableEq c]
    (Y : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ m) :
    (Y * Yᵀ) * topLeftSingularCols Y hd =
      topLeftSingularCols Y hd *
        Matrix.diagonal (fun t : Fin d ↦ ((Matrix.toEuclideanLin Y).singularValues t) ^ 2) := by
  let f (inst : DecidableEq c) : Matrix (Fin m) (Fin d) ℝ :=
    let _ := inst
    let hS := Y.toEuclideanLin.isSymmetric_self_comp_adjoint
    let hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
    let b := hS.eigenvectorBasis hm
    Matrix.of fun row t ↦ (b (Fin.castLE hd t)).ofLp row
  have hU_eq : topLeftSingularCols Y hd = f ‹DecidableEq c› :=
    congrArg f (Subsingleton.elim (Classical.decEq c) ‹DecidableEq c›)
  rw [hU_eq]
  let hS := Y.toEuclideanLin.isSymmetric_self_comp_adjoint
  let hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  let b := hS.eigenvectorBasis hm
  have hself :
      Y.toEuclideanLin ∘ₗ LinearMap.adjoint Y.toEuclideanLin = (Y * Yᵀ).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.toLpLin_mul_same 2 Y Yᵀ]
  ext i t
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i)
    ((LinearMap.congr_fun hself (b (Fin.castLE hd t))).symm.trans
      (hS.apply_eigenvectorBasis hm (Fin.castLE hd t)))
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq] at hval
  have hsq_ev : hS.eigenvalues hm (Fin.castLE hd t) =
      ((Matrix.toEuclideanLin Y).singularValues t) ^ 2 :=
    (Y.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint hm
      (lt_of_lt_of_le t.isLt hd)).symm
  rw [hsq_ev] at hval
  simpa only [f, Matrix.of_apply, hS, b, hm] using hval.trans (mul_comm _ _)

section FrobeniusSVD
open scoped Matrix.Norms.Frobenius

private lemma sum_filter_le_card_fin_eq {n₁ n₂ : ℕ} (h : n₁ = n₂) (d : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n₁ ↦ d ≤ (j : ℕ)), f j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ d ≤ (j : ℕ)), f j := by
  subst h; rfl

/-- Squared Frobenius error of `topLeftSingularCols Y hd` equals the Eckart–Young tail
singular-value sum `∑_{j ≥ d} σ_j(Y)²`. -/
theorem frobenius_norm_sub_topLeftSingularCols_sq {m : ℕ} {c : Type*} [Fintype c] [DecidableEq c]
    (Y : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ m) :
    ‖(1 - topLeftSingularCols Y hd * (topLeftSingularCols Y hd)ᵀ) * Y‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min (Fintype.card c) m) ↦ d ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin Y).singularValues j) ^ 2 := by
  let U := topLeftSingularCols Y hd
  have hU : Uᵀ * U = 1 := transpose_topLeftSingularCols_mul_self Y hd
  have hsub : (1 - U * Uᵀ) * Y = Y - U * Uᵀ * Y := by rw [Matrix.sub_mul, Matrix.one_mul]
  rw [hsub, Matrix.frobenius_norm_sub_proj_sq hU Y]
  let σY := (Matrix.toEuclideanLin Y).singularValues
  have hU_tr : (Uᵀ * (Y * Yᵀ) * U).trace = ∑ t : Fin d, (σY t) ^ 2 := by
    rw [Matrix.mul_assoc, mul_transpose_mul_topLeftSingularCols Y hd, ← Matrix.mul_assoc, hU,
      Matrix.one_mul, Matrix.trace_diagonal]
  have hY_sq : ‖Y‖ ^ 2 = ∑ j : Fin (min (Fintype.card c) m), (σY j) ^ 2 := by
    have hfrob := Y.frobenius_norm_sub_truncatedSVD_sq 0
    simp only [Matrix.truncatedSVD_zero, sub_zero, Nat.zero_le, Finset.filter_true] at hfrob
    have hcard : min (Fintype.card c) (Fintype.card (Fin m)) = min (Fintype.card c) m := by
      rw [Fintype.card_fin]
    exact hfrob.trans (Fintype.sum_equiv (finCongr hcard) _ _ fun _ ↦ rfl)
  let sLT := Finset.univ.filter (fun j : Fin (min (Fintype.card c) m) ↦ (j : ℕ) < d)
  have hhead : ∑ t : Fin d, (σY t) ^ 2 = ∑ j ∈ sLT, (σY j) ^ 2 := by
    refine Finset.sum_bij_ne_zero (fun t _ ht ↦ ⟨t, ?_⟩) (fun _ _ _ ↦ by simp [sLT])
      (fun _ _ _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
      (fun j hj hne ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, hne, by ext; rfl⟩)
      (fun _ _ _ ↦ rfl)
    refine lt_min (lt_of_not_ge fun hge ↦ ht ?_) (lt_of_lt_of_le t.isLt hd)
    rw [show σY t = 0 by
      rw [show σY t = (Matrix.toEuclideanLin Y).singularValues t from rfl,
        LinearMap.singularValues_eq_zero_iff_le_finrank_range]
      exact (LinearMap.finrank_range_le _).trans (finrank_euclideanSpace.trans_le hge),
      zero_pow two_ne_zero]
  have hcompl : Finset.univ.filter (fun j : Fin (min (Fintype.card c) m) ↦ d ≤ (j : ℕ)) =
      sLTᶜ := by
    ext j; simp [sLT, not_lt]
  rw [hY_sq, hU_tr, hhead, hcompl]
  linarith [Finset.sum_add_sum_compl sLT (fun j : Fin (min (Fintype.card c) m) ↦ (σY j) ^ 2)]

/-- **Global Eckart–Young optimality of `topLeftSingularCols` over all projectors of rank `≤ d`**
(Sections 3.1, 3.2, 4.1). -/
theorem topLeftSingularCols_optimal_orthProj {m : ℕ} {c : Type*} [Fintype c]
    (Y : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ m)
    (Θ : Matrix (Fin m) (Fin m) ℝ) (hΘ : Θ.rank ≤ d) :
    ‖(1 - topLeftSingularCols Y hd * (topLeftSingularCols Y hd)ᵀ) * Y‖ ^ 2 ≤
      ‖(1 - Θ) * Y‖ ^ 2 := by
  classical
  rw [frobenius_norm_sub_topLeftSingularCols_sq Y hd,
    show (1 - Θ) * Y = Y - Θ * Y by rw [Matrix.sub_mul, Matrix.one_mul]]
  have hmey := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le Y (B := Θ * Y)
    ((Matrix.rank_mul_le_left Θ Y).trans hΘ)
  rwa [sum_filter_le_card_fin_eq (by rw [Fintype.card_fin]) d
    (fun j ↦ ((Matrix.toEuclideanLin Y).singularValues j) ^ 2)] at hmey

end FrobeniusSVD

/-- Subroutine `\label{updatecentroidsfixed}`: computes top `dᵢ` left singular vectors of each
cluster matrix `Yᵢ = Vᵢ - zᵢ` (`hd i : d i ≤ m`). -/
noncomputable def updateCentroidsFixed {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m) (z : Fin k → Fin m → ℝ)
    (i : Fin k) : Matrix (Fin m) (Fin (d i)) ℝ :=
  topLeftSingularCols (matrixSubCol (clusterMatrix A part i) (z i)) (hd i)

/-- Definitional formula for `Papers.arxiv_2402_07325.updateCentroidsFixed`. -/
theorem updateCentroidsFixed_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m) (z : Fin k → Fin m → ℝ)
    (i : Fin k) :
    updateCentroidsFixed A part d hd z i =
      topLeftSingularCols (matrixSubCol (clusterMatrix A part i) (z i)) (hd i) := rfl

/-- One alternating-minimization step of `\label{alg:CVOD}`: update centroids via
`updateCentroidsFixed`, then update Voronoi partition via `findVoronoiSets`. -/
noncomputable def cvodStep {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (state : (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)) :
    (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :=
  let U' := updateCentroidsFixed A state.1 d hd 0
  (findVoronoiSets hk A d U' 0, U')

/-- Definitional formula for `Papers.arxiv_2402_07325.cvodStep`. -/
theorem cvodStep_def {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (state : (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)) :
    cvodStep hk A d hd state =
      let U' := updateCentroidsFixed A state.1 d hd 0
      (findVoronoiSets hk A d U' 0, U') := rfl

/-- **Monotone energy descent of `\label{alg:CVOD}`**: each CVOD step never increases
`cvodEnergy`. -/
theorem cvodEnergy_cvodStep_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (part : Fin n → Fin k) (U : ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    let next := cvodStep hk A d hd (part, U)
    cvodEnergy A next.1 (fun i ↦ next.2 i * (next.2 i)ᵀ) ≤
      cvodEnergy A part (fun i ↦ U i * (U i)ᵀ) := by
  classical
  dsimp only [cvodStep]
  let U' := updateCentroidsFixed A part d hd 0
  calc cvodEnergy A (findVoronoiSets hk A d U' 0) (fun i ↦ U' i * (U' i)ᵀ)
      ≤ cvodEnergy A part (fun i ↦ U' i * (U' i)ᵀ) :=
        cvodEnergy_findVoronoiSets_le hk A part d U'
    _ ≤ cvodEnergy A part (fun i ↦ U i * (U i)ᵀ) := by
        rw [cvodEnergy_eq_sum_frobenius_sq, cvodEnergy_eq_sum_frobenius_sq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hrank : (U i * (U i)ᵀ).rank ≤ d i :=
          (Matrix.rank_mul_le_left (U i) (U i)ᵀ).trans (by simpa using (U i).rank_le_card_width)
        have hopt := topLeftSingularCols_optimal_orthProj
          (matrixSubCol (clusterMatrix A part i) 0) (hd i) (U i * (U i)ᵀ) hrank
        simpa only [matrixSubCol_zero, U', updateCentroidsFixed, Pi.zero_apply] using hopt

/-- Iterated CVOD states starting from `(part₀, U₀)`. -/
noncomputable def cvodIter {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (init : (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)) :
    ℕ → (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)
  | 0 => init
  | j + 1 => cvodStep hk A d hd (cvodIter hk A d hd init j)

/-- Nonnegativity of `cvodEnergy`. -/
theorem cvodEnergy_nonneg {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (part : n → k) (Θ : k → Matrix m m ℝ) :
    0 ≤ cvodEnergy A part Θ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `vqpcaEnergy`. -/
theorem vqpcaEnergy_nonneg {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (part : n → k) (Θ : k → Matrix m m ℝ) (β : k → m → ℝ) :
    0 ≤ vqpcaEnergy A part Θ β :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma exists_seq_delta_le {g : ℕ → ℝ} (hnn : ∀ j, 0 ≤ g j) {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ 1, g j - g (j + 1) ≤ ε := by
  by_contra h
  push Not at h
  have hdrop : ∀ N : ℕ, g (N + 1) ≤ g 1 - (N : ℝ) * ε := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hgt : ε < g (N + 1) - g (N + 1 + 1) := h (N + 1) (Nat.succ_pos N)
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (g 1 / ε)
  have hmul : g 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  linarith [hdrop N, hnn (N + 1)]

/-- Guaranteed stopping of `\label{alg:CVOD}` for every positive tolerance `ε > 0`. -/
theorem exists_cvod_delta_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (init : (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ 1,
      let s := cvodIter hk A d hd init j
      let s' := cvodIter hk A d hd init (j + 1)
      cvodEnergy A s.1 (fun i ↦ s.2 i * (s.2 i)ᵀ) -
        cvodEnergy A s'.1 (fun i ↦ s'.2 i * (s'.2 i)ᵀ) ≤ ε :=
  exists_seq_delta_le (g := fun j ↦
    let s := cvodIter hk A d hd init j
    cvodEnergy A s.1 (fun i ↦ s.2 i * (s.2 i)ᵀ))
    (fun _ ↦ cvodEnergy_nonneg _ _ _) hε

/-- One alternating-minimization step of VQPCA (Section 3.2): compute cluster means `zᵢ = x̄ᵢ`,
update centroids `Uᵢ` on centered matrices `Vᵢ - x̄ᵢ`, and update Voronoi sets `Vᵢ'` via
`findVoronoiSets`. -/
noncomputable def vqpcaStep {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (state : (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)) :
    (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :=
  let z := clusterMean A state.1
  let U' := updateCentroidsFixed A state.1 d hd z
  (findVoronoiSets hk A d U' z, U')

/-- Definitional formula for `Papers.arxiv_2402_07325.vqpcaStep`. -/
theorem vqpcaStep_def {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (state : (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)) :
    vqpcaStep hk A d hd state =
      let z := clusterMean A state.1
      let U' := updateCentroidsFixed A state.1 d hd z
      (findVoronoiSets hk A d U' z, U') := rfl

/-- **Monotone energy descent of VQPCA**: using the optimal mean-residual shifts
`βᵢ = (I - Uᵢ Uᵢᵀ) x̄ᵢ`, each VQPCA step never increases `vqpcaEnergy`. -/
theorem vqpcaEnergy_vqpcaStep_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (part : Fin n → Fin k) (U : ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    let next := vqpcaStep hk A d hd (part, U)
    vqpcaEnergy A next.1 (fun i ↦ next.2 i * (next.2 i)ᵀ)
        (fun i ↦ (1 - next.2 i * (next.2 i)ᵀ) *ᵥ clusterMean A next.1 i) ≤
      vqpcaEnergy A part (fun i ↦ U i * (U i)ᵀ)
        (fun i ↦ (1 - U i * (U i)ᵀ) *ᵥ clusterMean A part i) := by
  classical
  dsimp only [vqpcaStep]
  let z := clusterMean A part
  let U' := updateCentroidsFixed A part d hd z
  let part' := findVoronoiSets hk A d U' z
  calc vqpcaEnergy A part' (fun i ↦ U' i * (U' i)ᵀ)
          (fun i ↦ (1 - U' i * (U' i)ᵀ) *ᵥ clusterMean A part' i)
      ≤ vqpcaEnergy A part' (fun i ↦ U' i * (U' i)ᵀ)
          (fun i ↦ (1 - U' i * (U' i)ᵀ) *ᵥ z i) :=
        vqpcaEnergy_optimalShift_le A part' _ _
    _ ≤ vqpcaEnergy A part (fun i ↦ U' i * (U' i)ᵀ)
          (fun i ↦ (1 - U' i * (U' i)ᵀ) *ᵥ z i) :=
        vqpcaEnergy_findVoronoiSets_le hk A part d U' z
    _ ≤ vqpcaEnergy A part (fun i ↦ U i * (U i)ᵀ)
          (fun i ↦ (1 - U i * (U i)ᵀ) *ᵥ z i) := by
        rw [vqpcaEnergy_optimalShift_eq_frobenius, vqpcaEnergy_optimalShift_eq_frobenius]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hrank : (U i * (U i)ᵀ).rank ≤ d i :=
          (Matrix.rank_mul_le_left (U i) (U i)ᵀ).trans (by simpa using (U i).rank_le_card_width)
        exact topLeftSingularCols_optimal_orthProj
          (matrixSubCol (clusterMatrix A part i) (z i)) (hd i) (U i * (U i)ᵀ) hrank

/-- Iterated VQPCA states starting from `(part₀, U₀)`. -/
noncomputable def vqpcaIter {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (init : (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)) :
    ℕ → (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)
  | 0 => init
  | j + 1 => vqpcaStep hk A d hd (vqpcaIter hk A d hd init j)

/-- Guaranteed stopping of VQPCA for every positive tolerance `ε > 0`. -/
theorem exists_vqpca_delta_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ m)
    (init : (Fin n → Fin k) × (∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ 1,
      let s := vqpcaIter hk A d hd init j
      let s' := vqpcaIter hk A d hd init (j + 1)
      vqpcaEnergy A s.1 (fun i ↦ s.2 i * (s.2 i)ᵀ)
          (fun i ↦ (1 - s.2 i * (s.2 i)ᵀ) *ᵥ clusterMean A s.1 i) -
        vqpcaEnergy A s'.1 (fun i ↦ s'.2 i * (s'.2 i)ᵀ)
          (fun i ↦ (1 - s'.2 i * (s'.2 i)ᵀ) *ᵥ clusterMean A s'.1 i) ≤ ε :=
  exists_seq_delta_le (g := fun j ↦
    let s := vqpcaIter hk A d hd init j
    vqpcaEnergy A s.1 (fun i ↦ s.2 i * (s.2 i)ᵀ)
      (fun i ↦ (1 - s.2 i * (s.2 i)ᵀ) *ᵥ clusterMean A s.1 i))
    (fun _ ↦ vqpcaEnergy_nonneg _ _ _ _) hε

end VoronoiAndSVDUpdates

end Papers.arxiv_2402_07325
