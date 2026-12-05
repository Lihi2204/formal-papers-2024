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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import Papers.arxiv_2402_07325.AdaptivePartitioning

import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Partitioned DEIM, Thin-QR Projector Equivalence, and Repaired Lemma 1

Formalization of Section 5 (`\label{alg:pDEIM}` and repaired `\label{lemma1}`) of Emelianenko and
Oldaker IV, *Adaptive Voronoi-based Column Selection Methods for Interpretable Dimensionality
Reduction* (`arXiv:2402.07325`, 2024-02-11), covering:

1. Deterministic sorting of clusters by centroid rank (`sortOrderByRank`).
2. Right singular vector extraction (`topRightSingularCols`) and a general full-column-rank
   theorem for DEIM column selection (`fullColRank_submatrixCols_deim_of_eq`,
   `fullColRank_submatrixCols_deim_topRightSingularCols`,
   `fullColRank_submatrixCols_deim_transpose_mul`).
3. Thin-QR range projector identity `C * C.pinv = Q * Qᵀ` for full-column-rank matrices
   (`mul_pinv_eq_qr_proj_of_rank_eq`).
4. Incremental `PartitionedDEIM` (`partitionedDeim`) and its rank-clamped adaptive variant
   (`adaptivePartitionedDeim`), together with the repaired full-column-rank theorem
   (`partitionedDeim_fullColRank_of_projectedRank`, `adaptivePartitionedDeim_fullColRank`) and
   block-span inclusions.

(The formal counterexample to the literal statement of `\label{lemma1}` is housed in
`Papers/arxiv_2402_07325/Lemma1Counterexample.lean`.)

## Main declarations

* `sortOrderByRank`, `sortOrderByRank_monotone`.
* `topRightSingularCols`, `transpose_topRightSingularCols_mul_self`,
  `fullColRank_submatrixCols_deim_of_eq`, `fullColRank_submatrixCols_deim_topRightSingularCols`,
  `fullColRank_submatrixCols_deim_transpose_mul`.
* `mul_pinv_eq_qr_proj_of_rank_eq`.
* `deimBlockSelect`, `appendCols`, `partitionedDeim`, `partitionedDeimBlock`,
  `range_partitionedDeimBlock_le`, `partitionedDeim_fullColRank_of_projectedRank`,
  `adaptivePartitionedDeim`, `adaptivePartitionedDeimBlock`,
  `range_adaptivePartitionedDeimBlock_le`, `adaptivePartitionedDeim_fullColRank`.

## Source correspondence

* Section 5 & `\label{alg:pDEIM}` (lines 457–502): `sortOrderByRank`, `topRightSingularCols`,
  `mul_pinv_eq_qr_proj_of_rank_eq`, `partitionedDeim`, `adaptivePartitionedDeim`.
* `\label{lemma1}` (lines 506–515): `partitionedDeim_fullColRank_of_projectedRank`,
  `adaptivePartitionedDeim_fullColRank`.

## Formalization Notes

* `\label{lemma1}` (lines 506–515): see `Papers/arxiv_2402_07325/Lemma1Counterexample.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2402_07325

/-! ### 1. Deterministic Rank Sorting of Clusters -/

section RankSorting

/-- Lexicographic sort key `(d i, i)` for ordering clusters nondecreasingly by centroid rank. -/
def rankSortKey {k : ℕ} (d : Fin k → ℕ) (i : Fin k) : ℕ ×ₗ Fin k :=
  toLex (d i, i)

/-- Definitional formula for `VoronoiDeim.rankSortKey`. -/
theorem rankSortKey_def {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    rankSortKey d i = toLex (d i, i) := rfl

/-- `rankSortKey d` is injective on `Fin k`. -/
lemma rankSortKey_injective {k : ℕ} (d : Fin k → ℕ) :
    Function.Injective (rankSortKey d) := by
  intro i j hij
  exact (Prod.ext_iff.mp (congrArg ofLex hij)).2

/-- Order isomorphism between `Fin k` and the sorted image of `rankSortKey d`. -/
noncomputable def rankSortOrderIso {k : ℕ} (d : Fin k → ℕ) :
    Fin k ≃o ↥(Finset.univ.image (rankSortKey d)) :=
  (Finset.univ.image (rankSortKey d)).orderIsoOfFin (by
    rw [Finset.card_image_of_injective _ (rankSortKey_injective d), Finset.card_univ,
      Fintype.card_fin])

/-- Deterministic permutation sorting cluster indices `Fin k` in nondecreasing order of `d i`,
breaking ties by index. -/
noncomputable def sortOrderByRank {k : ℕ} (d : Fin k → ℕ) : Equiv.Perm (Fin k) where
  toFun t := (Finset.mem_image.mp ((rankSortOrderIso d t).2)).choose
  invFun i :=
    (rankSortOrderIso d).symm
      ⟨rankSortKey d i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  left_inv t := by
    apply (rankSortOrderIso d).injective
    dsimp only
    rw [OrderIso.apply_symm_apply]
    ext1
    exact (Finset.mem_image.mp ((rankSortOrderIso d t).2)).choose_spec.2
  right_inv i := by
    apply rankSortKey_injective d
    dsimp only
    rw [OrderIso.apply_symm_apply]
    exact (Finset.mem_image.mp
      (Finset.mem_image_of_mem (rankSortKey d) (Finset.mem_univ i))).choose_spec.2

/-- Evaluation of `(sortOrderByRank d).symm` via `rankSortOrderIso`. -/
theorem sortOrderByRank_symm_apply {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    (sortOrderByRank d).symm i =
      (rankSortOrderIso d).symm
        ⟨rankSortKey d i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ := rfl

/-- `sortOrderByRank d` orders `d` nondecreasingly: `a ≤ b → d (order a) ≤ d (order b)`. -/
theorem sortOrderByRank_monotone {k : ℕ} (d : Fin k → ℕ) :
    Monotone (fun t : Fin k ↦ d (sortOrderByRank d t)) := by
  intro a b hab
  have hle : ((rankSortOrderIso d a).1) ≤ ((rankSortOrderIso d b).1) :=
    (rankSortOrderIso d).monotone hab
  have ha := (Finset.mem_image.mp ((rankSortOrderIso d a).2)).choose_spec.2
  have hb := (Finset.mem_image.mp ((rankSortOrderIso d b).2)).choose_spec.2
  have ha_eq : rankSortKey d (sortOrderByRank d a) = (rankSortOrderIso d a).1 := ha
  have hb_eq : rankSortKey d (sortOrderByRank d b) = (rankSortOrderIso d b).1 := hb
  rw [← ha_eq, ← hb_eq, rankSortKey, rankSortKey, Prod.Lex.toLex_le_toLex] at hle
  rcases hle with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

end RankSorting

/-! ### 2. Right Singular Vectors and Full-Rank DEIM Selection -/

section RightSingularAndDeim

/-- Canonical matrix of top `d` right singular vectors of `B : Matrix (Fin m) c ℝ`
(`hd : d ≤ Fintype.card c`), extracted from `B.toEuclideanLin.rightSingularBasis`. -/
noncomputable def topRightSingularCols {m : ℕ} {c : Type*} [Fintype c] [DecidableEq c]
    (B : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ Fintype.card c) : Matrix c (Fin d) ℝ :=
  let hc : Module.finrank ℝ (EuclideanSpace ℝ c) = Fintype.card c := finrank_euclideanSpace
  let v := B.toEuclideanLin.rightSingularBasis
  Matrix.of fun col t ↦ (v (Fin.cast hc.symm (Fin.castLE hd t))).ofLp col

/-- Definitional formula for `Papers.arxiv_2402_07325.topRightSingularCols`. -/
theorem topRightSingularCols_def {m : ℕ} {c : Type*} [Fintype c] [DecidableEq c]
    (B : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ Fintype.card c) :
    topRightSingularCols B hd =
      let hc : Module.finrank ℝ (EuclideanSpace ℝ c) = Fintype.card c := finrank_euclideanSpace
      let v := B.toEuclideanLin.rightSingularBasis
      Matrix.of fun col t ↦ (v (Fin.cast hc.symm (Fin.castLE hd t))).ofLp col := rfl

/-- `topRightSingularCols B hd` has orthonormal columns: `Wᵀ * W = 1`. -/
theorem transpose_topRightSingularCols_mul_self {m : ℕ} {c : Type*} [Fintype c] [DecidableEq c]
    (B : Matrix (Fin m) c ℝ) {d : ℕ} (hd : d ≤ Fintype.card c) :
    (topRightSingularCols B hd)ᵀ * topRightSingularCols B hd = 1 := by
  dsimp only [topRightSingularCols]
  let hc : Module.finrank ℝ (EuclideanSpace ℝ c) = Fintype.card c := finrank_euclideanSpace
  let v := B.toEuclideanLin.rightSingularBasis
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  have horth := orthonormal_iff_ite.mp v.orthonormal
    (Fin.cast hc.symm (Fin.castLE hd s)) (Fin.cast hc.symm (Fin.castLE hd t))
  rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
  have heq : (Fin.cast hc.symm (Fin.castLE hd s) = Fin.cast hc.symm (Fin.castLE hd t)) ↔
      s = t := by
    simp [Fin.ext_iff]
  simp only [dotProduct, star_trivial, heq] at horth
  simpa only [Matrix.transpose_apply, Matrix.of_apply] using
    (Finset.sum_congr rfl fun j _ ↦
      mul_comm ((v (Fin.cast hc.symm (Fin.castLE hd s))).ofLp j)
        ((v (Fin.cast hc.symm (Fin.castLE hd t))).ofLp j)).trans horth

/-- **Master DEIM column-selection rank lemma**: if `L * B = D * Wᵀ` with `IsUnit D` and
`W.mulVec` injective, then selecting `deimIndices W` columns from `B` yields an invertible
projection `L * B.submatrix id (deimIndices W)` and hence full column rank `d`. -/
theorem fullColRank_submatrixCols_deim_of_eq {m : ℕ} {c : Type*} [Fintype c] [DecidableEq c]
    [Nonempty c] {d : ℕ} (B : Matrix (Fin m) c ℝ) (W : Matrix c (Fin d) ℝ)
    (L : Matrix (Fin d) (Fin m) ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (heq : L * B = D * Wᵀ) (hD : IsUnit D) (hW : Function.Injective W.mulVec) :
    let idx := Matrix.deimIndices W
    IsUnit (L * B.submatrix id idx) ∧ (B.submatrix id idx).rank = d := by
  intro idx
  let E : Matrix c (Fin d) ℝ := Matrix.deimSelectionMatrix idx
  have hEW : IsUnit (Eᵀ * W) :=
    Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_mulVec_injective hW
  have hsub : B.submatrix id idx = B * E := by
    ext row t
    rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      Finset.sum_eq_single (idx t)]
    · simp [E, Matrix.deimSelectionMatrix_apply]
    · intro j _ hj; simp [E, Matrix.deimSelectionMatrix_apply, hj]
    · intro hmem; exact absurd (Finset.mem_univ (idx t)) hmem
  have hLBE : L * B.submatrix id idx = D * (Eᵀ * W)ᵀ := by
    rw [hsub, ← Matrix.mul_assoc, heq, Matrix.mul_assoc, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hEWt : IsUnit (Eᵀ * W)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hEW
  have hunit : IsUnit (L * B.submatrix id idx) := hLBE ▸ hD.mul hEWt
  have hinj : Function.Injective (B.submatrix id idx).mulVec := fun x y hxy ↦ by
    have hmul : (L * B.submatrix id idx) *ᵥ x = (L * B.submatrix id idx) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    exact Matrix.mulVec_injective_of_isUnit hunit hmul
  exact ⟨hunit, (Matrix.rank_eq_card_iff_mulVec_injective (B.submatrix id idx)).mpr hinj |>.trans
    (Fintype.card_fin d)⟩

/-- Whenever `d ≤ B.rank`, selecting `d` columns from `B` via `deimIndices` on
`topRightSingularCols B hd` produces a submatrix of full column rank `d`. -/
theorem fullColRank_submatrixCols_deim_topRightSingularCols {m : ℕ} {c : Type*} [Fintype c]
    [DecidableEq c] [Nonempty c] (B : Matrix (Fin m) c ℝ) {d : ℕ} (hd_rank : d ≤ B.rank) :
    let hd : d ≤ Fintype.card c := hd_rank.trans B.rank_le_card_width
    (B.submatrix id (Matrix.deimIndices (topRightSingularCols B hd))).rank = d := by
  intro hd
  let W := topRightSingularCols B hd
  let hc : Module.finrank ℝ (EuclideanSpace ℝ c) = Fintype.card c := finrank_euclideanSpace
  let L : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun t row ↦
    (B.toEuclideanLin.leftSingularVector (Fin.cast hc.symm (Fin.castLE hd t))).ofLp row
  let σ : Fin d → ℝ := fun t ↦ (Matrix.toEuclideanLin B).singularValues t
  have hLB : L * B = Matrix.diagonal σ * Wᵀ := by
    ext t col
    rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.transpose_apply]
    have hadj := B.toEuclideanLin.adjoint_leftSingularVector
      (Fin.cast hc.symm (Fin.castLE hd t))
    have hlin : LinearMap.adjoint B.toEuclideanLin = Bᵀ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hlin] at hadj
    have hpt := congrArg (fun v : EuclideanSpace ℝ c ↦ v.ofLp col) hadj
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RCLike.ofReal_real_eq_id, id_eq] at hpt
    have hval_cast : (Fin.cast hc.symm (Fin.castLE hd t) : ℕ) = (t : ℕ) := rfl
    have hpt' : (∑ j : Fin m,
        (B.toEuclideanLin.leftSingularVector (Fin.cast hc.symm (Fin.castLE hd t))).ofLp j *
          B j col) =
        σ t * W col t := by
      refine (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans ?_
      simpa only [σ, W, topRightSingularCols, Matrix.of_apply, hval_cast] using hpt
    simpa only [L, Matrix.of_apply] using hpt'
  have hpos : ∀ t : Fin d, 0 < σ t := fun t ↦ by
    dsimp only [σ]
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact lt_of_lt_of_le t.isLt hd_rank
  have hD : IsUnit (Matrix.diagonal σ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hpos t).ne'
  have hW : Function.Injective W.mulVec := by
    have hWtW : Wᵀ * W = 1 := transpose_topRightSingularCols_mul_self B hd
    intro x y hxy
    have hmul : (Wᵀ * W) *ᵥ x = (Wᵀ * W) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    simpa [hWtW] using hmul
  exact (fullColRank_submatrixCols_deim_of_eq B W L (Matrix.diagonal σ) hLB hD hW).2

/-- When `U` has `d` orthonormal columns satisfying the left-Gram eigenvector equation
`(B * Bᵀ) * U = U * diagonal (fun t ↦ σ_t(B)^2)` and `d ≤ B.rank`, selecting columns of `B` via
`deimIndices (Bᵀ * U)` (`main.tex` line 498) produces a submatrix of full column rank `d`. -/
theorem fullColRank_submatrixCols_deim_transpose_mul {m : ℕ} {c : Type*} [Fintype c]
    [DecidableEq c] [Nonempty c] (B : Matrix (Fin m) c ℝ) {d : ℕ}
    (U : Matrix (Fin m) (Fin d) ℝ) (hU : Uᵀ * U = 1)
    (heig : (B * Bᵀ) * U =
      U * Matrix.diagonal (fun t : Fin d ↦ ((Matrix.toEuclideanLin B).singularValues t) ^ 2))
    (hd_rank : d ≤ B.rank) :
    (B.submatrix id (Matrix.deimIndices (Bᵀ * U))).rank = d := by
  let W := Bᵀ * U
  have hLB : Uᵀ * B = (1 : Matrix (Fin d) (Fin d) ℝ) * Wᵀ := by
    rw [Matrix.one_mul]
    simp [W, Matrix.transpose_mul]
  have hWtW : Wᵀ * W =
      Matrix.diagonal (fun t : Fin d ↦ ((Matrix.toEuclideanLin B).singularValues t) ^ 2) := by
    calc Wᵀ * W = Uᵀ * ((B * Bᵀ) * U) := by
          simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Uᵀ * U) * Matrix.diagonal
            (fun t : Fin d ↦ ((Matrix.toEuclideanLin B).singularValues t) ^ 2) := by
          rw [heig, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun t : Fin d ↦ ((Matrix.toEuclideanLin B).singularValues t) ^ 2) := by
          rw [hU, Matrix.one_mul]
  have hpos : ∀ t : Fin d, 0 < ((Matrix.toEuclideanLin B).singularValues t) ^ 2 := fun t ↦ by
    apply sq_pos_of_pos
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact lt_of_lt_of_le t.isLt hd_rank
  have hWtW_unit : IsUnit (Wᵀ * W) := by
    rw [hWtW, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hpos t).ne'
  have hW : Function.Injective W.mulVec := fun x y hxy ↦ by
    have hmul : (Wᵀ * W) *ᵥ x = (Wᵀ * W) *ᵥ y := by
      simpa only [← Matrix.mulVec_mulVec] using congrArg (Wᵀ *ᵥ ·) hxy
    exact Matrix.mulVec_injective_of_isUnit hWtW_unit hmul
  exact (fullColRank_submatrixCols_deim_of_eq B W Uᵀ (1 : Matrix (Fin d) (Fin d) ℝ) hLB
    isUnit_one hW).2

end RightSingularAndDeim

/-! ### 3. Thin-QR Projector Equivalence -/

section ThinQRProjector

/-- Orthogonal thin-QR factor `Q` of a matrix `C : Matrix (Fin m) (Fin r) ℝ` with `r ≤ m`. -/
noncomputable def thinQRFactor {m r : ℕ} (hrm : r ≤ m) (C : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  (Matrix.exists_thin_qr_factorization hrm C).choose

private lemma thinQRFactor_spec {m r : ℕ} (hrm : r ≤ m) (C : Matrix (Fin m) (Fin r) ℝ) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ,
      (thinQRFactor hrm C)ᵀ * thinQRFactor hrm C = 1 ∧
      R.IsUpperTriangular ∧ (∀ j, 0 ≤ R j j) ∧
      C = thinQRFactor hrm C * R ∧
      (C.rank = r → ∀ j, 0 < R j j) := by
  obtain ⟨R, hQ, hR_tri, hR_nn, hC, hR_pos⟩ :=
    (Matrix.exists_thin_qr_factorization hrm C).choose_spec
  refine ⟨R, ?_, hR_tri, hR_nn, hC, hR_pos⟩
  have hQ' : (thinQRFactor hrm C).IsUnitaryCols := hQ
  simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ'

/-- **Thin-QR projector identity** (`main.tex` lines 484–485): whenever
`C : Matrix (Fin m) (Fin r) ℝ` has full column rank `C.rank = r` (hence `r ≤ m`), its range
projector `C * C.pinv` equals `Q * Qᵀ` for its thin-QR orthogonal factor `Q`. -/
theorem mul_pinv_eq_qr_proj_of_rank_eq {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ)
    (hrank : C.rank = r) :
    let hrm : r ≤ m := by
      have h := C.rank_le_card_height
      rw [hrank, Fintype.card_fin] at h
      exact h
    let Q := thinQRFactor hrm C
    C * C.pinv = Q * Qᵀ := by
  intro hrm Q
  obtain ⟨R, hQtQ, hR_tri, _, hC, hR_pos⟩ := thinQRFactor_spec hrm C
  have hR_pos' : ∀ j, 0 < R j j := hR_pos hrank
  have hR_det : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos' j).ne'
  let G : Matrix (Fin r) (Fin m) ℝ := R⁻¹ * Qᵀ
  have hCG : C * G = Q * Qᵀ := by
    calc C * G = (Q * R) * (R⁻¹ * Qᵀ) := by rw [hC]
      _ = Q * (R * R⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᵀ := by rw [Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]
  have hGC : G * C = 1 := by
    calc G * C = (R⁻¹ * Qᵀ) * (Q * R) := by rw [hC]
      _ = R⁻¹ * (Qᵀ * Q) * R := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * R := by rw [hQtQ, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul R hR_det
  have hMP : Matrix.IsMoorePenroseInverse C G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hGC, Matrix.mul_one]
    · rw [hGC, Matrix.one_mul]
    · rw [hCG]
      change (Q * Qᵀ)ᵀ = Q * Qᵀ
      simp [Matrix.transpose_mul]
    · rw [hGC]
      exact Matrix.isHermitian_one
  have hGpinv : C.pinv = G := (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP)
  rw [hGpinv, hCG]

end ThinQRProjector

/-! ### 4. Partitioned DEIM and Repaired Lemma 1 -/

section PartitionedDeim

/-- Select `d_i` columns from cluster `V_i = clusterMatrix A part i` by applying DEIM to the
projected right singular vectors of `(1 - P) * V_i` (returning `0` when `d_i = 0`). -/
noncomputable def deimBlockSelect {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (i : Fin k) (P : Matrix (Fin m) (Fin m) ℝ)
    (d_i : ℕ) (hd_col : d_i ≤ Fintype.card {j : Fin n // part j = i}) :
    Matrix (Fin m) (Fin d_i) ℝ :=
  if hpos : 0 < d_i then
    let _ : Nonempty {j : Fin n // part j = i} :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le hpos hd_col)
    let V_i := clusterMatrix A part i
    let B := (1 - P) * V_i
    let W := topRightSingularCols B hd_col
    V_i.submatrix id (Matrix.deimIndices W)
  else
    0

/-- Definitional formula for `Papers.arxiv_2402_07325.deimBlockSelect`. -/
theorem deimBlockSelect_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (i : Fin k) (P : Matrix (Fin m) (Fin m) ℝ)
    (d_i : ℕ) (hd_col : d_i ≤ Fintype.card {j : Fin n // part j = i}) :
    deimBlockSelect A part i P d_i hd_col =
      if hpos : 0 < d_i then
        let _ : Nonempty {j : Fin n // part j = i} :=
          Fintype.card_pos_iff.mp (lt_of_lt_of_le hpos hd_col)
        let V_i := clusterMatrix A part i
        let B := (1 - P) * V_i
        let W := topRightSingularCols B hd_col
        V_i.submatrix id (Matrix.deimIndices W)
      else
        0 := rfl

/-- The columns selected by `deimBlockSelect` lie in the column space of cluster `V_i`. -/
theorem deimBlockSelect_col_mem_range {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (i : Fin k) (P : Matrix (Fin m) (Fin m) ℝ)
    (d_i : ℕ) (hd_col : d_i ≤ Fintype.card {j : Fin n // part j = i}) :
    LinearMap.range (deimBlockSelect A part i P d_i hd_col).mulVecLin ≤
      LinearMap.range (clusterMatrix A part i).mulVecLin := by
  rw [deimBlockSelect_def]
  split_ifs with hpos
  · let _ : Nonempty {j : Fin n // part j = i} :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le hpos hd_col)
    rintro _ ⟨v, rfl⟩
    let idx := Matrix.deimIndices (topRightSingularCols ((1 - P) * clusterMatrix A part i) hd_col)
    refine ⟨fun j ↦ ∑ t : Fin d_i, if idx t = j then v t else 0, funext fun row ↦ ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    calc ∑ j : {j : Fin n // part j = i},
          clusterMatrix A part i row j * ∑ t : Fin d_i, (if idx t = j then v t else 0)
        = ∑ j : {j : Fin n // part j = i}, ∑ t : Fin d_i,
            clusterMatrix A part i row j * (if idx t = j then v t else 0) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ t : Fin d_i, ∑ j : {j : Fin n // part j = i},
            clusterMatrix A part i row j * (if idx t = j then v t else 0) :=
          Finset.sum_comm
      _ = ∑ t : Fin d_i, clusterMatrix A part i row (idx t) * v t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_eq_single (idx t)]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hmem; exact absurd (Finset.mem_univ (idx t)) hmem
  · simp

/-- Horizontal column concatenation `[C₁, C₂]` of two matrices with the same row count. -/
def appendCols {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    Matrix (Fin m) (Fin (r₁ + r₂)) ℝ :=
  Matrix.of fun (row : Fin m) (t : Fin (r₁ + r₂)) ↦
    if h : (t : ℕ) < r₁ then C₁ row ⟨t, h⟩ else C₂ row ⟨(t : ℕ) - r₁, by omega⟩

/-- Definitional formula for `Papers.arxiv_2402_07325.appendCols`. -/
theorem appendCols_def {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    appendCols C₁ C₂ = Matrix.of fun (row : Fin m) (t : Fin (r₁ + r₂)) ↦
      if h : (t : ℕ) < r₁ then C₁ row ⟨t, h⟩ else C₂ row ⟨(t : ℕ) - r₁, by omega⟩ := rfl

private lemma appendCols_left_eq {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) (row : Fin m)
    (t : Fin r₁) : appendCols C₁ C₂ row (Fin.castAdd r₂ t) = C₁ row t := by
  simp [appendCols, t.isLt]

private lemma appendCols_right_eq {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) (row : Fin m)
    (t : Fin r₂) : appendCols C₁ C₂ row (Fin.natAdd r₁ t) = C₂ row t := by
  have hge : ¬ r₁ + (t : ℕ) < r₁ := by omega
  simp [appendCols, hge]

/-- Matrix-vector action of `appendCols C₁ C₂` splits as the sum of actions of `C₁` and `C₂`. -/
theorem mulVec_appendCols_split {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ)
    (w : Fin (r₁ + r₂) → ℝ) :
    appendCols C₁ C₂ *ᵥ w =
      C₁ *ᵥ (fun t : Fin r₁ ↦ w (Fin.castAdd r₂ t)) +
        C₂ *ᵥ (fun t : Fin r₂ ↦ w (Fin.natAdd r₁ t)) := by
  ext row
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun t _ ↦ by rw [appendCols_left_eq]
  · exact Finset.sum_congr rfl fun t _ ↦ by rw [appendCols_right_eq]

/-- The column space of `C₁` is contained in that of `appendCols C₁ C₂`. -/
theorem range_left_le_appendCols {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    LinearMap.range C₁.mulVecLin ≤ LinearMap.range (appendCols C₁ C₂).mulVecLin := by
  rintro _ ⟨v, rfl⟩
  refine ⟨fun t ↦ if h : (t : ℕ) < r₁ then v ⟨t, h⟩ else 0, ?_⟩
  change appendCols C₁ C₂ *ᵥ _ = C₁ *ᵥ v
  rw [mulVec_appendCols_split]
  have h1 : (fun t : Fin r₁ ↦ if h : ((Fin.castAdd r₂ t : Fin (r₁ + r₂)) : ℕ) < r₁ then
      v ⟨(Fin.castAdd r₂ t : ℕ), h⟩ else 0) = v := funext fun t ↦ by simp [t.isLt]
  have h2 : (fun t : Fin r₂ ↦ if h : ((Fin.natAdd r₁ t : Fin (r₁ + r₂)) : ℕ) < r₁ then
      v ⟨(Fin.natAdd r₁ t : ℕ), h⟩ else 0) = 0 := funext fun t ↦ by
    have hlt : ¬ r₁ + (t : ℕ) < r₁ := by omega
    simp [hlt]
  rw [h1, h2, Matrix.mulVec_zero, add_zero]

/-- The column space of `C₂` is contained in that of `appendCols C₁ C₂`. -/
theorem range_right_le_appendCols {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    LinearMap.range C₂.mulVecLin ≤ LinearMap.range (appendCols C₁ C₂).mulVecLin := by
  rintro _ ⟨v, rfl⟩
  refine ⟨fun t ↦ if h : (t : ℕ) < r₁ then 0 else v ⟨(t : ℕ) - r₁, by omega⟩, ?_⟩
  change appendCols C₁ C₂ *ᵥ _ = C₂ *ᵥ v
  rw [mulVec_appendCols_split]
  have h1 : (fun t : Fin r₁ ↦ if h : ((Fin.castAdd r₂ t : Fin (r₁ + r₂)) : ℕ) < r₁ then
      (0 : ℝ) else v ⟨(Fin.castAdd r₂ t : ℕ) - r₁, by omega⟩) = 0 :=
    funext fun t ↦ by simp [t.isLt]
  have h2 : (fun t : Fin r₂ ↦ if h : ((Fin.natAdd r₁ t : Fin (r₁ + r₂)) : ℕ) < r₁ then
      (0 : ℝ) else v ⟨(Fin.natAdd r₁ t : ℕ) - r₁, by omega⟩) = v := funext fun t ↦ by
    have hlt : ¬ r₁ + (t : ℕ) < r₁ := by omega
    simp [hlt]
  rw [h1, h2, Matrix.mulVec_zero, zero_add]

private lemma appendCols_fullColRank {m r₁ r₂ : ℕ}
    {C₁ : Matrix (Fin m) (Fin r₁) ℝ} {C₂ : Matrix (Fin m) (Fin r₂) ℝ}
    (h₁ : C₁.rank = r₁) (h₂ : ((1 - C₁ * C₁.pinv) * C₂).rank = r₂) :
    (appendCols C₁ C₂).rank = r₁ + r₂ := by
  have hinj1 : Function.Injective C₁.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective C₁).mp (h₁.trans (Fintype.card_fin r₁).symm)
  have hinj2 : Function.Injective ((1 - C₁ * C₁.pinv) * C₂).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective ((1 - C₁ * C₁.pinv) * C₂)).mp
      (h₂.trans (Fintype.card_fin r₂).symm)
  refine ((Matrix.rank_eq_card_iff_mulVec_injective (appendCols C₁ C₂)).mpr ?_).trans
    (Fintype.card_fin _)
  intro x y hxy
  have hzero : appendCols C₁ C₂ *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [mulVec_appendCols_split] at hzero
  set x₁ : Fin r₁ → ℝ := fun t ↦ (x - y) (Fin.castAdd r₂ t)
  set x₂ : Fin r₂ → ℝ := fun t ↦ (x - y) (Fin.natAdd r₁ t)
  have hproj_C1 : (1 - C₁ * C₁.pinv) * C₁ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
  have hmul2 : ((1 - C₁ * C₁.pinv) * C₂) *ᵥ x₂ = 0 := by
    have h := congrArg ((1 - C₁ * C₁.pinv) *ᵥ ·) hzero
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hproj_C1,
      Matrix.zero_mulVec, zero_add, Matrix.mulVec_zero] at h
    exact h
  have hx₂ : x₂ = 0 := hinj2 (hmul2.trans (Matrix.mulVec_zero _).symm)
  have hmul1 : C₁ *ᵥ x₁ = 0 := by
    simpa [hx₂] using hzero
  have hx₁ : x₁ = 0 := hinj1 (hmul1.trans (Matrix.mulVec_zero _).symm)
  ext t
  refine sub_eq_zero.mp ?_
  by_cases ht : (t : ℕ) < r₁
  · have := congrFun hx₁ ⟨t, ht⟩
    simpa [x₁] using this
  · have := congrFun hx₂ ⟨(t : ℕ) - r₁, by omega⟩
    have hcast : Fin.natAdd r₁ (⟨(t : ℕ) - r₁, by omega⟩ : Fin r₂) = t := by
      ext; simp; omega
    simpa [x₂, hcast] using this

/-- Recursive prefix state `(r_t, C_t)` of `\label{alg:pDEIM}` after processing the first `t`
rank-sorted clusters `order 0, …, order (t - 1)`. -/
noncomputable def partitionedDeimPrefix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i})
    (order : Equiv.Perm (Fin k)) : (t : ℕ) → t ≤ k → Σ r : ℕ, Matrix (Fin m) (Fin r) ℝ
  | 0, _ => ⟨0, 0⟩
  | t + 1, ht =>
    let prev := partitionedDeimPrefix A part d hd_col order t (Nat.le_of_succ_le ht)
    let i := order ⟨t, ht⟩
    let C_t := deimBlockSelect A part i (prev.2 * prev.2.pinv) (d i) (hd_col i)
    ⟨prev.1 + d i, appendCols prev.2 C_t⟩

/-- Base case `t = 0` of `Papers.arxiv_2402_07325.partitionedDeimPrefix`. -/
theorem partitionedDeimPrefix_zero {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i})
    (order : Equiv.Perm (Fin k)) (h0 : 0 ≤ k) :
    partitionedDeimPrefix A part d hd_col order 0 h0 = ⟨0, 0⟩ := rfl

/-- Recursive step `t + 1` of `Papers.arxiv_2402_07325.partitionedDeimPrefix`. -/
theorem partitionedDeimPrefix_succ {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i})
    (order : Equiv.Perm (Fin k)) (t : ℕ) (ht : t + 1 ≤ k) :
    partitionedDeimPrefix A part d hd_col order (t + 1) ht =
      let prev := partitionedDeimPrefix A part d hd_col order t (Nat.le_of_succ_le ht)
      let i := order ⟨t, ht⟩
      let C_t := deimBlockSelect A part i (prev.2 * prev.2.pinv) (d i) (hd_col i)
      ⟨prev.1 + d i, appendCols prev.2 C_t⟩ := rfl

/-- Final matrix `C` produced by `\label{alg:pDEIM}` (`t = k`), together with its accumulated
column count `∑ t, d (order t) = ∑ i, d i`. -/
noncomputable def partitionedDeim {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i}) :
    Σ r : ℕ, Matrix (Fin m) (Fin r) ℝ :=
  partitionedDeimPrefix A part d hd_col (sortOrderByRank d) k le_rfl

/-- Definitional formula for `Papers.arxiv_2402_07325.partitionedDeim`. -/
theorem partitionedDeim_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i}) :
    partitionedDeim A part d hd_col =
      partitionedDeimPrefix A part d hd_col (sortOrderByRank d) k le_rfl := rfl

/-- The columns `Cᵢ` selected from cluster `i` during `partitionedDeim`. -/
noncomputable def partitionedDeimBlock {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i}) (i : Fin k) :
    Matrix (Fin m) (Fin (d i)) ℝ :=
  let ord := sortOrderByRank d
  let t := ord.symm i
  let prev := partitionedDeimPrefix A part d hd_col ord t.1 (Nat.le_of_lt t.isLt)
  deimBlockSelect A part i (prev.2 * prev.2.pinv) (d i) (hd_col i)

/-- Every column of `partitionedDeimBlock` lies in the column space of cluster `i`. -/
theorem range_partitionedDeimBlock_le_cluster {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i}) (i : Fin k) :
    LinearMap.range (partitionedDeimBlock A part d hd_col i).mulVecLin ≤
      LinearMap.range (clusterMatrix A part i).mulVecLin :=
  deimBlockSelect_col_mem_range _ _ _ _ _ _

private lemma range_cast_matrix_eq {m a b : ℕ} (h : a = b)
    (M₁ : Matrix (Fin m) (Fin a) ℝ) (M₂ : Matrix (Fin m) (Fin b) ℝ)
    (hheq : HEq M₁ M₂) :
    LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin := by
  subst h
  cases eq_of_heq hheq
  rfl

private lemma partitionedDeimPrefix_mono_range {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i})
    (order : Equiv.Perm (Fin k)) :
    ∀ (s t : ℕ) (hs : s ≤ k) (ht : t ≤ k), s ≤ t →
      LinearMap.range (partitionedDeimPrefix A part d hd_col order s hs).2.mulVecLin ≤
        LinearMap.range (partitionedDeimPrefix A part d hd_col order t ht).2.mulVecLin := by
  intro s t hs ht hst
  induction t with
  | zero =>
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hst
    subst hs0
    exact le_rfl
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hst with hle | rfl
    · refine (ih (Nat.le_of_succ_le ht) hle).trans ?_
      rw [partitionedDeimPrefix_succ]
      exact range_left_le_appendCols _ _
    · exact le_rfl

/-- Every block `partitionedDeimBlock A part d hd_col i` has column space contained in that of
`partitionedDeim A part d hd_col`. -/
theorem range_partitionedDeimBlock_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i}) (i : Fin k) :
    LinearMap.range (partitionedDeimBlock A part d hd_col i).mulVecLin ≤
      LinearMap.range (partitionedDeim A part d hd_col).2.mulVecLin := by
  let ord := sortOrderByRank d
  let t := ord.symm i
  have ht1 : t.1 + 1 ≤ k := t.isLt
  have hord_t : ord ⟨t.1, ht1⟩ = i := ord.apply_symm_apply i
  have hstep :
      LinearMap.range (partitionedDeimBlock A part d hd_col i).mulVecLin ≤
        LinearMap.range
          (partitionedDeimPrefix A part d hd_col ord (t.1 + 1) ht1).2.mulVecLin := by
    rw [partitionedDeimPrefix_succ]
    refine le_trans ?_ (range_right_le_appendCols _ _)
    refine le_of_eq (range_cast_matrix_eq (congrArg d hord_t.symm) _ _ ?_)
    dsimp only [partitionedDeimBlock]
    rw [hord_t]
  exact hstep.trans
    (partitionedDeimPrefix_mono_range A part d hd_col ord (t.1 + 1) k ht1 le_rfl ht1)

private lemma partitionedDeimPrefix_width {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i})
    (order : Equiv.Perm (Fin k)) :
    ∀ (t : ℕ) (ht : t ≤ k),
      (partitionedDeimPrefix A part d hd_col order t ht).1 =
        ∑ s : Fin t, d (order (Fin.castLE ht s))
  | 0, _ => by simp [partitionedDeimPrefix_zero]
  | t + 1, ht => by
    rw [partitionedDeimPrefix_succ]
    dsimp only
    rw [partitionedDeimPrefix_width A part d hd_col order t (Nat.le_of_succ_le ht),
      Fin.sum_univ_castSucc]
    rfl

/-- `partitionedDeim` produces exactly `∑ i : Fin k, d i` columns. -/
theorem partitionedDeim_width {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i}) :
    (partitionedDeim A part d hd_col).1 = ∑ i : Fin k, d i := by
  rw [partitionedDeim_def, partitionedDeimPrefix_width]
  exact Equiv.sum_comp (sortOrderByRank d) d

private lemma deimBlockSelect_projected_rank {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (i : Fin k) (P : Matrix (Fin m) (Fin m) ℝ)
    (d_i : ℕ) (hd_col : d_i ≤ Fintype.card {j : Fin n // part j = i})
    (hrank : d_i ≤ ((1 - P) * clusterMatrix A part i).rank) :
    ((1 - P) * deimBlockSelect A part i P d_i hd_col).rank = d_i := by
  rw [deimBlockSelect_def]
  split_ifs with hpos
  · let _ : Nonempty {j : Fin n // part j = i} :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le hpos hd_col)
    have hmul : (1 - P) * ((clusterMatrix A part i).submatrix id
        (Matrix.deimIndices (topRightSingularCols ((1 - P) * clusterMatrix A part i) hd_col))) =
        ((1 - P) * clusterMatrix A part i).submatrix id
          (Matrix.deimIndices
            (topRightSingularCols ((1 - P) * clusterMatrix A part i) hd_col)) := by
      ext row t
      simp [Matrix.mul_apply]
    rw [hmul]
    exact fullColRank_submatrixCols_deim_topRightSingularCols ((1 - P) * clusterMatrix A part i)
      hrank
  · have hd0 : d_i = 0 := Nat.eq_zero_of_not_pos hpos
    subst hd0
    simp

/-- **Repaired `\label{lemma1}`**: if at every step `t` the projected cluster matrix
`(1 - C_{<t} C_{<t}⁺) V_{order t}` has rank at least `d (order t)`, then `partitionedDeim`
produces a full-column-rank matrix `C` of rank `∑ i, d i`. Note also that when `C_{<t}` has full
column rank, `C_{<t} C_{<t}⁺ = Q_{<t} Q_{<t}ᵀ` by `mul_pinv_eq_qr_proj_of_rank_eq`. -/
theorem partitionedDeim_fullColRank_of_projectedRank {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i})
    (hproj : ∀ (t : ℕ) (ht : t < k),
      let prev := partitionedDeimPrefix A part d hd_col (sortOrderByRank d) t ht.le
      d (sortOrderByRank d ⟨t, ht⟩) ≤
        ((1 - prev.2 * prev.2.pinv) * clusterMatrix A part (sortOrderByRank d ⟨t, ht⟩)).rank) :
    (partitionedDeim A part d hd_col).2.rank = ∑ i : Fin k, d i := by
  have hprefix : ∀ (t : ℕ) (ht : t ≤ k),
      (partitionedDeimPrefix A part d hd_col (sortOrderByRank d) t ht).2.rank =
        (partitionedDeimPrefix A part d hd_col (sortOrderByRank d) t ht).1 := by
    intro t
    induction t with
    | zero =>
      intro h0
      rw [partitionedDeimPrefix_zero]
      simp
    | succ t ih =>
      intro ht
      rw [partitionedDeimPrefix_succ]
      have h1 := ih (Nat.le_of_succ_le ht)
      have h2 := deimBlockSelect_projected_rank A part (sortOrderByRank d ⟨t, ht⟩)
        ((partitionedDeimPrefix A part d hd_col (sortOrderByRank d) t
            (Nat.le_of_succ_le ht)).2 *
          (partitionedDeimPrefix A part d hd_col (sortOrderByRank d) t
            (Nat.le_of_succ_le ht)).2.pinv)
        (d (sortOrderByRank d ⟨t, ht⟩)) (hd_col _) (hproj t ht)
      exact appendCols_fullColRank h1 h2
  rw [partitionedDeim_def, hprefix k le_rfl, ← partitionedDeim_width A part d hd_col,
    partitionedDeim_def]

/-- Every column of `partitionedDeim` lies in the column space of `A` (`range C ≤ range A`). -/
theorem range_partitionedDeim_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i}) :
    LinearMap.range (partitionedDeim A part d hd_col).2.mulVecLin ≤
      LinearMap.range A.mulVecLin := by
  have hcluster_le : ∀ i : Fin k,
      LinearMap.range (clusterMatrix A part i).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    intro i y hy
    rcases hy with ⟨v, rfl⟩
    refine ⟨fun j ↦ if h : part j = i then v ⟨j, h⟩ else 0, funext fun row ↦ ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, clusterMatrix_apply]
    let e : (Σ c : Fin k, {j : Fin n // part j = c}) ≃ Fin n := Equiv.sigmaFiberEquiv part
    calc ∑ j : Fin n, A row j * (if h : part j = i then v ⟨j, h⟩ else 0)
        = ∑ p : (Σ c : Fin k, {j : Fin n // part j = c}),
            A row p.2.1 * (if h : part p.2.1 = i then v ⟨p.2.1, h⟩ else 0) :=
          (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      _ = ∑ c : Fin k, ∑ j : {j : Fin n // part j = c},
            A row j.1 * (if h : part j.1 = i then v ⟨j.1, h⟩ else 0) :=
          Fintype.sum_sigma (f := fun p : Σ c : Fin k, {j : Fin n // part j = c} ↦
            A row p.2.1 * (if h : part p.2.1 = i then v ⟨p.2.1, h⟩ else 0))
      _ = ∑ j : {j : Fin n // part j = i}, A row j.1 * v j := by
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [j.2]
          · intro c _ hc
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hjne : part j.1 ≠ i := j.2.symm ▸ hc
            simp [hjne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
  have hprefix : ∀ (t : ℕ) (ht : t ≤ k),
      LinearMap.range (partitionedDeimPrefix A part d hd_col (sortOrderByRank d) t ht).2.mulVecLin ≤
        LinearMap.range A.mulVecLin := by
    intro t
    induction t with
    | zero =>
      intro h0
      rw [partitionedDeimPrefix_zero]
      simp
    | succ t ih =>
      intro ht
      rw [partitionedDeimPrefix_succ]
      rintro _ ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, mulVec_appendCols_split]
      refine Submodule.add_mem _ (ih (Nat.le_of_succ_le ht) ⟨_, rfl⟩) ?_
      exact hcluster_le _ (deimBlockSelect_col_mem_range _ _ _ _ _ _ ⟨_, rfl⟩)
  exact hprefix k le_rfl

/-- **Rank-clamped `PartitionedDEIM`** matching `\KwResult` (`C ∈ ℝ^{m × r̃}`, `r̃ ≤ r`, line 473):
at each step `t`, clamps the target rank to `min (d (order t)) (((1 - P_{<t}) V_{order t}).rank)`
so that `C` has full column rank `r̃ ≤ ∑ i, d i` unconditionally. -/
noncomputable def adaptivePartitionedDeimPrefix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (order : Equiv.Perm (Fin k)) :
    (t : ℕ) → t ≤ k → Σ r : ℕ, Matrix (Fin m) (Fin r) ℝ
  | 0, _ => ⟨0, 0⟩
  | t + 1, ht =>
    let prev := adaptivePartitionedDeimPrefix A part d order t (Nat.le_of_succ_le ht)
    let i := order ⟨t, ht⟩
    let P := prev.2 * prev.2.pinv
    let d_eff := min (d i) ((1 - P) * clusterMatrix A part i).rank
    have hd_col : d_eff ≤ Fintype.card {j : Fin n // part j = i} :=
      (min_le_right _ _).trans ((1 - P) * clusterMatrix A part i).rank_le_card_width
    let C_t := deimBlockSelect A part i P d_eff hd_col
    ⟨prev.1 + d_eff, appendCols prev.2 C_t⟩

/-- Base case `t = 0` of `Papers.arxiv_2402_07325.adaptivePartitionedDeimPrefix`. -/
theorem adaptivePartitionedDeimPrefix_zero {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (order : Equiv.Perm (Fin k)) (h0 : 0 ≤ k) :
    adaptivePartitionedDeimPrefix A part d order 0 h0 = ⟨0, 0⟩ := rfl

/-- Recursive step `t + 1` of `Papers.arxiv_2402_07325.adaptivePartitionedDeimPrefix`. -/
theorem adaptivePartitionedDeimPrefix_succ {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (order : Equiv.Perm (Fin k))
    (t : ℕ) (ht : t + 1 ≤ k) :
    adaptivePartitionedDeimPrefix A part d order (t + 1) ht =
      let prev := adaptivePartitionedDeimPrefix A part d order t (Nat.le_of_succ_le ht)
      let i := order ⟨t, ht⟩
      let P := prev.2 * prev.2.pinv
      let d_eff := min (d i) ((1 - P) * clusterMatrix A part i).rank
      have hd_col : d_eff ≤ Fintype.card {j : Fin n // part j = i} :=
        (min_le_right _ _).trans ((1 - P) * clusterMatrix A part i).rank_le_card_width
      let C_t := deimBlockSelect A part i P d_eff hd_col
      ⟨prev.1 + d_eff, appendCols prev.2 C_t⟩ := rfl

/-- Final rank-clamped `PartitionedDEIM` output `(r̃, C)`. -/
noncomputable def adaptivePartitionedDeim {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) :
    Σ r : ℕ, Matrix (Fin m) (Fin r) ℝ :=
  adaptivePartitionedDeimPrefix A part d (sortOrderByRank d) k le_rfl

/-- Definitional formula for `Papers.arxiv_2402_07325.adaptivePartitionedDeim`. -/
theorem adaptivePartitionedDeim_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) :
    adaptivePartitionedDeim A part d =
      adaptivePartitionedDeimPrefix A part d (sortOrderByRank d) k le_rfl := rfl

/-- The effective rank selected from cluster `i` in `adaptivePartitionedDeim`. -/
noncomputable def adaptivePartitionedDeimBlockRank {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (i : Fin k) : ℕ :=
  let ord := sortOrderByRank d
  let t := ord.symm i
  let prev := adaptivePartitionedDeimPrefix A part d ord t.1 (Nat.le_of_lt t.isLt)
  let P := prev.2 * prev.2.pinv
  min (d i) ((1 - P) * clusterMatrix A part i).rank

/-- The columns `Cᵢ` selected from cluster `i` during `adaptivePartitionedDeim`. -/
noncomputable def adaptivePartitionedDeimBlock {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (i : Fin k) :
    Matrix (Fin m) (Fin (adaptivePartitionedDeimBlockRank A part d i)) ℝ :=
  let ord := sortOrderByRank d
  let t := ord.symm i
  let prev := adaptivePartitionedDeimPrefix A part d ord t.1 (Nat.le_of_lt t.isLt)
  let P := prev.2 * prev.2.pinv
  deimBlockSelect A part i P (adaptivePartitionedDeimBlockRank A part d i)
    ((min_le_right _ _).trans ((1 - P) * clusterMatrix A part i).rank_le_card_width)

/-- Every column of `adaptivePartitionedDeimBlock` lies in the column space of cluster `i`. -/
theorem range_adaptivePartitionedDeimBlock_le_cluster {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (i : Fin k) :
    LinearMap.range (adaptivePartitionedDeimBlock A part d i).mulVecLin ≤
      LinearMap.range (clusterMatrix A part i).mulVecLin :=
  deimBlockSelect_col_mem_range _ _ _ _ _ _

private lemma adaptivePartitionedDeimPrefix_mono_range {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (order : Equiv.Perm (Fin k)) :
    ∀ (s t : ℕ) (hs : s ≤ k) (ht : t ≤ k), s ≤ t →
      LinearMap.range (adaptivePartitionedDeimPrefix A part d order s hs).2.mulVecLin ≤
        LinearMap.range (adaptivePartitionedDeimPrefix A part d order t ht).2.mulVecLin := by
  intro s t hs ht hst
  induction t with
  | zero =>
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hst
    subst hs0
    exact le_rfl
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hst with hle | rfl
    · refine (ih (Nat.le_of_succ_le ht) hle).trans ?_
      rw [adaptivePartitionedDeimPrefix_succ]
      exact range_left_le_appendCols _ _
    · exact le_rfl

private lemma deimBlockSelect_heq_of_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {i₁ i₂ : Fin k} (hi : i₁ = i₂)
    (P₁ P₂ : Matrix (Fin m) (Fin m) ℝ) (hP : P₁ = P₂)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h₁ : d₁ ≤ Fintype.card {j : Fin n // part j = i₁})
    (h₂ : d₂ ≤ Fintype.card {j : Fin n // part j = i₂}) :
    HEq (deimBlockSelect A part i₁ P₁ d₁ h₁) (deimBlockSelect A part i₂ P₂ d₂ h₂) := by
  subst hi; subst hP; subst hd; rfl

/-- Every block `adaptivePartitionedDeimBlock A part d i` has column space contained in that of
`adaptivePartitionedDeim A part d`. -/
theorem range_adaptivePartitionedDeimBlock_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) (i : Fin k) :
    LinearMap.range (adaptivePartitionedDeimBlock A part d i).mulVecLin ≤
      LinearMap.range (adaptivePartitionedDeim A part d).2.mulVecLin := by
  let ord := sortOrderByRank d
  let t := ord.symm i
  have ht1 : t.1 + 1 ≤ k := t.isLt
  have hord_t : ord ⟨t.1, ht1⟩ = i := ord.apply_symm_apply i
  have hdeq :
      min (d (ord ⟨t.1, ht1⟩))
          ((1 - (adaptivePartitionedDeimPrefix A part d ord t.1 (Nat.le_of_succ_le ht1)).2 *
              (adaptivePartitionedDeimPrefix A part d ord t.1 (Nat.le_of_succ_le ht1)).2.pinv) *
            clusterMatrix A part (ord ⟨t.1, ht1⟩)).rank =
        adaptivePartitionedDeimBlockRank A part d i := by
    simp only [adaptivePartitionedDeimBlockRank]
    congr 2 <;> rw [hord_t]
  have hstep :
      LinearMap.range (adaptivePartitionedDeimBlock A part d i).mulVecLin ≤
        LinearMap.range
          (adaptivePartitionedDeimPrefix A part d ord (t.1 + 1) ht1).2.mulVecLin := by
    rw [adaptivePartitionedDeimPrefix_succ]
    refine le_trans ?_ (range_right_le_appendCols _ _)
    refine le_of_eq (range_cast_matrix_eq hdeq.symm _ _ ?_)
    dsimp only [adaptivePartitionedDeimBlock]
    exact deimBlockSelect_heq_of_eq A part hord_t.symm _ _ rfl hdeq.symm _ _
  exact hstep.trans
    (adaptivePartitionedDeimPrefix_mono_range A part d ord (t.1 + 1) k ht1 le_rfl ht1)

/-- Unconditional full column rank and width bound `r̃ ≤ ∑ i, d i` for `adaptivePartitionedDeim`. -/
theorem adaptivePartitionedDeim_fullColRank {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) (d : Fin k → ℕ) :
    (adaptivePartitionedDeim A part d).2.rank = (adaptivePartitionedDeim A part d).1 ∧
      (adaptivePartitionedDeim A part d).1 ≤ ∑ i : Fin k, d i := by
  have hprefix : ∀ (t : ℕ) (ht : t ≤ k),
      (adaptivePartitionedDeimPrefix A part d (sortOrderByRank d) t ht).2.rank =
        (adaptivePartitionedDeimPrefix A part d (sortOrderByRank d) t ht).1 ∧
      (adaptivePartitionedDeimPrefix A part d (sortOrderByRank d) t ht).1 ≤
        ∑ s : Fin t, d (sortOrderByRank d (Fin.castLE ht s)) := by
    intro t
    induction t with
    | zero =>
      intro h0
      rw [adaptivePartitionedDeimPrefix_zero]
      simp
    | succ t ih =>
      intro ht
      obtain ⟨h1, hle⟩ := ih (Nat.le_of_succ_le ht)
      rw [adaptivePartitionedDeimPrefix_succ]
      refine ⟨?_, ?_⟩
      · refine appendCols_fullColRank h1 ?_
        exact deimBlockSelect_projected_rank _ _ _ _ _ _ (min_le_right _ _)
      · rw [Fin.sum_univ_castSucc]
        exact Nat.add_le_add hle (min_le_left _ _)
  obtain ⟨hr, hle⟩ := hprefix k le_rfl
  refine ⟨hr, hle.trans_eq ?_⟩
  exact Equiv.sum_comp (sortOrderByRank d) d

end PartitionedDeim

end Papers.arxiv_2402_07325
