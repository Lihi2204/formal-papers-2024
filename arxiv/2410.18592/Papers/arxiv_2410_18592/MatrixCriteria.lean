module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Xiong, Jianzhou Liu, "The Role of
   Tensor-Generated Matrices in Analyzing Spin State Classicality and Tensor H-Eigenvalue
   Distributions", arXiv:2410.18592, https://arxiv.org/abs/2410.18592. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Papers.arxiv_2410_18592.Defs
import Mathlib.Analysis.MeanInequalities
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Matrix `H`-Matrix Criteria and Eigenvalue Inclusion Theorems

This module proves the matrix-level `H`-matrix criteria, weighted AM–GM inequalities,
irreducible diagonal dominance criteria (including the counterexample and sharp repair of the
irreducible doubly diagonally dominant case), classical matrix eigenvalue inclusion theorems
(Brauer, Ostrowski, and `S`-type), and weakly chained diagonal dominance criterion used in
Xiong and Liu, *The Role of Tensor-Generated Matrices in Analyzing Spin State Classicality
and Tensor H-Eigenvalue Distributions* (`arXiv:2410.18592`), all under standard Lean axioms.

## Main declarations

* `weighted_am_gm`, `weighted_am_gm_nonneg`, `weighted_am_gm_eq_iff`,
  `weighted_am_gm_eq_iff_boundary_counterexample`: weighted AM–GM inequality and boundary
  equality characterization (Lemma 7).
* `isHMatrix_of_no_nonpos_real_eigenvalue_comparisonMatrix`,
  `isHMatrix_of_isBlockIrreducible_no_nonpos_posEigenvector`: Perron–Frobenius criteria for
  `Matrix.IsHMatrix`.
* `isHMatrix_of_isStrictlyRowDiagDominant`, `isHMatrix_of_isStrictlyDoublyDiagDominant`,
  `isHMatrix_of_isStrictlyGammaDiagDominant`, `isHMatrix_of_isStrictlyProdGammaDiagDominant`,
  `isHMatrix_of_isGenDiagDominant`, `isHMatrix_of_isGenGammaDiagDominant`,
  `isHMatrix_of_isGenProdGammaDiagDominant`, `lemma_hmat`: strict and generalized `H`-matrix
  criteria (Lemma 1).
* `isHMatrix_of_isBlockIrreducible_diagDominant`, `not_lemma_3_8_part2_literal`,
  `isHMatrix_of_isBlockIrreducible_doublyDiagDominant_strict_edge`,
  `isHMatrix_of_isBlockIrreducible_gammaDiagDominant`,
  `isHMatrix_of_isBlockIrreducible_prodGammaDiagDominant`: irreducible `H`-matrix criteria
  and counterexample/repair of the doubly diagonally dominant case (Lemma 3).
* `brauer_cassini_matrix`, `ostrowski_matrix`, `matrixSGershgorinDisk`, `matrixSVSet`,
  `matrixSTypeSet`, `exists_mem_matrixSTypeSet_of_mulVec_eq_smul`,
  `mem_matrixSTypeSet_of_hasEigenvalue`, `isHMatrix_of_isStrictlySDiagDominant`:
  Brauer, Ostrowski, and `S`-type matrix eigenvalue inclusion theorems (§5).
* `isHMatrix_of_weaklyChainedDiagDominant`: weakly chained diagonally dominant matrices are
  `H`-matrices.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_18592

section WeightedAMGM

/-- Weighted AM–GM inequality for nonnegative reals `p, q ≥ 0` and `γ ∈ [0, 1]`:
`p ^ γ * q ^ (1 - γ) ≤ γ * p + (1 - γ) * q`. -/
theorem weighted_am_gm_nonneg {p q γ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    p ^ γ * q ^ (1 - γ) ≤ γ * p + (1 - γ) * q :=
  Real.geom_mean_le_arith_mean2_weighted hγ0 (sub_nonneg.mpr hγ1) hp hq (add_sub_cancel γ 1)

/-- Weighted AM–GM inequality for positive reals `p, q > 0` and `γ ∈ [0, 1]` (Lemma 7). -/
theorem weighted_am_gm {p q γ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    p ^ γ * q ^ (1 - γ) ≤ γ * p + (1 - γ) * q :=
  weighted_am_gm_nonneg hp.le hq.le hγ0 hγ1

/-- Equality characterization for weighted AM–GM in the interior `0 < γ < 1` (Lemma 7, repaired
at the boundary `γ ∈ {0, 1}`). -/
theorem weighted_am_gm_eq_iff {p q γ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    p ^ γ * q ^ (1 - γ) = γ * p + (1 - γ) * q ↔ p = q :=
  Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hγ0 (sub_pos.mpr hγ1) hp.le hq.le
    (add_sub_cancel γ 1)

/-- Boundary counterexample showing that the literal equality characterization of Lemma 7 fails
at `γ = 0` (and symmetrically at `γ = 1`). -/
theorem weighted_am_gm_eq_iff_boundary_counterexample :
    ∃ p q γ : ℝ, 0 < p ∧ 0 < q ∧ 0 ≤ γ ∧ γ ≤ 1 ∧
      p ^ γ * q ^ (1 - γ) = γ * p + (1 - γ) * q ∧ p ≠ q :=
  ⟨1, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end WeightedAMGM

section PerronHMatrixHelpers

private lemma offDiagRowSum_comparisonMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup R] (A : Matrix n n R) (i : n) :
    A.comparisonMatrix.offDiagRowSum i = A.offDiagRowSum i := by
  rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [Matrix.comparisonMatrix_apply_ne A hij, norm_neg, Real.norm_of_nonneg (norm_nonneg _)]

private lemma offDiagColSum_comparisonMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup R] (A : Matrix n n R) (j : n) :
    A.comparisonMatrix.offDiagColSum j = A.offDiagColSum j := by
  rw [Matrix.offDiagColSum_eq_offDiagRowSum_transpose, ← Matrix.comparisonMatrix_transpose,
    offDiagRowSum_comparisonMatrix, Matrix.offDiagRowSum_transpose]

private lemma ostrowskiRadius_comparisonMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup R] (A : Matrix n n R) (γ : ℝ) (i : n) :
    A.comparisonMatrix.ostrowskiRadius γ i = A.ostrowskiRadius γ i := by
  rw [Matrix.ostrowskiRadius_def, Matrix.ostrowskiRadius_def,
    offDiagRowSum_comparisonMatrix, offDiagColSum_comparisonMatrix]

private lemma offDiagRowSumS_comparisonMatrix {n R : Type*} [DecidableEq n]
    [SeminormedAddCommGroup R] (A : Matrix n n R) (S : Finset n) (i : n) :
    offDiagRowSumS A.comparisonMatrix S i = offDiagRowSumS A S i := by
  rw [offDiagRowSumS_def, offDiagRowSumS_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [Matrix.comparisonMatrix_apply_ne A hij, norm_neg, Real.norm_of_nonneg (norm_nonneg _)]

private lemma offDiagRowSumComplS_comparisonMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup R] (A : Matrix n n R) (S : Finset n) (i : n) :
    offDiagRowSumComplS A.comparisonMatrix S i = offDiagRowSumComplS A S i := by
  rw [offDiagRowSumComplS_def, offDiagRowSumComplS_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [Matrix.comparisonMatrix_apply_ne A hij, norm_neg, Real.norm_of_nonneg (norm_nonneg _)]

private lemma isBlockIrreducible_comparisonMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup R] {A : Matrix n n R} (hirr : A.IsBlockIrreducible) :
    A.comparisonMatrix.IsBlockIrreducible := by
  rw [Matrix.isBlockIrreducible_iff] at hirr ⊢
  refine ⟨hirr.1, fun hred ↦ hirr.2 ?_⟩
  rw [Matrix.isBlockReducible_iff] at hred ⊢
  obtain ⟨s, hs, hs_ne, hzero⟩ := hred
  refine ⟨s, hs, hs_ne, fun i hi j hj ↦ ?_⟩
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  have h0 := hzero i hi j hj
  rw [Matrix.comparisonMatrix_apply_ne A hij, neg_eq_zero, norm_eq_zero] at h0
  exact h0

private lemma comparisonMatrix_mulVec_apply_eq_sub {n R : Type*} [Fintype n] [DecidableEq n]
    [Norm R] (A : Matrix n n R) (v : n → ℝ) (i : n) :
    (A.comparisonMatrix *ᵥ v) i = ‖A i i‖ * v i - ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ A.comparisonMatrix i j * v j) (Finset.mem_univ i),
    Matrix.comparisonMatrix_apply_self, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Matrix.comparisonMatrix_apply_ne A (Finset.mem_erase.mp hj).1.symm, neg_mul]

/-- If every nonnegative nonzero eigenvector of `A.comparisonMatrix` has strictly positive real
eigenvalue, then `A` is an `H`-matrix. -/
theorem isHMatrix_of_no_nonpos_real_eigenvalue_comparisonMatrix {n K : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [NormedField K] {A : Matrix n n K}
    (h : ∀ (μ : ℝ) (v : n → ℝ), 0 ≤ v → v ≠ 0 → A.comparisonMatrix *ᵥ v = μ • v → 0 < μ) :
    A.IsHMatrix := by
  let α : ℝ := (∑ i : n, ‖A i i‖) + 1
  let N : Matrix n n ℝ := α • (1 : Matrix n n ℝ) - A.comparisonMatrix
  have hα_nonneg : 0 ≤ α := by
    have hs : 0 ≤ ∑ i : n, ‖A i i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  have hα_gt : ∀ i : n, A.comparisonMatrix i i < α := fun i ↦ by
    rw [Matrix.comparisonMatrix_apply_self]
    have hle : ‖A i i‖ ≤ ∑ k : n, ‖A k k‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (A k k)) (Finset.mem_univ i)
    linarith
  have hN_nn : N.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro i j
    change 0 ≤ α * (1 : Matrix n n ℝ) i j - A.comparisonMatrix i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, mul_one]
      exact (sub_pos.mpr (hα_gt i)).le
    · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub,
        Matrix.comparisonMatrix_apply_ne A hij, neg_neg]
      exact norm_nonneg _
  have hdecomp : A.comparisonMatrix = α • (1 : Matrix n n ℝ) - N := by
    ext i j
    simp [N]
  obtain ⟨r, hr0, hsr, v, hv0, hvne, hNv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN_nn.apply i j)
  have hMv : A.comparisonMatrix *ᵥ v = (α - r) • v := by
    rw [hdecomp, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNv, sub_smul]
  have hpos : 0 < α - r := h (α - r) v hv0 hvne hMv
  have hpr : Matrix.perronRoot N = r := by
    rw [Matrix.perronRoot_def, hsr, ENNReal.toReal_ofReal hr0]
  rw [Matrix.isHMatrix_iff, Matrix.isNonsingularMMatrix_iff]
  exact ⟨α, N, hα_nonneg, hN_nn, by linarith, hdecomp⟩

/-- If `A` is block-irreducible and every entrywise positive eigenvector of `A.comparisonMatrix`
has strictly positive real eigenvalue, then `A` is an `H`-matrix. -/
theorem isHMatrix_of_isBlockIrreducible_no_nonpos_posEigenvector {n K : Type*}
    [Fintype n] [DecidableEq n] [NormedField K] {A : Matrix n n K}
    (hirr : A.IsBlockIrreducible)
    (h : ∀ (μ : ℝ) (v : n → ℝ), (∀ i, 0 < v i) → A.comparisonMatrix *ᵥ v = μ • v → 0 < μ) :
    A.IsHMatrix := by
  have _ : Nonempty n := hirr.nonempty
  let α : ℝ := (∑ i : n, ‖A i i‖) + 1
  let N : Matrix n n ℝ := α • (1 : Matrix n n ℝ) - A.comparisonMatrix
  have hα_nonneg : 0 ≤ α := by
    have hs : 0 ≤ ∑ i : n, ‖A i i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  have hα_gt : ∀ i : n, A.comparisonMatrix i i < α := fun i ↦ by
    rw [Matrix.comparisonMatrix_apply_self]
    have hle : ‖A i i‖ ≤ ∑ k : n, ‖A k k‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (A k k)) (Finset.mem_univ i)
    linarith
  have hN_nn : N.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro i j
    change 0 ≤ α * (1 : Matrix n n ℝ) i j - A.comparisonMatrix i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, mul_one]
      exact (sub_pos.mpr (hα_gt i)).le
    · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub,
        Matrix.comparisonMatrix_apply_ne A hij, neg_neg]
      exact norm_nonneg _
  have hdecomp : A.comparisonMatrix = α • (1 : Matrix n n ℝ) - N := by
    ext i j
    simp [N]
  have hN_irr : N.IsIrreducible :=
    (isBlockIrreducible_comparisonMatrix hirr).isIrreducible_smul_one_sub
      (Matrix.comparisonMatrix_isZMatrix A) hα_gt
  obtain ⟨r, hr0, hsr, v, hv0, hvne, hNv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN_nn.apply i j)
  have hvpos : ∀ i, 0 < v i := fun i ↦ hN_irr.pos_of_mulVec_eq_smul hv0 hvne hNv i
  have hMv : A.comparisonMatrix *ᵥ v = (α - r) • v := by
    rw [hdecomp, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNv, sub_smul]
  have hpos : 0 < α - r := h (α - r) v hvpos hMv
  have hpr : Matrix.perronRoot N = r := by
    rw [Matrix.perronRoot_def, hsr, ENNReal.toReal_ofReal hr0]
  rw [Matrix.isHMatrix_iff, Matrix.isNonsingularMMatrix_iff]
  exact ⟨α, N, hα_nonneg, hN_nn, by linarith, hdecomp⟩

end PerronHMatrixHelpers

section Lemma1

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Lemma 1(1): Every strictly row diagonally dominant matrix is an `H`-matrix. -/
theorem isHMatrix_of_isStrictlyRowDiagDominant {A : Matrix n n 𝕜}
    (hA : A.IsStrictlyRowDiagDominant) : A.IsHMatrix :=
  hA.isHMatrix

/-- Lemma 1(2): Every strictly doubly diagonally dominant matrix (for `n ≥ 2`) is an `H`-matrix. -/
theorem isHMatrix_of_isStrictlyDoublyDiagDominant [Nontrivial n] {A : Matrix n n 𝕜}
    (hA : IsStrictlyDoublyDiagDominant A) : A.IsHMatrix := by
  refine isHMatrix_of_no_nonpos_real_eigenvalue_comparisonMatrix fun μ v _ hvne hMv ↦ ?_
  by_contra hμ
  push Not at hμ
  obtain ⟨i, j, hij, hmem⟩ := Matrix.exists_mem_brauerCassiniOval_of_mulVec_eq_smul hMv hvne
  rw [Matrix.mem_brauerCassiniOval_iff, Matrix.comparisonMatrix_apply_self,
    Matrix.comparisonMatrix_apply_self, offDiagRowSum_comparisonMatrix,
    offDiagRowSum_comparisonMatrix] at hmem
  have hi : ‖A i i‖ ≤ ‖μ - ‖A i i‖‖ := by
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [norm_nonneg (A i i)])]
    linarith
  have hj : ‖A j j‖ ≤ ‖μ - ‖A j j‖‖ := by
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [norm_nonneg (A j j)])]
    linarith
  have hmul : ‖A i i‖ * ‖A j j‖ ≤ ‖μ - ‖A i i‖‖ * ‖μ - ‖A j j‖‖ :=
    mul_le_mul hi hj (norm_nonneg _) (norm_nonneg _)
  linarith [isStrictlyDoublyDiagDominant_iff.mp hA i j hij]

/-- Lemma 1(4): Every strictly product `γ`-diagonally dominant matrix (`γ ∈ [0, 1]`) is an
`H`-matrix. -/
theorem isHMatrix_of_isStrictlyProdGammaDiagDominant {A : Matrix n n 𝕜} {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hA : IsStrictlyProdGammaDiagDominant γ A) : A.IsHMatrix := by
  by_cases hemp : IsEmpty n
  · exact (show A.IsStrictlyRowDiagDominant from fun i ↦ IsEmpty.elim hemp i).isHMatrix
  · have _ : Nonempty n := not_isEmpty_iff.mp hemp
    refine isHMatrix_of_no_nonpos_real_eigenvalue_comparisonMatrix fun μ v _ hvne hMv ↦ ?_
    by_contra hμ
    push Not at hμ
    obtain ⟨i, hi⟩ :=
      Matrix.exists_norm_sub_diag_le_ostrowskiRadius_of_mulVec_eq_smul hγ hMv hvne
    rw [Matrix.comparisonMatrix_apply_self, ostrowskiRadius_comparisonMatrix] at hi
    have hge : ‖A i i‖ ≤ ‖μ - ‖A i i‖‖ := by
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [norm_nonneg (A i i)])]
      linarith
    linarith [isStrictlyProdGammaDiagDominant_iff.mp hA i]

/-- Lemma 1(3): Every strictly `γ`-diagonally dominant matrix (`γ ∈ [0, 1]`) is an `H`-matrix. -/
theorem isHMatrix_of_isStrictlyGammaDiagDominant {A : Matrix n n 𝕜} {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hA : IsStrictlyGammaDiagDominant γ A) : A.IsHMatrix := by
  refine isHMatrix_of_isStrictlyProdGammaDiagDominant hγ
    (isStrictlyProdGammaDiagDominant_iff.mpr fun i ↦ ?_)
  rw [Matrix.ostrowskiRadius_def]
  exact lt_of_le_of_lt
    (weighted_am_gm_nonneg (A.offDiagRowSum_nonneg i) (A.offDiagColSum_nonneg i) hγ.1 hγ.2)
    (isStrictlyGammaDiagDominant_iff.mp hA i)

/-- Lemma 1(5a): Every generalized diagonally dominant matrix is an `H`-matrix. -/
theorem isHMatrix_of_isGenDiagDominant {A : Matrix n n 𝕜}
    (hA : IsGenDiagDominant A) : A.IsHMatrix := by
  obtain ⟨d, hd, hsd⟩ := (isGenDiagDominant_def A).mp hA
  have hd' : ∀ i : n, (d i : 𝕜) ≠ 0 := fun i ↦ by
    rw [ne_eq, RCLike.ofReal_eq_zero]
    exact (hd i).ne'
  exact (Matrix.isHMatrix_mul_diagonal_iff hd').mp (isHMatrix_of_isStrictlyRowDiagDominant hsd)

/-- Lemma 1(5b): Every generalized `γ`-diagonally dominant matrix (`γ ∈ [0, 1]`) is an
`H`-matrix. -/
theorem isHMatrix_of_isGenGammaDiagDominant {A : Matrix n n 𝕜} {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hA : IsGenGammaDiagDominant γ A) : A.IsHMatrix := by
  obtain ⟨d, hd, hsd⟩ := (isGenGammaDiagDominant_def γ A).mp hA
  have hd' : ∀ i : n, (d i : 𝕜) ≠ 0 := fun i ↦ by
    rw [ne_eq, RCLike.ofReal_eq_zero]
    exact (hd i).ne'
  exact (Matrix.isHMatrix_mul_diagonal_iff hd').mp
    (isHMatrix_of_isStrictlyGammaDiagDominant hγ hsd)

/-- Lemma 1(5c): Every generalized product `γ`-diagonally dominant matrix (`γ ∈ [0, 1]`) is an
`H`-matrix. -/
theorem isHMatrix_of_isGenProdGammaDiagDominant {A : Matrix n n 𝕜} {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hA : IsGenProdGammaDiagDominant γ A) : A.IsHMatrix := by
  obtain ⟨d, hd, hsd⟩ := (isGenProdGammaDiagDominant_def γ A).mp hA
  have hd' : ∀ i : n, (d i : 𝕜) ≠ 0 := fun i ↦ by
    rw [ne_eq, RCLike.ofReal_eq_zero]
    exact (hd i).ne'
  exact (Matrix.isHMatrix_mul_diagonal_iff hd').mp
    (isHMatrix_of_isStrictlyProdGammaDiagDominant hγ hsd)

/-- Lemma 1: Combined sufficient diagonal dominance criteria for `A.IsHMatrix`. -/
theorem lemma_hmat [Nontrivial n] {A : Matrix n n 𝕜}
    (h : A.IsStrictlyRowDiagDominant ∨
      IsStrictlyDoublyDiagDominant A ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1, IsStrictlyGammaDiagDominant γ A) ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1, IsStrictlyProdGammaDiagDominant γ A) ∨
      IsGenDiagDominant A ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1, IsGenGammaDiagDominant γ A) ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1, IsGenProdGammaDiagDominant γ A)) :
    A.IsHMatrix := by
  rcases h with h1 | h2 | ⟨γ, hγ, h3⟩ | ⟨γ, hγ, h4⟩ | h5a | ⟨γ, hγ, h5b⟩ | ⟨γ, hγ, h5c⟩
  · exact isHMatrix_of_isStrictlyRowDiagDominant h1
  · exact isHMatrix_of_isStrictlyDoublyDiagDominant h2
  · exact isHMatrix_of_isStrictlyGammaDiagDominant hγ h3
  · exact isHMatrix_of_isStrictlyProdGammaDiagDominant hγ h4
  · exact isHMatrix_of_isGenDiagDominant h5a
  · exact isHMatrix_of_isGenGammaDiagDominant hγ h5b
  · exact isHMatrix_of_isGenProdGammaDiagDominant hγ h5c

end Lemma1

section Lemma3

private lemma exists_offDiag_ne_zero_of_isBlockIrreducible {n R : Type*} [Fintype n]
    [Nontrivial n] [Zero R] {A : Matrix n n R}
    (hirr : A.IsBlockIrreducible) (i : n) : ∃ j : n, j ≠ i ∧ A i j ≠ 0 := by
  classical
  let s : Finset n := ({i} : Finset n)ᶜ
  have hs_ne : s.Nonempty := by
    obtain ⟨k, hki⟩ := exists_ne i
    exact ⟨k, by simp [s, hki]⟩
  have hs_nu : s ≠ Finset.univ := fun huniv ↦ by
    have hmem : i ∈ s := huniv ▸ Finset.mem_univ i
    simp [s] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hirr.exists_apply_ne_zero_of_nonempty_of_ne_univ hs_ne hs_nu
  have hai : a = i := by simpa [s] using ha
  have hbi : b ≠ i := by simpa [s] using hb
  exact ⟨b, hbi, hai ▸ hab⟩

private lemma offDiagRowSum_pos_of_isBlockIrreducible {n R : Type*} [Fintype n]
    [DecidableEq n] [Nontrivial n] [NormedAddCommGroup R] {A : Matrix n n R}
    (hirr : A.IsBlockIrreducible) (i : n) : 0 < A.offDiagRowSum i := by
  obtain ⟨j, hji, hij⟩ := exists_offDiag_ne_zero_of_isBlockIrreducible hirr i
  rw [Matrix.offDiagRowSum_def]
  refine lt_of_lt_of_le (norm_pos_iff.mpr hij) ?_
  exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (A i k))
    (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

/-- Lemma 3(1): Every irreducible diagonally dominant matrix with strict inequality in at least
one row is an `H`-matrix. -/
theorem isHMatrix_of_isBlockIrreducible_diagDominant {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} (hirr : A.IsBlockIrreducible)
    (hdom : A.IsRowDiagDominant) (hstrict : ∃ i : n, A.offDiagRowSum i < ‖A i i‖) :
    A.IsHMatrix := by
  obtain ⟨k, hk⟩ := hstrict
  have habs_irr : A.entrywiseAbs.IsBlockIrreducible := by
    rw [Matrix.isBlockIrreducible_iff] at hirr ⊢
    refine ⟨hirr.1, fun hred ↦ hirr.2 ?_⟩
    rw [Matrix.isBlockReducible_iff] at hred ⊢
    obtain ⟨s, hs, hs_ne, hzero⟩ := hred
    exact ⟨s, hs, hs_ne, fun i hi j hj ↦ norm_eq_zero.mp (hzero i hi j hj)⟩
  have hconn := habs_irr.forall_reflTransGen_ne_and_pos
    (fun a b _ ↦ norm_nonneg (A a b))
  refine Matrix.isHMatrix_of_isRowDiagDominant_of_reachable hdom fun i ↦ ⟨k, ?_, hk⟩
  refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) i k (hconn i k)
  rw [Matrix.offDiagAdj_iff]
  exact ⟨hab.1, norm_pos_iff.mp hab.2⟩

/-- Counterexample refuting the literal statement of Lemma 3(2): the irreducible doubly
diagonally dominant matrix `!![1, 1, 1; 1, 2, 0; 1, 0, 2]` satisfies strict double diagonal
dominance at `(1, 2)` (`1 * 1 < 2 * 2`), yet is not an `H`-matrix because its comparison matrix
has determinant `0`. -/
theorem not_lemma_3_8_part2_literal :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsBlockIrreducible ∧ IsDoublyDiagDominant A ∧
      (∃ i j : Fin 3, i ≠ j ∧ A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖) ∧
      ¬ A.IsHMatrix := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![1, 2, 0], ![1, 0, 2]]
  have hrow0 : A.offDiagRowSum 0 = 2 := by
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
    norm_num [A]
  have hrow1 : A.offDiagRowSum 1 = 1 := by
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
    norm_num [A]
  have hrow2 : A.offDiagRowSum 2 = 1 := by
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
    norm_num [A]
  have hirr : A.IsBlockIrreducible := by
    rw [Matrix.isBlockIrreducible_iff]
    refine ⟨inferInstance, fun hred ↦ ?_⟩
    rw [Matrix.isBlockReducible_iff] at hred
    obtain ⟨s, ⟨x, hx⟩, hs_ne, hzero⟩ := hred
    by_cases h0 : (0 : Fin 3) ∈ s
    · have hex : ∃ y : Fin 3, y ∉ s := by
        by_contra hall
        push Not at hall
        exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨y, hy⟩ := hex
      have hval := hzero y hy 0 h0
      fin_cases y
      · exact hy h0
      · norm_num [A] at hval
      · norm_num [A] at hval
    · have hval := hzero 0 h0 x hx
      fin_cases x
      · exact h0 hx
      · norm_num [A] at hval
      · norm_num [A] at hval
  have hDD : IsDoublyDiagDominant A := by
    rw [isDoublyDiagDominant_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change A.offDiagRowSum 0 * A.offDiagRowSum 1 ≤ ‖A 0 0‖ * ‖A 1 1‖
      rw [hrow0, hrow1]; norm_num [A]
    · change A.offDiagRowSum 0 * A.offDiagRowSum 2 ≤ ‖A 0 0‖ * ‖A 2 2‖
      rw [hrow0, hrow2]; norm_num [A]
    · change A.offDiagRowSum 1 * A.offDiagRowSum 0 ≤ ‖A 1 1‖ * ‖A 0 0‖
      rw [hrow1, hrow0]; norm_num [A]
    · exact absurd rfl hij
    · change A.offDiagRowSum 1 * A.offDiagRowSum 2 ≤ ‖A 1 1‖ * ‖A 2 2‖
      rw [hrow1, hrow2]; norm_num [A]
    · change A.offDiagRowSum 2 * A.offDiagRowSum 0 ≤ ‖A 2 2‖ * ‖A 0 0‖
      rw [hrow2, hrow0]; norm_num [A]
    · change A.offDiagRowSum 2 * A.offDiagRowSum 1 ≤ ‖A 2 2‖ * ‖A 1 1‖
      rw [hrow2, hrow1]; norm_num [A]
    · exact absurd rfl hij
  have hstrict : ∃ i j : Fin 3, i ≠ j ∧
      A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖ := by
    refine ⟨1, 2, by decide, ?_⟩
    rw [hrow1, hrow2]
    norm_num [A]
  have hnotH : ¬ A.IsHMatrix := by
    intro hH
    have hdet_pos : 0 < A.comparisonMatrix.det := hH.det_comparisonMatrix_pos
    have hdet_zero : A.comparisonMatrix.det = 0 := by
      rw [Matrix.det_fin_three]
      simp [A, Matrix.comparisonMatrix_apply_self, Matrix.comparisonMatrix_apply_ne]
      norm_num
    linarith
  exact ⟨A, hirr, hDD, hstrict, hnotH⟩

/-- Sharp repair of Lemma 3(2) (Li–Tsatsomeros 1997, Theorem 2.5): an irreducible doubly
diagonally dominant matrix with strict inequality on at least one nonzero off-diagonal edge
`(i₀, j₀)` (`i₀ ≠ j₀`, `A i₀ j₀ ≠ 0`) is an `H`-matrix. -/
theorem isHMatrix_of_isBlockIrreducible_doublyDiagDominant_strict_edge {n K : Type*}
    [Fintype n] [DecidableEq n] [NormedField K] {A : Matrix n n K}
    (hirr : A.IsBlockIrreducible) (hDD : IsDoublyDiagDominant A)
    (hstrict : ∃ i₀ j₀ : n, i₀ ≠ j₀ ∧ A i₀ j₀ ≠ 0 ∧
      A.offDiagRowSum i₀ * A.offDiagRowSum j₀ < ‖A i₀ i₀‖ * ‖A j₀ j₀‖) :
    A.IsHMatrix := by
  obtain ⟨i₀, j₀, hi₀j₀, hA₀, hlt₀⟩ := hstrict
  have _ : Nontrivial n := ⟨⟨i₀, j₀, hi₀j₀⟩⟩
  refine isHMatrix_of_isBlockIrreducible_no_nonpos_posEigenvector hirr fun μ v hvpos hMv ↦ ?_
  by_contra hμ
  push Not at hμ
  have hineq : ∀ i : n, ‖A i i‖ * v i ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j := fun i ↦ by
    have hrow := congrFun hMv i
    rw [comparisonMatrix_mulVec_apply_eq_sub, Pi.smul_apply, smul_eq_mul] at hrow
    have hle : μ * v i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ (hvpos i).le
    linarith
  have hPpos : ∀ i : n, 0 < A.offDiagRowSum i := fun i ↦
    offDiagRowSum_pos_of_isBlockIrreducible hirr i
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let M₁ : ℝ := v i₁
  have hM₁_pos : 0 < M₁ := hvpos i₁
  let Smax : Finset n := Finset.univ.filter fun i ↦ v i = M₁
  have hi₁_mem : i₁ ∈ Smax := by simp [Smax, M₁]
  have hSmax_le : ∀ i ∈ Smax, ‖A i i‖ ≤ A.offDiagRowSum i := fun i hi ↦ by
    have hvi : v i = M₁ := (Finset.mem_filter.mp hi).2
    have h1 : ‖A i i‖ * M₁ ≤ A.offDiagRowSum i * M₁ := by
      calc
        ‖A i i‖ * M₁ = ‖A i i‖ * v i := by rw [hvi]
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j := hineq i
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * M₁ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₁_max j (Finset.mem_univ j)) (norm_nonneg _)
        _ = A.offDiagRowSum i * M₁ := by rw [← Finset.sum_mul, Matrix.offDiagRowSum_def]
    exact le_of_mul_le_mul_right h1 hM₁_pos
  have hSmax_lt : ∀ i ∈ Smax, ∀ b ∉ Smax, A i b ≠ 0 → ‖A i i‖ < A.offDiagRowSum i := by
    intro i hi b hb hAib
    have hvi : v i = M₁ := (Finset.mem_filter.mp hi).2
    have hbi : b ≠ i := fun h ↦ hb (h ▸ hi)
    have hvb_lt : v b < M₁ :=
      lt_of_le_of_ne (hi₁_max b (Finset.mem_univ b)) (by simpa [Smax] using hb)
    have hsum_lt :
        ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j <
          ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * M₁ := by
      refine Finset.sum_lt_sum (fun j _ ↦
        mul_le_mul_of_nonneg_left (hi₁_max j (Finset.mem_univ j)) (norm_nonneg _))
        ⟨b, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩,
          mul_lt_mul_of_pos_left hvb_lt (norm_pos_iff.mpr hAib)⟩
    have h1 : ‖A i i‖ * M₁ < A.offDiagRowSum i * M₁ := by
      calc
        ‖A i i‖ * M₁ = ‖A i i‖ * v i := by rw [hvi]
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j := hineq i
        _ < ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * M₁ := hsum_lt
        _ = A.offDiagRowSum i * M₁ := by rw [← Finset.sum_mul, Matrix.offDiagRowSum_def]
    exact lt_of_mul_lt_mul_right h1 hM₁_pos.le
  by_cases hSmax_univ : Smax = Finset.univ
  · have hle1 := hSmax_le i₀ (hSmax_univ ▸ Finset.mem_univ i₀)
    have hle2 := hSmax_le j₀ (hSmax_univ ▸ Finset.mem_univ j₀)
    have hmul : ‖A i₀ i₀‖ * ‖A j₀ j₀‖ ≤ A.offDiagRowSum i₀ * A.offDiagRowSum j₀ :=
      mul_le_mul hle1 hle2 (norm_nonneg _) (A.offDiagRowSum_nonneg i₀)
    linarith
  · by_cases hcard : 2 ≤ Smax.card
    · have hSc_ne : Smaxᶜ.Nonempty := by
        obtain ⟨k, hk⟩ : ∃ k : n, k ∉ Smax := by
          by_contra hall; push Not at hall
          exact hSmax_univ (Finset.eq_univ_iff_forall.mpr hall)
        exact ⟨k, Finset.mem_compl.mpr hk⟩
      have hSc_nu : Smaxᶜ ≠ Finset.univ := fun huniv ↦ by
        have hmem : i₁ ∈ Smaxᶜ := huniv ▸ Finset.mem_univ i₁
        exact (Finset.mem_compl.mp hmem) hi₁_mem
      obtain ⟨a, ha, b, hb, hAab⟩ :=
        hirr.exists_apply_ne_zero_of_nonempty_of_ne_univ hSc_ne hSc_nu
      have haS : a ∈ Smax := by simpa using ha
      have hbS : b ∉ Smax := Finset.mem_compl.mp hb
      have hlt_a : ‖A a a‖ < A.offDiagRowSum a := hSmax_lt a haS b hbS hAab
      obtain ⟨c, hcS, hca⟩ : ∃ c ∈ Smax, c ≠ a := by
        have hpos_erase : 0 < (Smax.erase a).card := by
          rw [Finset.card_erase_of_mem haS]; omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos_erase
        exact ⟨c, (Finset.mem_erase.mp hc).2, (Finset.mem_erase.mp hc).1⟩
      have hle_c : ‖A c c‖ ≤ A.offDiagRowSum c := hSmax_le c hcS
      have hmul_lt : ‖A a a‖ * ‖A c c‖ < A.offDiagRowSum a * A.offDiagRowSum c :=
        lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hle_c (norm_nonneg (A a a)))
          (mul_lt_mul_of_pos_right hlt_a (hPpos c))
      linarith [isDoublyDiagDominant_iff.mp hDD a c hca.symm]
    · have hSmax_eq : Smax = {i₁} := by
        have hcard1 : Smax.card = 1 := by
          have := Finset.card_pos.mpr ⟨i₁, hi₁_mem⟩; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have hxi : i₁ = x := Finset.mem_singleton.mp (hx ▸ hi₁_mem)
        exact hx.trans (by rw [hxi])
      have hv_lt_M₁ : ∀ j : n, j ≠ i₁ → v j < M₁ := fun j hji ↦ by
        have hjnot : j ∉ Smax := by simp [hSmax_eq, hji]
        exact lt_of_le_of_ne (hi₁_max j (Finset.mem_univ j)) (by simpa [Smax] using hjnot)
      let T : Finset n := Finset.univ.erase i₁
      have hT_ne : T.Nonempty := by
        obtain ⟨k, hki⟩ := exists_ne i₁
        exact ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
      obtain ⟨j₁, hj₁T, hj₁_max⟩ := Finset.exists_max_image T v hT_ne
      let M₂ : ℝ := v j₁
      have hM₂_pos : 0 < M₂ := hvpos j₁
      let S₂ : Finset n := T.filter fun j ↦ v j = M₂
      have hj₁_mem : j₁ ∈ S₂ := Finset.mem_filter.mpr ⟨hj₁T, rfl⟩
      have hM₂_lt_M₁ : M₂ < M₁ := hv_lt_M₁ j₁ (Finset.mem_erase.mp hj₁T).1
      have hi₁_bound : ‖A i₁ i₁‖ * M₁ ≤ A.offDiagRowSum i₁ * M₂ := by
        calc
          ‖A i₁ i₁‖ * M₁ = ‖A i₁ i₁‖ * v i₁ := rfl
          _ ≤ ∑ j ∈ Finset.univ.erase i₁, ‖A i₁ j‖ * v j := hineq i₁
          _ ≤ ∑ j ∈ Finset.univ.erase i₁, ‖A i₁ j‖ * M₂ :=
            Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (hj₁_max j hj) (norm_nonneg _)
          _ = A.offDiagRowSum i₁ * M₂ := by rw [← Finset.sum_mul, Matrix.offDiagRowSum_def]
      have hS₂_bound : ∀ j ∈ S₂, ‖A j j‖ * M₂ ≤ A.offDiagRowSum j * M₁ := fun j hj ↦ by
        have hvj : v j = M₂ := (Finset.mem_filter.mp hj).2
        calc
          ‖A j j‖ * M₂ = ‖A j j‖ * v j := by rw [hvj]
          _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * v k := hineq j
          _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * M₁ :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hi₁_max k (Finset.mem_univ k)) (norm_nonneg _)
          _ = A.offDiagRowSum j * M₁ := by rw [← Finset.sum_mul, Matrix.offDiagRowSum_def]
      have hS₂_eq : ∀ j ∈ S₂,
          ‖A i₁ i₁‖ * ‖A j j‖ = A.offDiagRowSum i₁ * A.offDiagRowSum j := fun j hj ↦ by
        have hji₁ : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
        have hmul := mul_le_mul hi₁_bound (hS₂_bound j hj)
          (mul_nonneg (norm_nonneg _) hM₂_pos.le)
          (mul_nonneg (A.offDiagRowSum_nonneg _) hM₂_pos.le)
        have hle : ‖A i₁ i₁‖ * ‖A j j‖ ≤ A.offDiagRowSum i₁ * A.offDiagRowSum j := by
          have hmul' : (‖A i₁ i₁‖ * ‖A j j‖) * (M₁ * M₂) ≤
              (A.offDiagRowSum i₁ * A.offDiagRowSum j) * (M₁ * M₂) := by linarith
          exact le_of_mul_le_mul_right hmul' (mul_pos hM₁_pos hM₂_pos)
        exact le_antisymm hle (isDoublyDiagDominant_iff.mp hDD i₁ j hji₁.symm)
      have hdiag_pos_i₁ : 0 < ‖A i₁ i₁‖ := by
        have hprod := hS₂_eq j₁ hj₁_mem
        have hpos : 0 < ‖A i₁ i₁‖ * ‖A j₁ j₁‖ := hprod.symm ▸ mul_pos (hPpos i₁) (hPpos j₁)
        exact pos_of_mul_pos_left hpos (norm_nonneg _)
      have hdiag_pos_S₂ : ∀ j ∈ S₂, 0 < ‖A j j‖ := fun j hj ↦ by
        have hprod := hS₂_eq j hj
        have hpos : 0 < ‖A i₁ i₁‖ * ‖A j j‖ := hprod.symm ▸ mul_pos (hPpos i₁) (hPpos j)
        exact pos_of_mul_pos_right hpos (norm_nonneg _)
      have hi₁_nbrs : ∀ b : n, b ≠ i₁ → A i₁ b ≠ 0 → b ∈ S₂ := fun b hbi hAb ↦ by
        by_contra hbS₂
        have hbT : b ∈ T := Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩
        have hvb_lt : v b < M₂ :=
          lt_of_le_of_ne (hj₁_max b hbT) (fun h ↦ hbS₂ (Finset.mem_filter.mpr ⟨hbT, h⟩))
        have hi₁_lt : ‖A i₁ i₁‖ * M₁ < A.offDiagRowSum i₁ * M₂ := by
          have hsum_lt :
              ∑ j ∈ Finset.univ.erase i₁, ‖A i₁ j‖ * v j <
                ∑ j ∈ Finset.univ.erase i₁, ‖A i₁ j‖ * M₂ :=
            Finset.sum_lt_sum (fun j hj ↦
              mul_le_mul_of_nonneg_left (hj₁_max j hj) (norm_nonneg _))
              ⟨b, hbT, mul_lt_mul_of_pos_left hvb_lt (norm_pos_iff.mpr hAb)⟩
          calc
            ‖A i₁ i₁‖ * M₁ = ‖A i₁ i₁‖ * v i₁ := rfl
            _ ≤ ∑ j ∈ Finset.univ.erase i₁, ‖A i₁ j‖ * v j := hineq i₁
            _ < ∑ j ∈ Finset.univ.erase i₁, ‖A i₁ j‖ * M₂ := hsum_lt
            _ = A.offDiagRowSum i₁ * M₂ := by rw [← Finset.sum_mul, Matrix.offDiagRowSum_def]
        have hmul_lt : (‖A i₁ i₁‖ * M₁) * (‖A j₁ j₁‖ * M₂) <
            (A.offDiagRowSum i₁ * M₂) * (A.offDiagRowSum j₁ * M₁) :=
          lt_of_lt_of_le
            (mul_lt_mul_of_pos_right hi₁_lt (mul_pos (hdiag_pos_S₂ j₁ hj₁_mem) hM₂_pos))
            (mul_le_mul_of_nonneg_left (hS₂_bound j₁ hj₁_mem)
              (mul_nonneg (A.offDiagRowSum_nonneg i₁) hM₂_pos.le))
        have hmul_eq : (‖A i₁ i₁‖ * M₁) * (‖A j₁ j₁‖ * M₂) =
            (A.offDiagRowSum i₁ * M₂) * (A.offDiagRowSum j₁ * M₁) := by
          calc
            (‖A i₁ i₁‖ * M₁) * (‖A j₁ j₁‖ * M₂)
              = (‖A i₁ i₁‖ * ‖A j₁ j₁‖) * (M₁ * M₂) := by ring
            _ = (A.offDiagRowSum i₁ * A.offDiagRowSum j₁) * (M₁ * M₂) := by rw [hS₂_eq j₁ hj₁_mem]
            _ = (A.offDiagRowSum i₁ * M₂) * (A.offDiagRowSum j₁ * M₁) := by ring
        linarith
      have hS₂_nbrs : ∀ j ∈ S₂, ∀ k : n, k ≠ j → A j k ≠ 0 → k = i₁ := fun j hj k hkj hAjk ↦ by
        by_contra hki₁
        have hvk_lt : v k < M₁ := hv_lt_M₁ k hki₁
        have hvj : v j = M₂ := (Finset.mem_filter.mp hj).2
        have hj_lt : ‖A j j‖ * M₂ < A.offDiagRowSum j * M₁ := by
          have hsum_lt :
              ∑ l ∈ Finset.univ.erase j, ‖A j l‖ * v l <
                ∑ l ∈ Finset.univ.erase j, ‖A j l‖ * M₁ :=
            Finset.sum_lt_sum (fun l _ ↦
              mul_le_mul_of_nonneg_left (hi₁_max l (Finset.mem_univ l)) (norm_nonneg _))
              ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩,
                mul_lt_mul_of_pos_left hvk_lt (norm_pos_iff.mpr hAjk)⟩
          calc
            ‖A j j‖ * M₂ = ‖A j j‖ * v j := by rw [hvj]
            _ ≤ ∑ l ∈ Finset.univ.erase j, ‖A j l‖ * v l := hineq j
            _ < ∑ l ∈ Finset.univ.erase j, ‖A j l‖ * M₁ := hsum_lt
            _ = A.offDiagRowSum j * M₁ := by rw [← Finset.sum_mul, Matrix.offDiagRowSum_def]
        have hmul_lt : (‖A i₁ i₁‖ * M₁) * (‖A j j‖ * M₂) <
            (A.offDiagRowSum i₁ * M₂) * (A.offDiagRowSum j * M₁) :=
          lt_of_lt_of_le
            (mul_lt_mul_of_pos_left hj_lt (mul_pos hdiag_pos_i₁ hM₁_pos))
            (mul_le_mul_of_nonneg_right hi₁_bound
              (mul_nonneg (A.offDiagRowSum_nonneg j) hM₁_pos.le))
        have hmul_eq : (‖A i₁ i₁‖ * M₁) * (‖A j j‖ * M₂) =
            (A.offDiagRowSum i₁ * M₂) * (A.offDiagRowSum j * M₁) := by
          calc
            (‖A i₁ i₁‖ * M₁) * (‖A j j‖ * M₂)
              = (‖A i₁ i₁‖ * ‖A j j‖) * (M₁ * M₂) := by ring
            _ = (A.offDiagRowSum i₁ * A.offDiagRowSum j) * (M₁ * M₂) := by rw [hS₂_eq j hj]
            _ = (A.offDiagRowSum i₁ * M₂) * (A.offDiagRowSum j * M₁) := by ring
        linarith
      let W : Finset n := insert i₁ S₂
      have hW_univ : W = Finset.univ := by
        by_contra hW_ne
        have hWc_ne : Wᶜ.Nonempty := by
          obtain ⟨k, hk⟩ : ∃ k : n, k ∉ W := by
            by_contra hall; push Not at hall
            exact hW_ne (Finset.eq_univ_iff_forall.mpr hall)
          exact ⟨k, Finset.mem_compl.mpr hk⟩
        have hWc_nu : Wᶜ ≠ Finset.univ := fun huniv ↦ by
          have hmem : i₁ ∈ Wᶜ := huniv ▸ Finset.mem_univ i₁
          exact (Finset.mem_compl.mp hmem) (Finset.mem_insert_self i₁ S₂)
        obtain ⟨a, ha, b, hb, hAab⟩ :=
          hirr.exists_apply_ne_zero_of_nonempty_of_ne_univ hWc_ne hWc_nu
        have haW : a ∈ W := by simpa using ha
        have hbW : b ∉ W := Finset.mem_compl.mp hb
        rcases Finset.mem_insert.mp haW with ha_eq | haS₂
        · rw [ha_eq] at hAab
          have hbi₁ : b ≠ i₁ := fun h ↦ hbW (h ▸ Finset.mem_insert_self i₁ S₂)
          exact hbW (Finset.mem_insert_of_mem (hi₁_nbrs b hbi₁ hAab))
        · have hba : b ≠ a := fun h ↦ hbW (h ▸ Finset.mem_insert_of_mem haS₂)
          have hbi₁ : b = i₁ := hS₂_nbrs a haS₂ b hba hAab
          exact hbW (hbi₁ ▸ Finset.mem_insert_self i₁ S₂)
      have hi₀W : i₀ ∈ W := hW_univ ▸ Finset.mem_univ i₀
      rcases Finset.mem_insert.mp hi₀W with hi₀_eq | hi₀S₂
      · rw [hi₀_eq] at hi₀j₀ hA₀ hlt₀
        have hj₀S₂ : j₀ ∈ S₂ := hi₁_nbrs j₀ hi₀j₀.symm hA₀
        linarith [hS₂_eq j₀ hj₀S₂]
      · have hj₀i₁ : j₀ = i₁ := hS₂_nbrs i₀ hi₀S₂ j₀ hi₀j₀.symm hA₀
        have heq := hS₂_eq i₀ hi₀S₂
        rw [hj₀i₁] at hlt₀
        linarith

/-- Lemma 3(4): Every irreducible product `γ`-diagonally dominant matrix (`γ ∈ [0, 1]`) with
strict inequality in at least one index is an `H`-matrix. -/
theorem isHMatrix_of_isBlockIrreducible_prodGammaDiagDominant {n K : Type*}
    [Fintype n] [DecidableEq n] [NormedField K] {A : Matrix n n K} {γ : ℝ}
    (hirr : A.IsBlockIrreducible) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hdom : IsProdGammaDiagDominant γ A)
    (hstrict : ∃ i₀ : n, A.ostrowskiRadius γ i₀ < ‖A i₀ i₀‖) :
    A.IsHMatrix := by
  rcases hγ.1.eq_or_lt with rfl | hγ_pos
  · have hdomT : Aᵀ.IsRowDiagDominant := fun i ↦ by
      rw [Matrix.offDiagRowSum_transpose]
      simpa [Matrix.ostrowskiRadius_zero] using isProdGammaDiagDominant_iff.mp hdom i
    have hstrictT : ∃ i₀ : n, Aᵀ.offDiagRowSum i₀ < ‖Aᵀ i₀ i₀‖ := by
      obtain ⟨i₀, hi₀⟩ := hstrict
      exact ⟨i₀, by
        rw [Matrix.offDiagRowSum_transpose, Matrix.transpose_apply]
        simpa [Matrix.ostrowskiRadius_zero] using hi₀⟩
    exact Matrix.isHMatrix_transpose_iff.mp
      (isHMatrix_of_isBlockIrreducible_diagDominant
        (Matrix.isBlockIrreducible_transpose_iff.mpr hirr) hdomT hstrictT)
  · rcases hγ.2.eq_or_lt with rfl | hγ_lt1
    · have hdom1 : A.IsRowDiagDominant := fun i ↦ by
        simpa [Matrix.ostrowskiRadius_one] using isProdGammaDiagDominant_iff.mp hdom i
      have hstrict1 : ∃ i₀ : n, A.offDiagRowSum i₀ < ‖A i₀ i₀‖ := by
        obtain ⟨i₀, hi₀⟩ := hstrict
        exact ⟨i₀, by simpa [Matrix.ostrowskiRadius_one] using hi₀⟩
      exact isHMatrix_of_isBlockIrreducible_diagDominant hirr hdom1 hstrict1
    · by_cases hnt : Nontrivial n
      · refine isHMatrix_of_isBlockIrreducible_no_nonpos_posEigenvector hirr fun μ v hvpos hMv ↦ ?_
        by_contra hμ
        push Not at hμ
        have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ_lt1
        let p : ℝ := 1 / γ
        let q : ℝ := 1 / (1 - γ)
        have hp_pos : 0 < p := one_div_pos.mpr hγ_pos
        have hq_pos : 0 < q := one_div_pos.mpr h1mγ
        have hpq : p.HolderConjugate q := by
          rw [Real.holderConjugate_iff]
          refine ⟨one_lt_one_div hγ_pos hγ_lt1, ?_⟩
          simp [p, q]
        have hPpos : ∀ i : n, 0 < A.offDiagRowSum i := fun i ↦
          offDiagRowSum_pos_of_isBlockIrreducible hirr i
        have hrow_ineq : ∀ i : n,
            ‖A i i‖ ^ q * v i ^ q ≤
              (A.offDiagRowSum i) ^ (γ * q) *
                ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q := fun i ↦ by
          have hineq : ‖A i i‖ * v i ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j := by
            have hrow := congrFun hMv i
            rw [comparisonMatrix_mulVec_apply_eq_sub, Pi.smul_apply, smul_eq_mul] at hrow
            have hle : μ * v i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ (hvpos i).le
            linarith
          have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ.erase i)
            (fun j ↦ ‖A i j‖ ^ γ) (fun j ↦ ‖A i j‖ ^ (1 - γ) * v j) hpq
          have hsplit : ∀ j : n,
              ‖A i j‖ ^ γ * (‖A i j‖ ^ (1 - γ) * v j) = ‖A i j‖ * v j := fun j ↦ by
            rw [← mul_assoc]
            congr 1
            rcases (norm_nonneg (A i j)).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hγ_pos.ne', zero_mul]
            · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
          have hterm1 : ∀ j : n, |‖A i j‖ ^ γ| ^ p = ‖A i j‖ := fun j ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
          have hterm2 : ∀ j : n,
              |‖A i j‖ ^ (1 - γ) * v j| ^ q = ‖A i j‖ * v j ^ q := fun j ↦ by
            rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hvpos j).le),
              Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hvpos j).le,
              ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h1mγ.ne', Real.rpow_one]
          have hstep : ‖A i i‖ * v i ≤
              (A.offDiagRowSum i) ^ γ *
                (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q) ^ (1 - γ) := by
            have h1 : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ≤
                (∑ j ∈ Finset.univ.erase i, ‖A i j‖) ^ (1 / p) *
                  (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q) ^ (1 / q) := by
              have hlhs :
                  ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j =
                    ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ γ * (‖A i j‖ ^ (1 - γ) * v j) :=
                Finset.sum_congr rfl fun j _ ↦ (hsplit j).symm
              have hrhs1 :
                  ∑ j ∈ Finset.univ.erase i, |‖A i j‖ ^ γ| ^ p =
                    ∑ j ∈ Finset.univ.erase i, ‖A i j‖ :=
                Finset.sum_congr rfl fun j _ ↦ hterm1 j
              have hrhs2 :
                  ∑ j ∈ Finset.univ.erase i, |‖A i j‖ ^ (1 - γ) * v j| ^ q =
                    ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q :=
                Finset.sum_congr rfl fun j _ ↦ hterm2 j
              rw [hlhs, ← hrhs1, ← hrhs2]
              exact hholder
            have hp_inv : 1 / p = γ := one_div_one_div γ
            have hq_inv : 1 / q = 1 - γ := one_div_one_div (1 - γ)
            rw [hp_inv, hq_inv, ← Matrix.offDiagRowSum_def] at h1
            exact hineq.trans h1
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q :=
            Finset.sum_nonneg fun j _ ↦
              mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hvpos j).le _)
          have hpow := Real.rpow_le_rpow
            (mul_nonneg (norm_nonneg (A i i)) (hvpos i).le) hstep hq_pos.le
          rw [Real.mul_rpow (norm_nonneg _) (hvpos i).le,
            Real.mul_rpow (Real.rpow_nonneg (A.offDiagRowSum_nonneg i) _)
              (Real.rpow_nonneg hsum_nn _),
            ← Real.rpow_mul (A.offDiagRowSum_nonneg i),
            ← Real.rpow_mul hsum_nn,
            mul_one_div_cancel h1mγ.ne', Real.rpow_one] at hpow
          exact hpow
        have hcol_le : ∀ i : n,
            A.offDiagColSum i * v i ^ q ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q := by
          intro i
          have hdom_q := Real.rpow_le_rpow (A.ostrowskiRadius_nonneg γ i)
            (isProdGammaDiagDominant_iff.mp hdom i) hq_pos.le
          rw [Matrix.ostrowskiRadius_def,
            Real.mul_rpow (Real.rpow_nonneg (A.offDiagRowSum_nonneg i) _)
              (Real.rpow_nonneg (A.offDiagColSum_nonneg i) _),
            ← Real.rpow_mul (A.offDiagRowSum_nonneg i),
            ← Real.rpow_mul (A.offDiagColSum_nonneg i),
            mul_one_div_cancel h1mγ.ne', Real.rpow_one] at hdom_q
          have hvq_pos : 0 < v i ^ q := Real.rpow_pos_of_pos (hvpos i) q
          have hmul := mul_le_mul_of_nonneg_right hdom_q hvq_pos.le
          have hcomb : (A.offDiagRowSum i) ^ (γ * q) * (A.offDiagColSum i * v i ^ q) ≤
              (A.offDiagRowSum i) ^ (γ * q) *
                ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q := by
            calc
              (A.offDiagRowSum i) ^ (γ * q) * (A.offDiagColSum i * v i ^ q)
                = (A.offDiagRowSum i) ^ (γ * q) * A.offDiagColSum i * v i ^ q := by ring
              _ ≤ ‖A i i‖ ^ q * v i ^ q := hmul
              _ ≤ (A.offDiagRowSum i) ^ (γ * q) *
                    ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q := hrow_ineq i
          exact le_of_mul_le_mul_left hcomb (Real.rpow_pos_of_pos (hPpos i) _)
        obtain ⟨i₀, hi₀⟩ := hstrict
        have hcol_lt :
            A.offDiagColSum i₀ * v i₀ ^ q <
              ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ * v j ^ q := by
          have hdom_q := Real.rpow_lt_rpow (A.ostrowskiRadius_nonneg γ i₀) hi₀ hq_pos
          rw [Matrix.ostrowskiRadius_def,
            Real.mul_rpow (Real.rpow_nonneg (A.offDiagRowSum_nonneg i₀) _)
              (Real.rpow_nonneg (A.offDiagColSum_nonneg i₀) _),
            ← Real.rpow_mul (A.offDiagRowSum_nonneg i₀),
            ← Real.rpow_mul (A.offDiagColSum_nonneg i₀),
            mul_one_div_cancel h1mγ.ne', Real.rpow_one] at hdom_q
          have hvq_pos : 0 < v i₀ ^ q := Real.rpow_pos_of_pos (hvpos i₀) q
          have hmul := mul_lt_mul_of_pos_right hdom_q hvq_pos
          have hcomb : (A.offDiagRowSum i₀) ^ (γ * q) * (A.offDiagColSum i₀ * v i₀ ^ q) <
              (A.offDiagRowSum i₀) ^ (γ * q) *
                ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ * v j ^ q := by
            calc
              (A.offDiagRowSum i₀) ^ (γ * q) * (A.offDiagColSum i₀ * v i₀ ^ q)
                = (A.offDiagRowSum i₀) ^ (γ * q) * A.offDiagColSum i₀ * v i₀ ^ q := by ring
              _ < ‖A i₀ i₀‖ ^ q * v i₀ ^ q := hmul
              _ ≤ (A.offDiagRowSum i₀) ^ (γ * q) *
                    ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ * v j ^ q := hrow_ineq i₀
          exact lt_of_mul_lt_mul_left hcomb (Real.rpow_nonneg (A.offDiagRowSum_nonneg i₀) _)
        have hsum_lt :
            ∑ i : n, A.offDiagColSum i * v i ^ q <
              ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q :=
          Finset.sum_lt_sum (fun i _ ↦ hcol_le i) ⟨i₀, Finset.mem_univ i₀, hcol_lt⟩
        have hsum_eq :
            ∑ i : n, A.offDiagColSum i * v i ^ q =
              ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j ^ q := by
          calc
            ∑ i : n, A.offDiagColSum i * v i ^ q
              = ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A j i‖ * v i ^ q := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Matrix.offDiagColSum_def, Finset.sum_mul]
            _ = ∑ i : n, ∑ j : n, if j ≠ i then ‖A j i‖ * v i ^ q else 0 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext j
                simp [Finset.mem_erase]
            _ = ∑ j : n, ∑ i : n, if j ≠ i then ‖A j i‖ * v i ^ q else 0 := Finset.sum_comm
            _ = ∑ j : n, ∑ i ∈ Finset.univ.erase j, ‖A j i‖ * v i ^ q := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext i
                simp [Finset.mem_erase, ne_comm]
        linarith
      · have hsub : Subsingleton n := not_nontrivial_iff_subsingleton.mp hnt
        obtain ⟨i₀, hi₀⟩ := hstrict
        have hstrict_row : A.IsStrictlyRowDiagDominant := fun i ↦ by
          have hii : i = i₀ := Subsingleton.elim i i₀
          subst hii
          have hrow0 : A.offDiagRowSum i = 0 := by
            rw [Matrix.offDiagRowSum_def]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            exact absurd (Subsingleton.elim j i) (Finset.mem_erase.mp hj).1
          have hcol0 : A.offDiagColSum i = 0 := by
            rw [Matrix.offDiagColSum_def]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            exact absurd (Subsingleton.elim j i) (Finset.mem_erase.mp hj).1
          rw [Matrix.ostrowskiRadius_def, hrow0, hcol0, Real.zero_rpow hγ_pos.ne', zero_mul] at hi₀
          rw [hrow0]
          exact hi₀
        exact hstrict_row.isHMatrix

/-- Lemma 3(3): Every irreducible `γ`-diagonally dominant matrix (`γ ∈ [0, 1]`) with strict
inequality in at least one index is an `H`-matrix. -/
theorem isHMatrix_of_isBlockIrreducible_gammaDiagDominant {n K : Type*}
    [Fintype n] [DecidableEq n] [NormedField K] {A : Matrix n n K} {γ : ℝ}
    (hirr : A.IsBlockIrreducible) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hdom : IsGammaDiagDominant γ A)
    (hstrict : ∃ i₀ : n,
      γ * A.offDiagRowSum i₀ + (1 - γ) * A.offDiagColSum i₀ < ‖A i₀ i₀‖) :
    A.IsHMatrix := by
  have hprod : IsProdGammaDiagDominant γ A :=
    isProdGammaDiagDominant_iff.mpr fun i ↦ by
      rw [Matrix.ostrowskiRadius_def]
      exact (weighted_am_gm_nonneg (A.offDiagRowSum_nonneg i) (A.offDiagColSum_nonneg i)
        hγ.1 hγ.2).trans (isGammaDiagDominant_iff.mp hdom i)
  obtain ⟨i₀, hi₀⟩ := hstrict
  have hstrict' : ∃ i₀ : n, A.ostrowskiRadius γ i₀ < ‖A i₀ i₀‖ := ⟨i₀, by
    rw [Matrix.ostrowskiRadius_def]
    exact lt_of_le_of_lt
      (weighted_am_gm_nonneg (A.offDiagRowSum_nonneg i₀) (A.offDiagColSum_nonneg i₀) hγ.1 hγ.2)
      hi₀⟩
  exact isHMatrix_of_isBlockIrreducible_prodGammaDiagDominant hirr hγ hprod hstrict'

end Lemma3

section MatrixEigenvalueInclusion

/-- Brauer's ovals of Cassini eigenvalue inclusion theorem for matrices (§5). -/
theorem brauer_cassini_matrix {n K : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [NormedField K] {A : Matrix n n K} {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i j : n, i ≠ j ∧ μ ∈ A.brauerCassiniOval i j :=
  Matrix.exists_mem_brauerCassiniOval_of_hasEigenvalue hμ

/-- Ostrowski's eigenvalue inclusion theorem for matrices (§5). -/
theorem ostrowski_matrix {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]
    {A : Matrix n n K} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i : n, ‖μ - A i i‖ ≤ A.ostrowskiRadius γ i :=
  Matrix.exists_norm_sub_diag_le_ostrowskiRadius_of_hasEigenvalue hγ hμ

/-- The `S`-type Gershgorin disk `Γ_i^S(A) = {z | ‖z - A i i‖ ≤ r_i^S(A)}` (§5). -/
def matrixSGershgorinDisk {n K : Type*} [DecidableEq n] [SeminormedAddCommGroup K]
    (A : Matrix n n K) (S : Finset n) (i : n) : Set K :=
  {z : K | ‖z - A i i‖ ≤ offDiagRowSumS A S i}

theorem matrixSGershgorinDisk_def {n K : Type*} [DecidableEq n] [SeminormedAddCommGroup K]
    (A : Matrix n n K) (S : Finset n) (i : n) :
    matrixSGershgorinDisk A S i = {z : K | ‖z - A i i‖ ≤ offDiagRowSumS A S i} := by rfl

@[simp]
theorem mem_matrixSGershgorinDisk_iff {n K : Type*} [DecidableEq n] [SeminormedAddCommGroup K]
    {A : Matrix n n K} {S : Finset n} {i : n} {z : K} :
    z ∈ matrixSGershgorinDisk A S i ↔ ‖z - A i i‖ ≤ offDiagRowSumS A S i := by rfl

/-- The `S`-type Cassini set `V_{i,j}^S(A)` (§5):
`{z | (‖z - A i i‖ - r_i^S(A)) * (‖z - A j j‖ - r_j^{S̄}(A)) ≤ r_i^{S̄}(A) * r_j^S(A)}`. -/
def matrixSVSet {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup K]
    (A : Matrix n n K) (S : Finset n) (i j : n) : Set K :=
  {z : K |
    (‖z - A i i‖ - offDiagRowSumS A S i) * (‖z - A j j‖ - offDiagRowSumComplS A S j) ≤
      offDiagRowSumComplS A S i * offDiagRowSumS A S j}

theorem matrixSVSet_def {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup K]
    (A : Matrix n n K) (S : Finset n) (i j : n) :
    matrixSVSet A S i j =
      {z : K |
        (‖z - A i i‖ - offDiagRowSumS A S i) * (‖z - A j j‖ - offDiagRowSumComplS A S j) ≤
          offDiagRowSumComplS A S i * offDiagRowSumS A S j} := by rfl

@[simp]
theorem mem_matrixSVSet_iff {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup K]
    {A : Matrix n n K} {S : Finset n} {i j : n} {z : K} :
    z ∈ matrixSVSet A S i j ↔
      (‖z - A i i‖ - offDiagRowSumS A S i) * (‖z - A j j‖ - offDiagRowSumComplS A S j) ≤
        offDiagRowSumComplS A S i * offDiagRowSumS A S j := by rfl

/-- The `S`-type eigenvalue inclusion region
`C^S(A) = (⋃ i ∈ S, Γ_i^S(A)) ∪ (⋃ i ∈ S, ⋃ j ∈ Sᶜ, V_{i,j}^S(A))` (§5). -/
def matrixSTypeSet {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup K]
    (A : Matrix n n K) (S : Finset n) : Set K :=
  (⋃ i ∈ S, matrixSGershgorinDisk A S i) ∪ (⋃ i ∈ S, ⋃ j ∈ Sᶜ, matrixSVSet A S i j)

theorem matrixSTypeSet_def {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup K]
    (A : Matrix n n K) (S : Finset n) :
    matrixSTypeSet A S =
      (⋃ i ∈ S, matrixSGershgorinDisk A S i) ∪ (⋃ i ∈ S, ⋃ j ∈ Sᶜ, matrixSVSet A S i j) := by
  rfl

@[simp]
theorem mem_matrixSTypeSet_iff {n K : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup K] {A : Matrix n n K} {S : Finset n} {z : K} :
    z ∈ matrixSTypeSet A S ↔
      (∃ i ∈ S, z ∈ matrixSGershgorinDisk A S i) ∨
      (∃ i ∈ S, ∃ j ∈ Sᶜ, z ∈ matrixSVSet A S i j) := by
  simp [matrixSTypeSet_def]

private lemma norm_sub_diag_mul_le_split {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} {x : n → K} {μ : K} (hAx : A *ᵥ x = μ • x)
    (S : Finset n) (i : n) {MS MC : ℝ}
    (hMS : ∀ k ∈ S, ‖x k‖ ≤ MS) (hMC : ∀ k ∈ Sᶜ, ‖x k‖ ≤ MC) :
    ‖μ - A i i‖ * ‖x i‖ ≤
      offDiagRowSumS A S i * MS + offDiagRowSumComplS A S i * MC := by
  have hrow : (μ - A i i) * x i = ∑ k ∈ Finset.univ.erase i, A i k * x k := by
    have h1 := congrFun hAx i
    rw [Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ A i k * x k) (Finset.mem_univ i),
      Pi.smul_apply, smul_eq_mul] at h1
    rw [sub_mul]
    exact (eq_sub_of_add_eq' h1).symm
  have hdisj : Disjoint (S.erase i) (Sᶜ.erase i) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact (Finset.mem_compl.mp (Finset.mem_erase.mp hk2).2) (Finset.mem_erase.mp hk1).2
  have hunion : Finset.univ.erase i = S.erase i ∪ Sᶜ.erase i := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
    tauto
  calc
    ‖μ - A i i‖ * ‖x i‖ = ‖(μ - A i i) * x i‖ := (norm_mul _ _).symm
    _ = ‖∑ k ∈ Finset.univ.erase i, A i k * x k‖ := by rw [hrow]
    _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k * x k‖ := norm_sum_le _ _
    _ = ∑ k ∈ S.erase i, ‖A i k‖ * ‖x k‖ + ∑ k ∈ Sᶜ.erase i, ‖A i k‖ * ‖x k‖ := by
        simp_rw [norm_mul, hunion, Finset.sum_union hdisj]
    _ ≤ ∑ k ∈ S.erase i, ‖A i k‖ * MS + ∑ k ∈ Sᶜ.erase i, ‖A i k‖ * MC :=
        add_le_add
          (Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hMS k (Finset.mem_erase.mp hk).2) (norm_nonneg _))
          (Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hMC k (Finset.mem_erase.mp hk).2) (norm_nonneg _))
    _ = offDiagRowSumS A S i * MS + offDiagRowSumComplS A S i * MC := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, offDiagRowSumS_def, offDiagRowSumComplS_def]

/-- Matrix `S`-type eigenvalue inclusion theorem (eigenvector form, §5): if `A *ᵥ x = μ • x`
with `x ≠ 0` and `S` is nonempty, then `μ ∈ matrixSTypeSet A S`. -/
theorem exists_mem_matrixSTypeSet_of_mulVec_eq_smul {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} {S : Finset n} (hS : S.Nonempty)
    {x : n → K} {μ : K} (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) :
    μ ∈ matrixSTypeSet A S := by
  rw [mem_matrixSTypeSet_iff]
  obtain ⟨i, hiS, hi_max⟩ := Finset.exists_max_image S (fun k ↦ ‖x k‖) hS
  have hex : ∃ k : n, x k ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  by_cases hSc : Sᶜ.Nonempty
  · obtain ⟨j, hjC, hj_max⟩ := Finset.exists_max_image Sᶜ (fun k ↦ ‖x k‖) hSc
    have hbi := norm_sub_diag_mul_le_split hAx S i hi_max hj_max
    have hbj := norm_sub_diag_mul_le_split hAx S j hi_max hj_max
    have hbi' : (‖μ - A i i‖ - offDiagRowSumS A S i) * ‖x i‖ ≤
        offDiagRowSumComplS A S i * ‖x j‖ := by linarith
    have hbj' : (‖μ - A j j‖ - offDiagRowSumComplS A S j) * ‖x j‖ ≤
        offDiagRowSumS A S j * ‖x i‖ := by linarith
    by_cases hdisk : ‖μ - A i i‖ ≤ offDiagRowSumS A S i
    · exact Or.inl ⟨i, hiS, hdisk⟩
    · push Not at hdisk
      refine Or.inr ⟨i, hiS, j, hjC, ?_⟩
      rw [mem_matrixSVSet_iff]
      by_cases hjle : ‖μ - A j j‖ ≤ offDiagRowSumComplS A S j
      · have hprod_nonpos :
            (‖μ - A i i‖ - offDiagRowSumS A S i) *
              (‖μ - A j j‖ - offDiagRowSumComplS A S j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hdisk).le (sub_nonpos.mpr hjle)
        exact hprod_nonpos.trans
          (mul_nonneg (offDiagRowSumComplS_nonneg A S i) (offDiagRowSumS_nonneg A S j))
      · push Not at hjle
        have hpos_or : 0 < ‖x i‖ ∨ 0 < ‖x j‖ := by
          obtain ⟨k, hk⟩ := hex
          have hkn : 0 < ‖x k‖ := norm_pos_iff.mpr hk
          by_cases hkS : k ∈ S
          · exact Or.inl (lt_of_lt_of_le hkn (hi_max k hkS))
          · exact Or.inr (lt_of_lt_of_le hkn (hj_max k (Finset.mem_compl.mpr hkS)))
        have hxi_pos : 0 < ‖x i‖ := by
          rcases (norm_nonneg (x i)).eq_or_lt with h0 | hpos
          · exfalso
            have hxj_pos : 0 < ‖x j‖ := hpos_or.resolve_left (by linarith)
            rw [← h0, mul_zero] at hbj'
            have : 0 < (‖μ - A j j‖ - offDiagRowSumComplS A S j) * ‖x j‖ :=
              mul_pos (sub_pos.mpr hjle) hxj_pos
            linarith
          · exact hpos
        have hxj_pos : 0 < ‖x j‖ := by
          rcases (norm_nonneg (x j)).eq_or_lt with h0 | hpos
          · exfalso
            rw [← h0, mul_zero] at hbi'
            have : 0 < (‖μ - A i i‖ - offDiagRowSumS A S i) * ‖x i‖ :=
              mul_pos (sub_pos.mpr hdisk) hxi_pos
            linarith
          · exact hpos
        have hmul := mul_le_mul hbi' hbj'
          (mul_pos (sub_pos.mpr hjle) hxj_pos).le
          (mul_nonneg (offDiagRowSumComplS_nonneg A S i) hxj_pos.le)
        have hmul' :
            (‖μ - A i i‖ - offDiagRowSumS A S i) *
              (‖μ - A j j‖ - offDiagRowSumComplS A S j) * (‖x i‖ * ‖x j‖) ≤
              offDiagRowSumComplS A S i * offDiagRowSumS A S j * (‖x i‖ * ‖x j‖) := by linarith
        exact le_of_mul_le_mul_right hmul' (mul_pos hxi_pos hxj_pos)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSc
    have hcompl0 : offDiagRowSumComplS A S i = 0 := by
      rw [offDiagRowSumComplS_def, hSc, Finset.erase_empty, Finset.sum_empty]
    have hbi := norm_sub_diag_mul_le_split hAx S i hi_max
      (fun k hk ↦ absurd hk (by simp [hSc])) (MC := 0)
    rw [hcompl0, mul_zero, add_zero] at hbi
    have hxi_pos : 0 < ‖x i‖ := by
      obtain ⟨k, hk⟩ := hex
      have hkS : k ∈ S := by
        by_contra hkS
        have : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
        simp [hSc] at this
      exact lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi_max k hkS)
    exact Or.inl ⟨i, hiS, le_of_mul_le_mul_right hbi hxi_pos⟩

/-- Matrix `S`-type eigenvalue inclusion theorem (§5): every eigenvalue of `A` lies in
`matrixSTypeSet A S` for any nonempty subset `S`. -/
theorem mem_matrixSTypeSet_of_hasEigenvalue {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} {S : Finset n} (hS : S.Nonempty) {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    μ ∈ matrixSTypeSet A S := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hAx : A *ᵥ x = μ • x := by
    simpa [Matrix.toLin'_apply] using hx.apply_eq_smul
  exact exists_mem_matrixSTypeSet_of_mulVec_eq_smul hS hAx hx.2

/-- Every strictly `S`-diagonally dominant matrix (`S` nonempty) is an `H`-matrix. -/
theorem isHMatrix_of_isStrictlySDiagDominant {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} {S : Finset n} (hS : S.Nonempty)
    (hA : IsStrictlySDiagDominant S A) : A.IsHMatrix := by
  obtain ⟨hA1, hA2⟩ := (isStrictlySDiagDominant_def S A).mp hA
  have _ : Nonempty n := let ⟨i, _⟩ := hS; ⟨i⟩
  refine isHMatrix_of_no_nonpos_real_eigenvalue_comparisonMatrix fun μ v _ hvne hMv ↦ ?_
  by_contra hμ
  push Not at hμ
  have hmem := exists_mem_matrixSTypeSet_of_mulVec_eq_smul hS hMv hvne
  rw [mem_matrixSTypeSet_iff] at hmem
  have hge : ∀ k : n, ‖A k k‖ ≤ ‖μ - A.comparisonMatrix k k‖ := fun k ↦ by
    rw [Matrix.comparisonMatrix_apply_self, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [norm_nonneg (A k k)])]
    linarith
  rcases hmem with ⟨i, hiS, hdisk⟩ | ⟨i, hiS, j, hjC, hvset⟩
  · rw [mem_matrixSGershgorinDisk_iff, offDiagRowSumS_comparisonMatrix] at hdisk
    linarith [hge i, hA1 i hiS]
  · rw [mem_matrixSVSet_iff, offDiagRowSumS_comparisonMatrix,
      offDiagRowSumComplS_comparisonMatrix, offDiagRowSumComplS_comparisonMatrix,
      offDiagRowSumS_comparisonMatrix] at hvset
    have hi_pos : 0 < ‖A i i‖ - offDiagRowSumS A S i := sub_pos.mpr (hA1 i hiS)
    have hprod_pos :
        0 < (‖A i i‖ - offDiagRowSumS A S i) * (‖A j j‖ - offDiagRowSumComplS A S j) :=
      lt_of_le_of_lt
        (mul_nonneg (offDiagRowSumComplS_nonneg A S i) (offDiagRowSumS_nonneg A S j))
        (hA2 i hiS j hjC)
    have hj_pos : 0 < ‖A j j‖ - offDiagRowSumComplS A S j :=
      pos_of_mul_pos_right hprod_pos hi_pos.le
    have hi_le : ‖A i i‖ - offDiagRowSumS A S i ≤
        ‖μ - A.comparisonMatrix i i‖ - offDiagRowSumS A S i := by linarith [hge i]
    have hj_le : ‖A j j‖ - offDiagRowSumComplS A S j ≤
        ‖μ - A.comparisonMatrix j j‖ - offDiagRowSumComplS A S j := by linarith [hge j]
    have hmul := mul_le_mul hi_le hj_le hj_pos.le (hi_pos.le.trans hi_le)
    linarith [hA2 i hiS j hjC]

end MatrixEigenvalueInclusion

section WeaklyChained

private lemma reflTransGen_offDiagAdj_of_transGen_matrixDigraph {n K : Type*} [Zero K]
    {A : Matrix n n K} {i j : n} (h : Relation.TransGen (matrixDigraph A) i j) :
    Relation.ReflTransGen A.OffDiagAdj i j := by
  induction h with
  | @single b hab =>
    by_cases hne : i = b
    · subst hne; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Matrix.offDiagAdj_iff.mpr ⟨hne, matrixDigraph_iff.mp hab⟩)
  | @tail b c _ hbc ih =>
    by_cases hne : b = c
    · subst hne; exact ih
    · exact ih.tail (Matrix.offDiagAdj_iff.mpr ⟨hne, matrixDigraph_iff.mp hbc⟩)

/-- Every weakly chained diagonally dominant matrix is an `H`-matrix. -/
theorem isHMatrix_of_weaklyChainedDiagDominant {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} (hdom : A.IsRowDiagDominant)
    (hchain : ∀ i : n, ‖A i i‖ ≤ A.offDiagRowSum i →
      ∃ j : n, A.offDiagRowSum j < ‖A j j‖ ∧ HasDirectedWalk (matrixDigraph A) i j) :
    A.IsHMatrix := by
  refine Matrix.isHMatrix_of_isRowDiagDominant_of_reachable hdom fun i ↦ ?_
  by_cases hi : A.offDiagRowSum i < ‖A i i‖
  · exact ⟨i, Relation.ReflTransGen.refl, hi⟩
  · obtain ⟨j, hj, hwalk⟩ := hchain i (not_lt.mp hi)
    exact ⟨j, reflTransGen_offDiagAdj_of_transGen_matrixDigraph (hasDirectedWalk_iff.mp hwalk), hj⟩

end WeaklyChained

end Papers.arxiv_2410_18592
