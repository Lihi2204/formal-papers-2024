module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihyun Lee, Kyungyong Lee, "An unexpected
   property of $\mathbf{g}$-vectors for rank 3 mutation-cyclic quivers", arXiv:2409.00599v1,
   https://arxiv.org/abs/2409.00599v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_00599/README.md.
-/

public import PaperLib.Algebra.ClusterAlgebra.Duality
public import PaperLib.Algebra.ClusterScattering.FramedMatrix
public import PaperLib.Algebra.ClusterScattering.QuasiCartanCompanion
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Definitions and Canonical Bridges for Rank-3 Mutation-Cyclic Quivers

This module formalizes the definitions of Lee–Lee (*An unexpected property of $\mathbf{g}$-vectors
for rank 3 mutation-cyclic quivers*, `arXiv:2409.00599v1`, Sections 2–3) on top of canonical
`Mathlib`, `TauCeti`, and `PaperLib` cluster algebra carriers:

1. **Skew-symmetric exchange matrices and quivers**: `IsSkewSymmetric`, `quiverOfMatrix`, and
   `matrixOfQuiver`, bridging `Matrix I I ℤ` (`Bᵀ = -B`), `Matrix.IsSkewSymmetrizer (fun _ ↦ 1)`,
   `TauCeti.HasDiagramArrow`, and `Quiver I`.
2. **Matrix, $C$-matrix, and $G$-matrix mutations**: equivalence of `TauCeti.matrixMutation`,
   `TauCeti.ySeedAtWord`, and `ClusterAlgebra.gMatrix` with the paper's `Int.sign`/`max` mutation
   rule, bottom-block $C$-matrix `paperCMatrix`, `G = ((C^\bw)^{-1})^T`, and Nakanishi–Zelevinsky
   matrix-operator updates using `posPartMat`, `colOnly`, `rowOnly`, `diagSignFlip`, and
   `singleEntryMat`.
3. **Mutation-cyclicity, pseudo-Cartan companions, $A$-mutation, and quadratic form**:
   `IsMutationCyclic` (bridged to `TauCeti.IsAcyclicDiagram` and nonempty `Quiver.Path` cycles),
   `pseudoCartanCompanion`, `dMatrix`, `aMatrixStep`, `aMatrixAtWord`, and `quadForm`.

## Main declarations

- `IsSkewSymmetric`, `quiverOfMatrix`, `matrixOfQuiver`
- `paperCMatrix`, `paperCVector`, `paperCMatrix_eq_submatrix_inr_principalExtendedAtWord`,
  `gMatrix_eq_inv_transpose_paperCMatrix`
- `posPartMat`, `colOnly`, `rowOnly`, `diagSignFlip`, `singleEntryMat`,
  `paperCMatrix_append_singleton_eq_paper`, `gMatrix_append_singleton_eq_paper`
- `IsMutationCyclic`, `pseudoCartanCompanion`, `dMatrix`, `aMatrixStep`, `aMatrixAtWord`,
  `quadForm`

## Source correspondence

- `rank3_g_vec.tex` (`arXiv:2409.00599v1`):
  - Definition 2.1: `IsSkewSymmetric`, `quiverOfMatrix`, `matrixOfQuiver`,
    `hasDiagramArrow_iff_nonempty_hom`, `arrowCount_quiverOfMatrix`.
  - Definition 2.2, Eq. (2.3): `matrixMutation_eq_paper`, `squareMatrixMutation_eq_paper`.
  - Definition 2.4 ($C$-matrix, $G$-matrix): `paperCMatrix`, `paperCVector`,
    `gMatrix_eq_inv_transpose_paperCMatrix`.
  - Eq. (2.5), Definition 2.6, Eq. (2.7): `posPartMat`, `colOnly`, `rowOnly`,
    `diagSignFlip`, `paperCMatrix_signCoherent_eq_paper`, `paperCMatrix_append_singleton_eq_paper`,
    `gMatrix_append_singleton_eq_paper`.
  - Definition 3.1 (Mutation-cyclic): `IsMutationCyclic`,
    `isMutationCyclic_iff_forall_quiver_cyclic`.
  - Definition 3.2: `pseudoCartanCompanion`.
  - Definition 3.3: `dMatrix`, `dMatrix_conjugate_indep`, `aMatrixStep`, `aMatrixAtWord`.
  - Corollary 3.2: `quadForm`, `two_mul_quadForm_eq_dotProduct_mulVec`.
-/

public section

namespace Papers.arxiv_2409_00599

open Matrix TauCeti ClusterAlgebra

/-! ### 1. Skew-Symmetric Exchange Matrices and Quivers -/

section SkewSymmetricQuiver

/-- A square integer matrix `B` is *skew-symmetric* when `Bᵀ = -B`. -/
@[expose] def IsSkewSymmetric {I : Type*} (B : Matrix I I ℤ) : Prop := Bᵀ = -B

theorem isSkewSymmetric_def {I : Type*} (B : Matrix I I ℤ) :
    IsSkewSymmetric B = (Bᵀ = -B) := rfl

@[grind =]
theorem isSkewSymmetric_iff {I : Type*} (B : Matrix I I ℤ) :
    IsSkewSymmetric B ↔ Bᵀ = -B := Iff.rfl

/-- Elementwise characterization of skew-symmetry: `B j i = -B i j` for all `i, j`. -/
theorem isSkewSymmetric_iff_apply {I : Type*} (B : Matrix I I ℤ) :
    IsSkewSymmetric B ↔ ∀ i j : I, B j i = -B i j := by
  rw [isSkewSymmetric_iff]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · simpa [transpose_apply] using congr_fun (congr_fun h i) j
  · ext i j
    simpa [transpose_apply] using h i j

/-- In a skew-symmetric integer matrix, every diagonal entry vanishes. -/
theorem IsSkewSymmetric.apply_self {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetric B) (i : I) : B i i = 0 := by
  have hii := (isSkewSymmetric_iff_apply B).mp hB i i
  omega

/-- In a skew-symmetric integer matrix, `B j i = -B i j`. -/
theorem IsSkewSymmetric.apply_symm {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetric B) (i j : I) : B j i = -B i j :=
  (isSkewSymmetric_iff_apply B).mp hB i j

/-- A skew-symmetric matrix is skew-symmetrized by the constant weight `1`. -/
theorem IsSkewSymmetric.isSkewSymmetrizer_one {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetric B) : B.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := one_pos
  mul_apply i j := by simpa [one_mul] using (hB.apply_symm j i)

/-- Skew-symmetry is equivalent to `Matrix.IsSkewSymmetrizer B (fun _ ↦ 1)`. -/
theorem isSkewSymmetric_iff_isSkewSymmetrizer_one {I : Type*} (B : Matrix I I ℤ) :
    IsSkewSymmetric B ↔ B.IsSkewSymmetrizer (fun _ ↦ 1) := by
  refine ⟨IsSkewSymmetric.isSkewSymmetrizer_one, fun h ↦ ?_⟩
  rw [isSkewSymmetric_iff_apply]
  intro i j
  simpa [one_mul] using h.mul_apply j i

/-- For a skew-symmetric matrix `B`, `-Bᵀ = B`. -/
theorem IsSkewSymmetric.neg_transpose_eq {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetric B) : -Bᵀ = B := by
  rw [(isSkewSymmetric_iff B).mp hB, neg_neg]

/-- Word-iterated matrix mutation preserves skew-symmetry. -/
theorem IsSkewSymmetric.matrixAtWord {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hB : IsSkewSymmetric B) (w : List I) :
    IsSkewSymmetric (matrixAtWord B w) :=
  (isSkewSymmetric_iff_isSkewSymmetrizer_one _).mpr (hB.isSkewSymmetrizer_one.matrixAtWord w)

/-- The quiver determined by an integer matrix `B`, having `(B i j).toNat` arrows `i → j`. -/
@[expose, instance_reducible] def quiverOfMatrix {I : Type*} (B : Matrix I I ℤ) : Quiver I :=
  ⟨fun i j ↦ Fin (B i j).toNat⟩

theorem quiverOfMatrix_hom {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    (quiverOfMatrix B).Hom i j = Fin (B i j).toNat := rfl

/-- The number of arrows `i → j` in `quiverOfMatrix B` is `(B i j).toNat`. -/
theorem arrowCount_quiverOfMatrix {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    @Fintype.card ((quiverOfMatrix B).Hom i j)
      (inferInstanceAs (Fintype (Fin (B i j).toNat))) = (B i j).toNat :=
  Fintype.card_fin _

/-- `TauCeti.HasDiagramArrow B i j` (`0 < B i j`) holds iff `quiverOfMatrix B` has at least one
arrow from `i` to `j`. -/
theorem hasDiagramArrow_iff_nonempty_hom {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    HasDiagramArrow B i j ↔ Nonempty ((quiverOfMatrix B).Hom i j) := by
  rw [hasDiagramArrow_iff, quiverOfMatrix_hom]
  refine ⟨fun h ↦ ⟨⟨0, Int.pos_iff_toNat_pos.mp h⟩⟩, fun ⟨a⟩ ↦ ?_⟩
  exact Int.pos_iff_toNat_pos.mpr (Nat.zero_lt_of_lt a.isLt)

/-- When `B` is skew-symmetric, `quiverOfMatrix B` has no loops (`i → i`). -/
theorem IsSkewSymmetric.quiverOfMatrix_no_loops {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetric B) (i : I) : IsEmpty ((quiverOfMatrix B).Hom i i) := by
  rw [quiverOfMatrix_hom, hB.apply_self i]
  exact Fin.isEmpty'

/-- When `B` is skew-symmetric, `quiverOfMatrix B` has no directed 2-cycles (`i → j` and
`j → i`). -/
theorem IsSkewSymmetric.quiverOfMatrix_no_two_cycles {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetric B) (i j : I) :
    IsEmpty ((quiverOfMatrix B).Hom i j) ∨ IsEmpty ((quiverOfMatrix B).Hom j i) := by
  by_cases hij : 0 < B i j
  · refine Or.inr ?_
    have hji : B j i ≤ 0 := by rw [hB.apply_symm i j]; omega
    rw [quiverOfMatrix_hom, Int.toNat_of_nonpos hji]
    exact Fin.isEmpty'
  · refine Or.inl ?_
    rw [quiverOfMatrix_hom, Int.toNat_of_nonpos (not_lt.mp hij)]
    exact Fin.isEmpty'

/-- The skew-symmetric exchange matrix `B(Q)` associated to a locally finite quiver `Q` on `I`. -/
@[expose] def matrixOfQuiver (I : Type*) [Quiver I] [∀ i j : I, Fintype (i ⟶ j)] :
    Matrix I I ℤ :=
  Matrix.of fun i j ↦ (Fintype.card (i ⟶ j) : ℤ) - (Fintype.card (j ⟶ i) : ℤ)

theorem matrixOfQuiver_def (I : Type*) [Quiver I] [∀ i j : I, Fintype (i ⟶ j)] :
    matrixOfQuiver I =
      Matrix.of fun i j ↦ (Fintype.card (i ⟶ j) : ℤ) - (Fintype.card (j ⟶ i) : ℤ) := rfl

@[simp, grind =]
theorem matrixOfQuiver_apply (I : Type*) [Quiver I] [∀ i j : I, Fintype (i ⟶ j)] (i j : I) :
    matrixOfQuiver I i j = (Fintype.card (i ⟶ j) : ℤ) - (Fintype.card (j ⟶ i) : ℤ) := rfl

/-- The matrix `matrixOfQuiver I` attached to any locally finite quiver is skew-symmetric. -/
theorem isSkewSymmetric_matrixOfQuiver (I : Type*) [Quiver I] [∀ i j : I, Fintype (i ⟶ j)] :
    IsSkewSymmetric (matrixOfQuiver I) := by
  rw [isSkewSymmetric_iff_apply]
  intro i j
  simp only [matrixOfQuiver_apply]
  ring

/-- For a locally finite quiver without 2-cycles, `0 < matrixOfQuiver I i j` holds iff there is at
least one arrow `i ⟶ j`. -/
theorem matrixOfQuiver_pos_iff_nonempty (I : Type*) [Quiver I] [∀ i j : I, Fintype (i ⟶ j)]
    (hno2 : ∀ i j : I, IsEmpty (i ⟶ j) ∨ IsEmpty (j ⟶ i)) (i j : I) :
    0 < matrixOfQuiver I i j ↔ Nonempty (i ⟶ j) := by
  rw [matrixOfQuiver_apply]
  rcases hno2 i j with hij | hji
  · have h0 : Fintype.card (i ⟶ j) = 0 := Fintype.card_eq_zero
    rw [h0]
    simp [not_nonempty_iff.mpr hij]
  · have h0 : Fintype.card (j ⟶ i) = 0 := Fintype.card_eq_zero
    simp only [h0, Nat.cast_zero, sub_zero, Nat.cast_pos]
    exact Fintype.card_pos_iff

/-- Taking `matrixOfQuiver` of `quiverOfMatrix B` recovers `B` when `B` is skew-symmetric. -/
theorem IsSkewSymmetric.matrixOfQuiver_quiverOfMatrix {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetric B) :
    @matrixOfQuiver I (quiverOfMatrix B)
      (fun i j ↦ inferInstanceAs (Fintype (Fin (B i j).toNat))) = B := by
  ext i j
  change ((Fintype.card (Fin (B i j).toNat) : ℤ) - (Fintype.card (Fin (B j i).toNat) : ℤ)) = B i j
  rw [Fintype.card_fin, Fintype.card_fin, hB.apply_symm i j]
  rcases le_total 0 (B i j) with h | h <;> omega

end SkewSymmetricQuiver

/-! ### 2. Matrix, `C`-Matrix, and `G`-Matrix Mutations -/

section MatrixAndCGMutation

/-- `TauCeti.matrixMutation` matches the paper's `Int.sign`/`max` mutation rule (Eq. `eqn-mmuu`).
-/
theorem matrixMutation_eq_paper {I K : Type*} [DecidableEq I] [DecidableEq K]
    (row : K ↪ I) (B : Matrix I K ℤ) (k : K) (i : I) (j : K) :
    matrixMutation row B k i j =
      if i = row k ∨ j = k then -B i j
      else B i j + Int.sign (B i k) * max (B i k * B (row k) j) 0 := by
  rw [matrixMutation_apply]
  split_ifs with h
  · rfl
  · have hpart : (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻ =
        Int.sign (B i k) * max (B i k * B (row k) j) 0 := by
      rcases lt_trichotomy (B i k) 0 with ha | ha | ha <;>
        rcases lt_trichotomy (B (row k) j) 0 with hb | hb | hb
      · rw [posPart_eq_zero.mpr ha.le, negPart_eq_neg.mpr ha.le, negPart_eq_neg.mpr hb.le,
          Int.sign_eq_neg_one_of_neg ha, max_eq_left (by nlinarith)]
        ring
      · simp [hb, Int.sign_eq_neg_one_of_neg ha, posPart_eq_zero.mpr ha.le]
      · rw [posPart_eq_zero.mpr ha.le, negPart_eq_zero.mpr hb.le,
          Int.sign_eq_neg_one_of_neg ha, max_eq_right (by nlinarith)]
        ring
      · simp [ha]
      · simp [ha]
      · simp [ha]
      · rw [posPart_eq_self.mpr ha.le, negPart_eq_zero.mpr ha.le, posPart_eq_zero.mpr hb.le,
          Int.sign_eq_one_of_pos ha, max_eq_right (by nlinarith)]
        ring
      · simp [hb, Int.sign_eq_one_of_pos ha, negPart_eq_zero.mpr ha.le]
      · rw [posPart_eq_self.mpr ha.le, negPart_eq_zero.mpr ha.le, posPart_eq_self.mpr hb.le,
          Int.sign_eq_one_of_pos ha, max_eq_left (by nlinarith)]
        ring
    linarith

/-- Specialization of `matrixMutation_eq_paper` to square matrices `TauCeti.squareMatrixMutation`.
-/
theorem squareMatrixMutation_eq_paper {I : Type*} [DecidableEq I]
    (B : Matrix I I ℤ) (k i j : I) :
    squareMatrixMutation B k i j =
      if i = k ∨ j = k then -B i j
      else B i j + Int.sign (B i k) * max (B i k * B k j) 0 := by
  simpa [squareMatrixMutation_def] using
    matrixMutation_eq_paper (Function.Embedding.refl I) B k i j

/-- The paper's $C$-matrix $C^{\mathbf{w}}$ whose columns are the $\mathbf{c}$-vectors
(transposed relative to `TauCeti.TropicalYSeed.cMatrix`). -/
@[expose] def paperCMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) : Matrix I I ℤ :=
  ((ySeedAtWord B₀ w).cMatrix)ᵀ

theorem paperCMatrix_def {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) :
    paperCMatrix B₀ w = ((ySeedAtWord B₀ w).cMatrix)ᵀ := rfl

@[simp, grind =]
theorem paperCMatrix_apply {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) (i j : I) :
    paperCMatrix B₀ w i j = (ySeedAtWord B₀ w).cMatrix j i := rfl

@[simp, grind =]
theorem paperCMatrix_nil {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) :
    paperCMatrix B₀ [] = 1 := by
  simp [paperCMatrix_def]

/-- The $j$-th column $\mathbf{c}_j^{\mathbf{w}}$ of `paperCMatrix B₀ w`. -/
@[expose] def paperCVector {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) (j : I) : I → ℤ :=
  fun i ↦ paperCMatrix B₀ w i j

theorem paperCVector_def {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) (j : I) :
    paperCVector B₀ w j = fun i ↦ paperCMatrix B₀ w i j := rfl

@[simp, grind =]
theorem paperCVector_apply {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) (j i : I) :
    paperCVector B₀ w j i = (ySeedAtWord B₀ w).cMatrix j i := rfl

/-- When `B₀` is skew-symmetrizable, `paperCMatrix B₀ w` equals the bottom $n \times n$ block of the
principal extended matrix `principalExtendedAtWord B₀ w`. -/
theorem paperCMatrix_eq_submatrix_inr_principalExtendedAtWord {I : Type*} [Fintype I]
    [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (w : List I) :
    paperCMatrix B₀ w = (principalExtendedAtWord B₀ w).submatrix Function.Embedding.inr id := by
  ext i j
  have hc := congr_fun (congr_fun
    (framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSkewSymmetrizer hB₀ w) j) i
  rw [framedCMatrix_apply] at hc
  simpa [paperCMatrix_apply] using hc.symm

/-- For skew-symmetric `B₀`, `(paperCMatrix B₀ w)ᵀ * gMatrix B₀ w = 1`, matching Definition 2.3's
relation $G^{\mathbf{w}} = ((C^{\mathbf{w}})^{-1})^T$. -/
theorem paperCMatrix_transpose_mul_gMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsSkewSymmetric B₀) (w : List I) :
    (paperCMatrix B₀ w)ᵀ * gMatrix B₀ w = 1 := by
  have h := cMatrix_neg_transpose_mul_gMatrix hB₀.isSkewSymmetrizer_one w
  rwa [hB₀.neg_transpose_eq] at h

/-- For skew-symmetric `B₀`, `gMatrix B₀ w * (paperCMatrix B₀ w)ᵀ = 1`. -/
theorem gMatrix_mul_paperCMatrix_transpose {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsSkewSymmetric B₀) (w : List I) :
    gMatrix B₀ w * (paperCMatrix B₀ w)ᵀ = 1 :=
  mul_eq_one_comm.mp (paperCMatrix_transpose_mul_gMatrix hB₀ w)

/-- Explicit matrix-inverse characterization `gMatrix B₀ w = ((paperCMatrix B₀ w)⁻¹)ᵀ` for
skew-symmetric `B₀` (Definition 2.3). -/
theorem gMatrix_eq_inv_transpose_paperCMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsSkewSymmetric B₀) (w : List I) :
    gMatrix B₀ w = ((paperCMatrix B₀ w)⁻¹)ᵀ := by
  have hunit : IsUnit (paperCMatrix B₀ w).det := by
    rw [paperCMatrix_def, det_transpose]
    exact isUnit_det_cMatrix_ySeedAtWord B₀ w
  calc
    gMatrix B₀ w = 1 * gMatrix B₀ w := (one_mul _).symm
    _ = (((paperCMatrix B₀ w)⁻¹)ᵀ * (paperCMatrix B₀ w)ᵀ) * gMatrix B₀ w := by
      rw [← transpose_mul, mul_nonsing_inv _ hunit, transpose_one]
    _ = ((paperCMatrix B₀ w)⁻¹)ᵀ * ((paperCMatrix B₀ w)ᵀ * gMatrix B₀ w) := Matrix.mul_assoc _ _ _
    _ = ((paperCMatrix B₀ w)⁻¹)ᵀ := by rw [paperCMatrix_transpose_mul_gMatrix hB₀ w, mul_one]

/-- Entrywise positive-part operator `[M]_+` on matrices (`b ↦ max b 0`). -/
@[expose] def posPartMat {I J : Type*} (M : Matrix I J ℤ) : Matrix I J ℤ :=
  Matrix.of fun i j ↦ (M i j)⁺

theorem posPartMat_def {I J : Type*} (M : Matrix I J ℤ) :
    posPartMat M = Matrix.of fun i j ↦ (M i j)⁺ := rfl

@[simp, grind =]
theorem posPartMat_apply {I J : Type*} (M : Matrix I J ℤ) (i : I) (j : J) :
    posPartMat M i j = (M i j)⁺ := rfl

/-- Column restriction `M^{\bullet l}` keeping column `l` and zeroing all other columns. -/
@[expose] def colOnly {I J : Type*} [DecidableEq J] (M : Matrix I J ℤ) (l : J) :
    Matrix I J ℤ :=
  Matrix.of fun i j ↦ if j = l then M i j else 0

theorem colOnly_def {I J : Type*} [DecidableEq J] (M : Matrix I J ℤ) (l : J) :
    colOnly M l = Matrix.of fun i j ↦ if j = l then M i j else 0 := rfl

@[simp, grind =]
theorem colOnly_apply {I J : Type*} [DecidableEq J] (M : Matrix I J ℤ) (l : J) (i : I) (j : J) :
    colOnly M l i j = if j = l then M i j else 0 := rfl

/-- Row restriction `M^{l \bullet}` keeping row `l` and zeroing all other rows. -/
@[expose] def rowOnly {I J : Type*} [DecidableEq I] (M : Matrix I J ℤ) (l : I) :
    Matrix I J ℤ :=
  Matrix.of fun i j ↦ if i = l then M i j else 0

theorem rowOnly_def {I J : Type*} [DecidableEq I] (M : Matrix I J ℤ) (l : I) :
    rowOnly M l = Matrix.of fun i j ↦ if i = l then M i j else 0 := rfl

@[simp, grind =]
theorem rowOnly_apply {I J : Type*} [DecidableEq I] (M : Matrix I J ℤ) (l : I) (i : I) (j : J) :
    rowOnly M l i j = if i = l then M i j else 0 := rfl

/-- Diagonal matrix `J_k` equal to `1` except for `(k, k)`-entry `-1`. -/
@[expose] def diagSignFlip {I : Type*} [DecidableEq I] (k : I) : Matrix I I ℤ :=
  Matrix.of fun i j ↦ if i = j then (if i = k then -1 else 1) else 0

theorem diagSignFlip_def {I : Type*} [DecidableEq I] (k : I) :
    diagSignFlip k = Matrix.of fun i j ↦ if i = j then (if i = k then -1 else 1) else 0 := rfl

@[simp, grind =]
theorem diagSignFlip_apply {I : Type*} [DecidableEq I] (k i j : I) :
    diagSignFlip k i j = if i = j then (if i = k then -1 else 1) else 0 := rfl

/-- Matrix unit `E^{r s}` with `1` at `(r, s)` and `0` elsewhere. -/
@[expose] def singleEntryMat {I J : Type*} [DecidableEq I] [DecidableEq J] (r : I) (s : J) :
    Matrix I J ℤ :=
  Matrix.of fun i j ↦ if i = r ∧ j = s then 1 else 0

theorem singleEntryMat_def {I J : Type*} [DecidableEq I] [DecidableEq J] (r : I) (s : J) :
    singleEntryMat r s = Matrix.of fun i j ↦ if i = r ∧ j = s then 1 else 0 := rfl

@[simp, grind =]
theorem singleEntryMat_apply {I J : Type*} [DecidableEq I] [DecidableEq J] (r i : I) (s j : J) :
    singleEntryMat r s i j = if i = r ∧ j = s then 1 else 0 := rfl

/-- Equation (`Csigncoherence`): for skew-symmetrizable `B₀`, every column `j` of
`paperCMatrix B₀ w` satisfies `[-\varepsilon_j(C) C]_+^{\bullet j} = 0`. -/
theorem paperCMatrix_signCoherent_eq_paper {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (w : List I) (j : I) :
    colOnly
        (posPartMat ((-cVectorSign ((ySeedAtWord B₀ w).cMatrix j)) • paperCMatrix B₀ w)) j =
      0 := by
  ext i r
  simp only [colOnly_apply, posPartMat_apply, Matrix.zero_apply]
  by_cases hr : r = j
  · subst hr
    simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, paperCMatrix_apply]
    have hnonneg := signRectifiedCVector_nonneg hB₀ w r i
    rw [signRectifiedCVector_apply] at hnonneg
    exact posPart_eq_zero.mpr (by linarith)
  · simp [hr]

/-- Equation (`CG-mutation`) for $C$-matrices:
`paperCMatrix B₀ (w ++ [k]) = paperCMatrix B₀ w * (J_k + [ε_k B^w]_+^{k •})`. -/
theorem paperCMatrix_append_singleton_eq_paper {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (k : I) :
    paperCMatrix B₀ (w ++ [k]) =
      paperCMatrix B₀ w *
        (diagSignFlip k +
          rowOnly (posPartMat (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) •
            matrixAtWord B₀ w)) k) := by
  have hdiag : matrixAtWord B₀ w k k = 0 := (hB₀.matrixAtWord w).apply_self k
  ext i j
  rw [paperCMatrix_apply, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix,
    ySeedAtWord_exchange, cMatrixMutation_apply, Matrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Matrix.add_apply, diagSignFlip_apply, rowOnly_apply,
      posPartMat_apply, paperCMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j
      (fun m _ hmj ↦ by simp [hmj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [hdiag]
  · simp only [hjk, ↓reduceIte, Matrix.add_apply, diagSignFlip_apply, rowOnly_apply,
      posPartMat_apply, paperCMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ∑ m : I,
        (ySeedAtWord B₀ w).cMatrix m i *
          (if m = j then (if m = k then (-1 : ℤ) else 1) else 0) =
        (ySeedAtWord B₀ w).cMatrix j i := by
      rw [Finset.sum_eq_single j
        (fun m _ hmj ↦ by simp [hmj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp [hjk]
    have h2 : ∑ m : I,
        (ySeedAtWord B₀ w).cMatrix m i *
          (if m = k then (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) *
            matrixAtWord B₀ w m j)⁺ else 0) =
        (ySeedAtWord B₀ w).cMatrix k i *
          (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k j)⁺ := by
      rw [Finset.sum_eq_single k
        (fun m _ hmk ↦ by simp [hmk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp
    have hsum : ∑ m : I,
        (ySeedAtWord B₀ w).cMatrix m i *
          ((if m = j then (if m = k then (-1 : ℤ) else 1) else 0) +
            if m = k then (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) *
              matrixAtWord B₀ w m j)⁺ else 0) =
        (ySeedAtWord B₀ w).cMatrix j i +
          (ySeedAtWord B₀ w).cMatrix k i *
            (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k j)⁺ := by
      simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]
    rw [hsum]
    ring

/-- Equation (`CG-mutation`) for $G$-matrices:
`gMatrix B₀ (w ++ [k]) = gMatrix B₀ w * (J_k + [-ε_k B^w]_+^{• k})`. -/
theorem gMatrix_append_singleton_eq_paper {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (k : I) :
    gMatrix B₀ (w ++ [k]) =
      gMatrix B₀ w *
        (diagSignFlip k +
          colOnly
            (posPartMat ((-cVectorSign ((ySeedAtWord B₀ w).cMatrix k)) • matrixAtWord B₀ w))
            k) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [gMatrix_append_singleton_apply_same_of_isSkewSymmetrizer hB₀]
    have h1 : ∑ m : I, gMatrix B₀ w i m * diagSignFlip j m j = -gMatrix B₀ w i j := by
      rw [Finset.sum_eq_single j
        (fun m _ hmj ↦ by simp [hmj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    have h2 : ∑ m : I, gMatrix B₀ w i m *
          colOnly
            (posPartMat ((-cVectorSign ((ySeedAtWord B₀ w).cMatrix j)) • matrixAtWord B₀ w))
            j m j =
        ∑ m : I, (-cVectorSign ((ySeedAtWord B₀ w).cMatrix j) * matrixAtWord B₀ w m j)⁺ *
          gMatrix B₀ w i m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [colOnly_apply, ↓reduceIte, posPartMat_apply, Matrix.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib, h1, h2]
  · rw [gMatrix_append_singleton, gMatrixStep_apply_of_ne _ _ _ _ hjk]
    rw [Finset.sum_eq_single j
      (fun m _ hmj ↦ by simp [hmj, hjk])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [hjk]

/-- Single-entry reduction (`CG-mutation2`) when column `m` of `[-ε_m B]_+` has its sole positive
entry at row `p`. -/
theorem gStepMat_eq_singleEntryMat {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {p m : I} (hBdiag : B m m = 0) {ε : ℤ}
    (hother : ∀ r : I, r ≠ p → r ≠ m → (-ε * B r m) ≤ 0) :
    diagSignFlip m + colOnly (posPartMat ((-ε) • B)) m =
      diagSignFlip m + (-ε * B p m)⁺ • singleEntryMat p m := by
  ext r s
  simp_rw [Matrix.add_apply, colOnly_apply, posPartMat_apply, Matrix.smul_apply, smul_eq_mul,
    singleEntryMat_apply]
  by_cases hsm : s = m
  · subst hsm
    by_cases hrp : r = p
    · subst hrp; simp
    · by_cases hrm : r = s
      · subst hrm; simp [hBdiag, hrp]
      · rw [posPart_eq_zero.mpr (hother r hrp hrm)]
        simp [hrp]
  · simp [hsm]

end MatrixAndCGMutation

/-! ### 3. Mutation-Cyclic Quivers, Pseudo-Cartan Companions, `A`-Mutation, and `q` -/

section Rank3Definitions

/-- An exchange matrix `B` is *mutation-cyclic* if `TauCeti.matrixAtWord B w` has a directed cycle
for every finite mutation sequence `w`. -/
@[expose] def IsMutationCyclic {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) : Prop :=
  ∀ w : List I, ¬ IsAcyclicDiagram (matrixAtWord B w)

theorem isMutationCyclic_def {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    IsMutationCyclic B = ∀ w : List I, ¬ IsAcyclicDiagram (matrixAtWord B w) := rfl

@[grind =]
theorem isMutationCyclic_iff {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    IsMutationCyclic B ↔ ∀ w : List I, ¬ IsAcyclicDiagram (matrixAtWord B w) := Iff.rfl

private theorem transGen_hasDiagramArrow_iff_nonempty_path {I : Type*}
    (B : Matrix I I ℤ) (a b : I) :
    Relation.TransGen (HasDiagramArrow B) a b ↔
      ∃ p : @Quiver.Path I (quiverOfMatrix B) a b,
        0 < @Quiver.Path.length I (quiverOfMatrix B) a b p := by
  let _ : Quiver I := quiverOfMatrix B
  constructor
  · intro h
    induction h with
    | single hbc =>
      obtain ⟨e⟩ := (hasDiagramArrow_iff_nonempty_hom B _ _).mp hbc
      exact ⟨e.toPath, by simp⟩
    | tail _ hcd ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨e⟩ := (hasDiagramArrow_iff_nonempty_hom B _ _).mp hcd
      exact ⟨p.cons e, by simp⟩
  · rintro ⟨p, hp⟩
    induction p with
    | nil => simp at hp
    | @cons b c q e ih =>
      have hbc : HasDiagramArrow B b c := (hasDiagramArrow_iff_nonempty_hom B b c).mpr ⟨e⟩
      cases q with
      | nil => exact Relation.TransGen.single hbc
      | cons _ _ => exact Relation.TransGen.tail (ih (by simp)) hbc

/-- Characterization of `IsMutationCyclic B` via existence of a nonempty directed cycle in
`quiverOfMatrix (matrixAtWord B w)` for every mutation word `w`. -/
theorem isMutationCyclic_iff_forall_quiver_cyclic {I : Type*} [DecidableEq I]
    (B : Matrix I I ℤ) :
    IsMutationCyclic B ↔
      ∀ w : List I, ∃ v : I,
        ∃ p : @Quiver.Path I (quiverOfMatrix (matrixAtWord B w)) v v,
          0 < @Quiver.Path.length I (quiverOfMatrix (matrixAtWord B w)) v v p := by
  simp only [isMutationCyclic_def, isAcyclicDiagram_def, transGen_hasDiagramArrow_iff_nonempty_path,
    not_forall, not_not]

/-- Definition `Amatdefn`: the pseudo-Cartan companion `A` of `B`, with `2` on the diagonal and
`|B i j|` off the diagonal. -/
@[expose] def pseudoCartanCompanion {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    Matrix I I ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 else |B i j|

theorem pseudoCartanCompanion_def {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    pseudoCartanCompanion B = Matrix.of fun i j ↦ if i = j then 2 else |B i j| := rfl

@[simp, grind =]
theorem pseudoCartanCompanion_apply {I : Type*} [DecidableEq I]
    (B : Matrix I I ℤ) (i j : I) :
    pseudoCartanCompanion B i j = if i = j then 2 else |B i j| := rfl

theorem pseudoCartanCompanion_apply_self {I : Type*} [DecidableEq I]
    (B : Matrix I I ℤ) (i : I) :
    pseudoCartanCompanion B i i = 2 := by simp

theorem pseudoCartanCompanion_apply_of_ne {I : Type*} [DecidableEq I]
    (B : Matrix I I ℤ) {i j : I} (hij : i ≠ j) :
    pseudoCartanCompanion B i j = |B i j| := by simp [hij]

/-- For a skew-symmetric matrix `B`, `pseudoCartanCompanion B` is symmetric. -/
theorem IsSkewSymmetric.isSymm_pseudoCartanCompanion {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} (hB : IsSkewSymmetric B) :
    (pseudoCartanCompanion B).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, ne_comm.mp hij, hB.apply_symm i j, abs_neg]

/-- Relation to `TauCeti.cartanCounterpart`: `pseudoCartanCompanion B` equals `2` on the diagonal
and `-cartanCounterpart B i j` off the diagonal. -/
theorem pseudoCartanCompanion_eq_neg_cartanCounterpart {I : Type*} [DecidableEq I]
    (B : Matrix I I ℤ) {i j : I} (hij : i ≠ j) :
    pseudoCartanCompanion B i j = -cartanCounterpart B i j := by
  simp [hij]

/-- Definition `Adef`: the conjugation matrix `D^{(k, l)}` on `Fin 3` with `A k l` at `(k, l)`,
`-1` at `(l, l)`, `1` on the remaining diagonal entries, and `0` elsewhere. -/
@[expose] def dMatrix (A : Matrix (Fin 3) (Fin 3) ℤ) (k l : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r s ↦
    if r = k ∧ s = l then A k l
    else if r = l ∧ s = l then -1
    else if r = s then 1
    else 0

theorem dMatrix_def (A : Matrix (Fin 3) (Fin 3) ℤ) (k l : Fin 3) :
    dMatrix A k l = Matrix.of fun r s ↦
      if r = k ∧ s = l then A k l
      else if r = l ∧ s = l then -1
      else if r = s then 1
      else 0 := rfl

@[simp, grind =]
theorem dMatrix_apply (A : Matrix (Fin 3) (Fin 3) ℤ) (k l r s : Fin 3) :
    dMatrix A k l r s =
      if r = k ∧ s = l then A k l
      else if r = l ∧ s = l then -1
      else if r = s then 1
      else 0 := rfl

/-- When `l ≠ k`, `dMatrix A k l` decomposes as `J_l + A k l • E^{k l}`. -/
theorem dMatrix_eq_diagSignFlip_add_singleEntryMat (A : Matrix (Fin 3) (Fin 3) ℤ)
    {k l : Fin 3} (hlk : l ≠ k) :
    dMatrix A k l = diagSignFlip l + A k l • singleEntryMat k l := by
  ext r s
  rw [dMatrix_apply, Matrix.add_apply, diagSignFlip_apply, Matrix.smul_apply, smul_eq_mul,
    singleEntryMat_apply]
  fin_cases k <;> fin_cases l <;> fin_cases r <;> fin_cases s <;>
    simp_all

/-- Entrywise formula for `(dMatrix A k l)ᵀ * A * dMatrix A k l` when `A` is symmetric with
diagonal `2` and `l ≠ k`. -/
theorem dMatrix_conjugate_apply {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hAsym : A.IsSymm) (hAdiag : ∀ i : Fin 3, A i i = 2)
    {k l : Fin 3} (hlk : l ≠ k) (i j : Fin 3) :
    ((dMatrix A k l)ᵀ * A * dMatrix A k l) i j =
      if i = j then 2 else if i = k ∨ j = k then A i j else A i k * A k j - A i j := by
  have h10 := hAsym.apply 1 0
  have h20 := hAsym.apply 2 0
  have h21 := hAsym.apply 2 1
  have h00 := hAdiag 0
  have h11 := hAdiag 1
  have h22 := hAdiag 2
  fin_cases k <;> fin_cases l <;> try exact absurd rfl hlk
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, dMatrix_apply, Fin.sum_univ_three, h10, h20, h21, h00, h11, h22] <;>
      ring

/-- Definition `Adef` well-definedness: `(dMatrix A k l₁)ᵀ * A * dMatrix A k l₁` is independent of
the choice of `l₁, l₂ ∈ {0, 1, 2} \ {k}`. -/
theorem dMatrix_conjugate_indep {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hAsym : A.IsSymm) (hAdiag : ∀ i : Fin 3, A i i = 2)
    {k l₁ l₂ : Fin 3} (hl₁ : l₁ ≠ k) (hl₂ : l₂ ≠ k) :
    (dMatrix A k l₁)ᵀ * A * dMatrix A k l₁ = (dMatrix A k l₂)ᵀ * A * dMatrix A k l₂ := by
  ext i j
  rw [dMatrix_conjugate_apply hAsym hAdiag hl₁, dMatrix_conjugate_apply hAsym hAdiag hl₂]

/-- Single-step $A$-mutation $\mu_k(A)$ on `Fin 3`, computed via the canonical neighbor `k + 1`. -/
@[expose] def aMatrixStep (A : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  (dMatrix A k (k + 1))ᵀ * A * dMatrix A k (k + 1)

theorem aMatrixStep_def (A : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3) :
    aMatrixStep A k = (dMatrix A k (k + 1))ᵀ * A * dMatrix A k (k + 1) := rfl

private theorem fin3_add_one_ne (k : Fin 3) : k + 1 ≠ k := by fin_cases k <;> decide

/-- For symmetric `A` with diagonal `2`, `aMatrixStep A k` equals `(D^{(k, l)})ᵀ * A * D^{(k, l)}`
for every `l ≠ k` (Definition `Adef`). -/
theorem aMatrixStep_eq_dMatrix_conjugate {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hAsym : A.IsSymm) (hAdiag : ∀ i : Fin 3, A i i = 2) {k l : Fin 3} (hlk : l ≠ k) :
    aMatrixStep A k = (dMatrix A k l)ᵀ * A * dMatrix A k l :=
  dMatrix_conjugate_indep hAsym hAdiag (fin3_add_one_ne k) hlk

/-- Entrywise formula for `aMatrixStep A k` when `A` is symmetric with diagonal `2`. -/
theorem aMatrixStep_apply {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hAsym : A.IsSymm) (hAdiag : ∀ i : Fin 3, A i i = 2) (k i j : Fin 3) :
    aMatrixStep A k i j =
      if i = j then 2 else if i = k ∨ j = k then A i j else A i k * A k j - A i j :=
  dMatrix_conjugate_apply hAsym hAdiag (fin3_add_one_ne k) i j

/-- `aMatrixStep` preserves symmetry when `A` is symmetric with diagonal `2`. -/
theorem isSymm_aMatrixStep {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hAsym : A.IsSymm) (hAdiag : ∀ i : Fin 3, A i i = 2) (k : Fin 3) :
    (aMatrixStep A k).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  rw [aMatrixStep_apply hAsym hAdiag, aMatrixStep_apply hAsym hAdiag]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik; simp [hjk, Ne.symm hjk, hAsym.apply]
    · subst hjk; simp [hik, Ne.symm hik, hAsym.apply]
    · have hnk : ¬ (i = k ∨ j = k) := by tauto
      have hnk' : ¬ (j = k ∨ i = k) := by tauto
      simp only [hij, Ne.symm hij, hnk, hnk', ↓reduceIte]
      rw [hAsym.apply k j, hAsym.apply k i, hAsym.apply i j]
      ring

/-- `aMatrixStep` preserves diagonal `2` when `A` is symmetric with diagonal `2`. -/
theorem aMatrixStep_diag {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hAsym : A.IsSymm) (hAdiag : ∀ i : Fin 3, A i i = 2) (k i : Fin 3) :
    aMatrixStep A k i i = 2 := by
  rw [aMatrixStep_apply hAsym hAdiag]
  simp

/-- `aMatrixStep` is involutive on symmetric `3 × 3` matrices with diagonal `2`. -/
@[simp]
theorem aMatrixStep_aMatrixStep {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hAsym : A.IsSymm) (hAdiag : ∀ i : Fin 3, A i i = 2) (k : Fin 3) :
    aMatrixStep (aMatrixStep A k) k = A := by
  have hAsym' := isSymm_aMatrixStep hAsym hAdiag k
  have hAdiag' := aMatrixStep_diag hAsym hAdiag k
  ext i j
  rw [aMatrixStep_apply hAsym' hAdiag']
  by_cases hij : i = j
  · subst hij; simp [hAdiag i]
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik; simp [aMatrixStep_apply hAsym hAdiag, hjk, Ne.symm hjk]
    · subst hjk; simp [aMatrixStep_apply hAsym hAdiag, hik]
    · have hjk' : k ≠ j := Ne.symm hjk
      simp [aMatrixStep_apply hAsym hAdiag, hij, hik, hjk, hjk']

/-- Word-iterated $A$-matrix `A^{\mathbf{w}}` starting from `pseudoCartanCompanion B₀`
(Definition `Adef`). -/
@[expose] def aMatrixAtWord (B₀ : Matrix (Fin 3) (Fin 3) ℤ) (w : List (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  w.foldl aMatrixStep (pseudoCartanCompanion B₀)

theorem aMatrixAtWord_def (B₀ : Matrix (Fin 3) (Fin 3) ℤ) (w : List (Fin 3)) :
    aMatrixAtWord B₀ w = w.foldl aMatrixStep (pseudoCartanCompanion B₀) := rfl

@[simp, grind =]
theorem aMatrixAtWord_nil (B₀ : Matrix (Fin 3) (Fin 3) ℤ) :
    aMatrixAtWord B₀ [] = pseudoCartanCompanion B₀ := rfl

@[simp, grind =]
theorem aMatrixAtWord_singleton (B₀ : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3) :
    aMatrixAtWord B₀ [k] = aMatrixStep (pseudoCartanCompanion B₀) k := rfl

@[grind =]
theorem aMatrixAtWord_append (B₀ : Matrix (Fin 3) (Fin 3) ℤ) (w₁ w₂ : List (Fin 3)) :
    aMatrixAtWord B₀ (w₁ ++ w₂) = w₂.foldl aMatrixStep (aMatrixAtWord B₀ w₁) :=
  List.foldl_append

@[simp, grind =]
theorem aMatrixAtWord_append_singleton (B₀ : Matrix (Fin 3) (Fin 3) ℤ) (w : List (Fin 3))
    (k : Fin 3) :
    aMatrixAtWord B₀ (w ++ [k]) = aMatrixStep (aMatrixAtWord B₀ w) k := by
  rw [aMatrixAtWord_append, List.foldl_cons, List.foldl_nil]

/-- For skew-symmetric `B₀`, `aMatrixAtWord B₀ w` is symmetric and has diagonal `2`. -/
theorem IsSkewSymmetric.isSymm_and_diag_aMatrixAtWord {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (w : List (Fin 3)) :
    (aMatrixAtWord B₀ w).IsSymm ∧ ∀ i : Fin 3, aMatrixAtWord B₀ w i i = 2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨hB₀.isSymm_pseudoCartanCompanion, fun i ↦ by simp⟩
  | append_singleton u k ih =>
    rw [aMatrixAtWord_append_singleton]
    exact ⟨isSymm_aMatrixStep ih.1 ih.2 k, aMatrixStep_diag ih.1 ih.2 k⟩

theorem IsSkewSymmetric.isSymm_aMatrixAtWord {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (w : List (Fin 3)) :
    (aMatrixAtWord B₀ w).IsSymm :=
  (hB₀.isSymm_and_diag_aMatrixAtWord w).1

theorem IsSkewSymmetric.aMatrixAtWord_diag {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (w : List (Fin 3)) (i : Fin 3) :
    aMatrixAtWord B₀ w i i = 2 :=
  (hB₀.isSymm_and_diag_aMatrixAtWord w).2 i

/-- For skew-symmetric `B₀`, mutating `aMatrixAtWord B₀ w` twice at `k` recovers
`aMatrixAtWord B₀ w`. -/
theorem IsSkewSymmetric.aMatrixAtWord_append_pair_same {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (w : List (Fin 3)) (k : Fin 3) :
    aMatrixAtWord B₀ (w ++ [k, k]) = aMatrixAtWord B₀ w := by
  have hpair : w ++ [k, k] = (w ++ [k]) ++ [k] := by simp
  obtain ⟨hS, hD⟩ := hB₀.isSymm_and_diag_aMatrixAtWord w
  rw [hpair, aMatrixAtWord_append_singleton, aMatrixAtWord_append_singleton,
    aMatrixStep_aMatrixStep hS hD]

/-- For skew-symmetric `B₀`, `aMatrixAtWord B₀ (w ++ [k])` equals
`(dMatrix (aMatrixAtWord B₀ w) k l)ᵀ * aMatrixAtWord B₀ w * dMatrix (aMatrixAtWord B₀ w) k l`
for every `l ≠ k`. -/
theorem IsSkewSymmetric.aMatrixAtWord_append_singleton_eq_dMatrix {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (w : List (Fin 3)) {k l : Fin 3} (hlk : l ≠ k) :
    aMatrixAtWord B₀ (w ++ [k]) =
      (dMatrix (aMatrixAtWord B₀ w) k l)ᵀ * aMatrixAtWord B₀ w *
        dMatrix (aMatrixAtWord B₀ w) k l := by
  obtain ⟨hS, hD⟩ := hB₀.isSymm_and_diag_aMatrixAtWord w
  rw [aMatrixAtWord_append_singleton, aMatrixStep_eq_dMatrix_conjugate hS hD hlk]

/-- Corollary `cor-rank3`: the quadratic form
`q(x) = x₀² + x₁² + x₂² + |B₀₁| x₀ x₁ + |B₁₂| x₁ x₂ + |B₂₀| x₂ x₀`. -/
@[expose] def quadForm (B : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : ℤ :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 +
    |B 0 1| * x 0 * x 1 + |B 1 2| * x 1 * x 2 + |B 2 0| * x 2 * x 0

theorem quadForm_def (B : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) :
    quadForm B x =
      (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 +
        |B 0 1| * x 0 * x 1 + |B 1 2| * x 1 * x 2 + |B 2 0| * x 2 * x 0 := rfl

/-- For skew-symmetric `B`, `2 * quadForm B x` equals the bilinear pairing
`x ⬝ᵥ pseudoCartanCompanion B *ᵥ x`. -/
theorem two_mul_quadForm_eq_dotProduct_mulVec {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (x : Fin 3 → ℤ) :
    2 * quadForm B x = x ⬝ᵥ pseudoCartanCompanion B *ᵥ x := by
  have h10 : |B 1 0| = |B 0 1| := by rw [hB.apply_symm 0 1, abs_neg]
  have h21 : |B 2 1| = |B 1 2| := by rw [hB.apply_symm 1 2, abs_neg]
  have h02 : |B 0 2| = |B 2 0| := by rw [hB.apply_symm 2 0, abs_neg]
  rw [quadForm_def, dotProduct, Fin.sum_univ_three]
  simp [mulVec, dotProduct, Fin.sum_univ_three, pseudoCartanCompanion_apply, h10, h21, h02]
  ring

/-- If `(Gᵀ * pseudoCartanCompanion B * G) j j = 2` for skew-symmetric `B`, then the `j`-th column
of `G` satisfies `quadForm B (fun i ↦ G i j) = 1`. -/
theorem quadForm_col_eq_one_of_transpose_mul {B G A' : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (hEq : Gᵀ * pseudoCartanCompanion B * G = A')
    {j : Fin 3} (hdiag : A' j j = 2) :
    quadForm B (fun i ↦ G i j) = 1 := by
  have hmul : 2 * quadForm B (fun i ↦ G i j) = 2 := by
    rw [two_mul_quadForm_eq_dotProduct_mulVec hB]
    have hdiag' := congr_fun (congr_fun hEq j) j
    rw [hdiag] at hdiag'
    rw [← hdiag', Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [transpose_apply, mulVec, dotProduct, Matrix.mul_apply]
  omega

end Rank3Definitions

end Papers.arxiv_2409_00599
