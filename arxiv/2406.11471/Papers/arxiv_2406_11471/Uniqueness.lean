module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas El Hachimi, Khalide Jbilou, Ahmed
   Ratnani, "Non-negative Einstein tensor factorization for unmixing hyperspectral images",
   arXiv:2406.11471 (v1), https://arxiv.org/abs/2406.11471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.11471/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2406_11471.Decompositions
public import Papers.arxiv_2406_11471.NonnegFactorization
public import Papers.arxiv_2406_11471.Preliminaries

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniqueness of Non-Negative Einstein Tensor Factorization

This module formalizes positive monomial matrices (generalized permutation matrices with positive
diagonal scalings), the non-negative matrix inverse characterization, uniqueness and monomial gauge
invariance of exact non-negative Einstein tensor factorizations (ENTF), invertible change-of-basis
matrices between minimal-rank ENTFs, the necessary and sufficient uniqueness criterion, an anchor
subblock sufficient criterion, and explicit order-4 uniqueness and non-uniqueness witnesses under
standard Lean axioms for `arXiv:2406.11471v1`.

## Main declarations

- `Papers.«arxiv-2406.11471».IsPosMonomialMatrix`,
  `Papers.«arxiv-2406.11471».isPosMonomialMatrix_iff_perm_mul_diagonal`,
  `Papers.«arxiv-2406.11471».inv_diagonal_mul_transpose_permMatrix`,
  `Papers.«arxiv-2406.11471».isPosMonomialMatrix_iff_isUnit_and_nonneg_inv`: positive monomial
  matrices `D Pᵀ`, left-permuted form `P D`, closure, explicit inverse, and non-negative inverse
  characterization.
- `Papers.«arxiv-2406.11471».IsUniqueENTF`, `Papers.«arxiv-2406.11471».isExactENTF_of_posMonomial`,
  `Papers.«arxiv-2406.11471».isUniqueENTF_iff_exists_posMonomial`: ENTF uniqueness and monomial
  gauge invariance.
- `Papers.«arxiv-2406.11471».existsUnique_invertible_of_isExactENTF_einsteinRank`,
  `Papers.«arxiv-2406.11471».exists_invertible_of_isExactENTF_einsteinRank`,
  `Papers.«arxiv-2406.11471».isUniqueENTF_iff_forall_isPosMonomialMatrix`,
  `Papers.«arxiv-2406.11471».isUniqueENTF_of_anchor_indices`: minimal-rank change-of-basis theorem,
  necessary and sufficient uniqueness criterion, and separable anchor-index condition.
- `Papers.«arxiv-2406.11471».uniqueWitnessA`, `Papers.«arxiv-2406.11471».nonUniqueWitnessA`,
  `Papers.«arxiv-2406.11471».isUniqueENTF_uniqueWitness`,
  `Papers.«arxiv-2406.11471».isExactENTF_and_not_isUniqueENTF_nonUniqueWitness`: explicit order-4
  intended-domain rank-`2` uniqueness and non-uniqueness witnesses.

## Source correspondence

- Section 3, Definition 3.7 (lines 419–424): `IsUniqueENTF`, `isUniqueENTF_iff_exists_posMonomial`,
  `isExactENTF_of_posMonomial`.
- Section 3, Lemma 3.9 (lines 464–490): `existsUnique_invertible_of_isExactENTF_einsteinRank`,
  `exists_invertible_of_isExactENTF_einsteinRank`.
- Section 3, Theorem 3.10 and proof (lines 492–502): `IsPosMonomialMatrix`,
  `isPosMonomialMatrix_iff_isUnit_and_nonneg_inv`, `isUniqueENTF_iff_forall_isPosMonomialMatrix`,
  `isUniqueENTF_of_anchor_indices`.
-/

@[expose] public section
open scoped Matrix

namespace Papers.arxiv_2406_11471

/-! ### 1. Positive Monomial Matrices and Non-Negative Inverse Characterization -/

section PosMonomialMatrix
variable {r : ℕ}

/-- Entry `(i, j)` of `Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ` equals `d i` if `i = σ j` else `0`. -/
theorem diagonal_mul_transpose_permMatrix_apply (d : Fin r → ℝ) (σ : Equiv.Perm (Fin r))
    (i j : Fin r) :
    (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ) i j = if i = σ j then d i else 0 := by
  rw [Matrix.transpose_permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  have hs : Equiv.symm σ⁻¹ = σ := rfl
  simp [Matrix.diagonal_apply, hs]

/-- Entry `(i, j)` of `σ.permMatrix ℝ * Matrix.diagonal d` equals `d j` if `σ i = j` else `0`. -/
theorem permMatrix_mul_diagonal_apply (σ : Equiv.Perm (Fin r)) (d : Fin r → ℝ) (i j : Fin r) :
    (σ.permMatrix ℝ * Matrix.diagonal d) i j = if σ i = j then d j else 0 := by
  rw [PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-- Right-permuted monomial `D Pᵀ` rewritten in left-permuted form `(σ⁻¹).permMatrix ℝ * diag`. -/
theorem diagonal_mul_transpose_permMatrix_eq_permMatrix_mul_diagonal (d : Fin r → ℝ)
    (σ : Equiv.Perm (Fin r)) :
    Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ = (σ⁻¹).permMatrix ℝ * Matrix.diagonal (d ∘ σ) := by
  ext i j; rw [diagonal_mul_transpose_permMatrix_apply, permMatrix_mul_diagonal_apply]
  have heq : (σ⁻¹ i = j) ↔ (i = σ j) := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  simp only [Function.comp_apply, heq]; split_ifs with h
  · rw [h]
  · rfl

private theorem permMatrix_mul_diagonal_eq_diagonal_mul_transpose_permMatrix
    (σ : Equiv.Perm (Fin r)) (d : Fin r → ℝ) :
    σ.permMatrix ℝ * Matrix.diagonal d = Matrix.diagonal (d ∘ σ) * ((σ⁻¹).permMatrix ℝ)ᵀ := by
  rw [diagonal_mul_transpose_permMatrix_eq_permMatrix_mul_diagonal, inv_inv]; congr 2; ext i; simp

/-- Right inverse identity `(D Pᵀ) (P D⁻¹) = 1` when all diagonal entries of `d` are non-zero. -/
theorem diagonal_mul_transpose_permMatrix_mul_inv_eq_one (σ : Equiv.Perm (Fin r)) {d : Fin r → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ) * (σ.permMatrix ℝ * Matrix.diagonal d⁻¹) = 1 := by
  have hperm : (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hdiag : Matrix.diagonal d * Matrix.diagonal d⁻¹ = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (hd i)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (σ.permMatrix ℝ)ᵀ, hperm, Matrix.one_mul, hdiag]

/-- Left inverse identity `(P D⁻¹) (D Pᵀ) = 1` when all diagonal entries of `d` are non-zero. -/
theorem permMatrix_mul_diagonal_inv_mul_eq_one (σ : Equiv.Perm (Fin r)) {d : Fin r → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    (σ.permMatrix ℝ * Matrix.diagonal d⁻¹) * (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ) = 1 := by
  have hdiag : Matrix.diagonal d⁻¹ * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact inv_mul_cancel₀ (hd i)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal d⁻¹), hdiag, Matrix.one_mul,
    Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Explicit matrix inverse `(D Pᵀ)⁻¹ = P D⁻¹` when every diagonal entry of `d` is positive. -/
theorem inv_diagonal_mul_transpose_permMatrix (σ : Equiv.Perm (Fin r)) {d : Fin r → ℝ}
    (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ)⁻¹ = σ.permMatrix ℝ * Matrix.diagonal d⁻¹ :=
  Matrix.inv_eq_right_inv (diagonal_mul_transpose_permMatrix_mul_inv_eq_one σ fun i ↦ (hd i).ne')

/-- Predicate characterizing `r × r` positive monomial matrices `M = D Pᵀ` with `d > 0`. -/
def IsPosMonomialMatrix (M : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin r)) (d : Fin r → ℝ),
    (∀ i, 0 < d i) ∧ M = Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ

/-- Definitional formula for `IsPosMonomialMatrix`. -/
theorem isPosMonomialMatrix_def (M : Matrix (Fin r) (Fin r) ℝ) :
    IsPosMonomialMatrix M = ∃ (σ : Equiv.Perm (Fin r)) (d : Fin r → ℝ),
      (∀ i, 0 < d i) ∧ M = Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ := rfl

/-- Simplification characterization of `IsPosMonomialMatrix`. -/
@[simp, grind =] theorem isPosMonomialMatrix_iff {M : Matrix (Fin r) (Fin r) ℝ} :
    IsPosMonomialMatrix M ↔ ∃ (σ : Equiv.Perm (Fin r)) (d : Fin r → ℝ),
      (∀ i, 0 < d i) ∧ M = Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ := Iff.rfl

/-- Equivalence between right-permuted form `D Pᵀ` and left-permuted form `P D`. -/
theorem isPosMonomialMatrix_iff_perm_mul_diagonal {M : Matrix (Fin r) (Fin r) ℝ} :
    IsPosMonomialMatrix M ↔ ∃ (σ : Equiv.Perm (Fin r)) (d : Fin r → ℝ),
      (∀ i, 0 < d i) ∧ M = σ.permMatrix ℝ * Matrix.diagonal d := by
  rw [isPosMonomialMatrix_iff]
  exact ⟨fun ⟨σ, d, hd, hM⟩ ↦ ⟨σ⁻¹, d ∘ σ, fun i ↦ hd (σ i),
      hM.trans (diagonal_mul_transpose_permMatrix_eq_permMatrix_mul_diagonal d σ)⟩,
    fun ⟨σ, d, hd, hM⟩ ↦ ⟨σ⁻¹, d ∘ σ, fun i ↦ hd (σ i),
      hM.trans (permMatrix_mul_diagonal_eq_diagonal_mul_transpose_permMatrix σ d)⟩⟩

/-- The `r × r` identity matrix is a positive monomial matrix. -/
theorem isPosMonomialMatrix_one : IsPosMonomialMatrix (1 : Matrix (Fin r) (Fin r) ℝ) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp⟩

/-- The transpose of a positive monomial matrix is a positive monomial matrix. -/
theorem IsPosMonomialMatrix.transpose {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : IsPosMonomialMatrix M) : IsPosMonomialMatrix Mᵀ := by
  rcases isPosMonomialMatrix_iff.mp hM with ⟨σ, d, hd, rfl⟩
  exact isPosMonomialMatrix_iff_perm_mul_diagonal.mpr ⟨σ, d, hd,
    by rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]⟩

/-- Positive monomial matrices are closed under matrix multiplication. -/
theorem IsPosMonomialMatrix.mul {M₁ M₂ : Matrix (Fin r) (Fin r) ℝ}
    (h₁ : IsPosMonomialMatrix M₁) (h₂ : IsPosMonomialMatrix M₂) :
    IsPosMonomialMatrix (M₁ * M₂) := by
  rcases isPosMonomialMatrix_iff_perm_mul_diagonal.mp h₁ with ⟨σ₁, d₁, hd₁, rfl⟩
  rcases isPosMonomialMatrix_iff_perm_mul_diagonal.mp h₂ with ⟨σ₂, d₂, hd₂, rfl⟩
  rw [isPosMonomialMatrix_iff_perm_mul_diagonal]
  refine ⟨σ₂ * σ₁, fun i ↦ d₁ (σ₂⁻¹ i) * d₂ i, fun i ↦ mul_pos (hd₁ (σ₂⁻¹ i)) (hd₂ i), ?_⟩
  have hcomm : Matrix.diagonal d₁ * σ₂.permMatrix ℝ =
      σ₂.permMatrix ℝ * Matrix.diagonal (fun i ↦ d₁ (σ₂⁻¹ i)) := by
    have htr : σ₂.permMatrix ℝ = ((σ₂⁻¹).permMatrix ℝ)ᵀ := by
      rw [Matrix.transpose_permMatrix, inv_inv]
    conv_lhs => rw [htr, diagonal_mul_transpose_permMatrix_eq_permMatrix_mul_diagonal, inv_inv]
    rfl
  calc (σ₁.permMatrix ℝ * Matrix.diagonal d₁) * (σ₂.permMatrix ℝ * Matrix.diagonal d₂)
      = σ₁.permMatrix ℝ * ((Matrix.diagonal d₁ * σ₂.permMatrix ℝ) * Matrix.diagonal d₂) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (σ₁.permMatrix ℝ * σ₂.permMatrix ℝ) *
          (Matrix.diagonal (fun i ↦ d₁ (σ₂⁻¹ i)) * Matrix.diagonal d₂) := by
          rw [hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc (σ₁.permMatrix ℝ)]
    _ = (σ₂ * σ₁).permMatrix ℝ * Matrix.diagonal (fun i ↦ d₁ (σ₂⁻¹ i) * d₂ i) := by
          rw [Matrix.permMatrix_mul, Matrix.diagonal_mul_diagonal]

/-- Every positive monomial matrix is invertible (`IsUnit`). -/
theorem IsPosMonomialMatrix.isUnit {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : IsPosMonomialMatrix M) : IsUnit M := by
  rcases isPosMonomialMatrix_iff.mp hM with ⟨σ, d, hd, rfl⟩
  have hne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  exact ⟨⟨Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ, σ.permMatrix ℝ * Matrix.diagonal d⁻¹,
    diagonal_mul_transpose_permMatrix_mul_inv_eq_one σ hne,
    permMatrix_mul_diagonal_inv_mul_eq_one σ hne⟩, rfl⟩

/-- The nonsingular inverse of a positive monomial matrix is a positive monomial matrix. -/
theorem IsPosMonomialMatrix.inv {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : IsPosMonomialMatrix M) : IsPosMonomialMatrix M⁻¹ := by
  rcases isPosMonomialMatrix_iff.mp hM with ⟨σ, d, hd, rfl⟩
  rw [inv_diagonal_mul_transpose_permMatrix σ hd, isPosMonomialMatrix_iff_perm_mul_diagonal]
  exact ⟨σ, d⁻¹, fun i ↦ inv_pos.mpr (hd i), rfl⟩

/-- Every entry of a positive monomial matrix is non-negative. -/
theorem IsPosMonomialMatrix.entry_nonneg {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : IsPosMonomialMatrix M) (i j : Fin r) : 0 ≤ M i j := by
  rcases isPosMonomialMatrix_iff.mp hM with ⟨σ, d, hd, rfl⟩
  rw [diagonal_mul_transpose_permMatrix_apply]; split_ifs
  · exact (hd i).le
  · exact le_rfl

/-- An `r × r` real matrix `Q` is a positive monomial matrix if and only if `Q` is invertible and
both `Q` and `Q⁻¹` are entrywise non-negative. -/
theorem isPosMonomialMatrix_iff_isUnit_and_nonneg_inv {Q : Matrix (Fin r) (Fin r) ℝ} :
    IsPosMonomialMatrix Q ↔ IsUnit Q ∧ (∀ i j, 0 ≤ Q i j) ∧ (∀ i j, 0 ≤ Q⁻¹ i j) := by
  refine ⟨fun hQ ↦ ⟨hQ.isUnit, hQ.entry_nonneg, hQ.inv.entry_nonneg⟩, fun ⟨hUnit, hQ, hQinv⟩ ↦ ?_⟩
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hUnit
  have hQR : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hRQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  have hex : ∀ j : Fin r, ∃ i : Fin r, Q⁻¹ j i * Q i j ≠ 0 := fun j ↦ by
    by_contra hall; push Not at hall
    have h1 : (Q⁻¹ * Q) j j = 1 := by rw [hRQ, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun i _ ↦ hall i] at h1; exact zero_ne_one h1
  choose f hf using hex
  have hfR : ∀ j : Fin r, Q⁻¹ j (f j) ≠ 0 := fun j h0 ↦ hf j (by rw [h0, zero_mul])
  have hfQ : ∀ j : Fin r, Q (f j) j ≠ 0 := fun j h0 ↦ hf j (by rw [h0, mul_zero])
  have hzero : ∀ (i j : Fin r), i ≠ f j → Q i j = 0 := fun i j hij ↦ by
    have h0 : (Q * Q⁻¹) i (f j) = 0 := by rw [hQR, Matrix.one_apply_ne hij]
    rw [Matrix.mul_apply,
      Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hQ i k) (hQinv k (f j))] at h0
    exact (mul_eq_zero.mp (h0 j (Finset.mem_univ j))).resolve_right (hfR j)
  have hf_inj : Function.Injective f := fun j₁ j₂ hfeq ↦ by
    by_contra hjne
    have h0 : (Q⁻¹ * Q) j₁ j₂ = 0 := by rw [hRQ, Matrix.one_apply_ne hjne]
    rw [Matrix.mul_apply,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hQinv j₁ i) (hQ i j₂)] at h0
    have hprod := h0 (f j₁) (Finset.mem_univ (f j₁)); rw [hfeq] at hprod
    exact hfQ j₂ ((mul_eq_zero.mp hprod).resolve_left (hfeq ▸ hfR j₁))
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ : ∀ j : Fin r, σ j = f j := fun _ ↦ rfl
  let d : Fin r → ℝ := fun i ↦ Q i (σ⁻¹ i)
  have hd_pos : ∀ i : Fin r, 0 < d i := fun i ↦
    lt_of_le_of_ne (hQ i (σ⁻¹ i)) fun h0 ↦ by
      have hfi : f (σ⁻¹ i) = i := by rw [← hσ, Equiv.Perm.inv_def, σ.apply_symm_apply]
      have hQi : Q i (σ⁻¹ i) = 0 := h0.symm
      exact hfQ (σ⁻¹ i) (by rwa [hfi])
  refine isPosMonomialMatrix_iff.mpr ⟨σ, d, hd_pos, ?_⟩
  ext i j; rw [diagonal_mul_transpose_permMatrix_apply]; split_ifs with hij
  · change Q i j = Q i (σ⁻¹ i); rw [hij, Equiv.Perm.inv_def, σ.symm_apply_apply]
  · exact hzero i j (by rwa [← hσ])

end PosMonomialMatrix

/-! ### 2. Uniqueness of Exact ENTF and Monomial Gauge Invariance -/

section UniquenessDef
variable {N M r : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Embedding the `r × r` identity matrix via `matToTensor` yields `einsteinId ![r]`. -/
theorem matToTensor_one (r : ℕ) :
    matToTensor (1 : Matrix (Fin r) (Fin r) ℝ) = einsteinId ![r] :=
  unfoldMat.injective <| by
    rw [unfoldMat_matToTensor, unfoldMat_einsteinId]; ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.one_apply, (singleIdxEquiv r).injective.eq_iff]

/-- Contraction identity `(X ×_{N+1} Qᵀ) *_1 (Y ×_1 Q⁻¹) = X *_1 Y` for any invertible `Q`. -/
theorem einsteinProd_lastModeProd_transpose_firstModeProd_inv
    (X : Tensor (Fin.append I ![r])) (Y : Tensor (Fin.append ![r] J))
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : IsUnit Q) :
    einsteinProd (lastModeProd X Qᵀ) (firstModeProd Y Q⁻¹) = einsteinProd X Y := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [← einsteinProd_matToTensor_eq_lastModeProd_transpose,
    firstModeProd_eq_matToTensor_einsteinProd, einsteinProd_assoc,
    ← einsteinProd_assoc (matToTensor Q) (matToTensor Q⁻¹) Y, einsteinProd_matToTensor,
    Matrix.mul_nonsing_inv Q hdet, matToTensor_one, einsteinId_einsteinProd]

/-- Invertible `Q` preserving factor non-negativity maps an exact `r`-ENTF of `A` to another. -/
theorem isExactENTF_of_isUnit {A : Tensor (Fin.append I J)} {X : Tensor (Fin.append I ![r])}
    {Y : Tensor (Fin.append ![r] J)} (hXY : IsExactENTF A X Y) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : IsUnit Q) (hXQ : 0 ≤ lastModeProd X Qᵀ) (hYQ : 0 ≤ firstModeProd Y Q⁻¹) :
    IsExactENTF A (lastModeProd X Qᵀ) (firstModeProd Y Q⁻¹) :=
  ⟨hXQ, hYQ, hXY.eq_einsteinProd.trans
    (einsteinProd_lastModeProd_transpose_firstModeProd_inv X Y hQ).symm⟩

/-- Monomial gauge invariance for positive monomial matrices `Q`. -/
theorem isExactENTF_of_isPosMonomialMatrix {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)}
    (hXY : IsExactENTF A X Y) {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : IsPosMonomialMatrix Q) :
    IsExactENTF A (lastModeProd X Qᵀ) (firstModeProd Y Q⁻¹) :=
  isExactENTF_of_isUnit hXY hQ.isUnit
    (lastModeProd_nonneg hXY.nonneg_left fun i j ↦ hQ.entry_nonneg j i)
    (firstModeProd_nonneg hXY.nonneg_right hQ.inv.entry_nonneg)

/-- Monomial gauge invariance under explicit permutation `σ` and positive diagonal scaling `d`. -/
theorem isExactENTF_of_posMonomial {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)}
    (hXY : IsExactENTF A X Y) (σ : Equiv.Perm (Fin r)) {d : Fin r → ℝ} (hd : ∀ i, 0 < d i) :
    IsExactENTF A (lastModeProd X (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ)ᵀ)
      (firstModeProd Y (σ.permMatrix ℝ * Matrix.diagonal d⁻¹)) := by
  rw [← inv_diagonal_mul_transpose_permMatrix σ hd]
  exact isExactENTF_of_isPosMonomialMatrix hXY ⟨σ, d, hd, rfl⟩

/-- Uniqueness of an exact size-`r` ENTF `(X, Y)` of `A` up to permutation `σ` and positive
diagonal scaling `d`: `X' = X ×_{N+1} (D Pᵀ)ᵀ` and `Y' = Y ×_1 (P D⁻¹)`. -/
def IsUniqueENTF (A : Tensor (Fin.append I J)) (X : Tensor (Fin.append I ![r]))
    (Y : Tensor (Fin.append ![r] J)) : Prop :=
  IsExactENTF A X Y ∧
    ∀ (X' : Tensor (Fin.append I ![r])) (Y' : Tensor (Fin.append ![r] J)), IsExactENTF A X' Y' →
      ∃ (σ : Equiv.Perm (Fin r)) (d : Fin r → ℝ), (∀ i, 0 < d i) ∧
        X' = lastModeProd X (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ)ᵀ ∧
        Y' = firstModeProd Y (σ.permMatrix ℝ * Matrix.diagonal d⁻¹)

/-- Definitional formula for `IsUniqueENTF`. -/
theorem isUniqueENTF_def (A : Tensor (Fin.append I J)) (X : Tensor (Fin.append I ![r]))
    (Y : Tensor (Fin.append ![r] J)) :
    IsUniqueENTF A X Y = (IsExactENTF A X Y ∧
      ∀ (X' : Tensor (Fin.append I ![r])) (Y' : Tensor (Fin.append ![r] J)), IsExactENTF A X' Y' →
        ∃ (σ : Equiv.Perm (Fin r)) (d : Fin r → ℝ), (∀ i, 0 < d i) ∧
          X' = lastModeProd X (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ)ᵀ ∧
          Y' = firstModeProd Y (σ.permMatrix ℝ * Matrix.diagonal d⁻¹)) := rfl

/-- Simplification characterization of `IsUniqueENTF`. -/
@[simp, grind =] theorem isUniqueENTF_iff {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} :
    IsUniqueENTF A X Y ↔ IsExactENTF A X Y ∧
      ∀ (X' : Tensor (Fin.append I ![r])) (Y' : Tensor (Fin.append ![r] J)), IsExactENTF A X' Y' →
        ∃ (σ : Equiv.Perm (Fin r)) (d : Fin r → ℝ), (∀ i, 0 < d i) ∧
          X' = lastModeProd X (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ)ᵀ ∧
          Y' = firstModeProd Y (σ.permMatrix ℝ * Matrix.diagonal d⁻¹) := Iff.rfl

/-- Every unique `r`-ENTF of `A` is an exact `r`-ENTF of `A`. -/
theorem IsUniqueENTF.isExactENTF {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)}
    (h : IsUniqueENTF A X Y) : IsExactENTF A X Y := h.1

/-- Equivalence reformulating `IsUniqueENTF` in terms of positive monomial matrices `Q`. -/
theorem isUniqueENTF_iff_exists_posMonomial {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} :
    IsUniqueENTF A X Y ↔ IsExactENTF A X Y ∧
      ∀ (X' : Tensor (Fin.append I ![r])) (Y' : Tensor (Fin.append ![r] J)), IsExactENTF A X' Y' →
        ∃ Q : Matrix (Fin r) (Fin r) ℝ, IsPosMonomialMatrix Q ∧
          X' = lastModeProd X Qᵀ ∧ Y' = firstModeProd Y Q⁻¹ := by
  rw [isUniqueENTF_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun X' Y' ↦ imp_congr_right fun _ ↦
    ⟨fun ⟨σ, d, hd, hX', hY'⟩ ↦ ⟨Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ, ⟨σ, d, hd, rfl⟩, hX',
      by rwa [inv_diagonal_mul_transpose_permMatrix σ hd]⟩,
    fun ⟨_, ⟨σ, d, hd, rfl⟩, hX', hY'⟩ ↦ ⟨σ, d, hd, hX',
      by rwa [inv_diagonal_mul_transpose_permMatrix σ hd] at hY'⟩⟩

/-- Einstein transposition preserves ENTF uniqueness (`A^T = Y^T *_1 X^T`). -/
theorem IsUniqueENTF.einsteinTranspose {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} (h : IsUniqueENTF A X Y) :
    IsUniqueENTF (Papers.arxiv_2406_11471.einsteinTranspose A)
      (Papers.arxiv_2406_11471.einsteinTranspose Y)
      (Papers.arxiv_2406_11471.einsteinTranspose X) := by
  rw [isUniqueENTF_iff_exists_posMonomial] at h ⊢
  refine ⟨h.1.einsteinTranspose, fun U V hUV ↦ ?_⟩
  have hBA : IsExactENTF A (Papers.arxiv_2406_11471.einsteinTranspose V)
      (Papers.arxiv_2406_11471.einsteinTranspose U) := by simpa using hUV.einsteinTranspose
  obtain ⟨Q, hQ, hV, hU⟩ := h.2 _ _ hBA
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hM_inv : ((Q⁻¹)ᵀ)⁻¹ = Qᵀ := Matrix.inv_eq_right_inv
    (by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv Q hdet, Matrix.transpose_one])
  refine ⟨(Q⁻¹)ᵀ, hQ.inv.transpose, ?_, ?_⟩
  · have hU' := congrArg Papers.arxiv_2406_11471.einsteinTranspose hU
    rw [einsteinTranspose_einsteinTranspose, firstModeProd_eq_matToTensor_einsteinProd,
      einsteinTranspose_einsteinProd, einsteinTranspose_matToTensor,
      einsteinProd_matToTensor_eq_lastModeProd_transpose, Matrix.transpose_transpose] at hU'
    simpa only [Matrix.transpose_transpose] using hU'
  · have hV' := congrArg Papers.arxiv_2406_11471.einsteinTranspose hV
    rw [einsteinTranspose_einsteinTranspose, ← einsteinProd_matToTensor_eq_lastModeProd_transpose,
      einsteinTranspose_einsteinProd, einsteinTranspose_matToTensor,
      matToTensor_einsteinProd_eq_firstModeProd] at hV'
    rwa [hM_inv]

end UniquenessDef

/-! ### 3. Minimal-Rank Change of Basis and Uniqueness Criteria -/

section ChangeOfBasisAndCriteria
variable {N M r : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

private theorem einsteinContractRight_einsteinId_single (z : Tensor ![r]) :
    einsteinContractRight (einsteinId ![r]) z = z := by
  rw [einsteinContractRight_eq_mulVec, unfoldMat_einsteinId, Matrix.one_mulVec]

/-- Left cancellation of `lastModeProd X (·)ᵀ` when `einsteinRank X = r`. -/
theorem eq_of_lastModeProd_transpose_eq_of_einsteinRank_eq {s : ℕ}
    {X : Tensor (Fin.append I ![r])} (hrX : einsteinRank X = r)
    {Q₁ Q₂ : Matrix (Fin r) (Fin s) ℝ} (hEq : lastModeProd X Q₁ᵀ = lastModeProd X Q₂ᵀ) :
    Q₁ = Q₂ := by
  have hXL : einsteinProd (leftTensorInv X) X = einsteinId ![r] :=
    leftTensorInv_einsteinProd_of_einsteinRank_eq (by simp [hrX])
  rw [← einsteinProd_matToTensor_eq_lastModeProd_transpose,
    ← einsteinProd_matToTensor_eq_lastModeProd_transpose] at hEq
  have hmul := congrArg (einsteinProd (leftTensorInv X)) hEq
  rw [← einsteinProd_assoc, ← einsteinProd_assoc, hXL,
    einsteinId_einsteinProd, einsteinId_einsteinProd] at hmul
  exact matToTensor.injective hmul

/-- Between any two exact size-`r` ENTFs `(X, Y)` and `(X', Y')` of `A` at minimal rank
`r = einsteinRank A`, there exists a unique invertible `r × r` matrix `Q` satisfying
`X' = X ×_{N+1} Qᵀ ≥ 0` and `Y' = Y ×_1 Q⁻¹ ≥ 0`. -/
theorem existsUnique_invertible_of_isExactENTF_einsteinRank {A : Tensor (Fin.append I J)}
    {X X' : Tensor (Fin.append I ![r])} {Y Y' : Tensor (Fin.append ![r] J)}
    (hXY : IsExactENTF A X Y) (hXY' : IsExactENTF A X' Y') (hr : r = einsteinRank A) :
    ∃! Q : Matrix (Fin r) (Fin r) ℝ, IsUnit Q ∧ X' = lastModeProd X Qᵀ ∧
      0 ≤ lastModeProd X Qᵀ ∧ Y' = firstModeProd Y Q⁻¹ ∧ 0 ≤ firstModeProd Y Q⁻¹ := by
  have hrX : einsteinRank X = r := (einsteinRank_left_eq_of_isExactENTF hXY hr).trans hr.symm
  have hrX' : einsteinRank X' = r := (einsteinRank_left_eq_of_isExactENTF hXY' hr).trans hr.symm
  have hXL : einsteinProd (leftTensorInv X) X = einsteinId ![r] :=
    leftTensorInv_einsteinProd_of_einsteinRank_eq (by simp [hrX])
  have hX'L : einsteinProd (leftTensorInv X') X' = einsteinId ![r] :=
    leftTensorInv_einsteinProd_of_einsteinRank_eq (by simp [hrX'])
  have him : tensorIm X' = tensorIm X :=
    (tensorIm_left_eq_of_isExactENTF hXY' hr).trans (tensorIm_left_eq_of_isExactENTF hXY hr).symm
  let Q : Matrix (Fin r) (Fin r) ℝ := matToTensor.symm (einsteinProd (leftTensorInv X) X')
  let R : Matrix (Fin r) (Fin r) ℝ := matToTensor.symm (einsteinProd (leftTensorInv X') X)
  have hQ_ten : matToTensor Q = einsteinProd (leftTensorInv X) X' :=
    LinearEquiv.apply_symm_apply _ _
  have hR_ten : matToTensor R = einsteinProd (leftTensorInv X') X :=
    LinearEquiv.apply_symm_apply _ _
  have hX'_prod : X' = einsteinProd X (matToTensor Q) := by
    rw [tensor_eq_iff_forall_rightSlice]; intro m
    rcases him ▸ rightSlice_mem_tensorIm X' m with ⟨z, hz⟩
    rw [hQ_ten, rightSlice_einsteinProd, rightSlice_einsteinProd, hz,
      ← einsteinContractRight_einsteinProd (leftTensorInv X) X z, hXL,
      einsteinContractRight_einsteinId_single]
  have hX_prod : X = einsteinProd X' (matToTensor R) := by
    rw [tensor_eq_iff_forall_rightSlice]; intro m
    rcases him.symm ▸ rightSlice_mem_tensorIm X m with ⟨z, hz⟩
    rw [hR_ten, rightSlice_einsteinProd, rightSlice_einsteinProd, hz,
      ← einsteinContractRight_einsteinProd (leftTensorInv X') X' z, hX'L,
      einsteinContractRight_einsteinId_single]
  have hQR : Q * R = 1 := matToTensor.injective <| by
    rw [← einsteinProd_matToTensor, hQ_ten, einsteinProd_assoc, ← hX_prod, hXL, matToTensor_one]
  have hRQ : R * Q = 1 := matToTensor.injective <| by
    rw [← einsteinProd_matToTensor, hR_ten, einsteinProd_assoc, ← hX'_prod, hX'L, matToTensor_one]
  have hQ_unit : IsUnit Q := ⟨⟨Q, R, hQR, hRQ⟩, rfl⟩
  have hQ_inv : Q⁻¹ = R := Matrix.inv_eq_right_inv hQR
  have hX'_mode : X' = lastModeProd X Qᵀ :=
    hX'_prod.trans (einsteinProd_matToTensor_eq_lastModeProd_transpose X Q)
  have hY'_mode : Y' = firstModeProd Y Q⁻¹ := by
    have hprodEq : einsteinProd X (einsteinProd (matToTensor Q) Y') = einsteinProd X Y := by
      rw [← einsteinProd_assoc, ← hX'_prod, ← hXY'.eq_einsteinProd, hXY.eq_einsteinProd]
    have hQY' : einsteinProd (matToTensor Q) Y' = Y := by
      simpa only [← einsteinProd_assoc, hXL, einsteinId_einsteinProd] using
        congrArg (einsteinProd (leftTensorInv X)) hprodEq
    rw [firstModeProd_eq_matToTensor_einsteinProd, ← hQY', ← einsteinProd_assoc,
      einsteinProd_matToTensor, hQ_inv, hRQ, matToTensor_one, einsteinId_einsteinProd]
  refine ⟨Q, ⟨hQ_unit, hX'_mode, hX'_mode ▸ hXY'.nonneg_left,
    hY'_mode, hY'_mode ▸ hXY'.nonneg_right⟩, fun Q₁ ⟨_, hX'₁, _, _, _⟩ ↦
    eq_of_lastModeProd_transpose_eq_of_einsteinRank_eq hrX (hX'₁.symm.trans hX'_mode)⟩

/-- Existential change-of-basis theorem between exact size-`r` ENTFs at `r = einsteinRank A`. -/
theorem exists_invertible_of_isExactENTF_einsteinRank {A : Tensor (Fin.append I J)}
    {X X' : Tensor (Fin.append I ![r])} {Y Y' : Tensor (Fin.append ![r] J)}
    (hXY : IsExactENTF A X Y) (hXY' : IsExactENTF A X' Y') (hr : r = einsteinRank A) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ, IsUnit Q ∧ X' = lastModeProd X Qᵀ ∧
      0 ≤ lastModeProd X Qᵀ ∧ Y' = firstModeProd Y Q⁻¹ ∧ 0 ≤ firstModeProd Y Q⁻¹ :=
  (existsUnique_invertible_of_isExactENTF_einsteinRank hXY hXY' hr).exists

/-- Necessary and sufficient uniqueness criterion for minimal-rank exact ENTF: when
`r = einsteinRank A`, `IsUniqueENTF A X Y` holds if and only if every invertible `Q` satisfying
`X ×_{N+1} Qᵀ ≥ 0` and `Y ×_1 Q⁻¹ ≥ 0` is a positive monomial matrix. -/
theorem isUniqueENTF_iff_forall_isPosMonomialMatrix {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)}
    (hXY : IsExactENTF A X Y) (hr : r = einsteinRank A) :
    IsUniqueENTF A X Y ↔ ∀ Q : Matrix (Fin r) (Fin r) ℝ,
      IsUnit Q → 0 ≤ lastModeProd X Qᵀ → 0 ≤ firstModeProd Y Q⁻¹ → IsPosMonomialMatrix Q := by
  rw [isUniqueENTF_iff_exists_posMonomial]
  have hrX : einsteinRank X = r := (einsteinRank_left_eq_of_isExactENTF hXY hr).trans hr.symm
  refine ⟨fun ⟨_, hUniq⟩ Q hQ hXQ hYQ ↦ ?_, fun hall ↦ ⟨hXY, fun X' Y' hXY' ↦ ?_⟩⟩
  · obtain ⟨Q₀, hQ₀, hX'Eq, _⟩ := hUniq _ _ (isExactENTF_of_isUnit hXY hQ hXQ hYQ)
    exact (eq_of_lastModeProd_transpose_eq_of_einsteinRank_eq hrX hX'Eq) ▸ hQ₀
  · obtain ⟨Q, hQ, hX'Eq, hXQ, hY'Eq, hYQ⟩ :=
      exists_invertible_of_isExactENTF_einsteinRank hXY hXY' hr
    exact ⟨Q, hall Q hQ hXQ hYQ, hX'Eq, hY'Eq⟩

/-- Positive-diagonal anchor slices at `iAnchor` and `jAnchor` force `einsteinRank A = r`. -/
theorem einsteinRank_eq_of_anchor_indices {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} (hXY : IsExactENTF A X Y)
    (iAnchor : Fin r → MultiIdx I) (jAnchor : Fin r → MultiIdx J)
    {cX cY : Fin r → ℝ} (hcX : ∀ a, 0 < cX a) (hcY : ∀ b, 0 < cY b)
    (hX : ∀ a b, X (joinIdx (iAnchor a) ((singleIdxEquiv r).symm b)) = if a = b then cX a else 0)
    (hY : ∀ a b, Y (joinIdx ((singleIdxEquiv r).symm a) (jAnchor b)) = if a = b then cY b else 0) :
    einsteinRank A = r := by
  have hA_anchor : ∀ a b : Fin r,
      A (joinIdx (iAnchor a) (jAnchor b)) = if a = b then cX a * cY b else 0 := fun a b ↦ by
    rw [hXY.eq_einsteinProd, einsteinProd_apply_joinIdx, ← (singleIdxEquiv r).symm.sum_comp]
    simp_rw [hX, hY]; rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]; split_ifs <;> ring
    · intro k _ hka; simp [Ne.symm hka]
    · simp
  let v : Fin r → tensorImSubmodule A := fun b ↦
    ⟨rightSlice A (jAnchor b),
      mem_tensorImSubmodule_iff.mpr (rightSlice_mem_tensorIm A (jAnchor b))⟩
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun g hg a ↦ by
    have hval := congrFun (congrArg Subtype.val hg) (iAnchor a)
    simp only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rightSlice_apply, hA_anchor,
      Pi.zero_apply] at hval
    rw [Finset.sum_eq_single a] at hval
    · simp only [↓reduceIte] at hval
      exact (mul_eq_zero.mp hval).resolve_right (mul_pos (hcX a) (hcY a)).ne'
    · intro b _ hba; simp [Ne.symm hba]
    · simp
  have hge : r ≤ einsteinRank A := by
    simpa [finrank_tensorImSubmodule] using hli.fintype_card_le_finrank
  exact le_antisymm ((einsteinRank_le_einsteinNonnegRank hXY.nonneg).trans
    (einsteinNonnegRank_le_of_isExactENTF hXY)) hge

/-- Positive-diagonal anchor slices also force `einsteinNonnegRank A = r`. -/
theorem einsteinNonnegRank_eq_of_anchor_indices {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} (hXY : IsExactENTF A X Y)
    (iAnchor : Fin r → MultiIdx I) (jAnchor : Fin r → MultiIdx J)
    {cX cY : Fin r → ℝ} (hcX : ∀ a, 0 < cX a) (hcY : ∀ b, 0 < cY b)
    (hX : ∀ a b, X (joinIdx (iAnchor a) ((singleIdxEquiv r).symm b)) = if a = b then cX a else 0)
    (hY : ∀ a b, Y (joinIdx ((singleIdxEquiv r).symm a) (jAnchor b)) = if a = b then cY b else 0) :
    einsteinNonnegRank A = r :=
  le_antisymm (einsteinNonnegRank_le_of_isExactENTF hXY) <|
    calc r = einsteinRank A :=
          (einsteinRank_eq_of_anchor_indices hXY iAnchor jAnchor hcX hcY hX hY).symm
      _ ≤ einsteinNonnegRank A := einsteinRank_le_einsteinNonnegRank hXY.nonneg

/-- Separable / scaled-identity subblock sufficient criterion for ENTF uniqueness. -/
theorem isUniqueENTF_of_anchor_indices {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} (hXY : IsExactENTF A X Y)
    (iAnchor : Fin r → MultiIdx I) (jAnchor : Fin r → MultiIdx J)
    {cX cY : Fin r → ℝ} (hcX : ∀ a, 0 < cX a) (hcY : ∀ b, 0 < cY b)
    (hX : ∀ a b, X (joinIdx (iAnchor a) ((singleIdxEquiv r).symm b)) = if a = b then cX a else 0)
    (hY : ∀ a b, Y (joinIdx ((singleIdxEquiv r).symm a) (jAnchor b)) = if a = b then cY b else 0) :
    IsUniqueENTF A X Y := by
  have hr : r = einsteinRank A :=
    (einsteinRank_eq_of_anchor_indices hXY iAnchor jAnchor hcX hcY hX hY).symm
  rw [isUniqueENTF_iff_forall_isPosMonomialMatrix hXY hr]
  intro Q hUnit hXQ hYQ
  refine isPosMonomialMatrix_iff_isUnit_and_nonneg_inv.mpr ⟨hUnit, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have hval : 0 ≤ lastModeProd X Qᵀ (joinIdx (iAnchor a) ((singleIdxEquiv r).symm b)) :=
      tensor_nonneg_iff.mp hXQ _
    rw [lastModeProd_apply_joinIdx, Equiv.apply_symm_apply] at hval
    simp_rw [hX, Matrix.transpose_apply] at hval; rw [Finset.sum_eq_single a] at hval
    · simp only [↓reduceIte] at hval; exact nonneg_of_mul_nonneg_right hval (hcX a)
    · intro k _ hka; simp [Ne.symm hka]
    · simp
  · have hval : 0 ≤ firstModeProd Y Q⁻¹ (joinIdx ((singleIdxEquiv r).symm a) (jAnchor b)) :=
      tensor_nonneg_iff.mp hYQ _
    rw [firstModeProd_apply_joinIdx, Equiv.apply_symm_apply] at hval
    simp_rw [hY] at hval; rw [Finset.sum_eq_single b] at hval
    · simp only [↓reduceIte] at hval; exact nonneg_of_mul_nonneg_right hval (hcY b)
    · intro k _ hkb; simp [hkb]
    · simp

end ChangeOfBasisAndCriteria

/-! ### 4. Concrete Order-4 Intended-Domain Witnesses and Errata Counterexamples -/

section ConcreteWitnesses

private def idx22 (a b : Fin 2) : MultiIdx ![2, 2] := Fin.cases a (Fin.cases b fun i ↦ i.elim0)
@[simp] private theorem idx22_zero_val (a b : Fin 2) : (idx22 a b 0 : ℕ) = a := rfl
@[simp] private theorem idx22_one_val (a b : Fin 2) : (idx22 a b 1 : ℕ) = b := rfl

/-- Explicit left factor `X` of size `2 × 2 × 2` witnessing a unique rank-`2` ENTF. -/
def uniqueWitnessX : Tensor (Fin.append ![2, 2] ![2]) := fun idx ↦
  let p := splitIdxEquiv ![2, 2] ![2] idx
  if (singleIdxEquiv 2 p.2 : ℕ) = 0 then
    if (p.1 0 : ℕ) = 0 then (if (p.1 1 : ℕ) = 0 then 1 else 0) else 2
  else if (p.1 0 : ℕ) = 0 then (if (p.1 1 : ℕ) = 0 then 0 else 1) else 3

/-- Definitional formula for `uniqueWitnessX`. -/
theorem uniqueWitnessX_def (idx : MultiIdx (Fin.append ![2, 2] ![2])) :
    uniqueWitnessX idx = let p := splitIdxEquiv ![2, 2] ![2] idx
      if (singleIdxEquiv 2 p.2 : ℕ) = 0 then
        if (p.1 0 : ℕ) = 0 then (if (p.1 1 : ℕ) = 0 then 1 else 0) else 2
      else if (p.1 0 : ℕ) = 0 then (if (p.1 1 : ℕ) = 0 then 0 else 1) else 3 := rfl

/-- Explicit right factor `Y` of size `2 × 2 × 2` witnessing a unique rank-`2` ENTF. -/
def uniqueWitnessY : Tensor (Fin.append ![2] ![2, 2]) := fun idx ↦
  let p := splitIdxEquiv ![2] ![2, 2] idx
  if (singleIdxEquiv 2 p.1 : ℕ) = 0 then
    if (p.2 0 : ℕ) = 0 then (if (p.2 1 : ℕ) = 0 then 1 else 0) else 2
  else if (p.2 0 : ℕ) = 0 then (if (p.2 1 : ℕ) = 0 then 0 else 1) else 5

/-- Definitional formula for `uniqueWitnessY`. -/
theorem uniqueWitnessY_def (idx : MultiIdx (Fin.append ![2] ![2, 2])) :
    uniqueWitnessY idx = let p := splitIdxEquiv ![2] ![2, 2] idx
      if (singleIdxEquiv 2 p.1 : ℕ) = 0 then
        if (p.2 0 : ℕ) = 0 then (if (p.2 1 : ℕ) = 0 then 1 else 0) else 2
      else if (p.2 0 : ℕ) = 0 then (if (p.2 1 : ℕ) = 0 then 0 else 1) else 5 := rfl

/-- Explicit order-4 non-negative tensor of shape `2 × 2 × 2 × 2` and rank `2` admitting a unique
exact `2`-ENTF `(uniqueWitnessX, uniqueWitnessY)`. -/
def uniqueWitnessA : Tensor (Fin.append ![2, 2] ![2, 2]) := fun idx ↦
  let p := splitIdxEquiv ![2, 2] ![2, 2] idx
  (if (p.1 0 : ℕ) = 0 then (if (p.1 1 : ℕ) = 0 then 1 else 0) else 2) *
    (if (p.2 0 : ℕ) = 0 then (if (p.2 1 : ℕ) = 0 then 1 else 0) else 2) +
  (if (p.1 0 : ℕ) = 0 then (if (p.1 1 : ℕ) = 0 then 0 else 1) else 3) *
    (if (p.2 0 : ℕ) = 0 then (if (p.2 1 : ℕ) = 0 then 0 else 1) else 5)

/-- Definitional formula for `uniqueWitnessA`. -/
theorem uniqueWitnessA_def (idx : MultiIdx (Fin.append ![2, 2] ![2, 2])) :
    uniqueWitnessA idx = let p := splitIdxEquiv ![2, 2] ![2, 2] idx
      (if (p.1 0 : ℕ) = 0 then (if (p.1 1 : ℕ) = 0 then 1 else 0) else 2) *
        (if (p.2 0 : ℕ) = 0 then (if (p.2 1 : ℕ) = 0 then 1 else 0) else 2) +
      (if (p.1 0 : ℕ) = 0 then (if (p.1 1 : ℕ) = 0 then 0 else 1) else 3) *
        (if (p.2 0 : ℕ) = 0 then (if (p.2 1 : ℕ) = 0 then 0 else 1) else 5) := rfl

/-- Explicit strictly positive off-diagonal entry of `uniqueWitnessA` (`¬ IsModeDiagonalTensor`). -/
theorem uniqueWitnessA_nondiag_pos :
    (∃ i j : MultiIdx ![2, 2], i ≠ j ∧ uniqueWitnessA (joinIdx i j) = 19) ∧
      ¬ IsModeDiagonalTensor uniqueWitnessA := by
  have hne : idx22 1 0 ≠ idx22 1 1 := fun heq ↦ by simpa using congrArg Fin.val (congrFun heq 1)
  have hval : uniqueWitnessA (joinIdx (idx22 1 0) (idx22 1 1)) = 19 := by
    rw [uniqueWitnessA_def]; dsimp only; rw [splitIdxEquiv_joinIdx]; norm_num
  exact ⟨⟨idx22 1 0, idx22 1 1, hne, hval⟩, fun hdiag ↦ by
    have h0 := isModeDiagonalTensor_self_iff.mp hdiag (idx22 1 0) (idx22 1 1) hne; linarith⟩

/-- `(uniqueWitnessX, uniqueWitnessY)` is an exact `2`-ENTF of `uniqueWitnessA`. -/
theorem isExactENTF_uniqueWitness :
    IsExactENTF uniqueWitnessA uniqueWitnessX uniqueWitnessY := by
  rw [isExactENTF_iff]; refine ⟨?_, ?_, tensor_ext_joinIdx fun i j ↦ ?_⟩
  · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro i m
    rw [uniqueWitnessX_def]; dsimp only; split_ifs <;> norm_num
  · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro m j
    rw [uniqueWitnessY_def]; dsimp only; split_ifs <;> norm_num
  · rw [einsteinProd_apply_joinIdx, ← (singleIdxEquiv 2).symm.sum_comp, Fin.sum_univ_two,
      uniqueWitnessA_def, uniqueWitnessX_def, uniqueWitnessY_def, uniqueWitnessX_def,
      uniqueWitnessY_def]
    dsimp only; simp only [Equiv.apply_symm_apply]; norm_num

/-- `uniqueWitnessA` is entrywise non-negative. -/
theorem uniqueWitnessA_nonneg : 0 ≤ uniqueWitnessA := isExactENTF_uniqueWitness.nonneg

private theorem uniqueWitnessX_anchor (a b : Fin 2) :
    uniqueWitnessX (joinIdx (idx22 0 a) ((singleIdxEquiv 2).symm b)) = if a = b then 1 else 0 := by
  rw [uniqueWitnessX_def]; dsimp only; rw [splitIdxEquiv_joinIdx]
  fin_cases a <;> fin_cases b <;> simp

private theorem uniqueWitnessY_anchor (a b : Fin 2) :
    uniqueWitnessY (joinIdx ((singleIdxEquiv 2).symm a) (idx22 0 b)) = if a = b then 1 else 0 := by
  rw [uniqueWitnessY_def]; dsimp only; rw [splitIdxEquiv_joinIdx]
  fin_cases a <;> fin_cases b <;> simp

/-- `uniqueWitnessA` has Einstein rank `2`. -/
theorem einsteinRank_uniqueWitnessA : einsteinRank uniqueWitnessA = 2 :=
  einsteinRank_eq_of_anchor_indices isExactENTF_uniqueWitness (idx22 0) (idx22 0)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) uniqueWitnessX_anchor uniqueWitnessY_anchor

/-- `uniqueWitnessA` has Einstein non-negative rank `2`. -/
theorem einsteinNonnegRank_uniqueWitnessA : einsteinNonnegRank uniqueWitnessA = 2 :=
  einsteinNonnegRank_eq_of_anchor_indices isExactENTF_uniqueWitness (idx22 0) (idx22 0)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) uniqueWitnessX_anchor uniqueWitnessY_anchor

/-- `(uniqueWitnessX, uniqueWitnessY)` is a unique `2`-ENTF of `uniqueWitnessA`. -/
theorem isUniqueENTF_uniqueWitness : IsUniqueENTF uniqueWitnessA uniqueWitnessX uniqueWitnessY :=
  isUniqueENTF_of_anchor_indices isExactENTF_uniqueWitness (idx22 0) (idx22 0)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) uniqueWitnessX_anchor uniqueWitnessY_anchor

/-- Explicit strictly positive left factor `X` of size `2 × 2 × 2` for a non-unique rank-`2`
ENTF. -/
def nonUniqueWitnessX : Tensor (Fin.append ![2, 2] ![2]) := fun idx ↦
  let p := splitIdxEquiv ![2, 2] ![2] idx
  if (singleIdxEquiv 2 p.2 : ℕ) = 0 then if (p.1 0 : ℕ) = 0 ∧ (p.1 1 : ℕ) = 0 then 2 else 1
  else if (p.1 0 : ℕ) = 0 ∧ (p.1 1 : ℕ) = 1 then 2 else 1

/-- Definitional formula for `nonUniqueWitnessX`. -/
theorem nonUniqueWitnessX_def (idx : MultiIdx (Fin.append ![2, 2] ![2])) :
    nonUniqueWitnessX idx = let p := splitIdxEquiv ![2, 2] ![2] idx
      if (singleIdxEquiv 2 p.2 : ℕ) = 0 then if (p.1 0 : ℕ) = 0 ∧ (p.1 1 : ℕ) = 0 then 2 else 1
      else if (p.1 0 : ℕ) = 0 ∧ (p.1 1 : ℕ) = 1 then 2 else 1 := rfl

/-- Explicit strictly positive right factor `Y` of size `2 × 2 × 2` for a non-unique rank-`2`
ENTF. -/
def nonUniqueWitnessY : Tensor (Fin.append ![2] ![2, 2]) := fun idx ↦
  let p := splitIdxEquiv ![2] ![2, 2] idx
  if (singleIdxEquiv 2 p.1 : ℕ) = 0 then if (p.2 0 : ℕ) = 0 ∧ (p.2 1 : ℕ) = 0 then 2 else 1
  else if (p.2 0 : ℕ) = 0 ∧ (p.2 1 : ℕ) = 1 then 2 else 1

/-- Definitional formula for `nonUniqueWitnessY`. -/
theorem nonUniqueWitnessY_def (idx : MultiIdx (Fin.append ![2] ![2, 2])) :
    nonUniqueWitnessY idx = let p := splitIdxEquiv ![2] ![2, 2] idx
      if (singleIdxEquiv 2 p.1 : ℕ) = 0 then if (p.2 0 : ℕ) = 0 ∧ (p.2 1 : ℕ) = 0 then 2 else 1
      else if (p.2 0 : ℕ) = 0 ∧ (p.2 1 : ℕ) = 1 then 2 else 1 := rfl

/-- Explicit order-4 strictly positive tensor of shape `2 × 2 × 2 × 2` and rank `2` admitting
multiple non-monomial-equivalent exact `2`-ENTFs. -/
def nonUniqueWitnessA : Tensor (Fin.append ![2, 2] ![2, 2]) := fun idx ↦
  let p := splitIdxEquiv ![2, 2] ![2, 2] idx
  (if (p.1 0 : ℕ) = 0 ∧ (p.1 1 : ℕ) = 0 then 2 else 1) *
    (if (p.2 0 : ℕ) = 0 ∧ (p.2 1 : ℕ) = 0 then 2 else 1) +
  (if (p.1 0 : ℕ) = 0 ∧ (p.1 1 : ℕ) = 1 then 2 else 1) *
    (if (p.2 0 : ℕ) = 0 ∧ (p.2 1 : ℕ) = 1 then 2 else 1)

/-- Definitional formula for `nonUniqueWitnessA`. -/
theorem nonUniqueWitnessA_def (idx : MultiIdx (Fin.append ![2, 2] ![2, 2])) :
    nonUniqueWitnessA idx = let p := splitIdxEquiv ![2, 2] ![2, 2] idx
      (if (p.1 0 : ℕ) = 0 ∧ (p.1 1 : ℕ) = 0 then 2 else 1) *
        (if (p.2 0 : ℕ) = 0 ∧ (p.2 1 : ℕ) = 0 then 2 else 1) +
      (if (p.1 0 : ℕ) = 0 ∧ (p.1 1 : ℕ) = 1 then 2 else 1) *
        (if (p.2 0 : ℕ) = 0 ∧ (p.2 1 : ℕ) = 1 then 2 else 1) := rfl

/-- Every entry of `nonUniqueWitnessA` is strictly positive (`2 ≤ nonUniqueWitnessA idx`). -/
theorem nonUniqueWitnessA_pos (idx : MultiIdx (Fin.append ![2, 2] ![2, 2])) :
    0 < nonUniqueWitnessA idx := by
  rw [nonUniqueWitnessA_def]; dsimp only; split_ifs <;> norm_num

/-- `(nonUniqueWitnessX, nonUniqueWitnessY)` is an exact `2`-ENTF of `nonUniqueWitnessA`. -/
theorem isExactENTF_nonUniqueWitness :
    IsExactENTF nonUniqueWitnessA nonUniqueWitnessX nonUniqueWitnessY := by
  rw [isExactENTF_iff]; refine ⟨?_, ?_, tensor_ext_joinIdx fun i j ↦ ?_⟩
  · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro i m
    rw [nonUniqueWitnessX_def]; dsimp only; split_ifs <;> norm_num
  · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro m j
    rw [nonUniqueWitnessY_def]; dsimp only; split_ifs <;> norm_num
  · rw [einsteinProd_apply_joinIdx, ← (singleIdxEquiv 2).symm.sum_comp, Fin.sum_univ_two,
      nonUniqueWitnessA_def, nonUniqueWitnessX_def, nonUniqueWitnessY_def, nonUniqueWitnessX_def,
      nonUniqueWitnessY_def]
    dsimp only; simp only [Equiv.apply_symm_apply]; norm_num

/-- `nonUniqueWitnessA` has Einstein rank `2`. -/
theorem einsteinRank_nonUniqueWitnessA : einsteinRank nonUniqueWitnessA = 2 := by
  have hv (a b : Fin 2) :
      nonUniqueWitnessA (joinIdx (idx22 0 a) (idx22 0 b)) = if a = b then 5 else 4 := by
    rw [nonUniqueWitnessA_def]; dsimp only; rw [splitIdxEquiv_joinIdx]
    fin_cases a <;> fin_cases b <;> norm_num
  let v : Fin 2 → tensorImSubmodule nonUniqueWitnessA := fun b ↦
    ⟨rightSlice nonUniqueWitnessA (idx22 0 b),
      mem_tensorImSubmodule_iff.mpr (rightSlice_mem_tensorIm nonUniqueWitnessA (idx22 0 b))⟩
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    rw [Fin.sum_univ_two] at hg
    have h0 := congrFun (congrArg Subtype.val hg) (idx22 0 0)
    have h1 := congrFun (congrArg Subtype.val hg) (idx22 0 1)
    simp only [v, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, rightSlice_apply, Pi.zero_apply, hv,
      ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero] at h0 h1
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    intro a; fin_cases a <;> [exact hg0; exact hg1]
  have hge : 2 ≤ einsteinRank nonUniqueWitnessA := by
    simpa [finrank_tensorImSubmodule] using hli.fintype_card_le_finrank
  exact le_antisymm ((einsteinRank_le_einsteinNonnegRank isExactENTF_nonUniqueWitness.nonneg).trans
    (einsteinNonnegRank_le_of_isExactENTF isExactENTF_nonUniqueWitness)) hge

/-- `nonUniqueWitnessA` has Einstein non-negative rank `2`. -/
theorem einsteinNonnegRank_nonUniqueWitnessA : einsteinNonnegRank nonUniqueWitnessA = 2 :=
  le_antisymm (einsteinNonnegRank_le_of_isExactENTF isExactENTF_nonUniqueWitness) <|
    einsteinRank_nonUniqueWitnessA.symm.trans_le
      (einsteinRank_le_einsteinNonnegRank isExactENTF_nonUniqueWitness.nonneg)

/-- `(nonUniqueWitnessX, nonUniqueWitnessY)` is not a unique `2`-ENTF of `nonUniqueWitnessA`. -/
theorem not_isUniqueENTF_nonUniqueWitness :
    ¬ IsUniqueENTF nonUniqueWitnessA nonUniqueWitnessX nonUniqueWitnessY := by
  rw [isUniqueENTF_iff_forall_isPosMonomialMatrix isExactENTF_nonUniqueWitness
    einsteinRank_nonUniqueWitnessA.symm]
  intro hall
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, (1 / 3 : ℝ); 0, 1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(1 / 3 : ℝ); 0, 1]
  have hQR : Q * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hRQ : R * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ_inv : Q⁻¹ = R := Matrix.inv_eq_right_inv hQR
  have hXQ : 0 ≤ lastModeProd nonUniqueWitnessX Qᵀ :=
    lastModeProd_nonneg isExactENTF_nonUniqueWitness.nonneg_left fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Q]
  have hYQ : 0 ≤ firstModeProd nonUniqueWitnessY Q⁻¹ := by
    rw [hQ_inv, tensor_nonneg_iff, forall_multiIdx_append]; intro m j
    rw [firstModeProd_apply_joinIdx, Fin.sum_univ_two, nonUniqueWitnessY_def, nonUniqueWitnessY_def]
    dsimp only; simp only [Equiv.apply_symm_apply]
    rcases (show singleIdxEquiv 2 m = 0 ∨ singleIdxEquiv 2 m = 1 by omega) with ha | ha <;>
      rw [ha] <;> simp only [R] <;> split_ifs <;> norm_num
  have hR01 : 0 ≤ R 0 1 := hQ_inv ▸ (isPosMonomialMatrix_iff_isUnit_and_nonneg_inv.mp
    (hall Q ⟨⟨Q, R, hQR, hRQ⟩, rfl⟩ hXQ hYQ)).2.2 0 1
  norm_num [R] at hR01

/-- Combined non-uniqueness witness theorem on `Fin.append ![2, 2] ![2, 2]`. -/
theorem isExactENTF_and_not_isUniqueENTF_nonUniqueWitness :
    IsExactENTF nonUniqueWitnessA nonUniqueWitnessX nonUniqueWitnessY ∧
      ¬ IsUniqueENTF nonUniqueWitnessA nonUniqueWitnessX nonUniqueWitnessY :=
  ⟨isExactENTF_nonUniqueWitness, not_isUniqueENTF_nonUniqueWitness⟩

/-! ### 5. Counterexamples for Un-Transposed Last-Mode Scaling and Unmatched Left Rank -/

/-- Counterexample showing why `lastModeProd X` requires the outer transpose `(D Pᵀ)ᵀ` on `I_2`. -/
theorem exists_isExactENTF_posMonomial_not_untransposed_lastModeProd :
    ∃ (X' Y' : Tensor (Fin.append ![2] ![2])),
      IsUniqueENTF (einsteinId ![2]) (einsteinId ![2]) (einsteinId ![2]) ∧
      IsExactENTF (einsteinId ![2]) X' Y' ∧
      ¬ ∃ (σ : Equiv.Perm (Fin 2)) (d : Fin 2 → ℝ), (∀ i, 0 < d i) ∧
        X' = lastModeProd (einsteinId ![2]) (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ) ∧
        Y' = firstModeProd (einsteinId ![2]) (σ.permMatrix ℝ * Matrix.diagonal d⁻¹) := by
  have hId : IsExactENTF (einsteinId ![2]) (einsteinId ![2]) (einsteinId ![2]) :=
    ⟨einsteinId_nonneg ![2], einsteinId_nonneg ![2], (einsteinId_einsteinProd _).symm⟩
  have hUniq : IsUniqueENTF (einsteinId ![2]) (einsteinId ![2]) (einsteinId ![2]) :=
    isUniqueENTF_of_anchor_indices hId (singleIdxEquiv 2).symm (singleIdxEquiv 2).symm
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
      (fun a b ↦ by simp [(singleIdxEquiv 2).symm.injective.eq_iff])
      (fun a b ↦ by simp [(singleIdxEquiv 2).symm.injective.eq_iff])
  let σ₀ : Equiv.Perm (Fin 2) := Equiv.swap 0 1; let d₀ : Fin 2 → ℝ := ![2, 1]
  have hd₀ : ∀ i : Fin 2, 0 < d₀ i := fun i ↦ by fin_cases i <;> norm_num [d₀]
  let X' := lastModeProd (einsteinId ![2]) (Matrix.diagonal d₀ * (σ₀.permMatrix ℝ)ᵀ)ᵀ
  let Y' := firstModeProd (einsteinId ![2]) (σ₀.permMatrix ℝ * Matrix.diagonal d₀⁻¹)
  refine ⟨X', Y', hUniq, isExactENTF_of_posMonomial hId σ₀ hd₀, fun ⟨σ, d, _, hX', hY'⟩ ↦ ?_⟩
  have hX'_mat : matToTensor.symm X' = Matrix.diagonal d₀ * (σ₀.permMatrix ℝ)ᵀ := by
    dsimp only [X']; rw [← einsteinProd_matToTensor_eq_lastModeProd_transpose,
      einsteinId_einsteinProd, LinearEquiv.symm_apply_apply]
  have hY'_mat : matToTensor.symm Y' = σ₀.permMatrix ℝ * Matrix.diagonal d₀⁻¹ := by
    dsimp only [Y']; rw [firstModeProd_eq_matToTensor_einsteinProd, einsteinProd_einsteinId,
      LinearEquiv.symm_apply_apply]
  have hX_rhs : matToTensor.symm X' = σ.permMatrix ℝ * Matrix.diagonal d := by
    rw [hX', lastModeProd_eq_einsteinProd_matToTensor_transpose, einsteinId_einsteinProd,
      LinearEquiv.symm_apply_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
  have hY_rhs : matToTensor.symm Y' = σ.permMatrix ℝ * Matrix.diagonal d⁻¹ := by
    rw [hY', firstModeProd_eq_matToTensor_einsteinProd, einsteinProd_einsteinId,
      LinearEquiv.symm_apply_apply]
  have hX01 := congrFun (congrFun (hX'_mat.symm.trans hX_rhs) 0) 1
  have hY01 := congrFun (congrFun (hY'_mat.symm.trans hY_rhs) 0) 1
  rw [diagonal_mul_transpose_permMatrix_apply, permMatrix_mul_diagonal_apply] at hX01
  rw [permMatrix_mul_diagonal_apply, permMatrix_mul_diagonal_apply] at hY01
  have hσ0 : σ 0 = 1 := (show σ 0 = 0 ∨ σ 0 = 1 by omega).resolve_left fun h ↦ by
    simp [σ₀, d₀, h] at hX01
  have hd1 : d 1 = 2 := by simpa [σ₀, d₀, hσ0] using hX01.symm
  have hY_val : (1 : ℝ) = (d 1)⁻¹ := by simpa [σ₀, d₀, hσ0] using hY01
  rw [hd1] at hY_val; norm_num at hY_val

/-- Counterexample showing that replacing `r = einsteinRank A` by `r = einsteinRank X` allows two
strictly positive exact `2`-ENTFs `(X, Y)` and `(X', Y')` of a strictly positive tensor `A` with no
invertible change-of-basis matrix `Q`. -/
theorem exists_isExactENTF_einsteinRank_left_eq_not_exists_isUnit_lastModeProd :
    ∃ (A X X' Y Y' : Tensor (Fin.append ![2] ![2])),
      (∀ idx, 0 < A idx) ∧ (∀ idx, 0 < X idx) ∧ (∀ idx, 0 < Y idx) ∧
      (∀ idx, 0 < X' idx) ∧ (∀ idx, 0 < Y' idx) ∧
      IsExactENTF A X Y ∧ IsExactENTF A X' Y' ∧ einsteinRank X = 2 ∧
      ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit Q ∧ (X' = lastModeProd X Qᵀ ∨ X' = lastModeProd X Q) := by
  let M_A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let M_X : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let M_Xinv : Matrix (Fin 2) (Fin 2) ℝ := !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3]
  let M_Y : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 3 : ℝ), 1 / 3; 1 / 3, 1 / 3]
  let M_X' : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]
  have hpos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 < M a b) (idx) :
      0 < matToTensor M idx := by
    rw [← joinIdx_fst_snd idx, matToTensor_apply_joinIdx]; exact hM _ _
  have hA_pos : ∀ a b, 0 < M_A a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [M_A]
  have hX_pos : ∀ a b, 0 < M_X a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [M_X]
  have hY_pos : ∀ a b, 0 < M_Y a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [M_Y]
  have hX'_pos : ∀ a b, 0 < M_X' a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [M_X']
  have hXY : IsExactENTF (matToTensor M_A) (matToTensor M_X) (matToTensor M_Y) :=
    ⟨fun i ↦ (hpos hX_pos i).le, fun i ↦ (hpos hY_pos i).le, by
      rw [einsteinProd_matToTensor]; congr 1; ext a b; fin_cases a <;> fin_cases b <;>
        simp [M_A, M_X, M_Y, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  have hXY' : IsExactENTF (matToTensor M_A) (matToTensor M_X') (matToTensor M_A) :=
    ⟨fun i ↦ (hpos hX'_pos i).le, fun i ↦ (hpos hA_pos i).le, by
      rw [einsteinProd_matToTensor]; congr 1; ext a b; fin_cases a <;> fin_cases b <;>
        simp [M_A, M_X', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  have hdetX : M_X.det ≠ 0 := by norm_num [M_X, Matrix.det_fin_two]
  have hdetX' : M_X'.det = 0 := by norm_num [M_X', Matrix.det_fin_two]
  have hrX : einsteinRank (matToTensor M_X) = 2 := hasLeftTensorInverse_iff_einsteinRank_eq.mp
    ⟨matToTensor M_Xinv, by
      rw [einsteinProd_matToTensor, ← matToTensor_one]; congr 1; ext a b
      fin_cases a <;> fin_cases b <;> simp [M_Xinv, M_X, Matrix.mul_apply, Fin.sum_univ_two]
        <;> norm_num⟩ |>.trans (by simp)
  refine ⟨matToTensor M_A, matToTensor M_X, matToTensor M_X', matToTensor M_Y, matToTensor M_A,
    hpos hA_pos, hpos hX_pos, hpos hY_pos, hpos hX'_pos, hpos hA_pos, hXY, hXY', hrX,
    fun ⟨Q, hQ, hEq⟩ ↦ ?_⟩
  have hdetQ : Q.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
  rcases hEq with hEqT | hEqU
  · rw [← einsteinProd_matToTensor_eq_lastModeProd_transpose, einsteinProd_matToTensor] at hEqT
    have hd := congrArg Matrix.det (matToTensor.injective hEqT)
    rw [hdetX', Matrix.det_mul] at hd; exact mul_ne_zero hdetX hdetQ hd.symm
  · rw [lastModeProd_eq_einsteinProd_matToTensor_transpose, einsteinProd_matToTensor] at hEqU
    have hd := congrArg Matrix.det (matToTensor.injective hEqU)
    rw [hdetX', Matrix.det_mul, Matrix.det_transpose] at hd; exact mul_ne_zero hdetX hdetQ hd.symm

end ConcreteWitnesses
end Papers.arxiv_2406_11471
