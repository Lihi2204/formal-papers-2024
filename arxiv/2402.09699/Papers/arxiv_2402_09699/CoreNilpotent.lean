module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Maharana, J. K. Sahoo, Néstor Thome,
   "G-Drazin inverse combined with inner inverse", arXiv:2402.09699 (v1),
   https://arxiv.org/abs/2402.09699, DOI: https://doi.org/10.1080/03081087.2024.2316786.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CoreEP.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Core–Nilpotent Block Decomposition and Greville's Linear Matrix Equations

This module establishes the similarity-block infrastructure for complex square matrices used in the
block representations of `GD1` and `1GD` generalized inverses under standard Lean axioms:

1. **Conjugation–reindexing ring equivalence**: for an index equivalence `e : r ⊕ s ≃ n` and a
   nonsingular matrix `P : Matrix n n ℂ`, `conjReindexRingEquiv e P hP` is the ring isomorphism
   `Matrix (r ⊕ s) (r ⊕ s) ℂ ≃+* Matrix n n ℂ` mapping `M ↦ P * M.reindex e e * P⁻¹`, transporting
   inner, outer, and reflexive generalized inverses as well as `drazinIndex` and `drazinInverse`.
2. **Block-diagonal core–nilpotent algebra**: power, Drazin inverse, Drazin index, nilpotent
   index-power annihilation, and inner-inverse block characterizations for
   `Matrix.fromBlocks C 0 0 N` with nonsingular core block `C` and nilpotent block `N`.
3. **Core–nilpotent block decomposition and universal existence**: `IsCoreNilpotentBlockDecomp`
   formalizes $A = P \begin{pmatrix} C & 0 \\ 0 & N \end{pmatrix} P^{-1}$ with $P, C$ nonsingular
   and $N$ nilpotent, derives the block formula for $A^D$, proves $N^{\mathrm{ind}(A)} = 0$ and
   $|r| = \mathrm{rank}(A^{\mathrm{ind}(A)})$, and proves universal existence for every
   `A : Matrix n n ℂ` via the Fitting splitting
   $\mathrm{range}(A^{\mathrm{ind}(A)}) \oplus \ker(A^{\mathrm{ind}(A)})$.
4. **Greville's linear matrix equation characterizations**: general parametric solutions of
   `Y * N = 0`, `N * T = 0`, `Z * N = N_inner * N`, `N * Z = N * N_inner`, and `M * W * Q = 0` in
   terms of inner `{1}`-inverses, together with inner-inverse witnesses for the complementary
   idempotent projectors `1 - N_inner * N`, `1 - N * N_inner`, and their negations.

## Main declarations

* `Papers.arxiv_2402_09699.conjReindexRingEquiv`,
  `Papers.arxiv_2402_09699.isInnerInverse_conjReindexRingEquiv_iff`,
  `Papers.arxiv_2402_09699.isOuterInverse_conjReindexRingEquiv_iff`,
  `Papers.arxiv_2402_09699.isReflexiveInverse_conjReindexRingEquiv_iff`,
  `Papers.arxiv_2402_09699.drazinIndex_conjReindexRingEquiv`,
  `Papers.arxiv_2402_09699.drazinInverse_conjReindexRingEquiv`.
* `Papers.arxiv_2402_09699.fromBlocks_diag_pow`,
  `Papers.arxiv_2402_09699.drazinInverse_fromBlocks_core_nilpotent`,
  `Papers.arxiv_2402_09699.drazinIndex_fromBlocks_core_nilpotent`,
  `Papers.arxiv_2402_09699.pow_drazinIndex_nilpotent_eq_zero_of_fromBlocks`,
  `Papers.arxiv_2402_09699.isInnerInverse_fromBlocks_core_iff`.
* `Papers.arxiv_2402_09699.IsCoreNilpotentBlockDecomp`,
  `Papers.arxiv_2402_09699.IsCoreNilpotentBlockDecomp.drazinInverse_eq`,
  `Papers.arxiv_2402_09699.IsCoreNilpotentBlockDecomp.pow_drazinIndex_nilpotent_eq_zero`,
  `Papers.arxiv_2402_09699.IsCoreNilpotentBlockDecomp.card_core_eq_rank`,
  `Papers.arxiv_2402_09699.exists_fin_isCoreNilpotentBlockDecomp`,
  `Papers.arxiv_2402_09699.exists_isCoreNilpotentBlockDecomp`.
* `Papers.arxiv_2402_09699.mul_eq_zero_right_iff_exists_of_isInnerInverse`,
  `Papers.arxiv_2402_09699.mul_eq_zero_left_iff_exists_of_isInnerInverse`,
  `Papers.arxiv_2402_09699.mul_eq_inner_mul_iff_exists_of_isInnerInverse`,
  `Papers.arxiv_2402_09699.mul_eq_mul_inner_iff_exists_of_isInnerInverse`,
  `Papers.arxiv_2402_09699.mul_mul_eq_zero_iff_exists_of_isInnerInverse`,
  `Papers.arxiv_2402_09699.isInnerInverse_one_sub_inner_mul_self`,
  `Papers.arxiv_2402_09699.isInnerInverse_one_sub_mul_inner_self`,
  `Papers.arxiv_2402_09699.isInnerInverse_mul_inner_sub_one_neg`.

## Source correspondence

* `arXiv:2402.09699v1` (`Manuscript_LAMA-2023-0455.tex`):
  - Subsection 2.2 (lines 479–485, equation `(3)`): `conjReindexRingEquiv`,
    `conjReindexRingEquiv_def`, `conjReindexRingEquiv_apply`, `conjReindexRingEquiv_symm_apply`,
    `isInnerInverse_conjReindexRingEquiv_iff`, `isOuterInverse_conjReindexRingEquiv_iff`,
    `isReflexiveInverse_conjReindexRingEquiv_iff`, `drazinIndex_conjReindexRingEquiv`,
    `drazinInverse_conjReindexRingEquiv`, `fromBlocks_diag_pow`,
    `drazinInverse_fromBlocks_core_nilpotent`, `drazinIndex_fromBlocks_core_nilpotent`,
    `pow_drazinIndex_nilpotent_eq_zero_of_fromBlocks`, `isInnerInverse_fromBlocks_core_iff`,
    `IsCoreNilpotentBlockDecomp`, `isCoreNilpotentBlockDecomp_def`,
    `isCoreNilpotentBlockDecomp_iff`, `IsCoreNilpotentBlockDecomp.isUnit_P`,
    `IsCoreNilpotentBlockDecomp.isUnit_C`, `IsCoreNilpotentBlockDecomp.isNilpotent_N`,
    `IsCoreNilpotentBlockDecomp.eq`, `IsCoreNilpotentBlockDecomp.eq_conjReindexRingEquiv`,
    `IsCoreNilpotentBlockDecomp.symm_apply_self`, `IsCoreNilpotentBlockDecomp.pow_eq`,
    `IsCoreNilpotentBlockDecomp.drazinInverse_eq`,
    `IsCoreNilpotentBlockDecomp.pow_drazinIndex_nilpotent_eq_zero`,
    `IsCoreNilpotentBlockDecomp.drazinIndex_eq`,
    `IsCoreNilpotentBlockDecomp.pow_drazinIndex_eq`,
    `IsCoreNilpotentBlockDecomp.card_core_eq_rank`,
    `IsCoreNilpotentBlockDecomp.card_nilpotent_eq_sub_rank`,
    `exists_fin_isCoreNilpotentBlockDecomp`, `exists_isCoreNilpotentBlockDecomp`.
  - Subsection 2.2 (lines 516–519) and Section 3 (lines 685–693), formalizing the cited matrix
    equation solutions of Greville (`[12, Theorem 1, p. 52]`):
    `mul_eq_zero_right_iff_exists_of_isInnerInverse`,
    `mul_eq_zero_left_iff_exists_of_isInnerInverse`,
    `mul_eq_inner_mul_iff_exists_of_isInnerInverse`,
    `mul_eq_mul_inner_iff_exists_of_isInnerInverse`,
    `mul_mul_eq_zero_iff_exists_of_isInnerInverse`,
    `isIdempotentElem_one_sub_inner_mul`, `isIdempotentElem_one_sub_mul_inner`,
    `isInnerInverse_one_sub_inner_mul_self`, `isInnerInverse_one_sub_inner_mul_one`,
    `isInnerInverse_one_sub_mul_inner_self`, `isInnerInverse_one_sub_mul_inner_one`,
    `isInnerInverse_mul_inner_sub_one_neg`, `isInnerInverse_mul_inner_sub_one_neg_one`.
-/

public section

namespace Papers.arxiv_2402_09699

open PaperLib
open scoped Matrix

/-! ### 1. Conjugation–reindexing ring equivalence -/

section ConjReindex

variable {n r s : Type*} [Fintype n] [DecidableEq n] [Fintype r] [Fintype s]

/-- Ring isomorphism `Matrix (r ⊕ s) (r ⊕ s) ℂ ≃+* Matrix n n ℂ` conjugating a reindexed block
matrix `M` by a nonsingular matrix `P : Matrix n n ℂ`, mapping `M ↦ P * M.reindex e e * P⁻¹` with
inverse `Y ↦ (P⁻¹ * Y * P).submatrix e e`. -/
@[expose] noncomputable def conjReindexRingEquiv (e : r ⊕ s ≃ n) (P : Matrix n n ℂ)
    (hP : IsUnit P) : Matrix (r ⊕ s) (r ⊕ s) ℂ ≃+* Matrix n n ℂ where
  toFun M := P * M.reindex e e * P⁻¹
  invFun Y := (P⁻¹ * Y * P).submatrix e e
  left_inv M := by
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hmul : P⁻¹ * (P * M.reindex e e * P⁻¹) * P = M.reindex e e := by
      calc P⁻¹ * (P * M.reindex e e * P⁻¹) * P
          = (P⁻¹ * P) * M.reindex e e * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
        _ = M.reindex e e := by
          rw [Matrix.nonsing_inv_mul P hPdet, Matrix.one_mul, Matrix.mul_one]
    dsimp only
    rw [hmul, Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
      Matrix.submatrix_id_id]
  right_inv Y := by
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hsub : ((P⁻¹ * Y * P).submatrix e e).reindex e e = P⁻¹ * Y * P := by
      rw [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
        Matrix.submatrix_id_id]
    dsimp only
    rw [hsub]
    calc P * (P⁻¹ * Y * P) * P⁻¹
        = (P * P⁻¹) * Y * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [Matrix.mul_nonsing_inv P hPdet, Matrix.one_mul, Matrix.mul_one]
  map_mul' M₁ M₂ := by
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hre : (M₁ * M₂).reindex e e = M₁.reindex e e * M₂.reindex e e := by
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hre]
    calc P * (M₁.reindex e e * M₂.reindex e e) * P⁻¹
        = P * M₁.reindex e e * (P⁻¹ * P) * M₂.reindex e e * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul P hPdet, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (P * M₁.reindex e e * P⁻¹) * (P * M₂.reindex e e * P⁻¹) := by
          simp only [Matrix.mul_assoc]
  map_add' M₁ M₂ := by
    have hre : (M₁ + M₂).reindex e e = M₁.reindex e e + M₂.reindex e e := by
      ext i j
      simp
    rw [hre, Matrix.mul_add, Matrix.add_mul]

/-- Definitional unfolding of the forward map of `conjReindexRingEquiv`. -/
theorem conjReindexRingEquiv_def (e : r ⊕ s ≃ n) (P : Matrix n n ℂ) (hP : IsUnit P) :
    ⇑(conjReindexRingEquiv e P hP) = fun M ↦ P * M.reindex e e * P⁻¹ :=
  rfl

@[simp, grind =]
theorem conjReindexRingEquiv_apply (e : r ⊕ s ≃ n) (P : Matrix n n ℂ) (hP : IsUnit P)
    (M : Matrix (r ⊕ s) (r ⊕ s) ℂ) :
    conjReindexRingEquiv e P hP M = P * M.reindex e e * P⁻¹ :=
  rfl

@[simp, grind =]
theorem conjReindexRingEquiv_symm_apply (e : r ⊕ s ≃ n) (P : Matrix n n ℂ) (hP : IsUnit P)
    (Y : Matrix n n ℂ) :
    (conjReindexRingEquiv e P hP).symm Y = (P⁻¹ * Y * P).submatrix e e :=
  rfl

/-- `conjReindexRingEquiv` preserves and reflects inner `{1}`-inverses. -/
theorem isInnerInverse_conjReindexRingEquiv_iff (e : r ⊕ s ≃ n) (P : Matrix n n ℂ) (hP : IsUnit P)
    {M G : Matrix (r ⊕ s) (r ⊕ s) ℂ} :
    (conjReindexRingEquiv e P hP M).IsInnerInverse (conjReindexRingEquiv e P hP G) ↔
      M.IsInnerInverse G := by
  rw [Matrix.isInnerInverse_iff, Matrix.isInnerInverse_iff, ← map_mul, ← map_mul]
  exact (conjReindexRingEquiv e P hP).injective.eq_iff

/-- `conjReindexRingEquiv` preserves and reflects outer `{2}`-inverses. -/
theorem isOuterInverse_conjReindexRingEquiv_iff (e : r ⊕ s ≃ n) (P : Matrix n n ℂ) (hP : IsUnit P)
    {M G : Matrix (r ⊕ s) (r ⊕ s) ℂ} :
    (conjReindexRingEquiv e P hP M).IsOuterInverse (conjReindexRingEquiv e P hP G) ↔
      M.IsOuterInverse G := by
  rw [Matrix.isOuterInverse_iff, Matrix.isOuterInverse_iff, ← map_mul, ← map_mul]
  exact (conjReindexRingEquiv e P hP).injective.eq_iff

/-- `conjReindexRingEquiv` preserves and reflects reflexive `{1,2}`-inverses. -/
theorem isReflexiveInverse_conjReindexRingEquiv_iff (e : r ⊕ s ≃ n) (P : Matrix n n ℂ)
    (hP : IsUnit P) {M G : Matrix (r ⊕ s) (r ⊕ s) ℂ} :
    (conjReindexRingEquiv e P hP M).IsReflexiveInverse (conjReindexRingEquiv e P hP G) ↔
      M.IsReflexiveInverse G := by
  rw [Matrix.isReflexiveInverse_iff_inner_and_outer,
    Matrix.isReflexiveInverse_iff_inner_and_outer,
    isInnerInverse_conjReindexRingEquiv_iff, isOuterInverse_conjReindexRingEquiv_iff]

end ConjReindex

section ConjReindexDrazin

variable {n r s : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  [Fintype s] [DecidableEq s]

/-- `conjReindexRingEquiv` preserves the Drazin index. -/
theorem drazinIndex_conjReindexRingEquiv (e : r ⊕ s ≃ n) (P : Matrix n n ℂ) (hP : IsUnit P)
    (M : Matrix (r ⊕ s) (r ⊕ s) ℂ) :
    drazinIndex (conjReindexRingEquiv e P hP M) = drazinIndex M :=
  (conjReindexRingEquiv e P hP).drazinIndex_apply M

/-- `conjReindexRingEquiv` commutes with `drazinInverse`. -/
theorem drazinInverse_conjReindexRingEquiv (e : r ⊕ s ≃ n) (P : Matrix n n ℂ) (hP : IsUnit P)
    (M : Matrix (r ⊕ s) (r ⊕ s) ℂ) :
    drazinInverse (conjReindexRingEquiv e P hP M) =
      conjReindexRingEquiv e P hP (drazinInverse M) :=
  ((conjReindexRingEquiv e P hP).map_drazinInverse M).symm

end ConjReindexDrazin

/-! ### 2. Block-diagonal core–nilpotent algebra -/

section BlockDiagCoreNilpotent

variable {r s : Type*} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]

/-- Any natural power of a block-diagonal complex matrix `Matrix.fromBlocks C 0 0 N` is the
block-diagonal matrix of powers `Matrix.fromBlocks (C ^ k) 0 0 (N ^ k)`. -/
@[simp, grind =]
theorem fromBlocks_diag_pow (C : Matrix r r ℂ) (N : Matrix s s ℂ) (k : ℕ) :
    (Matrix.fromBlocks C (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) N) ^ k =
      Matrix.fromBlocks (C ^ k) 0 0 (N ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp [pow_succ]

private lemma isDrazinInverseOf_fromBlocks_core_nilpotent_of_pow_eq_zero {C : Matrix r r ℂ}
    {N : Matrix s s ℂ} {m : ℕ} (hC : IsUnit C) (hm : N ^ m = 0) :
    IsDrazinInverseOf (Matrix.fromBlocks C (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) N)
      (Matrix.fromBlocks C⁻¹ 0 0 0) m := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  rw [isDrazinInverseOf_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv C hCdet, Matrix.nonsing_inv_mul C hCdet]
  · simp [Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul C hCdet]
  · rw [fromBlocks_diag_pow, hm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul C hCdet]

/-- For nonsingular `C : Matrix r r ℂ` and nilpotent `N : Matrix s s ℂ`, the Drazin inverse of the
block-diagonal matrix `Matrix.fromBlocks C 0 0 N` is `Matrix.fromBlocks C⁻¹ 0 0 0`. -/
theorem drazinInverse_fromBlocks_core_nilpotent {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hC : IsUnit C) (hN : IsNilpotent N) :
    drazinInverse (Matrix.fromBlocks C (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) N) =
      Matrix.fromBlocks C⁻¹ 0 0 0 := by
  rcases hN with ⟨m, hm⟩
  exact (isDrazinInverseOf_fromBlocks_core_nilpotent_of_pow_eq_zero hC hm).eq_drazinInverse.symm

/-- For nonsingular `C : Matrix r r ℂ` and nilpotent `N : Matrix s s ℂ`, raising `N` to the Drazin
index of `Matrix.fromBlocks C 0 0 N` yields `0`. -/
theorem pow_drazinIndex_nilpotent_eq_zero_of_fromBlocks {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hC : IsUnit C) (hN : IsNilpotent N) :
    N ^ drazinIndex (Matrix.fromBlocks C (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) N) = 0 := by
  let M : Matrix (r ⊕ s) (r ⊕ s) ℂ := Matrix.fromBlocks C 0 0 N
  let k : ℕ := drazinIndex M
  have habs : drazinInverse M * M ^ (k + 1) = M ^ k :=
    Matrix.drazinInverse_mul_pow_succ_drazinIndex M
  rw [drazinInverse_fromBlocks_core_nilpotent hC hN, fromBlocks_diag_pow, fromBlocks_diag_pow,
    Matrix.fromBlocks_multiply] at habs
  have hblk := (Matrix.fromBlocks_inj.mp habs).2.2.2
  simpa using hblk.symm

/-- For nonsingular `C : Matrix r r ℂ` and nilpotent `N : Matrix s s ℂ`, the Drazin index of
`Matrix.fromBlocks C 0 0 N` equals `drazinIndex N`. -/
theorem drazinIndex_fromBlocks_core_nilpotent {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hC : IsUnit C) (hN : IsNilpotent N) :
    drazinIndex (Matrix.fromBlocks C (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) N) =
      drazinIndex N := by
  refine le_antisymm ?_ ?_
  · have hN0 : N ^ drazinIndex N = 0 := by
      have habs := Matrix.drazinInverse_mul_pow_succ_drazinIndex N
      rwa [drazinInverse_of_isNilpotent hN, zero_mul, eq_comm] at habs
    exact (isDrazinInverseOf_fromBlocks_core_nilpotent_of_pow_eq_zero hC hN0).drazinIndex_le
  · exact (IsDrazinInverseOf.zero_of_pow_eq_zero
      (pow_drazinIndex_nilpotent_eq_zero_of_fromBlocks hC hN)).drazinIndex_le

end BlockDiagCoreNilpotent

section BlockDiagInnerInverse

variable {r s : Type*} [Fintype r] [DecidableEq r] [Fintype s]

/-- Block characterization of inner `{1}`-inverses of `Matrix.fromBlocks C 0 0 N` when `C` is
nonsingular: `Matrix.fromBlocks M₁ M₂ M₃ M₄` is an inner inverse of `Matrix.fromBlocks C 0 0 N` if
and only if `M₁ = C⁻¹`, `M₂ * N = 0`, `N * M₃ = 0`, and `M₄` is an inner inverse of `N`. -/
theorem isInnerInverse_fromBlocks_core_iff {C : Matrix r r ℂ} (hC : IsUnit C) {N : Matrix s s ℂ}
    {M₁ : Matrix r r ℂ} {M₂ : Matrix r s ℂ} {M₃ : Matrix s r ℂ} {M₄ : Matrix s s ℂ} :
    (Matrix.fromBlocks C 0 0 N).IsInnerInverse (Matrix.fromBlocks M₁ M₂ M₃ M₄) ↔
      M₁ = C⁻¹ ∧ M₂ * N = 0 ∧ N * M₃ = 0 ∧ N.IsInnerInverse M₄ := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  rw [Matrix.isInnerInverse_iff, Matrix.isInnerInverse_iff, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.fromBlocks_inj]
  refine ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨?_, ?_, ?_, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨?_, ?_, ?_, h₄⟩⟩
  · calc M₁ = (C⁻¹ * C) * M₁ * (C * C⁻¹) := by
          rw [Matrix.nonsing_inv_mul C hCdet, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul,
            Matrix.mul_one]
      _ = C⁻¹ * (C * M₁ * C) * C⁻¹ := by simp only [Matrix.mul_assoc]
      _ = C⁻¹ * C * C⁻¹ := by rw [h₁]
      _ = C⁻¹ := by rw [Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul]
  · calc M₂ * N = (C⁻¹ * C) * (M₂ * N) := by rw [Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul]
      _ = C⁻¹ * (C * M₂ * N) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h₂, Matrix.mul_zero]
  · calc N * M₃ = (N * M₃) * (C * C⁻¹) := by rw [Matrix.mul_nonsing_inv C hCdet, Matrix.mul_one]
      _ = (N * M₃ * C) * C⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h₃, Matrix.zero_mul]
  · rw [h₁, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul]
  · rw [Matrix.mul_assoc, h₂, Matrix.mul_zero]
  · rw [h₃, Matrix.zero_mul]

end BlockDiagInnerInverse

/-! ### 3. Core–nilpotent block decomposition and universal existence -/

section CoreNilpotentDecomp

variable {n r s : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  [Fintype s] [DecidableEq s]

/-- A matrix `A : Matrix n n ℂ` admits `(e, P, C, N)` as a *core–nilpotent block decomposition*
along `e : r ⊕ s ≃ n` if `P` and `C` are nonsingular, `N` is nilpotent, and
`A = P * (Matrix.fromBlocks C 0 0 N).reindex e e * P⁻¹`. -/
def IsCoreNilpotentBlockDecomp (A : Matrix n n ℂ) (e : r ⊕ s ≃ n) (P : Matrix n n ℂ)
    (C : Matrix r r ℂ) (N : Matrix s s ℂ) : Prop :=
  IsUnit P ∧ IsUnit C ∧ IsNilpotent N ∧ A = P * (Matrix.fromBlocks C 0 0 N).reindex e e * P⁻¹

/-- Definitional unfolding of `IsCoreNilpotentBlockDecomp`. -/
theorem isCoreNilpotentBlockDecomp_def (A : Matrix n n ℂ) (e : r ⊕ s ≃ n) (P : Matrix n n ℂ)
    (C : Matrix r r ℂ) (N : Matrix s s ℂ) :
    IsCoreNilpotentBlockDecomp A e P C N ↔
      IsUnit P ∧ IsUnit C ∧ IsNilpotent N ∧
        A = P * (Matrix.fromBlocks C 0 0 N).reindex e e * P⁻¹ :=
  Iff.rfl

@[simp, grind =]
theorem isCoreNilpotentBlockDecomp_iff {A : Matrix n n ℂ} {e : r ⊕ s ≃ n} {P : Matrix n n ℂ}
    {C : Matrix r r ℂ} {N : Matrix s s ℂ} :
    IsCoreNilpotentBlockDecomp A e P C N ↔
      IsUnit P ∧ IsUnit C ∧ IsNilpotent N ∧
        A = P * (Matrix.fromBlocks C 0 0 N).reindex e e * P⁻¹ :=
  Iff.rfl

/-- Nonsingularity of the similarity factor `P` in `IsCoreNilpotentBlockDecomp`. -/
theorem IsCoreNilpotentBlockDecomp.isUnit_P {A : Matrix n n ℂ} {e : r ⊕ s ≃ n} {P : Matrix n n ℂ}
    {C : Matrix r r ℂ} {N : Matrix s s ℂ} (h : IsCoreNilpotentBlockDecomp A e P C N) :
    IsUnit P :=
  h.1

/-- Nonsingularity of the core block `C` in `IsCoreNilpotentBlockDecomp`. -/
theorem IsCoreNilpotentBlockDecomp.isUnit_C {A : Matrix n n ℂ} {e : r ⊕ s ≃ n} {P : Matrix n n ℂ}
    {C : Matrix r r ℂ} {N : Matrix s s ℂ} (h : IsCoreNilpotentBlockDecomp A e P C N) :
    IsUnit C :=
  h.2.1

/-- Nilpotency of the nilpotent block `N` in `IsCoreNilpotentBlockDecomp`. -/
theorem IsCoreNilpotentBlockDecomp.isNilpotent_N {A : Matrix n n ℂ} {e : r ⊕ s ≃ n}
    {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (h : IsCoreNilpotentBlockDecomp A e P C N) :
    IsNilpotent N :=
  h.2.2.1

/-- Block similarity equation `A = P * (Matrix.fromBlocks C 0 0 N).reindex e e * P⁻¹`. -/
theorem IsCoreNilpotentBlockDecomp.eq {A : Matrix n n ℂ} {e : r ⊕ s ≃ n} {P : Matrix n n ℂ}
    {C : Matrix r r ℂ} {N : Matrix s s ℂ} (h : IsCoreNilpotentBlockDecomp A e P C N) :
    A = P * (Matrix.fromBlocks C 0 0 N).reindex e e * P⁻¹ :=
  h.2.2.2

/-- Expresses `A` as the image of `Matrix.fromBlocks C 0 0 N` under `conjReindexRingEquiv`. -/
theorem IsCoreNilpotentBlockDecomp.eq_conjReindexRingEquiv {A : Matrix n n ℂ} {e : r ⊕ s ≃ n}
    {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (h : IsCoreNilpotentBlockDecomp A e P C N) :
    A = conjReindexRingEquiv e P h.isUnit_P (Matrix.fromBlocks C 0 0 N) :=
  h.eq

/-- Applying `(conjReindexRingEquiv e P h.isUnit_P).symm` to `A` recovers
`Matrix.fromBlocks C 0 0 N`. -/
theorem IsCoreNilpotentBlockDecomp.symm_apply_self {A : Matrix n n ℂ} {e : r ⊕ s ≃ n}
    {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (h : IsCoreNilpotentBlockDecomp A e P C N) :
    (conjReindexRingEquiv e P h.isUnit_P).symm A = Matrix.fromBlocks C 0 0 N :=
  (conjReindexRingEquiv e P h.isUnit_P).toEquiv.symm_apply_eq.mpr h.eq_conjReindexRingEquiv

/-- Block similarity formula for `A ^ k` under `IsCoreNilpotentBlockDecomp`. -/
theorem IsCoreNilpotentBlockDecomp.pow_eq {A : Matrix n n ℂ} {e : r ⊕ s ≃ n} {P : Matrix n n ℂ}
    {C : Matrix r r ℂ} {N : Matrix s s ℂ} (h : IsCoreNilpotentBlockDecomp A e P C N) (k : ℕ) :
    A ^ k = P * (Matrix.fromBlocks (C ^ k) 0 0 (N ^ k)).reindex e e * P⁻¹ := by
  calc A ^ k
      = (conjReindexRingEquiv e P h.isUnit_P (Matrix.fromBlocks C 0 0 N)) ^ k := by
        rw [← h.eq_conjReindexRingEquiv]
    _ = conjReindexRingEquiv e P h.isUnit_P ((Matrix.fromBlocks C 0 0 N) ^ k) :=
        (map_pow (conjReindexRingEquiv e P h.isUnit_P) _ k).symm
    _ = P * (Matrix.fromBlocks (C ^ k) 0 0 (N ^ k)).reindex e e * P⁻¹ := by
        rw [fromBlocks_diag_pow, conjReindexRingEquiv_apply]

/-- For a core–nilpotent block decomposition `(e, P, C, N)` of `A`, the Drazin inverse of `A` is
`P * (Matrix.fromBlocks C⁻¹ 0 0 0).reindex e e * P⁻¹`. -/
theorem IsCoreNilpotentBlockDecomp.drazinInverse_eq {A : Matrix n n ℂ} {e : r ⊕ s ≃ n}
    {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (h : IsCoreNilpotentBlockDecomp A e P C N) :
    drazinInverse A = P * (Matrix.fromBlocks C⁻¹ 0 0 0).reindex e e * P⁻¹ := by
  calc drazinInverse A
      = drazinInverse (conjReindexRingEquiv e P h.isUnit_P (Matrix.fromBlocks C 0 0 N)) := by
        rw [← h.eq_conjReindexRingEquiv]
    _ = conjReindexRingEquiv e P h.isUnit_P
          (drazinInverse (Matrix.fromBlocks C (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) N)) :=
        drazinInverse_conjReindexRingEquiv e P h.isUnit_P _
    _ = P * (Matrix.fromBlocks C⁻¹ 0 0 0).reindex e e * P⁻¹ := by
        rw [drazinInverse_fromBlocks_core_nilpotent h.isUnit_C h.isNilpotent_N,
          conjReindexRingEquiv_apply]

/-- For a core–nilpotent block decomposition `(e, P, C, N)` of `A`, the nilpotent block `N`
satisfies `N ^ drazinIndex A = 0`. -/
theorem IsCoreNilpotentBlockDecomp.pow_drazinIndex_nilpotent_eq_zero {A : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (h : IsCoreNilpotentBlockDecomp A e P C N) :
    N ^ drazinIndex A = 0 := by
  have hidx : drazinIndex A =
      drazinIndex (Matrix.fromBlocks C (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) N) := by
    conv_lhs => rw [h.eq_conjReindexRingEquiv]
    exact drazinIndex_conjReindexRingEquiv e P h.isUnit_P _
  rw [hidx]
  exact pow_drazinIndex_nilpotent_eq_zero_of_fromBlocks h.isUnit_C h.isNilpotent_N

/-- Under `IsCoreNilpotentBlockDecomp`, `drazinIndex A` equals `drazinIndex N`. -/
theorem IsCoreNilpotentBlockDecomp.drazinIndex_eq {A : Matrix n n ℂ} {e : r ⊕ s ≃ n}
    {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (h : IsCoreNilpotentBlockDecomp A e P C N) :
    drazinIndex A = drazinIndex N := by
  calc drazinIndex A
      = drazinIndex (Matrix.fromBlocks C (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) N) := by
        conv_lhs => rw [h.eq_conjReindexRingEquiv]
        exact drazinIndex_conjReindexRingEquiv e P h.isUnit_P _
    _ = drazinIndex N := drazinIndex_fromBlocks_core_nilpotent h.isUnit_C h.isNilpotent_N

/-- At `k = drazinIndex A`, `A ^ drazinIndex A` has vanishing `(2, 2)` block in any core–nilpotent
block decomposition. -/
theorem IsCoreNilpotentBlockDecomp.pow_drazinIndex_eq {A : Matrix n n ℂ} {e : r ⊕ s ≃ n}
    {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (h : IsCoreNilpotentBlockDecomp A e P C N) :
    A ^ drazinIndex A = P * (Matrix.fromBlocks (C ^ drazinIndex A) 0 0 0).reindex e e * P⁻¹ := by
  rw [h.pow_eq (drazinIndex A), h.pow_drazinIndex_nilpotent_eq_zero]

/-- In any core–nilpotent block decomposition `(e, P, C, N)` of `A`, the size `Fintype.card r` of
the nonsingular core block `C` equals `(A ^ drazinIndex A).rank`. -/
theorem IsCoreNilpotentBlockDecomp.card_core_eq_rank {A : Matrix n n ℂ} {e : r ⊕ s ≃ n}
    {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (h : IsCoreNilpotentBlockDecomp A e P C N) :
    Fintype.card r = (A ^ drazinIndex A).rank := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp h.isUnit_P
  have hPinv : IsUnit P⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact Matrix.isUnit_nonsing_inv_det P hPdet
  have hPinvdet : IsUnit (P⁻¹).det := (Matrix.isUnit_iff_isUnit_det P⁻¹).mp hPinv
  have hCk : IsUnit (C ^ drazinIndex A) := h.isUnit_C.pow (drazinIndex A)
  symm
  calc (A ^ drazinIndex A).rank
      = (P * (Matrix.fromBlocks (C ^ drazinIndex A) (0 : Matrix r s ℂ)
            (0 : Matrix s r ℂ) (0 : Matrix s s ℂ)).reindex e e * P⁻¹).rank := by
        rw [← h.pow_drazinIndex_eq]
    _ = ((Matrix.fromBlocks (C ^ drazinIndex A) (0 : Matrix r s ℂ)
            (0 : Matrix s r ℂ) (0 : Matrix s s ℂ)).reindex e e).rank := by
        rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hPinvdet,
          Matrix.rank_mul_eq_right_of_isUnit_det _ _ hPdet]
    _ = (Matrix.fromBlocks (C ^ drazinIndex A) (0 : Matrix r s ℂ)
            (0 : Matrix s r ℂ) (0 : Matrix s s ℂ)).rank := by
        rw [Matrix.reindex_apply, Matrix.rank_submatrix]
    _ = (C ^ drazinIndex A).rank + (0 : Matrix s s ℂ).rank := Matrix.rank_fromBlocks_zero _ _
    _ = Fintype.card r := by rw [Matrix.rank_of_isUnit _ hCk, Matrix.rank_zero, add_zero]

/-- In any core–nilpotent block decomposition `(e, P, C, N)` of `A`, the size `Fintype.card s` of
the nilpotent block `N` equals `Fintype.card n - (A ^ drazinIndex A).rank`. -/
theorem IsCoreNilpotentBlockDecomp.card_nilpotent_eq_sub_rank {A : Matrix n n ℂ} {e : r ⊕ s ≃ n}
    {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (h : IsCoreNilpotentBlockDecomp A e P C N) :
    Fintype.card s = Fintype.card n - (A ^ drazinIndex A).rank := by
  have hsum : Fintype.card r + Fintype.card s = Fintype.card n := by
    rw [← Fintype.card_sum, Fintype.card_congr e]
  have hr := h.card_core_eq_rank
  omega

end CoreNilpotentDecomp

section CoreNilpotentExistence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_end_of_bijective {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : Module.End ℂ M} (hf : Function.Bijective f) : IsUnit f := by
  let e : M ≃ₗ[ℂ] M := LinearEquiv.ofBijective f hf
  exact ⟨⟨f, e.symm.toLinearMap, LinearMap.ext e.right_inv, LinearMap.ext e.left_inv⟩, rfl⟩

private lemma exists_isCoreNilpotentBlockDecomp_of_bases {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (A : Matrix n n ℂ)
    (bU : Module.Basis r ℂ (LinearMap.range (A ^ drazinIndex A).mulVecLin))
    (bV : Module.Basis s ℂ (LinearMap.ker (A ^ drazinIndex A).mulVecLin))
    (e : r ⊕ s ≃ n) :
    ∃ (P : Matrix n n ℂ) (C : Matrix r r ℂ) (N : Matrix s s ℂ),
      IsCoreNilpotentBlockDecomp A e P C N := by
  let k : ℕ := drazinIndex A
  let U : Submodule ℂ (n → ℂ) := LinearMap.range (A ^ k).mulVecLin
  let V : Submodule ℂ (n → ℂ) := LinearMap.ker (A ^ k).mulVecLin
  have hUV : IsCompl U V := Matrix.isCompl_range_pow_drazinIndex_ker_pow_drazinIndex A
  have hU_inv : ∀ x ∈ U, A.mulVecLin x ∈ U := by
    rintro _ ⟨y, rfl⟩
    refine ⟨A *ᵥ y, ?_⟩
    change (A ^ k) *ᵥ (A *ᵥ y) = A *ᵥ ((A ^ k) *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ, ← pow_succ']
  have hV_inv : ∀ x ∈ V, A.mulVecLin x ∈ V := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change (A ^ k) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ', ← Matrix.mulVec_mulVec]
    change A *ᵥ ((A ^ k).mulVecLin x) = 0
    rw [hx, Matrix.mulVec_zero]
  let fU : Module.End ℂ U := A.mulVecLin.restrict hU_inv
  let fV : Module.End ℂ V := A.mulVecLin.restrict hV_inv
  have hfU_inj : Function.Injective fU := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hu0 : A *ᵥ (u : n → ℂ) = 0 := congrArg Subtype.val hu
    have hmemV : (u : n → ℂ) ∈ V := by
      have hkerEq : LinearMap.ker (A ^ (k + 1)).mulVecLin = V :=
        Matrix.ker_pow_eq_of_drazinIndex_le (Nat.le_succ k)
      rw [← hkerEq, LinearMap.mem_ker]
      change (A ^ (k + 1)) *ᵥ (u : n → ℂ) = 0
      rw [pow_succ, ← Matrix.mulVec_mulVec, hu0, Matrix.mulVec_zero]
    have hbot : (u : n → ℂ) ∈ U ⊓ V := ⟨u.2, hmemV⟩
    rw [hUV.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hfU_unit : IsUnit fU :=
    isUnit_end_of_bijective ⟨hfU_inj, LinearMap.injective_iff_surjective.mp hfU_inj⟩
  have hfV_pow : ∀ (m : ℕ) (v : V), (((fV ^ m) v : V) : n → ℂ) = (A ^ m).mulVecLin v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ']
      change A *ᵥ (((fV ^ m) v : V) : n → ℂ) = (A ^ (m + 1)) *ᵥ (v : n → ℂ)
      rw [ih v, pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVecLin_apply]
  have hfV_nil : fV ^ k = 0 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [LinearMap.zero_apply, Submodule.coe_zero, hfV_pow k v]
    exact LinearMap.mem_ker.mp v.2
  let bVec : r ⊕ s → (n → ℂ) :=
    Sum.elim (fun i ↦ (bU i : n → ℂ)) (fun j ↦ (bV j : n → ℂ))
  let P : Matrix n n ℂ := Matrix.of (fun i j ↦ bVec (e.symm j) i)
  let C : Matrix r r ℂ := LinearMap.toMatrix bU bU fU
  let N : Matrix s s ℂ := LinearMap.toMatrix bV bV fV
  have hC_unit : IsUnit C :=
    hfU_unit.map (LinearMap.toMatrixAlgEquiv bU).toMonoidHom
  have hN_nil : IsNilpotent N := by
    refine ⟨k, ?_⟩
    have hpow : N ^ k = LinearMap.toMatrix bV bV (fV ^ k) :=
      (map_pow (LinearMap.toMatrixAlgEquiv bV) fV k).symm
    rw [hpow, hfV_nil, map_zero]
  have hP_inj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    let u : U := ∑ i : r, z (e (Sum.inl i)) • bU i
    let v : V := ∑ j : s, z (e (Sum.inr j)) • bV j
    have huv : (u : n → ℂ) + (v : n → ℂ) = 0 := by
      ext i
      have hzi : (P *ᵥ z) i = 0 := congrFun hz i
      simp only [Matrix.mulVec, dotProduct] at hzi
      have hrew : (∑ j : n, P i j * z j) = ∑ x : r ⊕ s, z (e x) * bVec x i := by
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change bVec (e.symm (e x)) i * z (e x) = z (e x) * bVec x i
        rw [Equiv.symm_apply_apply, mul_comm]
      rw [hrew, Fintype.sum_sum_type] at hzi
      simpa only [u, v, bVec, Sum.elim_inl, Sum.elim_inr, Submodule.coe_sum, Submodule.coe_smul,
        Finset.sum_apply, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] using hzi
    have huV : (u : n → ℂ) ∈ V := by
      have heq : (u : n → ℂ) = -(v : n → ℂ) := eq_neg_of_add_eq_zero_left huv
      rw [heq]
      exact V.neg_mem v.2
    have hubot : (u : n → ℂ) ∈ U ⊓ V := ⟨u.2, huV⟩
    rw [hUV.inf_eq_bot, Submodule.mem_bot] at hubot
    have hu0 : u = 0 := Subtype.ext hubot
    have hv0 : v = 0 := by
      apply Subtype.ext
      simpa only [hubot, zero_add, Submodule.coe_zero] using huv
    have hzL : ∀ i, z (e (Sum.inl i)) = 0 :=
      Fintype.linearIndependent_iff.mp bU.linearIndependent _ hu0
    have hzR : ∀ j, z (e (Sum.inr j)) = 0 :=
      Fintype.linearIndependent_iff.mp bV.linearIndependent _ hv0
    ext j
    obtain ⟨x, rfl⟩ := e.surjective j
    rcases x with i | j'
    · exact hzL i
    · exact hzR j'
  have hP_unit : IsUnit P := by
    have hEndUnit : IsUnit (Matrix.toLinAlgEquiv' P : Module.End ℂ (n → ℂ)) :=
      isUnit_end_of_bijective ⟨hP_inj, LinearMap.injective_iff_surjective.mp hP_inj⟩
    exact (isUnit_map_iff (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ)) P).mp
      hEndUnit
  have hAP : A * P = P * (Matrix.fromBlocks C 0 0 N).reindex e e := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs : ∑ l : n, A i l * P l j = (A *ᵥ bVec (e.symm j)) i := rfl
    have hrhs : ∑ l : n, P i l * ((Matrix.fromBlocks C 0 0 N).reindex e e) l j =
        ∑ x : r ⊕ s, bVec x i * (Matrix.fromBlocks C 0 0 N) x (e.symm j) := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change bVec (e.symm (e x)) i * (Matrix.fromBlocks C 0 0 N) (e.symm (e x)) (e.symm j) =
        bVec x i * (Matrix.fromBlocks C 0 0 N) x (e.symm j)
      rw [Equiv.symm_apply_apply]
    rw [hlhs, hrhs, Fintype.sum_sum_type]
    rcases e.symm j with w₁ | w₂
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, bVec, Sum.elim_inl]
      have hfu : ∑ x₁ : r, C x₁ w₁ • bU x₁ = fU (bU w₁) := by
        simp only [C, LinearMap.toMatrix_apply]
        exact bU.sum_repr (fU (bU w₁))
      have hfui : (∑ x₁ : r, C x₁ w₁ * (bU x₁ : n → ℂ) i) =
          ((fU (bU w₁) : U) : n → ℂ) i := by
        have hval := congrFun (congrArg Subtype.val hfu) i
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using hval
      have hcomm : (∑ x₁ : r, (bU x₁ : n → ℂ) i * C x₁ w₁) =
          ∑ x₁ : r, C x₁ w₁ * (bU x₁ : n → ℂ) i :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm, hfui]
      rfl
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, bVec, Sum.elim_inr]
      have hfv : ∑ x₂ : s, N x₂ w₂ • bV x₂ = fV (bV w₂) := by
        simp only [N, LinearMap.toMatrix_apply]
        exact bV.sum_repr (fV (bV w₂))
      have hfvi : (∑ x₂ : s, N x₂ w₂ * (bV x₂ : n → ℂ) i) =
          ((fV (bV w₂) : V) : n → ℂ) i := by
        have hval := congrFun (congrArg Subtype.val hfv) i
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using hval
      have hcomm : (∑ x₂ : s, (bV x₂ : n → ℂ) i * N x₂ w₂) =
          ∑ x₂ : s, N x₂ w₂ * (bV x₂ : n → ℂ) i :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm, hfvi]
      rfl
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hAeq : A = P * (Matrix.fromBlocks C 0 0 N).reindex e e * P⁻¹ := by
    calc A = A * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv P hPdet, Matrix.mul_one]
      _ = (A * P) * P⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = P * (Matrix.fromBlocks C 0 0 N).reindex e e * P⁻¹ := by rw [hAP]
  exact ⟨P, C, N, hP_unit, hC_unit, hN_nil, hAeq⟩

/-- **Universal existence of the core–nilpotent block decomposition (`Fin`-indexed form)**: every
complex square matrix `A : Matrix n n ℂ` admits a core–nilpotent block decomposition indexed by
`Fin (A ^ drazinIndex A).rank` and `Fin (Fintype.card n - (A ^ drazinIndex A).rank)`. -/
theorem exists_fin_isCoreNilpotentBlockDecomp (A : Matrix n n ℂ) :
    ∃ (e : Fin (A ^ drazinIndex A).rank ⊕
          Fin (Fintype.card n - (A ^ drazinIndex A).rank) ≃ n)
      (P : Matrix n n ℂ)
      (C : Matrix (Fin (A ^ drazinIndex A).rank) (Fin (A ^ drazinIndex A).rank) ℂ)
      (N : Matrix (Fin (Fintype.card n - (A ^ drazinIndex A).rank))
          (Fin (Fintype.card n - (A ^ drazinIndex A).rank)) ℂ),
      IsCoreNilpotentBlockDecomp A e P C N := by
  let k : ℕ := drazinIndex A
  let U : Submodule ℂ (n → ℂ) := LinearMap.range (A ^ k).mulVecLin
  let V : Submodule ℂ (n → ℂ) := LinearMap.ker (A ^ k).mulVecLin
  have hfinSum : Module.finrank ℂ U + Module.finrank ℂ V = Fintype.card n := by
    simpa only [U, V, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (A ^ k).mulVecLin
  have hfinU : Module.finrank ℂ U = (A ^ k).rank := rfl
  have hfinV : Module.finrank ℂ V = Fintype.card n - (A ^ k).rank := by omega
  let bU : Module.Basis (Fin (A ^ k).rank) ℂ U :=
    (Module.finBasis ℂ U).reindex (finCongr hfinU)
  let bV : Module.Basis (Fin (Fintype.card n - (A ^ k).rank)) ℂ V :=
    (Module.finBasis ℂ V).reindex (finCongr hfinV)
  have hcard :
      Fintype.card (Fin (A ^ k).rank ⊕ Fin (Fintype.card n - (A ^ k).rank)) =
        Fintype.card n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  let e : Fin (A ^ k).rank ⊕ Fin (Fintype.card n - (A ^ k).rank) ≃ n :=
    Fintype.equivOfCardEq hcard
  obtain ⟨P, C, N, h⟩ := exists_isCoreNilpotentBlockDecomp_of_bases A bU bV e
  exact ⟨e, P, C, N, h⟩

/-- **Universal existence of the core–nilpotent block decomposition**: every complex square matrix
`A : Matrix n n ℂ` admits finite index types `r, s : Type`, an equivalence `e : r ⊕ s ≃ n`,
nonsingular matrices `P : Matrix n n ℂ` and `C : Matrix r r ℂ`, and a nilpotent matrix
`N : Matrix s s ℂ` satisfying `IsCoreNilpotentBlockDecomp A e P C N`. -/
theorem exists_isCoreNilpotentBlockDecomp (A : Matrix n n ℂ) :
    ∃ (r s : Type) (_ : Fintype r) (_ : DecidableEq r) (_ : Fintype s) (_ : DecidableEq s)
      (e : r ⊕ s ≃ n) (P : Matrix n n ℂ) (C : Matrix r r ℂ) (N : Matrix s s ℂ),
      IsCoreNilpotentBlockDecomp A e P C N := by
  obtain ⟨e, P, C, N, h⟩ := exists_fin_isCoreNilpotentBlockDecomp A
  exact ⟨Fin (A ^ drazinIndex A).rank, Fin (Fintype.card n - (A ^ drazinIndex A).rank),
    inferInstance, inferInstance, inferInstance, inferInstance, e, P, C, N, h⟩

end CoreNilpotentExistence

/-! ### 4. Greville's linear matrix equation characterizations -/

section GrevilleOneSided

variable {r s : Type*} [Fintype s] [DecidableEq s]

/-- **Greville's right homogeneous equation**: given an inner `{1}`-inverse `N_inner` of
`N : Matrix s s ℂ`, a matrix `Y : Matrix r s ℂ` satisfies `Y * N = 0` if and only if
`Y = V * (1 - N * N_inner)` for some `V : Matrix r s ℂ`. -/
theorem mul_eq_zero_right_iff_exists_of_isInnerInverse {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) {Y : Matrix r s ℂ} :
    Y * N = 0 ↔ ∃ V : Matrix r s ℂ, Y = V * (1 - N * N_inner) := by
  refine ⟨fun hYN ↦ ⟨Y, ?_⟩, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hYN, Matrix.zero_mul, sub_zero]
  · rintro ⟨V, rfl⟩
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hN.mul_mul_eq_self, sub_self,
      Matrix.mul_zero]

/-- **Greville's left homogeneous equation**: given an inner `{1}`-inverse `N_inner` of
`N : Matrix s s ℂ`, a matrix `T : Matrix s r ℂ` satisfies `N * T = 0` if and only if
`T = (1 - N_inner * N) * V` for some `V : Matrix s r ℂ`. -/
theorem mul_eq_zero_left_iff_exists_of_isInnerInverse {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) {T : Matrix s r ℂ} :
    N * T = 0 ↔ ∃ V : Matrix s r ℂ, T = (1 - N_inner * N) * V := by
  refine ⟨fun hNT ↦ ⟨T, ?_⟩, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hNT, Matrix.mul_zero, sub_zero]
  · rintro ⟨V, rfl⟩
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hN.mul_mul_eq_self, sub_self, Matrix.zero_mul]

/-- **Greville's right inhomogeneous projector equation**: given an inner `{1}`-inverse `N_inner`
of `N : Matrix s s ℂ`, `Z * N = N_inner * N` holds if and only if
`Z = N_inner * N * N_inner + W * (1 - N * N_inner)` for some `W : Matrix s s ℂ`. -/
theorem mul_eq_inner_mul_iff_exists_of_isInnerInverse {N N_inner Z : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    Z * N = N_inner * N ↔
      ∃ W : Matrix s s ℂ, Z = N_inner * N * N_inner + W * (1 - N * N_inner) := by
  refine ⟨fun hZN ↦ ⟨Z, ?_⟩, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Z N N_inner, hZN]
    exact (add_sub_cancel _ _).symm
  · rintro ⟨W, rfl⟩
    rw [Matrix.add_mul, Matrix.mul_assoc (N_inner * N) N_inner N,
      Matrix.mul_assoc N_inner N (N_inner * N), ← Matrix.mul_assoc N N_inner N,
      hN.mul_mul_eq_self, Matrix.mul_assoc W, Matrix.sub_mul, Matrix.one_mul,
      hN.mul_mul_eq_self, sub_self, Matrix.mul_zero, add_zero]

/-- **Greville's left inhomogeneous projector equation**: given an inner `{1}`-inverse `N_inner` of
`N : Matrix s s ℂ`, `N * Z = N * N_inner` holds if and only if
`Z = N_inner * N * N_inner + (1 - N_inner * N) * W` for some `W : Matrix s s ℂ`. -/
theorem mul_eq_mul_inner_iff_exists_of_isInnerInverse {N N_inner Z : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    N * Z = N * N_inner ↔
      ∃ W : Matrix s s ℂ, Z = N_inner * N * N_inner + (1 - N_inner * N) * W := by
  refine ⟨fun hNZ ↦ ⟨Z, ?_⟩, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc N_inner N Z, hNZ,
      ← Matrix.mul_assoc N_inner N N_inner]
    exact (add_sub_cancel _ _).symm
  · rintro ⟨W, rfl⟩
    rw [Matrix.mul_add, ← Matrix.mul_assoc N (N_inner * N) N_inner,
      ← Matrix.mul_assoc N N_inner N, hN.mul_mul_eq_self, ← Matrix.mul_assoc N,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc N N_inner N, hN.mul_mul_eq_self,
      sub_self, Matrix.zero_mul, add_zero]

/-- For any inner `{1}`-inverse `N_inner` of `N`, the complementary projector `1 - N_inner * N` is
idempotent. -/
theorem isIdempotentElem_one_sub_inner_mul {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    IsIdempotentElem (1 - N_inner * N) := by
  have hidem : IsIdempotentElem (N_inner * N) := by
    rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc N N_inner N, hN.mul_mul_eq_self]
  exact hidem.one_sub

/-- For any inner `{1}`-inverse `N_inner` of `N`, the complementary projector `1 - N * N_inner` is
idempotent. -/
theorem isIdempotentElem_one_sub_mul_inner {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    IsIdempotentElem (1 - N * N_inner) := by
  have hidem : IsIdempotentElem (N * N_inner) := by
    rw [IsIdempotentElem, ← Matrix.mul_assoc, hN.mul_mul_eq_self]
  exact hidem.one_sub

/-- For any inner `{1}`-inverse `N_inner` of `N`, the complementary projector `1 - N_inner * N` is
an inner `{1}`-inverse of itself. -/
theorem isInnerInverse_one_sub_inner_mul_self {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    (1 - N_inner * N).IsInnerInverse (1 - N_inner * N) := by
  have hidem := isIdempotentElem_one_sub_inner_mul hN
  rw [Matrix.isInnerInverse_iff, hidem.eq, hidem.eq]

/-- For any inner `{1}`-inverse `N_inner` of `N`, `1` is an inner `{1}`-inverse of
`1 - N_inner * N`. -/
theorem isInnerInverse_one_sub_inner_mul_one {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    (1 - N_inner * N).IsInnerInverse 1 := by
  rw [Matrix.isInnerInverse_iff, Matrix.mul_one]
  exact (isIdempotentElem_one_sub_inner_mul hN).eq

/-- For any inner `{1}`-inverse `N_inner` of `N`, the complementary projector `1 - N * N_inner` is
an inner `{1}`-inverse of itself. -/
theorem isInnerInverse_one_sub_mul_inner_self {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    (1 - N * N_inner).IsInnerInverse (1 - N * N_inner) := by
  have hidem := isIdempotentElem_one_sub_mul_inner hN
  rw [Matrix.isInnerInverse_iff, hidem.eq, hidem.eq]

/-- For any inner `{1}`-inverse `N_inner` of `N`, `1` is an inner `{1}`-inverse of
`1 - N * N_inner`. -/
theorem isInnerInverse_one_sub_mul_inner_one {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    (1 - N * N_inner).IsInnerInverse 1 := by
  rw [Matrix.isInnerInverse_iff, Matrix.mul_one]
  exact (isIdempotentElem_one_sub_mul_inner hN).eq

/-- For any inner `{1}`-inverse `N_inner` of `N`, `N * N_inner - 1` is an inner `{1}`-inverse of
itself. -/
theorem isInnerInverse_mul_inner_sub_one_neg {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    (N * N_inner - 1).IsInnerInverse (N * N_inner - 1) := by
  have hidem := isIdempotentElem_one_sub_mul_inner hN
  have hneg : N * N_inner - 1 = -(1 - N * N_inner) := (neg_sub (1 : Matrix s s ℂ) _).symm
  rw [Matrix.isInnerInverse_iff, hneg, neg_mul_neg, hidem.eq, mul_neg, hidem.eq]

/-- For any inner `{1}`-inverse `N_inner` of `N`, `-1` is an inner `{1}`-inverse of
`N * N_inner - 1`. -/
theorem isInnerInverse_mul_inner_sub_one_neg_one {N N_inner : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_inner) :
    (N * N_inner - 1).IsInnerInverse (-1) := by
  let E : Matrix s s ℂ := 1 - N * N_inner
  have hidem : E * E = E := (isIdempotentElem_one_sub_mul_inner hN).eq
  have hneg : N * N_inner - 1 = -E := (neg_sub (1 : Matrix s s ℂ) _).symm
  rw [Matrix.isInnerInverse_iff, hneg]
  calc (-E) * (-1) * (-E)
      = E * (-E) := by simp
    _ = -(E * E) := mul_neg E E
    _ = -E := by rw [hidem]

end GrevilleOneSided

section GrevilleTwoSided

variable {p q u v : Type*} [Fintype p] [Fintype q] [Fintype u] [Fintype v]

/-- **Greville's two-sided homogeneous equation**: given inner `{1}`-inverses `M_inner` of
`M : Matrix p q ℂ` and `Q_inner` of `Q : Matrix u v ℂ`, a matrix `W : Matrix q u ℂ` satisfies
`M * W * Q = 0` if and only if `W = L - M_inner * M * L * Q * Q_inner` for some `L : Matrix q u ℂ`.
-/
theorem mul_mul_eq_zero_iff_exists_of_isInnerInverse {M : Matrix p q ℂ} {M_inner : Matrix q p ℂ}
    {Q : Matrix u v ℂ} {Q_inner : Matrix v u ℂ} (hM : M.IsInnerInverse M_inner)
    (hQ : Q.IsInnerInverse Q_inner) {W : Matrix q u ℂ} :
    M * W * Q = 0 ↔ ∃ L : Matrix q u ℂ, W = L - M_inner * M * L * Q * Q_inner := by
  refine ⟨fun hMWQ ↦ ⟨W, ?_⟩, ?_⟩
  · have hzero : M_inner * M * W * Q * Q_inner = 0 := by
      calc M_inner * M * W * Q * Q_inner
          = M_inner * (M * W * Q) * Q_inner := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hMWQ, Matrix.mul_zero, Matrix.zero_mul]
    rw [hzero, sub_zero]
  · rintro ⟨L, rfl⟩
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have habs : M * (M_inner * M * L * Q * Q_inner) * Q = M * L * Q := by
      calc M * (M_inner * M * L * Q * Q_inner) * Q
          = (M * M_inner * M) * L * (Q * Q_inner * Q) := by simp only [Matrix.mul_assoc]
        _ = M * L * Q := by rw [hM.mul_mul_eq_self, hQ.mul_mul_eq_self]
    rw [habs, sub_self]

end GrevilleTwoSided

end Papers.arxiv_2402_09699
