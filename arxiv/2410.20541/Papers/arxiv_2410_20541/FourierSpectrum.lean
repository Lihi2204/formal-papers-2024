module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Can Chen, "Data-driven Analysis of T-Product-based Dynamical Systems", arXiv:2410.20541 (v1),
   https://arxiv.org/abs/2410.20541v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockCirculantSpectral
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2410_20541.BlockCirculantAlgebra

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Discrete Fourier Block Diagonalization, Rank Additivity, and Spectrum of TPDS Tensors

This module establishes the Fourier-domain spectral and rank identities for third-order tensors:

1. **Rectangular block-DFT intertwining**: `inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT`,
   showing that conjugating `bcirc T` by `blockCirculantDFT r (Fin n)` and
   `blockCirculantDFT r (Fin m)` yields the block-diagonal matrix of Fourier slices
   `fourierComplexSlice T k`.
2. **Rank additivity and Fourier singular-value characterization**:
   `rank_bcirc_complex_eq_sum_rank_fourierComplexSlice`, `rank_bcirc_eq_sum_rank_fourierSlice`,
   `rank_bcirc_complex_eq_mul_iff_forall_fourierComplexSingularValue_ne_zero`,
   `rank_bcirc_eq_mul_iff_forall_fourierSingularValue_ne_zero`, and
   `rank_bcirc_eq_mul_iff_realTSVD`.
3. **Characteristic polynomial, spectrum, and Schur stability in the Fourier domain**:
   `charpoly_bcirc_map_ofReal`, `mem_spectrum_bcirc_iff_exists_fourierSlice`,
   `isStableTPDS_iff_forall_fourier_eigenvalue_norm_lt_one`,
   `isMarginalStableTPDS_iff_forall_fourier_eigenvalue_norm_le_one`,
   `mem_spectrum_bcirc_iff_exists_tEigenDecomp`, and inverse mode-3 DFT slice synthesis
   `exists_real_tensor_fourierSlice_pair`.

## Main declarations

- `Papers.arxiv_2410_20541.inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT`,
  `Papers.arxiv_2410_20541.rank_bcirc_complex_eq_sum_rank_fourierComplexSlice`,
  `Papers.arxiv_2410_20541.rank_bcirc_eq_sum_rank_fourierSlice`,
  `Papers.arxiv_2410_20541.rank_bcirc_eq_mul_iff_forall_fourierSingularValue_ne_zero`,
  `Papers.arxiv_2410_20541.rank_bcirc_eq_mul_iff_realTSVD`.
- `Papers.arxiv_2410_20541.charpoly_bcirc_map_ofReal`,
  `Papers.arxiv_2410_20541.mem_spectrum_bcirc_iff_exists_fourierSlice`,
  `Papers.arxiv_2410_20541.isStableTPDS_iff_forall_fourier_eigenvalue_norm_lt_one`,
  `Papers.arxiv_2410_20541.isMarginalStableTPDS_iff_forall_fourier_eigenvalue_norm_le_one`,
  `Papers.arxiv_2410_20541.mem_spectrum_bcirc_iff_exists_tEigenDecomp`,
  `Papers.arxiv_2410_20541.exists_real_tensor_fourierSlice_pair`.

## Source correspondence

Compiled source `manuscript.tex` (`arXiv:2410.20541v1`):
- `\label{sec:prelim}` (lines 136–183): T-eigenvalue decomposition Definition 2, block-DFT
  diagonalization, and T-SVD Definition 3.

## Formalization Notes

None in this Fourier spectral module.
-/

public section

namespace Papers.arxiv_2410_20541

open TubalTensor

/-! ### 1. Rectangular Block-DFT Intertwining, Rank Additivity, and Singular Values -/

section BlockDFTIntertwining

/-- Entrywise bridge between `TubalTensor.dftMatrix r` and `Matrix.circulantRoot r`. -/
private lemma dftMatrix_apply_eq_circulantRoot_neg {r : ℕ} (k t : Fin r) :
    dftMatrix r k t = (Matrix.circulantRoot r (-k)) ^ (t : ℕ) := by
  rw [Matrix.circulantRoot_neg_eq_star, ← star_pow]
  change Complex.exp (-2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) * ((t : ℕ) : ℂ) / (r : ℂ)) =
    star ((Matrix.circulantRoot r k) ^ (t : ℕ))
  simp only [Matrix.circulantRoot_def, ← Complex.exp_nat_mul, Complex.star_def, ← Complex.exp_conj,
    map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
  congr 1
  ring

/-- Entrywise identity between `fourierComplexSlice T k` and the complex DFT sum over frontal
slices. -/
theorem fourierComplexSlice_eq_sum {n m r : ℕ} (T : Tensor3 ℂ n m r) (k : Fin r) :
    fourierComplexSlice T k =
      ∑ t : Fin r, (Matrix.circulantRoot r (-k)) ^ (t : ℕ) • frontalSlice T t := by
  ext i j
  rw [fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def, mode3Prod_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    dftMatrix_apply_eq_circulantRoot_neg]
  rfl

variable {n m r : ℕ} [NeZero r]

/-- **Rectangular block-DFT intertwining identity**:
`bcirc T * blockCirculantDFT r (Fin m)` equals
`blockCirculantDFT r (Fin n) * reindex(blockDiagonal(fourierComplexSlice T))`. -/
theorem bcirc_mul_blockCirculantDFT (T : Tensor3 ℂ n m r) :
    bcirc T * Matrix.blockCirculantDFT r (Fin m) =
      Matrix.blockCirculantDFT r (Fin n) *
        (Matrix.blockDiagonal (fourierComplexSlice T)).reindex
          (Equiv.prodComm (Fin n) (Fin r)) (Equiv.prodComm (Fin m) (Fin r)) := by
  ext ⟨t, i⟩ ⟨k, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, bcirc_apply, Matrix.blockCirculantDFT_apply,
    Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
  have hlhs : (∑ s : Fin r, ∑ c : Fin m, T i c (t - s) *
        (Matrix.circulantDFT r s k * if c = j then 1 else 0)) =
      ∑ s : Fin r, T i j (t - s) * Matrix.circulantDFT r s k :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.sum_eq_single j (fun c _ hcj ↦ by simp [hcj])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
  have hrhs : (∑ s : Fin r, ∑ c : Fin n, (Matrix.circulantDFT r t s * if i = c then 1 else 0) *
        if s = k then fourierComplexSlice T s c j else 0) =
      Matrix.circulantDFT r t k * fourierComplexSlice T k i j := by
    rw [Finset.sum_eq_single k (fun s _ hsk ↦ by simp [hsk])
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single i (fun c _ hci ↦ by simp [hci.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  rw [hlhs, hrhs, fourierComplexSlice_eq_sum, Matrix.sum_apply, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.subLeft t) _ _ fun s ↦ ?_).symm
  simp only [Equiv.subLeft_apply, sub_sub_self, Matrix.smul_apply, frontalSlice_apply, smul_eq_mul,
    Matrix.circulantDFT_apply]
  rw [← mul_assoc (Matrix.circulantRoot r k ^ (t : ℕ)), Matrix.circulantRoot_neg_eq_star,
    ← star_pow, ← Matrix.circulantRoot_pow_neg, ← Matrix.circulantRoot_pow_add,
    ← sub_eq_add_neg, mul_comm]

/-- **Rectangular block-DFT diagonalization**: conjugating `bcirc T` by `blockCirculantDFT`
yields `reindex(blockDiagonal(fourierComplexSlice T))`. -/
theorem inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT (T : Tensor3 ℂ n m r) :
    (Matrix.blockCirculantDFT r (Fin n))⁻¹ * bcirc T * Matrix.blockCirculantDFT r (Fin m) =
      (Matrix.blockDiagonal (fourierComplexSlice T)).reindex
        (Equiv.prodComm (Fin n) (Fin r)) (Equiv.prodComm (Fin m) (Fin r)) := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT r (Fin n))
  rw [Matrix.mul_assoc, bcirc_mul_blockCirculantDFT, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- The rank of `Matrix.blockDiagonal M` over `Fin k` equals `∑ i : Fin k, (M i).rank`. -/
private lemma rank_blockDiagonal_fin {α β : Type*} [Finite α] [Fintype β] :
    ∀ (k : ℕ) (M : Fin k → Matrix α β ℂ),
      (Matrix.blockDiagonal M).rank = ∑ i : Fin k, (M i).rank
  | 0, M => by
    have h0 : Matrix.blockDiagonal M = 0 := by
      ext ⟨_, i⟩
      exact Fin.elim0 i
    rw [h0, Matrix.rank_zero]
    simp
  | k + 1, M => by
    classical
    have : Fintype α := Fintype.ofFinite α
    let eRows : (α × Fin (k + 1)) ≃ (α × Fin k) ⊕ α :=
      { toFun := fun p ↦ Fin.lastCases (Sum.inr p.1) (fun i ↦ Sum.inl (p.1, i)) p.2
        invFun := fun s ↦ match s with
          | Sum.inl q => (q.1, q.2.castSucc)
          | Sum.inr a => (a, Fin.last k)
        left_inv := fun ⟨a, i⟩ ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        right_inv := fun s ↦ by cases s <;> simp }
    let eCols : (β × Fin (k + 1)) ≃ (β × Fin k) ⊕ β :=
      { toFun := fun p ↦ Fin.lastCases (Sum.inr p.1) (fun i ↦ Sum.inl (p.1, i)) p.2
        invFun := fun s ↦ match s with
          | Sum.inl q => (q.1, q.2.castSucc)
          | Sum.inr b => (b, Fin.last k)
        left_inv := fun ⟨b, i⟩ ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        right_inv := fun s ↦ by cases s <;> simp }
    have hblocks : (Matrix.blockDiagonal M).reindex eRows eCols =
        Matrix.fromBlocks (Matrix.blockDiagonal fun i : Fin k ↦ M i.castSucc)
          0 0 (M (Fin.last k)) := by
      ext x y
      rcases x with ⟨a, i⟩ | a <;> rcases y with ⟨b, j⟩ | b <;>
        simp [eRows, eCols, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.blockDiagonal_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
    rw [← Matrix.rank_reindex eRows eCols (Matrix.blockDiagonal M), hblocks,
      Matrix.rank_fromBlocks_zero, rank_blockDiagonal_fin k _, Fin.sum_univ_castSucc, add_comm]

/-- An invertible square matrix over `ℂ` has full rank equal to its dimension. -/
private lemma rank_of_isUnit {a : Type*} [Fintype a] [DecidableEq a]
    {U : Matrix a a ℂ} (hU : IsUnit U) :
    U.rank = Fintype.card a := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  have hdet : U.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det U).mp hU).ne_zero
  intro v₁ v₂ hv
  have hv0 : U.mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  by_contra hne
  have hsub_ne : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₁ - v₂, hsub_ne, hv0⟩)

/-- Left multiplication by an invertible matrix preserves matrix rank. -/
private lemma rank_unit_mul {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    {U : Matrix a a ℂ} (hU : IsUnit U) (A : Matrix a b ℂ) :
    (U * A).rank = A.rank :=
  Matrix.rank_mul_eq_right_of_rank_eq_card U A (rank_of_isUnit hU)

/-- Right multiplication by an invertible matrix preserves matrix rank. -/
private lemma rank_mul_unit {a b : Type*} [Finite a] [Fintype b] [DecidableEq b]
    (A : Matrix a b ℂ) {V : Matrix b b ℂ} (hV : IsUnit V) :
    (A * V).rank = A.rank := by
  have : Fintype a := Fintype.ofFinite a
  have hVt : IsUnit V.transpose := by
    rcases hV with ⟨u, rfl⟩
    exact IsUnit.of_mul_eq_one (u⁻¹ : (Matrix b b ℂ)ˣ).val.transpose
      (by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one])
  rw [← Matrix.rank_transpose, Matrix.transpose_mul, rank_unit_mul hVt,
    Matrix.rank_transpose]

/-- **Rank additivity in the Fourier domain (complex tensors)**:
`rank(bcirc T) = ∑ k : Fin r, rank(fourierComplexSlice T k)`. -/
theorem rank_bcirc_complex_eq_sum_rank_fourierComplexSlice (T : Tensor3 ℂ n m r) :
    (bcirc T).rank = ∑ k : Fin r, (fourierComplexSlice T k).rank := by
  have hUn_inv : IsUnit (Matrix.blockCirculantDFT r (Fin n))⁻¹ := by
    rcases Matrix.isUnit_blockCirculantDFT r (Fin n) with ⟨u, hu⟩
    exact ⟨u⁻¹, by simp [← hu]⟩
  have hUm : IsUnit (Matrix.blockCirculantDFT r (Fin m)) :=
    Matrix.isUnit_blockCirculantDFT r (Fin m)
  have h1 : (bcirc T).rank =
      ((Matrix.blockCirculantDFT r (Fin n))⁻¹ * bcirc T *
        Matrix.blockCirculantDFT r (Fin m)).rank := by
    rw [rank_mul_unit _ hUm, rank_unit_mul hUn_inv]
  rw [h1, inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT, Matrix.rank_reindex,
    rank_blockDiagonal_fin]

/-- **Rank additivity in the Fourier domain (real tensors)**:
`rank(bcirc T) = ∑ k : Fin r, rank(fourierSlice T k)`. -/
theorem rank_bcirc_eq_sum_rank_fourierSlice (T : Tensor3 ℝ n m r) :
    (bcirc T).rank = ∑ k : Fin r, (fourierSlice T k).rank := by
  have hmap : (bcirc T).map (algebraMap ℝ ℂ) = bcirc (ofRealTensor T) := rfl
  rw [← Matrix.rank_map (bcirc T) (algebraMap ℝ ℂ), hmap,
    rank_bcirc_complex_eq_sum_rank_fourierComplexSlice]
  rfl

/-- Full row rank of a complex matrix `M : Matrix (Fin n) (Fin m) ℂ` is equivalent to `n ≤ m`
and nonvanishing of its first `n` singular values. -/
theorem rank_eq_card_iff_forall_singularValue_ne_zero (M : Matrix (Fin n) (Fin m) ℂ) :
    M.rank = n ↔ n ≤ m ∧ ∀ j : Fin n, (Matrix.toEuclideanLin M).singularValues j ≠ 0 := by
  let A := Matrix.toEuclideanLin M
  have hrank : Module.finrank ℂ (LinearMap.range A) = M.rank :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin M).symm
  constructor
  · intro hM
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have hle : M.rank ≤ m := M.rank_le_width
      omega
    · have hjle := (LinearMap.singularValues_eq_zero_iff_le_finrank_range A).mp hj
      rw [hrank, hM] at hjle
      exact Nat.not_lt_of_ge hjle j.isLt
  · rintro ⟨hnm, hsv⟩
    have hle : M.rank ≤ n := M.rank_le_height
    by_contra hne
    have hlt : M.rank < n := Nat.lt_of_le_of_ne hle hne
    have hzero : A.singularValues M.rank = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, hrank]
    exact hsv ⟨M.rank, hlt⟩ hzero

/-- Complex `bcirc T` has full row rank `n * r` if and only if `n ≤ m` and every entry of the
first `n` Fourier-domain singular tuples of `T` is nonzero. -/
theorem rank_bcirc_complex_eq_mul_iff_forall_fourierComplexSingularValue_ne_zero
    (T : Tensor3 ℂ n m r) :
    (bcirc T).rank = n * r ↔
      n ≤ m ∧ ∀ (j : Fin n) (k : Fin r), fourierComplexSingularValue T j k ≠ 0 := by
  rw [rank_bcirc_complex_eq_sum_rank_fourierComplexSlice]
  have hbound : ∀ k : Fin r, (fourierComplexSlice T k).rank ≤ n :=
    fun k ↦ (fourierComplexSlice T k).rank_le_height
  have hsum_eq :
      (∑ k : Fin r, (fourierComplexSlice T k).rank) = n * r ↔
        ∀ k : Fin r, (fourierComplexSlice T k).rank = n := by
    constructor
    · intro hsum k
      by_contra hne
      have hlt : (fourierComplexSlice T k).rank < n := Nat.lt_of_le_of_ne (hbound k) hne
      have hstrict : (∑ i : Fin r, (fourierComplexSlice T i).rank) < ∑ _ : Fin r, n :=
        Finset.sum_lt_sum (fun i _ ↦ hbound i) ⟨k, Finset.mem_univ k, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm r n] at hstrict
      omega
    · intro hall
      simp [hall, mul_comm]
  rw [hsum_eq]
  simp_rw [rank_eq_card_iff_forall_singularValue_ne_zero]
  constructor
  · intro hall
    have hk0 : Fin r := ⟨0, NeZero.pos r⟩
    exact ⟨(hall hk0).1, fun j k ↦ (hall k).2 j⟩
  · rintro ⟨hnm, hsv⟩ k
    exact ⟨hnm, fun j ↦ hsv j k⟩

/-- Real `bcirc T` has full row rank `n * r` if and only if `n ≤ m` and every entry of the
first `n` Fourier-domain singular tuples of `T` is nonzero. -/
theorem rank_bcirc_eq_mul_iff_forall_fourierSingularValue_ne_zero (T : Tensor3 ℝ n m r) :
    (bcirc T).rank = n * r ↔
      n ≤ m ∧ ∀ (j : Fin n) (k : Fin r), fourierSingularValue T j k ≠ 0 := by
  have hmap : (bcirc T).map (algebraMap ℝ ℂ) = bcirc (ofRealTensor T) := rfl
  rw [← Matrix.rank_map (bcirc T) (algebraMap ℝ ℂ), hmap,
    rank_bcirc_complex_eq_mul_iff_forall_fourierComplexSingularValue_ne_zero]
  rfl

/-- Compatibility with `TubalTensor.RealTSVD`: when `T` is equipped with a `RealTSVD`
decomposition `S_tsvd`, `(bcirc T).rank = n * r` holds if and only if `n ≤ m` and every
diagonal entry of `fourierSlice S_tsvd.S k` is nonzero. -/
theorem rank_bcirc_eq_mul_iff_realTSVD (T : Tensor3 ℝ n m r) (S_tsvd : RealTSVD n m r T) :
    (bcirc T).rank = n * r ↔
      n ≤ m ∧ ∀ (j : Fin n) (k : Fin r) (hjm : (j : ℕ) < m),
        fourierSlice S_tsvd.S k j ⟨j, hjm⟩ ≠ 0 := by
  have horthU := (isOrthogonalTensor_iff_bcirc S_tsvd.U).mp S_tsvd.orth_U
  have horthV := (isOrthogonalTensor_iff_bcirc S_tsvd.V).mp S_tsvd.orth_V
  have hUunit : IsUnit (bcirc S_tsvd.U) := IsUnit.of_mul_eq_one (bcirc S_tsvd.U).transpose horthU.2
  have hVunit : IsUnit (bcirc S_tsvd.V) := IsUnit.of_mul_eq_one (bcirc S_tsvd.V).transpose horthV.2
  have hUrank : (bcirc S_tsvd.U).rank = Fintype.card (Fin r × Fin n) := by
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    have hdet : (bcirc S_tsvd.U).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hUunit).ne_zero
    intro v₁ v₂ hv
    have hv0 : (bcirc S_tsvd.U).mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₁ - v₂, sub_ne_zero.mpr hne, hv0⟩)
  have hVrank : (bcirc S_tsvd.V).rank = Fintype.card (Fin r × Fin m) := by
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    have hdet : (bcirc S_tsvd.V).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hVunit).ne_zero
    intro v₁ v₂ hv
    have hv0 : (bcirc S_tsvd.V).mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₁ - v₂, sub_ne_zero.mpr hne, hv0⟩)
  have hrankTS : (bcirc T).rank = (bcirc S_tsvd.S).rank := by
    have hprod : bcirc T = bcirc S_tsvd.U * (bcirc S_tsvd.S * (bcirc S_tsvd.V).transpose) := by
      have h := congrArg bcirc S_tsvd.eq_tProd
      rw [bcirc_tProd, bcirc_tProd, bcirc_tTranspose] at h
      exact h
    rw [hprod, Matrix.rank_mul_eq_right_of_rank_eq_card (bcirc S_tsvd.U) _ hUrank,
      ← Matrix.rank_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.rank_mul_eq_right_of_rank_eq_card (bcirc S_tsvd.V) _ hVrank,
      Matrix.rank_transpose]
  rw [hrankTS, rank_bcirc_eq_sum_rank_fourierSlice]
  have hfdiag : ∀ (k : Fin r) (i : Fin n) (j : Fin m),
      (i : ℕ) ≠ (j : ℕ) → fourierSlice S_tsvd.S k i j = 0 := by
    intro k i j hij
    rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
      mode3Prod_apply]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [ofRealTensor_apply, S_tsvd.fdiag_S i j t hij, Complex.ofReal_zero, mul_zero]
  have hdiag_rank : ∀ k : Fin r,
      (fourierSlice S_tsvd.S k).rank = n ↔
        n ≤ m ∧ ∀ (j : Fin n) (hjm : (j : ℕ) < m), fourierSlice S_tsvd.S k j ⟨j, hjm⟩ ≠ 0 := by
    intro k
    constructor
    · intro hrk
      have hnm : n ≤ m := hrk ▸ (fourierSlice S_tsvd.S k).rank_le_width
      refine ⟨hnm, fun j hjm hzero ↦ ?_⟩
      have hrow0 : (fourierSlice S_tsvd.S k) j = 0 := by
        ext c
        by_cases hjc : (j : ℕ) = (c : ℕ)
        · have hc : c = ⟨j, hjm⟩ := Fin.ext hjc.symm
          rw [hc]; exact hzero
        · exact hfdiag k j c hjc
      have hinj : Function.Injective (fourierSlice S_tsvd.S k).transpose.mulVec := by
        rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, hrk,
          Fintype.card_fin]
      have hvec : (fourierSlice S_tsvd.S k).transpose.mulVec (Pi.single j 1) =
          (fourierSlice S_tsvd.S k).transpose.mulVec 0 := by
        ext c
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Pi.zero_apply]
        simpa using congrFun hrow0 c
      have h10 : (Pi.single j (1 : ℂ) : Fin n → ℂ) j = (0 : Fin n → ℂ) j :=
        congrFun (hinj hvec) j
      simp at h10
    · rintro ⟨hnm, hdiag⟩
      refine le_antisymm (fourierSlice S_tsvd.S k).rank_le_height ?_
      let cols : Fin n → Fin m := fun j ↦ ⟨j, lt_of_lt_of_le j.isLt hnm⟩
      let sub : Matrix (Fin n) (Fin n) ℂ := (fourierSlice S_tsvd.S k).submatrix id cols
      have hsub_diag : sub = Matrix.diagonal (fun j : Fin n ↦
          fourierSlice S_tsvd.S k j ⟨j, lt_of_lt_of_le j.isLt hnm⟩) := by
        ext i j
        simp only [sub, cols, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ↓reduceIte]
          exact hfdiag k i ⟨j, lt_of_lt_of_le j.isLt hnm⟩ (Fin.val_ne_of_ne hij)
      have hsub_unit : IsUnit sub := by
        rw [hsub_diag, Matrix.isUnit_diagonal, Pi.isUnit_iff]
        intro j
        exact Ne.isUnit (hdiag j (lt_of_lt_of_le j.isLt hnm))
      have hsub_rank : sub.rank = n :=
        (rank_of_isUnit hsub_unit).trans (Fintype.card_fin n)
      have hsub_inj : Function.Injective sub.transpose.mulVec := by
        rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, hsub_rank,
          Fintype.card_fin]
      have hfull_rank : (fourierSlice S_tsvd.S k).rank = n := by
        refine (Matrix.rank_transpose _).symm.trans
          (((Matrix.rank_eq_card_iff_mulVec_injective _).mpr fun v₁ v₂ hv ↦ ?_).trans
            (Fintype.card_fin n))
        apply hsub_inj
        ext j
        have hj := congrFun hv (cols j)
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sub, cols,
          Matrix.submatrix_apply] using hj
      omega
  have hbound : ∀ k : Fin r, (fourierSlice S_tsvd.S k).rank ≤ n :=
    fun k ↦ (fourierSlice S_tsvd.S k).rank_le_height
  have hsum_eq :
      (∑ k : Fin r, (fourierSlice S_tsvd.S k).rank) = n * r ↔
        ∀ k : Fin r, (fourierSlice S_tsvd.S k).rank = n := by
    constructor
    · intro hsum k
      by_contra hne
      have hlt : (fourierSlice S_tsvd.S k).rank < n := Nat.lt_of_le_of_ne (hbound k) hne
      have hstrict : (∑ i : Fin r, (fourierSlice S_tsvd.S i).rank) < ∑ _ : Fin r, n :=
        Finset.sum_lt_sum (fun i _ ↦ hbound i) ⟨k, Finset.mem_univ k, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm r n] at hstrict
      omega
    · intro hall; simp [hall, mul_comm]
  rw [hsum_eq]
  simp_rw [hdiag_rank]
  constructor
  · intro hall
    have hk0 : Fin r := ⟨0, NeZero.pos r⟩
    exact ⟨(hall hk0).1, fun j k hjm ↦ (hall k).2 j hjm⟩
  · rintro ⟨hnm, hdiag⟩ k
    exact ⟨hnm, fun j hjm ↦ hdiag j k hjm⟩

end BlockDFTIntertwining

/-! ### 2. Characteristic Polynomial, Spectrum, and Stability in the Fourier Domain -/

section SquareFourierSpectrum

variable {n r : ℕ} [NeZero r]

/-- **Characteristic polynomial factorization**:
`charpoly(bcirc(A) ⊗ ℂ) = ∏ k : Fin r, charpoly(fourierSlice A k)`. -/
theorem charpoly_bcirc_map_ofReal (A : Tensor3 ℝ n n r) :
    ((bcirc A).map Complex.ofRealHom).charpoly =
      ∏ k : Fin r, (fourierSlice A k).charpoly := by
  have hb : (bcirc A).map Complex.ofRealHom =
      Matrix.blockRowCirculant (fun d : Fin r ↦ (frontalSlice A (-d)).map Complex.ofReal) := by
    ext ⟨t, i⟩ ⟨u, j⟩
    simp [bcirc_apply, Matrix.blockRowCirculant_apply, frontalSlice_apply, neg_sub]
  have hblk : Matrix.blockCirculantBlock
      (fun d : Fin r ↦ (frontalSlice A (-d)).map Complex.ofReal) = fourierSlice A := by
    ext k i j
    rw [fourierSlice_def, fourierComplexSlice_eq_sum, Matrix.sum_apply,
      Matrix.blockCirculantBlock_apply]
    refine (Fintype.sum_equiv (Equiv.neg (Fin r)) _ _ fun d ↦ ?_).symm
    simp only [Equiv.neg_apply, Matrix.smul_apply, frontalSlice_apply, smul_eq_mul,
      Matrix.map_apply, neg_neg, ofRealTensor_apply]
    rw [Matrix.circulantRoot_pow_comm, Matrix.circulantRoot_pow_neg,
      Matrix.circulantRoot_pow_comm, ← Matrix.circulantRoot_pow_neg, mul_comm]
  rw [hb, Matrix.charpoly_blockRowCirculant, hblk]

/-- Equivalence between `μ ∈ spectrum ℂ M` and `(M.charpoly).IsRoot μ` over `ℂ`. -/
private lemma mem_spectrum_iff_isRoot_charpoly {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ M.charpoly.IsRoot μ := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hdet : (Matrix.scalar α μ - M).det = 0 ↔
      ∃ v : α → ℂ, v ≠ 0 ∧ (Matrix.scalar α μ - M).mulVec v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.symm
  rw [hdet]
  have hscalar : ∀ v : α → ℂ, (Matrix.scalar α μ).mulVec v = μ • v := by
    intro v
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  refine ⟨fun ⟨v, hv, hMv⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hMv⟩ ↦ ⟨v, hv, ?_⟩⟩
  · rw [Matrix.sub_mulVec, hscalar v, sub_eq_zero, hMv]
  · rw [Matrix.sub_mulVec, hscalar v, sub_eq_zero] at hMv
    exact hMv.symm

/-- **Eigenvalue union in the Fourier domain**:
`μ ∈ spectrum ℂ (bcirc(A) ⊗ ℂ) ↔ ∃ k : Fin r, μ ∈ spectrum ℂ (fourierSlice A k)`. -/
theorem mem_spectrum_bcirc_iff_exists_fourierSlice (A : Tensor3 ℝ n n r) (μ : ℂ) :
    μ ∈ spectrum ℂ ((bcirc A).map Complex.ofRealHom) ↔
      ∃ k : Fin r, μ ∈ spectrum ℂ (fourierSlice A k) := by
  simp only [mem_spectrum_iff_isRoot_charpoly, charpoly_bcirc_map_ofReal, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]

/-- **Schur stability in the Fourier domain**:
`IsStableTPDS A` holds if and only if every complex eigenvalue of every Fourier slice
`fourierSlice A k` lies strictly inside the open unit disk (`‖μ‖ < 1`). -/
theorem isStableTPDS_iff_forall_fourier_eigenvalue_norm_lt_one (A : Tensor3 ℝ n n r) :
    IsStableTPDS A ↔
      ∀ (k : Fin r) (μ : ℂ), μ ∈ spectrum ℂ (fourierSlice A k) → ‖μ‖ < 1 := by
  rw [isStableTPDS_iff, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  simp_rw [mem_spectrum_bcirc_iff_exists_fourierSlice]
  exact ⟨fun h k μ hμ ↦ h μ ⟨k, hμ⟩, fun h μ ⟨k, hμ⟩ ↦ h k μ hμ⟩

/-- **Marginal stability in the Fourier domain**:
`IsMarginalStableTPDS A` holds if and only if every complex eigenvalue of every Fourier slice
`fourierSlice A k` has modulus at most `1` (`‖μ‖ ≤ 1`). -/
theorem isMarginalStableTPDS_iff_forall_fourier_eigenvalue_norm_le_one (A : Tensor3 ℝ n n r) :
    IsMarginalStableTPDS A ↔
      ∀ (k : Fin r) (μ : ℂ), μ ∈ spectrum ℂ (fourierSlice A k) → ‖μ‖ ≤ 1 := by
  rw [isMarginalStableTPDS_def]
  simp_rw [mem_spectrum_bcirc_iff_exists_fourierSlice]
  exact ⟨fun h k μ hμ ↦ h μ ⟨k, hμ⟩, fun h μ ⟨k, hμ⟩ ↦ h k μ hμ⟩

/-- **T-eigenvalue decomposition spectrum**: if `E : TEigenDecomp n r A` decomposes `A` into
`U ⋆ D ⋆ U⁻¹` with `D` T-diagonal, then the eigenvalues of `bcirc A` are precisely the
Fourier-domain diagonal entries `(fourierSlice E.D k) j j`. -/
theorem mem_spectrum_bcirc_iff_exists_tEigenDecomp (A : Tensor3 ℝ n n r)
    (E : TEigenDecomp n r A) (μ : ℂ) :
    μ ∈ spectrum ℂ ((bcirc A).map Complex.ofRealHom) ↔
      ∃ (j : Fin n) (k : Fin r), μ = fourierSlice E.D k j j := by
  have hinv := isTInverse_iff_bcirc_mul.mp E.isTInverse_U
  have hA : (bcirc A).map Complex.ofRealHom =
      ((bcirc E.U).map Complex.ofRealHom) *
        ((bcirc E.D).map Complex.ofRealHom) *
        ((bcirc E.uInv).map Complex.ofRealHom) := by
    have hprod : bcirc A = bcirc E.U * bcirc E.D * bcirc E.uInv := by
      have h := congrArg bcirc E.eq_tProd
      simpa only [bcirc_tProd, Matrix.mul_assoc] using h
    rw [hprod]
    ext p q
    simp [Matrix.mul_apply]
  have hUinv1 :
      ((bcirc E.U).map Complex.ofRealHom) * ((bcirc E.uInv).map Complex.ofRealHom) = 1 := by
    ext p q
    have h := congrArg Complex.ofReal (congrFun (congrFun hinv.1 p) q)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, apply_ite] using h
  have hUinv2 :
      ((bcirc E.uInv).map Complex.ofRealHom) * ((bcirc E.U).map Complex.ofRealHom) = 1 := by
    ext p q
    have h := congrArg Complex.ofReal (congrFun (congrFun hinv.2 p) q)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, apply_ite] using h
  have hchar : ((bcirc A).map Complex.ofRealHom).charpoly =
      ((bcirc E.D).map Complex.ofRealHom).charpoly := by
    rw [hA, Matrix.charpoly_mul_comm]
    congr 1
    rw [← Matrix.mul_assoc, hUinv2, Matrix.one_mul]
  rw [mem_spectrum_iff_isRoot_charpoly, hchar, ← mem_spectrum_iff_isRoot_charpoly,
    mem_spectrum_bcirc_iff_exists_fourierSlice]
  have hdiag : ∀ k : Fin r,
      fourierSlice E.D k = Matrix.diagonal (fun j : Fin n ↦ fourierSlice E.D k j j) := by
    intro k
    ext i j
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
        mode3Prod_apply]
      exact Finset.sum_eq_zero fun t _ ↦ by
        rw [ofRealTensor_apply, E.fdiag_D i j t (Fin.val_ne_of_ne hij), Complex.ofReal_zero,
          mul_zero]
  have hspec_diag : ∀ k : Fin r,
      μ ∈ spectrum ℂ (fourierSlice E.D k) ↔ ∃ j : Fin n, fourierSlice E.D k j j = μ := by
    intro k
    rw [mem_spectrum_iff_isRoot_charpoly, hdiag k, Polynomial.IsRoot.def,
      Matrix.charpoly_diagonal, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero, Matrix.diagonal_apply, ↓reduceIte]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  conv_lhs => arg 1; ext k; rw [hspec_diag k]
  exact ⟨fun ⟨k, j, h⟩ ↦ ⟨j, k, h.symm⟩, fun ⟨j, k, h⟩ ↦ ⟨k, j, h.symm⟩⟩

end SquareFourierSpectrum

/-! ### 3. Inverse Mode-3 DFT Synthesis of Real Tensor Perturbations -/

section InverseDFT

variable {n m r : ℕ} [NeZero r]

/-- Left inverse of `dftMatrix r`: `((r : ℂ)⁻¹ • (dftMatrix r)ᴴ) * dftMatrix r = 1`. -/
private lemma inv_smul_dftMatrix_conjTranspose_mul_self :
    (((r : ℂ)⁻¹) • (dftMatrix r).conjTranspose) * dftMatrix r = 1 := by
  ext k₁ k₂
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    Matrix.one_apply, dftMatrix_apply_eq_circulantRoot_neg]
  have hterm : ∀ t : Fin r,
      (r : ℂ)⁻¹ * star ((Matrix.circulantRoot r (-t)) ^ (k₁ : ℕ)) *
        (Matrix.circulantRoot r (-t)) ^ (k₂ : ℕ) =
      (r : ℂ)⁻¹ * (Matrix.circulantRoot r (k₁ - k₂)) ^ (t : ℕ) := by
    intro t
    rw [Matrix.circulantRoot_pow_comm r (-t) k₁, Matrix.circulantRoot_pow_comm r (-t) k₂,
      ← Matrix.circulantRoot_pow_neg, neg_neg, Matrix.circulantRoot_pow_neg,
      star_pow, ← Matrix.circulantRoot_neg_eq_star, mul_assoc, ← mul_pow,
      Matrix.circulantRoot_mul, sub_eq_add_neg]
  have hsum : (∑ t : Fin r, (r : ℂ)⁻¹ * star ((Matrix.circulantRoot r (-t)) ^ (k₁ : ℕ)) *
      (Matrix.circulantRoot r (-t)) ^ (k₂ : ℕ)) =
      ∑ t : Fin r, (r : ℂ)⁻¹ * (Matrix.circulantRoot r (k₁ - k₂)) ^ (t : ℕ) :=
    Finset.sum_congr rfl fun t _ ↦ hterm t
  rw [hsum, ← Finset.mul_sum, Matrix.sum_circulantRoot_pow_eq_ite]
  by_cases hk : k₁ = k₂
  · subst hk; simp [inv_mul_cancel₀ hr0]
  · have hne : k₁ - k₂ ≠ 0 := fun h ↦ hk (sub_eq_zero.mp h)
    simp [hk, hne]

/-- `mode3IDFT (mode3DFT X) = X` for every complex third-order tensor `X : Tensor3 ℂ n m r`. -/
theorem mode3IDFT_mode3DFT (X : Tensor3 ℂ n m r) :
    mode3IDFT (mode3DFT X) = X := by
  change mode3Prod (mode3Prod X (dftMatrix r)) (((r : ℂ)⁻¹) • (dftMatrix r).conjTranspose) = X
  rw [mode3Prod_mode3Prod, inv_smul_dftMatrix_conjTranspose_mul_self, mode3Prod_one]

/-- `mode3DFT (mode3IDFT Y) = Y` for every complex third-order tensor `Y : Tensor3 ℂ n m r`. -/
theorem mode3DFT_mode3IDFT (Y : Tensor3 ℂ n m r) :
    mode3DFT (mode3IDFT Y) = Y := by
  have hright : dftMatrix r * (((r : ℂ)⁻¹) • (dftMatrix r).conjTranspose) = 1 :=
    mul_eq_one_comm.mp inv_smul_dftMatrix_conjTranspose_mul_self
  change mode3Prod (mode3Prod Y (((r : ℂ)⁻¹) • (dftMatrix r).conjTranspose)) (dftMatrix r) = Y
  rw [mode3Prod_mode3Prod, hright, mode3Prod_one]

/-- Extracting the `k`-th Fourier slice of `mode3IDFT Y` recovers `frontalSlice Y k`. -/
theorem fourierComplexSlice_mode3IDFT (Y : Tensor3 ℂ n m r) (k : Fin r) :
    fourierComplexSlice (mode3IDFT Y) k = frontalSlice Y k := by
  rw [fourierComplexSlice_def, mode3DFT_mode3IDFT]

/-- **Real slice synthesis**: given a Fourier index `k₀ : Fin r` and a complex matrix
`M : Matrix (Fin n) (Fin m) ℂ`, there exists a real tensor `Δ : Tensor3 ℝ n m r` such that:
1. `fourierSlice Δ k₀ = M` and `fourierSlice Δ (-k₀) = M.map star` when `k₀ ≠ -k₀`;
2. `fourierSlice Δ k = 0` for all `k ∉ ({k₀, -k₀} : Finset (Fin r))`. -/
theorem exists_real_tensor_fourierSlice_pair (k₀ : Fin r) (M : Matrix (Fin n) (Fin m) ℂ)
    (hself : k₀ = -k₀ → ∀ i j, star (M i j) = M i j) :
    ∃ Δ : Tensor3 ℝ n m r,
      fourierSlice Δ k₀ = M ∧
      (k₀ ≠ -k₀ → fourierSlice Δ (-k₀) = M.map star) ∧
      ∀ k : Fin r, k ≠ k₀ → k ≠ -k₀ → fourierSlice Δ k = 0 := by
  let Y : Tensor3 ℂ n m r := fun i j k ↦
    if k = k₀ then M i j
    else if k = -k₀ then star (M i j)
    else 0
  have hY_conj : ∀ (i : Fin n) (j : Fin m) (k : Fin r), star (Y i j (-k)) = Y i j k := by
    intro i j k
    dsimp only [Y]
    by_cases hk1 : k = k₀
    · rw [hk1]
      by_cases hneg : -k₀ = k₀
      · simp [hneg, hself hneg.symm i j]
      · simp [hneg]
    · by_cases hk2 : k = -k₀
      · have hneg : -k₀ ≠ k₀ := hk2 ▸ hk1
        rw [hk2, neg_neg]
        simp [hneg]
      · have hn1 : -k ≠ k₀ := fun h ↦ hk2 (by rw [← h, neg_neg])
        have hn2 : -k ≠ -k₀ := fun h ↦ hk1 (neg_inj.mp h)
        simp [hk1, hk2, hn1, hn2]
  let Z : Tensor3 ℂ n m r := mode3IDFT Y
  have hZ_real : ∀ (i : Fin n) (j : Fin m) (t : Fin r), (Z i j t).im = 0 := by
    intro i j t
    have hconj : star (Z i j t) = Z i j t := by
      change star (mode3Prod Y (((r : ℂ)⁻¹) • (dftMatrix r).conjTranspose) i j t) =
        mode3Prod Y (((r : ℂ)⁻¹) • (dftMatrix r).conjTranspose) i j t
      simp only [mode3Prod_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
        smul_eq_mul, dftMatrix_apply_eq_circulantRoot_neg, star_sum, star_mul', star_inv₀,
        star_pow, ← Matrix.circulantRoot_neg_eq_star, neg_neg]
      refine (Fintype.sum_equiv (Equiv.neg (Fin r)) _ _ fun k ↦ ?_).symm
      simp only [Equiv.neg_apply, Matrix.circulantRoot_neg_eq_star, star_star,
        star_natCast]
      rw [← hY_conj i j k]
    exact Complex.conj_eq_iff_im.mp hconj
  let Δ : Tensor3 ℝ n m r := fun i j t ↦ (Z i j t).re
  have hofReal : ofRealTensor Δ = Z := by
    ext i j t
    exact Complex.ext rfl (hZ_real i j t).symm
  refine ⟨Δ, ?_, ?_, ?_⟩
  · rw [fourierSlice_def, hofReal, fourierComplexSlice_mode3IDFT]
    ext i j; simp [Y]
  · intro hne
    rw [fourierSlice_def, hofReal, fourierComplexSlice_mode3IDFT]
    ext i j; simp [Y, Ne.symm hne]
  · intro k hk1 hk2
    rw [fourierSlice_def, hofReal, fourierComplexSlice_mode3IDFT]
    ext i j; simp [Y, hk1, hk2]

end InverseDFT

end Papers.arxiv_2410_20541
