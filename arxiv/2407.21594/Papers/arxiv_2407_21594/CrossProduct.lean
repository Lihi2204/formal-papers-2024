module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilse C. F. Ipsen, Arvind K. Saibaba,
   "Stable Rank and Intrinsic Dimension of Real and Complex Matrices", arXiv:2407.21594 (v2),
   https://arxiv.org/abs/2407.21594, DOI: https://doi.org/10.1137/24m1681537. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2407_21594.Defs

import Papers.arxiv_2407_21594.BasicProperties
import Papers.arxiv_2407_21594.RankEqualities
import Papers.arxiv_2407_21594.SchattenAux

/-!
# Cross-Product Rank Inequalities and Cholesky Factorizations

This module formalizes Section 4.2 of Ipsen and Saibaba (`arXiv:2407.21594v2`), establishing
cross-product inequalities for the stable rank `Papers.«arxiv-2407.21594».stableRank` and
intrinsic dimension `Papers.«arxiv-2407.21594».intrinsicDimension`, an explicit strict-decay
diagonal family, and the pivoted Cholesky and square-root factorization analysis together with
its sharp `1`-stable-rank companion bound and lower-triangular counterexample.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2407.21594»`:
- **Cross-product inequalities (Section 4.2)**:
  - `stableRank_conjTranspose_mul_self_le`: `stableRank (Aᴴ * A) ≤ stableRank A`.
  - `stableRank_mul_conjTranspose_self_le`: `stableRank (A * Aᴴ) ≤ stableRank A`.
  - `intrinsicDimension_conjTranspose_mul_self_le`: for positive semidefinite `A`,
    `intrinsicDimension (Aᴴ * A) = stableRank A ≤ intrinsicDimension A`.
  - `crossProduct_strict_lt_example`: explicit `n × n` positive-definite diagonal family
    exhibiting strict drops `stableRank (Aᴴ * A) < stableRank A` and
    `intrinsicDimension (Aᴴ * A) < intrinsicDimension A`.
- **Pivoted Cholesky and square-root remarks (Section 4.2)**:
  - `intrinsicDimension_eq_stableRank_of_unitary_conj_eq_mul_conjTranspose`: universal identity
    `intrinsicDimension A = stableRank L` whenever `Uᴴ * A * U = L * Lᴴ`.
  - `intrinsicDimension_le_of_unitary_conj_eq_mul_conjTranspose`: Hermitian positive semidefinite
    factor bound `intrinsicDimension A ≤ intrinsicDimension L`.
  - `intrinsicDimension_le_intrinsicDimension_sqrt`: square-root bound
    `intrinsicDimension A ≤ intrinsicDimension (CFC.sqrt A)`.
  - `intrinsicDimension_le_pStableRank_one_of_unitary_conj_eq_mul_conjTranspose`: sharp
    general-factor bound `intrinsicDimension A ≤ pStableRank 1 L` for arbitrary `L` with
    `Uᴴ * A * U = L * Lᴴ`.
  - `exists_cholesky_factor_intrinsicDimension_lt`: `2 × 2` positive-definite real Cholesky
    counterexample with positive diagonal showing
    `intrinsicDimension L < 1 ≤ intrinsicDimension A`.

## Source correspondence

Corresponds to Section 4.2 (`\label{s_cross}`) of `arXiv:2407.21594v2`:
- Theorem `\label{t_eq1}`: `stableRank_conjTranspose_mul_self_le`,
  `stableRank_mul_conjTranspose_self_le`, `intrinsicDimension_conjTranspose_mul_self_le`.
- Unlabelled example: `crossProduct_strict_lt_example`.
- Unlabelled remark on pivoted Cholesky / square-root factors:
  `intrinsicDimension_eq_stableRank_of_unitary_conj_eq_mul_conjTranspose`,
  `intrinsicDimension_le_of_unitary_conj_eq_mul_conjTranspose`,
  `intrinsicDimension_le_intrinsicDimension_sqrt`,
  `intrinsicDimension_le_pStableRank_one_of_unitary_conj_eq_mul_conjTranspose`,
  `exists_cholesky_factor_intrinsicDimension_lt`.

## Formalization notes

In Section 4.2 (remark on Cholesky factors) of `arXiv:2407.21594v2`, the paper states that for a
Hermitian positive semidefinite matrix `A` with pivoted Cholesky factorization `P* A P = L L*`,
one has `intdim(A) ≤ intdim(L)`. Because a Cholesky factor `L` is lower triangular and not in
general Hermitian positive semidefinite, `re Tr(L) / ‖L‖₂` can be strictly smaller than
`intdim(A)`, even for an unpivoted positive-diagonal Cholesky factor of a positive-definite real
matrix (`exists_cholesky_factor_intrinsicDimension_lt`). What holds universally is
`intdim(A) = sr(L)` (`intrinsicDimension_eq_stableRank_of_unitary_conj_eq_mul_conjTranspose`) and
the sharp `1`-stable-rank bound `intdim(A) ≤ sr₁(L) = ‖L‖₁ / ‖L‖₂`
(`intrinsicDimension_le_pStableRank_one_of_unitary_conj_eq_mul_conjTranspose`). When `L` is also
Hermitian positive semidefinite (in particular `L = A^{1/2}`), `sr₁(L) = intdim(L)` and
`intdim(A) ≤ intdim(L)` holds (`intrinsicDimension_le_of_unitary_conj_eq_mul_conjTranspose`,
`intrinsicDimension_le_intrinsicDimension_sqrt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21594

open Matrix
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Private Helper Lemmas -/

section Helpers

private lemma l2_opNorm_diagonal_of_nonneg_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hdmax : ∃ i, d i = 1)
    (hdle : ∀ i, d i ≤ 1) : ‖diagonal (fun i : n ↦ (d i : 𝕜))‖ = 1 := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    simpa [RCLike.norm_ofReal, abs_of_nonneg (hd i)] using hdle i
  · obtain ⟨i₀, hi₀⟩ := hdmax
    have h1 : ‖((d i₀ : ℝ) : 𝕜)‖ = 1 := by simp [hi₀]
    exact h1 ▸ norm_le_pi_norm (fun i : n ↦ (d i : 𝕜)) i₀

private lemma stableRank_diagonal_of_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hdmax : ∃ i, d i = 1) (hdle : ∀ i, d i ≤ 1) :
    stableRank (diagonal (fun i : n ↦ (d i : 𝕜))) = ∑ i : n, d i ^ 2 := by
  rw [stableRank_eq_schattenNorm_two_sq_div,
    l2_opNorm_diagonal_of_nonneg_le_one hd hdmax hdle, one_pow, div_one, schattenNorm_diagonal]
  have hsum_nonneg : 0 ≤ ∑ i : n, ‖(d i : 𝕜)‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nonneg]
  norm_num

private lemma intrinsicDimension_diagonal_of_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hdmax : ∃ i, d i = 1)
    (hdle : ∀ i, d i ≤ 1) :
    intrinsicDimension (diagonal (fun i : n ↦ (d i : 𝕜))) = ∑ i : n, d i := by
  rw [intrinsicDimension_def, l2_opNorm_diagonal_of_nonneg_le_one hd hdmax hdle, div_one,
    trace_diagonal, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

end Helpers

/-! ### Section 4.2: Rank of a Cross Product -/

section CrossProduct

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- **Cross-product stable rank inequality** (source Gram matrix):
`stableRank (Aᴴ * A) ≤ stableRank A`. -/
theorem stableRank_conjTranspose_mul_self_le [DecidableEq n] (A : Matrix m n 𝕜) :
    stableRank (Aᴴ * A) ≤ stableRank A := by
  classical
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hsn : schattenNorm 2 (Aᴴ * A) ≤ ‖A‖ * schattenNorm 2 A := by
      simpa only [l2_opNorm_conjTranspose] using
        schattenNorm_mul_le_l2_opNorm_mul (by norm_num : (0 : ℝ) < 2) Aᴴ A
    have hsn_sq : schattenNorm 2 (Aᴴ * A) ^ 2 ≤ ‖A‖ ^ 2 * schattenNorm 2 A ^ 2 := by
      have h0 := pow_le_pow_left₀ (schattenNorm_nonneg 2 (Aᴴ * A)) hsn 2
      rwa [mul_pow] at h0
    have hop_sq : ‖Aᴴ * A‖ ^ 2 = ‖A‖ ^ 2 * ‖A‖ ^ 2 := by
      rw [l2_opNorm_conjTranspose_mul_self, ← sq, sq]
    rw [stableRank_eq_schattenNorm_two_sq_div, stableRank_eq_schattenNorm_two_sq_div, hop_sq]
    exact div_le_div_iff₀ (mul_pos (sq_pos_of_pos hAn) (sq_pos_of_pos hAn)) (sq_pos_of_pos hAn)
      |>.mpr (by nlinarith)

/-- **Cross-product stable rank inequality** (target Gram matrix):
`stableRank (A * Aᴴ) ≤ stableRank A`. -/
theorem stableRank_mul_conjTranspose_self_le [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) : stableRank (A * Aᴴ) ≤ stableRank A := by
  simpa only [conjTranspose_conjTranspose, stableRank_conjTranspose] using
    stableRank_conjTranspose_mul_self_le Aᴴ

/-- **Cross-product intrinsic dimension identity and inequality**: for a positive semidefinite
matrix `A`, `intrinsicDimension (Aᴴ * A) = stableRank A` and
`stableRank A ≤ intrinsicDimension A`. -/
theorem intrinsicDimension_conjTranspose_mul_self_le [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    intrinsicDimension (Aᴴ * A) = stableRank A ∧
      stableRank A ≤ intrinsicDimension A := by
  refine ⟨intrinsicDimension_conjTranspose_mul_self A, ?_⟩
  rcases eq_or_ne A 0 with rfl | hAne
  · simp
  · have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hAne
    have htr : RCLike.re (Aᴴ * A).trace ≤ ‖A‖ * RCLike.re A.trace := by
      simpa only [l2_opNorm_conjTranspose] using
        re_trace_mul_le_l2_opNorm_mul_re_trace_of_posSemidef (A := Aᴴ) hA
    rw [← intrinsicDimension_conjTranspose_mul_self A, intrinsicDimension_def,
      intrinsicDimension_def, l2_opNorm_conjTranspose_mul_self, ← sq]
    exact (div_le_div_iff₀ (sq_pos_of_pos hAn) hAn).mpr (by nlinarith)

/-- **Strict cross-product decrease example**: for `n ≥ 2` and `0 < α < 1`, the positive-definite
diagonal matrix `A = diagonal (fun i : Fin n ↦ if i.val = 0 then 1 else α)` satisfies
`stableRank (Aᴴ * A) < stableRank A` and
`intrinsicDimension (Aᴴ * A) < intrinsicDimension A`. -/
theorem crossProduct_strict_lt_example {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    let A : Matrix (Fin n) (Fin n) ℝ :=
      diagonal (fun i : Fin n ↦ if i.val = 0 then (1 : ℝ) else α)
    A.PosDef ∧ A.PosSemidef ∧
      stableRank A = 1 + ((n - 1 : ℕ) : ℝ) * α ^ 2 ∧
      stableRank (Aᴴ * A) = 1 + ((n - 1 : ℕ) : ℝ) * α ^ 4 ∧
      stableRank (Aᴴ * A) < stableRank A ∧
      intrinsicDimension A = 1 + ((n - 1 : ℕ) : ℝ) * α ∧
      intrinsicDimension (Aᴴ * A) = 1 + ((n - 1 : ℕ) : ℝ) * α ^ 2 ∧
      intrinsicDimension (Aᴴ * A) < intrinsicDimension A := by
  let d : Fin n → ℝ := fun i ↦ if i.val = 0 then 1 else α
  let A : Matrix (Fin n) (Fin n) ℝ := diagonal d
  have hpos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hpos⟩
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by dsimp only [d]; split_ifs <;> linarith
  have hd_le_one : ∀ i, d i ≤ 1 := fun i ↦ by dsimp only [d]; split_ifs <;> linarith
  have hsum_pow (c : ℝ) :
      ∑ i : Fin n, (if i.val = 0 then (1 : ℝ) else c) = 1 + ((n - 1 : ℕ) : ℝ) * c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : (if i₀.val = 0 then (1 : ℝ) else c) = 1 := by simp [i₀]
    have herase : ∑ i ∈ Finset.univ.erase i₀, (if i.val = 0 then (1 : ℝ) else c) =
        ((n - 1 : ℕ) : ℝ) * c := by
      have hterm (i : Fin n) (hi : i ∈ Finset.univ.erase i₀) :
          (if i.val = 0 then (1 : ℝ) else c) = c := by
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hval : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [hval]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul]
    rw [h0, herase]
  have hA_pd : A.PosDef := posDef_diagonal_iff.mpr fun i ↦ by
    dsimp only [d]; split_ifs <;> linarith
  have hA_sr : stableRank A = 1 + ((n - 1 : ℕ) : ℝ) * α ^ 2 := by
    have h := stableRank_diagonal_of_nonneg (𝕜 := ℝ) hd_nonneg ⟨i₀, by simp [d, i₀]⟩ hd_le_one
    have hsq (i : Fin n) : d i ^ 2 = if i.val = 0 then (1 : ℝ) else α ^ 2 := by
      dsimp only [d]; split_ifs <;> norm_num
    simpa only [RCLike.ofReal_real_eq_id, id_eq, hsq, hsum_pow] using h
  have hAA_eq : Aᴴ * A = diagonal (fun i : Fin n ↦ if i.val = 0 then (1 : ℝ) else α ^ 2) := by
    rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose, diagonal_mul_diagonal]
    congr 1; funext i; dsimp only [d]; split_ifs <;> ring
  have hd2_nonneg : ∀ i : Fin n, 0 ≤ if i.val = 0 then (1 : ℝ) else α ^ 2 := fun i ↦ by
    split_ifs <;> positivity
  have hd2_le_one : ∀ i : Fin n, (if i.val = 0 then (1 : ℝ) else α ^ 2) ≤ 1 := fun i ↦ by
    split_ifs <;> nlinarith
  have hAA_sr : stableRank (Aᴴ * A) = 1 + ((n - 1 : ℕ) : ℝ) * α ^ 4 := by
    rw [hAA_eq]
    have h := stableRank_diagonal_of_nonneg (𝕜 := ℝ) hd2_nonneg ⟨i₀, by simp [i₀]⟩ hd2_le_one
    have hsq (i : Fin n) : (if i.val = 0 then (1 : ℝ) else α ^ 2) ^ 2 =
        if i.val = 0 then (1 : ℝ) else α ^ 4 := by
      split_ifs <;> ring
    simpa only [RCLike.ofReal_real_eq_id, id_eq, hsq, hsum_pow] using h
  have hA_id : intrinsicDimension A = 1 + ((n - 1 : ℕ) : ℝ) * α := by
    have h := intrinsicDimension_diagonal_of_nonneg (𝕜 := ℝ) hd_nonneg ⟨i₀, by simp [d, i₀]⟩
      hd_le_one
    simpa only [RCLike.ofReal_real_eq_id, id_eq, d, hsum_pow] using h
  have hAA_id : intrinsicDimension (Aᴴ * A) = 1 + ((n - 1 : ℕ) : ℝ) * α ^ 2 := by
    rw [hAA_eq]
    have h := intrinsicDimension_diagonal_of_nonneg (𝕜 := ℝ) hd2_nonneg ⟨i₀, by simp [i₀]⟩
      hd2_le_one
    simpa only [RCLike.ofReal_real_eq_id, id_eq, hsum_pow] using h
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hα2_lt : α ^ 2 < α := by nlinarith
  have hα4_lt : α ^ 4 < α ^ 2 := by nlinarith [sq_pos_of_pos hα₀]
  exact ⟨hA_pd, hA_pd.posSemidef, hA_sr, hAA_sr, by rw [hAA_sr, hA_sr]; nlinarith,
    hA_id, hAA_id, by rw [hAA_id, hA_id]; nlinarith⟩

/-- **Intrinsic dimension of a unitary-conjugate Gram factorization**: if `U` is unitary (in
particular, a permutation matrix) and `Uᴴ * A * U = L * Lᴴ`, then
`intrinsicDimension A = stableRank L`. -/
theorem intrinsicDimension_eq_stableRank_of_unitary_conj_eq_mul_conjTranspose [DecidableEq n]
    {A L : Matrix n n 𝕜} (U : unitaryGroup n 𝕜)
    (h : (U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜) = L * Lᴴ) :
    intrinsicDimension A = stableRank L := by
  calc intrinsicDimension A
      = intrinsicDimension ((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)) :=
        (intrinsicDimension_unitary_conj A U).symm
    _ = intrinsicDimension (L * Lᴴ) := by rw [h]
    _ = intrinsicDimension ((Lᴴ)ᴴ * Lᴴ) := by rw [conjTranspose_conjTranspose]
    _ = stableRank Lᴴ := intrinsicDimension_conjTranspose_mul_self Lᴴ
    _ = stableRank L := stableRank_conjTranspose L

/-- **Intrinsic dimension bound for a positive semidefinite factor**: if `U` is unitary,
`Uᴴ * A * U = L * Lᴴ`, and `L` is positive semidefinite, then
`intrinsicDimension A ≤ intrinsicDimension L`. -/
theorem intrinsicDimension_le_of_unitary_conj_eq_mul_conjTranspose [DecidableEq n]
    {A L : Matrix n n 𝕜} (hL : L.PosSemidef) (U : unitaryGroup n 𝕜)
    (h : (U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜) = L * Lᴴ) :
    intrinsicDimension A ≤ intrinsicDimension L := by
  rw [intrinsicDimension_eq_stableRank_of_unitary_conj_eq_mul_conjTranspose U h]
  exact (intrinsicDimension_conjTranspose_mul_self_le hL).2

/-- **Intrinsic dimension bound for the positive semidefinite square root**: for any positive
semidefinite matrix `A`, `intrinsicDimension A ≤ intrinsicDimension (CFC.sqrt A)`. -/
theorem intrinsicDimension_le_intrinsicDimension_sqrt [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    intrinsicDimension A ≤ intrinsicDimension (CFC.sqrt A) := by
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hfac : ((1 : unitaryGroup n 𝕜) : Matrix n n 𝕜)ᴴ * A *
      ((1 : unitaryGroup n 𝕜) : Matrix n n 𝕜) = CFC.sqrt A * (CFC.sqrt A)ᴴ := by
    simp [hsqrt_psd.isHermitian.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  exact intrinsicDimension_le_of_unitary_conj_eq_mul_conjTranspose hsqrt_psd 1 hfac

/-- **Sharp `1`-stable-rank bound for a unitary-conjugate Gram factorization**: if `U` is unitary
(in particular, a permutation matrix) and `Uᴴ * A * U = L * Lᴴ`, then
`intrinsicDimension A ≤ pStableRank 1 L`, even when `L` is not Hermitian positive semidefinite. -/
theorem intrinsicDimension_le_pStableRank_one_of_unitary_conj_eq_mul_conjTranspose [DecidableEq n]
    {A L : Matrix n n 𝕜} (U : unitaryGroup n 𝕜)
    (h : (U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜) = L * Lᴴ) :
    intrinsicDimension A ≤ pStableRank 1 L := by
  rw [intrinsicDimension_eq_stableRank_of_unitary_conj_eq_mul_conjTranspose U h]
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · have hLn : 0 < ‖L‖ := norm_pos_iff.mpr hL
    have hsum : schattenNorm 2 L ^ 2 ≤ ‖L‖ * schattenNorm 1 L := by
      have h1 : schattenNorm 1 (Lᴴ * L) = schattenNorm 2 L ^ 2 := by
        simpa only [mul_one] using schattenNorm_conjTranspose_mul_self zero_lt_one L
      rw [← h1]
      simpa only [l2_opNorm_conjTranspose] using
        schattenNorm_mul_le_l2_opNorm_mul zero_lt_one Lᴴ L
    rw [stableRank_eq_schattenNorm_two_sq_div, pStableRank_def, Real.rpow_one, Real.rpow_one]
    exact (div_le_div_iff₀ (sq_pos_of_pos hLn) hLn).mpr (by nlinarith)

/-- **Lower-triangular Cholesky factor counterexample**: there exist a positive-definite `2 × 2`
real matrix `A`, a lower-triangular factor `L` with strictly positive diagonal, and a permutation
matrix `P` (`Pᵀ * A * P = L * Lᵀ`) such that
`intrinsicDimension L < 1 ≤ intrinsicDimension A`. -/
theorem exists_cholesky_factor_intrinsicDimension_lt :
    ∃ (A L : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2)),
      let P : Matrix (Fin 2) (Fin 2) ℝ := σ.permMatrix ℝ
      A.PosDef ∧ L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧
        Pᵀ * A * P = L * Lᵀ ∧
        1 ≤ intrinsicDimension A ∧ intrinsicDimension L < 1 ∧
        intrinsicDimension L < intrinsicDimension A := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 1 / 4]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
  refine ⟨A, L, 1, ?_⟩
  dsimp only
  have hP : (1 : Equiv.Perm (Fin 2)).permMatrix ℝ = 1 := permMatrix_one
  have hA_eq : A = Matrix.of ![![(1 : ℝ), 1], ![1, 17 / 16]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, L, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply] <;> norm_num
  have hA_pd : A.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hA_eq]
    · have hquad : star x ⬝ᵥ A *ᵥ x = (x 0 + x 1) ^ 2 + (1 / 16 : ℝ) * x 1 ^ 2 := by
        simp only [hA_eq, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hquad]
      by_contra hle
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hL_diag : ∀ i, 0 < L i i := fun i ↦ by
    fin_cases i <;> norm_num [L]
  have hPAP : ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ)ᵀ * A *
      (1 : Equiv.Perm (Fin 2)).permMatrix ℝ = L * Lᵀ := by
    rw [hP, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hA_id_ge : 1 ≤ intrinsicDimension A := by
    have hAne : A ≠ 0 := by
      intro h0
      have h00 := congrFun (congrFun h0 0) 0
      norm_num [hA_eq] at h00
    exact one_le_intrinsicDimension_of_posSemidef hA_pd.posSemidef hAne
  have hL_id_lt : intrinsicDimension L < 1 := by
    have hLtr : RCLike.re L.trace = 5 / 4 := by
      simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, L,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    let e₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hLe₀_sq : ‖L.toEuclideanLin e₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (L.toEuclideanLin e₀).ofLp 0 = 1 := by
        simp [e₀, toEuclideanLin, toLpLin_apply, L]
      have h1 : (L.toEuclideanLin e₀).ofLp 1 = 1 := by
        simp [e₀, toEuclideanLin, toLpLin_apply, L]
      rw [h0, h1]
      norm_num
    have hL_norm_gt : 5 / 4 < ‖L‖ := by
      have hmul := L.l2_opNorm_mulVec e₀
      rw [he₀, mul_one] at hmul
      have hsq : (2 : ℝ) ≤ ‖L‖ ^ 2 := by
        rw [← hLe₀_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
      nlinarith [norm_nonneg L]
    rw [intrinsicDimension_def, hLtr]
    exact (div_lt_one (by linarith)).mpr hL_norm_gt
  exact ⟨hA_pd, hL_tri, hL_diag, hPAP, hA_id_ge, hL_id_lt, hL_id_lt.trans_le hA_id_ge⟩

end CrossProduct

end Papers.arxiv_2407_21594
