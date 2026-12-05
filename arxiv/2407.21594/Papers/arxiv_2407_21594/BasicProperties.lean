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

public import Papers.arxiv_2407_21594.Defs

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Papers.arxiv_2407_21594.SchattenAux
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Basic Properties of Stable Rank and Intrinsic Dimension

This module formalizes the geometric-decay example from Section 1 and all basic bounds,
attainment examples, block-matrix inequalities, and Gram/square-root relations for the matrix
**stable rank** `Papers.«arxiv-2407.21594».stableRank` and **intrinsic dimension**
`Papers.«arxiv-2407.21594».intrinsicDimension` from Section 2 of Ipsen and Saibaba
(`arXiv:2407.21594v2`).

## Main declarations

- **Geometric-decay example (Section 1)**:
  - `Papers.«arxiv-2407.21594».stableRank_geometricDecay_eq`,
    `Papers.«arxiv-2407.21594».stableRank_geometricDecay_ne_paper_formula`.
- **Stable rank bounds, equality cases, and block bounds (Section 2.1)**:
  - `Papers.«arxiv-2407.21594».frobenius_norm_sq_le_rank_mul_l2_opNorm_sq`,
    `Papers.«arxiv-2407.21594».one_le_stableRank`,
    `Papers.«arxiv-2407.21594».stableRank_le_rank`,
    `Papers.«arxiv-2407.21594».stableRank_le_min_card`.
  - `Papers.«arxiv-2407.21594».frobenius_norm_eq_sqrt_stableRank_mul_l2_opNorm`,
    `Papers.«arxiv-2407.21594».frobenius_norm_le_sqrt_stableRank_mul_l2_opNorm`,
    `Papers.«arxiv-2407.21594».frobenius_norm_mul_le_sqrt_min_stableRank`,
    `Papers.«arxiv-2407.21594».min_stableRank_le_min_rank`,
    `Papers.«arxiv-2407.21594».frobenius_norm_mul_le_sqrt_min_rank`.
  - `Papers.«arxiv-2407.21594».stableRank_eq_one_of_rank_eq_one`,
    `Papers.«arxiv-2407.21594».stableRank_smul_unitary`,
    `Papers.«arxiv-2407.21594».stableRank_eq_rank_of_equal_pos_singularValues`,
    `Papers.«arxiv-2407.21594».stableRank_of_isStarProjection`.
  - `Papers.«arxiv-2407.21594».stableRank_fromBlocks_zero_le`,
    `Papers.«arxiv-2407.21594».min_le_stableRank_fromBlocks_zero`.
- **Intrinsic dimension bounds, equality cases, and block bounds (Section 2.2)**:
  - `Papers.«arxiv-2407.21594».one_le_intrinsicDimension_of_posSemidef`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_le_rank_of_posSemidef`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_le_card_of_posSemidef`.
  - `Papers.«arxiv-2407.21594».intrinsicDimension_eq_one_of_rank_eq_one_of_posSemidef`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_smul_one`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_eq_rank_of_equal_pos_eigenvalues`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_of_isStarProjection`.
  - `Papers.«arxiv-2407.21594».intrinsicDimension_fromBlocks_le`.
- **Relations between intrinsic dimension and stable rank (Section 2.3)**:
  - `Papers.«arxiv-2407.21594».intrinsicDimension_conjTranspose_mul_self`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_mul_conjTranspose_self`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_eq_stableRank_sqrt`.

## Source correspondence

Corresponds to `arXiv:2407.21594v2` (Ipsen and Saibaba):
- Section 1 (Introduction, geometric-decay example, `sec1.tex:101–107`):
  `stableRank_geometricDecay_eq`, `stableRank_geometricDecay_ne_paper_formula`.
- Section 2.1 (`\label{s_st}`, including `\label{e_ftnorm}`, `\label{e_ftnorm2}` and the
  traditional rank comparison at `sec2.tex:24–37`, `\label{ex_sr2}`, and the block-diagonal
  example): `frobenius_norm_sq_le_rank_mul_l2_opNorm_sq` through
  `min_le_stableRank_fromBlocks_zero`.
- Section 2.2 (`\label{s_id}`, including `\label{ex_intdim0}`):
  `one_le_intrinsicDimension_of_posSemidef` through `intrinsicDimension_fromBlocks_le`.
- Section 2.3 (`\label{s_idsr}`): `intrinsicDimension_conjTranspose_mul_self`,
  `intrinsicDimension_mul_conjTranspose_self`, `intrinsicDimension_eq_stableRank_sqrt`.

## Formalization notes

In Section 1 of `arXiv:2407.21594v2` (`sec1.tex:101–107`), the geometric-decay example considers
an `n × n` complex matrix with singular values `1 / 2^(j - 1)` (`1 ≤ j ≤ n`) and states
`sr(A) = (4 / 3) * (1 - 1 / n)`. The squared Frobenius norm is
`∑_{j=0}^{n-1} (1 / 4)^j = (4 / 3) * (1 - 1 / 4^n)` and `‖A‖₂ = 1`, so the exact stable rank is
`(4 / 3) * (1 - 1 / 4^n) ≤ 4 / 3` (`stableRank_geometricDecay_eq`). At `n = 2`, the diagonal
matrix `diag(1, 1 / 2)` gives `sr(A) = 5 / 4`, whereas `(4 / 3) * (1 - 1 / 2) = 2 / 3 < 1`
(`stableRank_geometricDecay_ne_paper_formula`).
-/

public section

namespace Papers.arxiv_2407_21594

open Matrix
open scoped ComplexOrder Matrix

/-! ### Helper Bridges -/

section Helpers

private lemma schattenNorm_two_sq_fromBlocks_zero {𝕜 m n k l : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [Fintype l] [DecidableEq l]
    (A₁₁ : Matrix m n 𝕜) (A₂₂ : Matrix k l 𝕜) :
    schattenNorm 2 (fromBlocks A₁₁ 0 0 A₂₂) ^ 2 =
      schattenNorm 2 A₁₁ ^ 2 + schattenNorm 2 A₂₂ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  simp only [schattenNorm_two_eq_frobenius, frobenius_norm_sq_fromBlocks_zero]

private lemma l2_opNorm_eq_one_of_isStarProjection_ne_zero {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : IsStarProjection A) (hAne : A ≠ 0) :
    @Norm.norm (Matrix n n 𝕜) instL2OpNormedAddCommGroup.toNorm A = 1 := by
  open scoped Matrix.Norms.L2Operator in
  have hmul : ‖A‖ * ‖A‖ = ‖A‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self A, ← star_eq_conjTranspose,
      hA.isSelfAdjoint.star_eq, hA.isIdempotentElem.eq]
  have hpos : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hAne
  simpa only [mul_one] using mul_left_cancel₀ hpos (hmul.trans (mul_one ‖A‖).symm)

private lemma frobenius_norm_sq_of_isStarProjection {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] {A : Matrix n n 𝕜} (hA : IsStarProjection A) :
    (@Norm.norm (Matrix n n 𝕜) frobeniusSeminormedAddCommGroup.toNorm A) ^ 2 = (A.rank : ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul, ← star_eq_conjTranspose,
    hA.isSelfAdjoint.star_eq, hA.isIdempotentElem.eq, isStarProjection_re_trace_eq_rank hA]

private lemma l2_opNorm_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    0 ≤ @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A := by
  open scoped Matrix.Norms.L2Operator in exact norm_nonneg A

private lemma l2_opNorm_pos_of_ne_zero {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    0 < @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A := by
  open scoped Matrix.Norms.L2Operator in exact norm_pos_iff.mpr hA

private lemma l2_opNorm_mul_le {𝕜 m k n : Type*} [RCLike 𝕜] [Fintype m] [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm (A * B) ≤
      @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
  open scoped Matrix.Norms.L2Operator in exact l2_opNorm_mul A B

private lemma frobenius_norm_mul_le_l2_opNorm_mul {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype n]
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    @Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm (A * B) ≤
      @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix k n 𝕜) frobeniusSeminormedAddCommGroup.toNorm B := by
  classical
  have h := schattenNorm_mul_le_l2_opNorm_mul (p := 2) (by norm_num) A B
  rw [schattenNorm_two_eq_frobenius (A * B), schattenNorm_two_eq_frobenius B] at h
  exact h

private lemma frobenius_norm_mul_le_mul_l2_opNorm {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [Fintype n] [DecidableEq n]
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    @Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm (A * B) ≤
      @Norm.norm (Matrix m k 𝕜) frobeniusSeminormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
  classical
  have h := schattenNorm_mul_le_mul_l2_opNorm (p := 2) (by norm_num) A B
  rw [schattenNorm_two_eq_frobenius (A * B), schattenNorm_two_eq_frobenius A] at h
  exact h

end Helpers

/-! ### Section 1: Geometric-Decay Singular Value Example -/

section GeometricDecay

/-- For `1 ≤ n`, a square matrix `A : Matrix (Fin n) (Fin n) 𝕜` with singular values
`σⱼ(A) = (1 / 2) ^ j` for `j : Fin n` has `A.rank = n` and exact stable rank
`stableRank A = (4 / 3) * (1 - 1 / 4 ^ n) ≤ 4 / 3`. -/
theorem stableRank_geometricDecay_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hσ : ∀ j : Fin n, A.toEuclideanLin.singularValues j = (1 / 2 : ℝ) ^ (j : ℕ)) :
    A.rank = n ∧ stableRank A = (4 / 3 : ℝ) * (1 - 1 / (4 : ℝ) ^ n) ∧ stableRank A ≤ 4 / 3 := by
  have hrank : A.rank = n := by
    refine le_antisymm A.rank_le_width ?_
    have hlt : n - 1 < A.rank := by
      rw [A.rank_eq_finrank_range_toEuclideanLin,
        ← A.toEuclideanLin.singularValues_pos_iff_lt_finrank_range]
      have hmem : n - 1 < n := Nat.sub_lt hn Nat.one_pos
      rw [show (n - 1 : ℕ) = ((⟨n - 1, hmem⟩ : Fin n) : ℕ) from rfl, hσ ⟨n - 1, hmem⟩]
      positivity
    omega
  have hop : @Norm.norm (Matrix (Fin n) (Fin n) 𝕜) instL2OpNormedAddCommGroup.toNorm A = 1 := by
    open scoped Matrix.Norms.L2Operator in
    have h0 : ((⟨0, hn⟩ : Fin n) : ℕ) = 0 := rfl
    have hnorm : ‖A‖ = A.toEuclideanLin.singularValues 0 :=
      l2_opNorm_def A ▸ A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero
    simpa only [h0, pow_zero] using hnorm.trans (hσ ⟨0, hn⟩)
  have hsch : schattenNorm 2 A ^ 2 = (4 / 3 : ℝ) * (1 - 1 / (4 : ℝ) ^ n) := by
    rw [schattenNorm_two_sq]
    have hsum :
        ∑ i : Fin (Fintype.card (Fin n)), A.toEuclideanLin.singularValues i ^ 2 =
          ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (1 / 4 : ℝ) ^ j) n]
      refine Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun i ↦ ?_
      have hval : (i : ℕ) = ((finCongr (Fintype.card_fin n) i : Fin n) : ℕ) := rfl
      rw [hval, hσ (finCongr (Fintype.card_fin n) i), ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hsum, geom_sum_eq (by norm_num)]
    have hpow : (1 / 4 : ℝ) ^ n = 1 / (4 : ℝ) ^ n := by rw [one_div, inv_pow, one_div]
    rw [hpow]
    ring
  have hsr : stableRank A = (4 / 3 : ℝ) * (1 - 1 / (4 : ℝ) ^ n) := by
    open scoped Matrix.Norms.L2Operator in
    rw [stableRank_eq_schattenNorm_two_sq_div, hop, one_pow, div_one, hsch]
  have hle : stableRank A ≤ 4 / 3 := by
    rw [hsr]
    have hpos : 0 ≤ 1 / (4 : ℝ) ^ n := by positivity
    linarith
  exact ⟨hrank, hsr, hle⟩

/-- Concrete `Fin 2` counterexample for the geometric-decay example:
`A = diagonal (fun j : Fin 2 ↦ ((1 / 2 : ℝ) ^ (j : ℕ) : ℂ))` has singular values `1, 1 / 2` and
rank `2`, yet `stableRank A = 5 / 4 ≠ (4 / 3 : ℝ) * (1 - 1 / (2 : ℝ))`. -/
theorem stableRank_geometricDecay_ne_paper_formula :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      diagonal (fun j : Fin 2 ↦ ((1 / 2 : ℝ) ^ (j : ℕ) : ℂ))
    (∀ j : Fin 2, A.toEuclideanLin.singularValues j = (1 / 2 : ℝ) ^ (j : ℕ)) ∧
      A.rank = 2 ∧ stableRank A = 5 / 4 ∧
      stableRank A ≠ (4 / 3 : ℝ) * (1 - 1 / (2 : ℝ)) := by
  intro A
  have hσ : ∀ j : Fin 2, A.toEuclideanLin.singularValues j = (1 / 2 : ℝ) ^ (j : ℕ) := by
    intro j
    have hanti : Antitone fun i : Fin 2 ↦ (1 / 2 : ℝ) ^ (i : ℕ) :=
      fun a b hab ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
    have hA :
        A = (1 : unitaryGroup (Fin 2) ℂ) *
          diagonal (fun i : Fin 2 ↦ (((1 / 2 : ℝ) ^ (i : ℕ) : ℝ) : ℂ)) *
          (1 : unitaryGroup (Fin 2) ℂ) := by
      simp [A]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A
      (fun i : Fin 2 ↦ (1 / 2 : ℝ) ^ (i : ℕ)) (fun _ ↦ by positivity) hanti 1 1 hA j
  obtain ⟨hrank, hsr, -⟩ := stableRank_geometricDecay_eq (by decide) A hσ
  have hsr54 : stableRank A = 5 / 4 := by
    rw [hsr]
    norm_num
  have hne : stableRank A ≠ (4 / 3 : ℝ) * (1 - 1 / (2 : ℝ)) := by
    rw [hsr54]
    norm_num
  exact ⟨hσ, hrank, hsr54, hne⟩

end GeometricDecay

/-! ### Section 2.1: Stable Rank Bounds, Equality Cases, and Block Bounds -/

section StableRankProps

open scoped Matrix.Norms.Frobenius in
/-- Rank upper bound for the squared Frobenius norm:
`‖A‖_F ^ 2 ≤ (A.rank : ℝ) * ‖A‖_2 ^ 2`. -/
theorem frobenius_norm_sq_le_rank_mul_l2_opNorm_sq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 ≤ (A.rank : ℝ) *
      (@Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A) ^ 2 := by
  have hsch := schattenNorm_le_rank_rpow_mul_l2_opNorm (p := 2) (by norm_num) A
  have hsq : schattenNorm 2 A ^ 2 ≤
      ((A.rank : ℝ) ^ (1 / 2 : ℝ) *
        @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A) ^ 2 :=
    pow_le_pow_left₀ (schattenNorm_nonneg 2 A) hsch 2
  rw [schattenNorm_two_eq_frobenius, mul_pow, ← Real.rpow_natCast ((A.rank : ℝ) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul (Nat.cast_nonneg _)] at hsq
  simpa using hsq

/-- Every nonzero matrix has stable rank at least `1`. -/
theorem one_le_stableRank {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : A ≠ 0) : 1 ≤ stableRank A := by
  open scoped Matrix.Norms.L2Operator in
  have hop : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hle : ‖A‖ ^ 2 ≤ schattenNorm 2 A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg A) (l2_opNorm_le_schattenNorm (by norm_num) A) 2
  rw [stableRank_eq_schattenNorm_two_sq_div]
  exact (one_le_div (sq_pos_of_pos hop)).mpr hle

/-- The stable rank of any matrix is at most its classical rank. -/
theorem stableRank_le_rank {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : stableRank A ≤ (A.rank : ℝ) := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · open scoped Matrix.Norms.L2Operator in
    have hop_pos :
        0 < (@Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A) ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hA)
    rw [stableRank_def]
    exact (div_le_iff₀ hop_pos).mpr (frobenius_norm_sq_le_rank_mul_l2_opNorm_sq A)

/-- The stable rank of a matrix `A : Matrix m n 𝕜` is at most
`min (Fintype.card m) (Fintype.card n)`. -/
theorem stableRank_le_min_card {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    stableRank A ≤ (min (Fintype.card m) (Fintype.card n) : ℝ) :=
  (stableRank_le_rank A).trans
    (le_min (Nat.cast_le.mpr A.rank_le_card_height) (Nat.cast_le.mpr A.rank_le_card_width))

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius–spectral norm identity via stable rank:
`‖A‖_F = √(stableRank A) * ‖A‖_2` for every matrix `A` (including `A = 0`). -/
theorem frobenius_norm_eq_sqrt_stableRank_mul_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ = Real.sqrt (stableRank A) *
      @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hop_pos : 0 < @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A :=
      l2_opNorm_pos_of_ne_zero hA
    rw [stableRank_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg A),
      Real.sqrt_sq hop_pos.le, div_mul_cancel₀ _ hop_pos.ne']

open scoped Matrix.Norms.Frobenius in
/-- Frobenius–spectral norm upper bound via stable rank:
`‖A‖_F ≤ √(stableRank A) * ‖A‖_2`. -/
theorem frobenius_norm_le_sqrt_stableRank_mul_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ≤ Real.sqrt (stableRank A) *
      @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A :=
  (frobenius_norm_eq_sqrt_stableRank_mul_l2_opNorm A).le

open scoped Matrix.Norms.Frobenius in
/-- Submultiplicative Frobenius norm bound sharpened by stable rank:
`‖A * B‖_F ≤ √(min (stableRank A) (min (stableRank B) (stableRank (A * B)))) * ‖A‖_2 * ‖B‖_2`. -/
theorem frobenius_norm_mul_le_sqrt_min_stableRank {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    ‖A * B‖ ≤
      Real.sqrt (min (stableRank A) (min (stableRank B) (stableRank (A * B)))) *
        @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
  have hA :
      ‖A * B‖ ≤ Real.sqrt (stableRank A) *
        @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
    calc ‖A * B‖
        ≤ ‖A‖ * @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B :=
          frobenius_norm_mul_le_mul_l2_opNorm A B
      _ = Real.sqrt (stableRank A) *
            @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
            @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
          rw [frobenius_norm_eq_sqrt_stableRank_mul_l2_opNorm A]
  have hB :
      ‖A * B‖ ≤ Real.sqrt (stableRank B) *
        @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
    calc ‖A * B‖
        ≤ @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A * ‖B‖ :=
          frobenius_norm_mul_le_l2_opNorm_mul A B
      _ = @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
            (Real.sqrt (stableRank B) *
              @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B) := by
          rw [frobenius_norm_eq_sqrt_stableRank_mul_l2_opNorm B]
      _ = Real.sqrt (stableRank B) *
            @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
            @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by ring
  have hAB :
      ‖A * B‖ ≤ Real.sqrt (stableRank (A * B)) *
        @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
    calc ‖A * B‖
        = Real.sqrt (stableRank (A * B)) *
            @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm (A * B) :=
          frobenius_norm_eq_sqrt_stableRank_mul_l2_opNorm (A * B)
      _ ≤ Real.sqrt (stableRank (A * B)) *
            (@Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
              @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_mul_le A B) (Real.sqrt_nonneg _)
      _ = Real.sqrt (stableRank (A * B)) *
            @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
            @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B :=
          (mul_assoc _ _ _).symm
  rcases le_total (stableRank A) (min (stableRank B) (stableRank (A * B))) with h1 | h1
  · rw [min_eq_left h1]
    exact hA
  · rw [min_eq_right h1]
    rcases le_total (stableRank B) (stableRank (A * B)) with h2 | h2
    · rw [min_eq_left h2]
      exact hB
    · rw [min_eq_right h2]
      exact hAB

/-- Pointwise comparison showing the stable-rank minimum is at most the classical-rank minimum for
a matrix product `A * B`. -/
theorem min_stableRank_le_min_rank {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    min (stableRank A) (min (stableRank B) (stableRank (A * B))) ≤
      min (A.rank : ℝ) (min (B.rank : ℝ) ((A * B).rank : ℝ)) :=
  le_min ((min_le_left _ _).trans (stableRank_le_rank A))
    (le_min (((min_le_right _ _).trans (min_le_left _ _)).trans (stableRank_le_rank B))
      (((min_le_right _ _).trans (min_le_right _ _)).trans (stableRank_le_rank (A * B))))

open scoped Matrix.Norms.Frobenius in
/-- Traditional rank-based submultiplicative Frobenius norm bound:
`‖A * B‖_F ≤ √(min (A.rank : ℝ) (min (B.rank : ℝ) ((A * B).rank : ℝ))) * ‖A‖_2 * ‖B‖_2`. -/
theorem frobenius_norm_mul_le_sqrt_min_rank {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    ‖A * B‖ ≤
      Real.sqrt (min (A.rank : ℝ) (min (B.rank : ℝ) ((A * B).rank : ℝ))) *
        @Norm.norm (Matrix m k 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix k n 𝕜) instL2OpNormedAddCommGroup.toNorm B :=
  (frobenius_norm_mul_le_sqrt_min_stableRank A B).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (min_stableRank_le_min_rank A B))
        (l2_opNorm_nonneg A))
      (l2_opNorm_nonneg B)

/-- Every matrix of rank `1` has stable rank `1`. -/
theorem stableRank_eq_one_of_rank_eq_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} (hA : A.rank = 1) : stableRank A = 1 := by
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, rank_zero] at hA
    exact zero_ne_one hA
  refine le_antisymm ?_ (one_le_stableRank hAne)
  simpa only [hA, Nat.cast_one] using stableRank_le_rank A

/-- Any nonzero scalar multiple `α • U` of a unitary (or real orthogonal) matrix
`U : unitaryGroup n 𝕜` has stable rank and rank equal to `Fintype.card n`. -/
theorem stableRank_smul_unitary {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : 𝕜} (hα : α ≠ 0) (U : unitaryGroup n 𝕜) :
    stableRank (α • (U : Matrix n n 𝕜)) = (Fintype.card n : ℝ) ∧
      (α • (U : Matrix n n 𝕜)).rank = Fintype.card n := by
  have hU_unit : IsUnit (U : Matrix n n 𝕜) :=
    ⟨⟨U, (star U : unitaryGroup n 𝕜),
        Unitary.mul_star_self_of_mem U.2, Unitary.star_mul_self_of_mem U.2⟩, rfl⟩
  have hrank : (α • (U : Matrix n n 𝕜)).rank = Fintype.card n := by
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hα),
      rank_of_isUnit _ hU_unit]
  refine ⟨?_, hrank⟩
  rw [stableRank_smul_of_ne_zero hα]
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (U : Matrix n n 𝕜) 0, stableRank_zero, Fintype.card_eq_zero,
      Nat.cast_zero]
  · open scoped Matrix.Norms.L2Operator in
    have hop : ‖(U : Matrix n n 𝕜)‖ = 1 := l2_opNorm_unitary_eq_one U
    have hfrob :
        (@Norm.norm (Matrix n n 𝕜) frobeniusSeminormedAddCommGroup.toNorm
          (U : Matrix n n 𝕜)) ^ 2 = (Fintype.card n : ℝ) := by
      open scoped Matrix.Norms.Frobenius in
      have hU_mul : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
        simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
      rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul, hU_mul, trace_one]
      simp
    rw [stableRank_def, hfrob, hop, one_pow, div_one]

/-- A matrix of rank `r ≥ 1` whose `r` nonzero singular values are all equal to `σ > 0` has
`stableRank A = (A.rank : ℝ)`. -/
theorem stableRank_eq_rank_of_equal_pos_singularValues {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n 𝕜} (hr : 1 ≤ A.rank)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ : ∀ i < A.rank, A.toEuclideanLin.singularValues i = σ) :
    stableRank A = (A.rank : ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  have hop : ‖A‖ = σ := by
    have hnorm : ‖A‖ = A.toEuclideanLin.singularValues 0 :=
      l2_opNorm_def A ▸ A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero
    exact hnorm.trans (hσ 0 hr)
  have hsum :
      schattenNorm 2 A ^ 2 = (A.rank : ℝ) * σ ^ 2 := by
    rw [schattenNorm_two_sq]
    let S : Finset (Fin (Fintype.card n)) :=
      Finset.univ.filter fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank)]
    have htail :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ ¬ (i : ℕ) < A.rank),
          A.toEuclideanLin.singularValues i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hge : Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) ≤ (i : ℕ) := by
        rw [← A.rank_eq_finrank_range_toEuclideanLin]
        exact not_lt.mp (Finset.mem_filter.mp hi).2
      rw [A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hge,
        zero_pow two_ne_zero]
    have hhead :
        ∑ i ∈ S, A.toEuclideanLin.singularValues i ^ 2 = (S.card : ℝ) * σ ^ 2 := by
      calc ∑ i ∈ S, A.toEuclideanLin.singularValues i ^ 2
          = ∑ _i ∈ S, σ ^ 2 :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hσ i.1 (Finset.mem_filter.mp hi).2]
        _ = (S.card : ℝ) * σ ^ 2 := by simp
    have hcard : S.card = A.rank := by
      simpa only [S, min_eq_right A.rank_le_card_width] using
        (Fin.card_filter_val_lt :
          (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank).card =
            min (Fintype.card n) A.rank)
    rw [htail, add_zero, show Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank)
        = S from rfl, hhead, hcard]
  rw [stableRank_eq_schattenNorm_two_sq_div, hsum, hop,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hσ_pos.ne')]

open scoped Matrix.Norms.Frobenius in
/-- Every orthogonal projection matrix (`IsStarProjection A`, i.e. `A * A = A` and `Aᴴ = A`)
satisfies `stableRank A = ‖A‖_F ^ 2 = (A.rank : ℝ)`. -/
theorem stableRank_of_isStarProjection {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsStarProjection A) :
    stableRank A = ‖A‖ ^ 2 ∧ stableRank A = (A.rank : ℝ) := by
  have hfrob : ‖A‖ ^ 2 = (A.rank : ℝ) := frobenius_norm_sq_of_isStarProjection hA
  rcases eq_or_ne A 0 with rfl | hAne
  · simp
  · have hop := l2_opNorm_eq_one_of_isStarProjection_ne_zero hA hAne
    have hsr : stableRank A = ‖A‖ ^ 2 := by
      rw [stableRank_def, hop, one_pow, div_one]
    exact ⟨hsr, hsr.trans hfrob⟩

/-- The stable rank of a block-diagonal matrix `fromBlocks A₁₁ 0 0 A₂₂` is bounded above by
`stableRank A₁₁ + stableRank A₂₂`. -/
theorem stableRank_fromBlocks_zero_le {𝕜 m n k l : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [Fintype l] [DecidableEq l]
    (A₁₁ : Matrix m n 𝕜) (A₂₂ : Matrix k l 𝕜) :
    stableRank (fromBlocks A₁₁ 0 0 A₂₂) ≤ stableRank A₁₁ + stableRank A₂₂ := by
  open scoped Matrix.Norms.L2Operator in
  rw [stableRank_eq_schattenNorm_two_sq_div, stableRank_eq_schattenNorm_two_sq_div,
    stableRank_eq_schattenNorm_two_sq_div, schattenNorm_two_sq_fromBlocks_zero,
    l2_opNorm_fromBlocks_zero]
  rcases eq_or_ne A₁₁ 0 with rfl | h1
  · simp
  rcases eq_or_ne A₂₂ 0 with rfl | h2
  · simp
  have h1_pos : 0 < ‖A₁₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
  have h2_pos : 0 < ‖A₂₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
  have hM1 : ‖A₁₁‖ ^ 2 ≤ (max ‖A₁₁‖ ‖A₂₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hM2 : ‖A₂₂‖ ^ 2 ≤ (max ‖A₁₁‖ ‖A₂₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  rw [add_div]
  exact add_le_add
    (div_le_div_of_nonneg_left (sq_nonneg _) h1_pos hM1)
    (div_le_div_of_nonneg_left (sq_nonneg _) h2_pos hM2)

/-- The stable rank of a block-diagonal matrix `fromBlocks A₁₁ 0 0 A₂₂` is bounded below by
`min (stableRank A₁₁) (stableRank A₂₂)`. -/
theorem min_le_stableRank_fromBlocks_zero {𝕜 m n k l : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [Fintype l] [DecidableEq l]
    (A₁₁ : Matrix m n 𝕜) (A₂₂ : Matrix k l 𝕜) :
    min (stableRank A₁₁) (stableRank A₂₂) ≤ stableRank (fromBlocks A₁₁ 0 0 A₂₂) := by
  open scoped Matrix.Norms.L2Operator in
  rw [stableRank_eq_schattenNorm_two_sq_div, stableRank_eq_schattenNorm_two_sq_div,
    stableRank_eq_schattenNorm_two_sq_div, schattenNorm_two_sq_fromBlocks_zero,
    l2_opNorm_fromBlocks_zero]
  rcases eq_or_lt_of_le (le_max_of_le_left (norm_nonneg A₁₁)) with hM0 | hMpos
  · have h10 : ‖A₁₁‖ = 0 :=
      le_antisymm (hM0 ▸ le_max_left ‖A₁₁‖ ‖A₂₂‖) (norm_nonneg _)
    have h20 : ‖A₂₂‖ = 0 :=
      le_antisymm (hM0 ▸ le_max_right ‖A₁₁‖ ‖A₂₂‖) (norm_nonneg _)
    simp [norm_eq_zero.mp h10, norm_eq_zero.mp h20]
  · rcases le_total ‖A₁₁‖ ‖A₂₂‖ with h12 | h21
    · rw [max_eq_right h12]
      have h2pos : 0 < ‖A₂₂‖ ^ 2 := sq_pos_of_pos (hMpos.trans_eq (max_eq_right h12))
      refine (min_le_right _ _).trans ?_
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) h2pos.le
    · rw [max_eq_left h21]
      have h1pos : 0 < ‖A₁₁‖ ^ 2 := sq_pos_of_pos (hMpos.trans_eq (max_eq_left h21))
      refine (min_le_left _ _).trans ?_
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) h1pos.le

end StableRankProps

/-! ### Section 2.2: Intrinsic Dimension Bounds, Equality Cases, and Block Bounds -/

section IntrinsicDimensionProps

/-- Every nonzero positive semidefinite matrix has intrinsic dimension at least `1`. -/
theorem one_le_intrinsicDimension_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hAne : A ≠ 0) :
    1 ≤ intrinsicDimension A := by
  open scoped Matrix.Norms.L2Operator in
  have hop : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hle : ‖A‖ ≤ RCLike.re A.trace := by
    rw [← schattenNorm_one_eq_re_trace_of_posSemidef hA]
    exact l2_opNorm_le_schattenNorm zero_lt_one A
  rw [intrinsicDimension_def]
  exact (one_le_div hop).mpr hle

/-- The intrinsic dimension of a positive semidefinite matrix is at most its rank. -/
theorem intrinsicDimension_le_rank_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    intrinsicDimension A ≤ (A.rank : ℝ) := by
  rcases eq_or_ne A 0 with rfl | hAne
  · simp
  · open scoped Matrix.Norms.L2Operator in
    have hop : 0 < ‖A‖ := norm_pos_iff.mpr hAne
    have hle : RCLike.re A.trace ≤ (A.rank : ℝ) * ‖A‖ := by
      rw [← schattenNorm_one_eq_re_trace_of_posSemidef hA]
      simpa only [div_one, Real.rpow_one] using
        schattenNorm_le_rank_rpow_mul_l2_opNorm zero_lt_one A
    rw [intrinsicDimension_def]
    exact (div_le_iff₀ hop).mpr hle

/-- The intrinsic dimension of a positive semidefinite matrix `A : Matrix n n 𝕜` is at most
`Fintype.card n`. -/
theorem intrinsicDimension_le_card_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    intrinsicDimension A ≤ (Fintype.card n : ℝ) :=
  (intrinsicDimension_le_rank_of_posSemidef hA).trans (Nat.cast_le.mpr A.rank_le_card_width)

/-- Every positive semidefinite matrix of rank `1` has intrinsic dimension `1`. -/
theorem intrinsicDimension_eq_one_of_rank_eq_one_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hr : A.rank = 1) :
    intrinsicDimension A = 1 := by
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, rank_zero] at hr
    exact zero_ne_one hr
  refine le_antisymm ?_ (one_le_intrinsicDimension_of_posSemidef hA hAne)
  simpa only [hr, Nat.cast_one] using intrinsicDimension_le_rank_of_posSemidef hA

/-- For any positive real scalar `α > 0`, `(α : 𝕜) • (1 : Matrix n n 𝕜)` has intrinsic dimension
and rank equal to `Fintype.card n`. -/
theorem intrinsicDimension_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) :
    intrinsicDimension ((α : 𝕜) • (1 : Matrix n n 𝕜)) = (Fintype.card n : ℝ) ∧
      ((α : 𝕜) • (1 : Matrix n n 𝕜)).rank = Fintype.card n := by
  have hαk : (α : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hα.ne'
  have hrank : ((α : 𝕜) • (1 : Matrix n n 𝕜)).rank = Fintype.card n := by
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hαk), rank_one]
  refine ⟨?_, hrank⟩
  rw [intrinsicDimension_smul_of_pos hα]
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (1 : Matrix n n 𝕜) 0, intrinsicDimension_zero, Fintype.card_eq_zero,
      Nat.cast_zero]
  · open scoped Matrix.Norms.L2Operator in
    rw [intrinsicDimension_def, l2_opNorm_one, div_one, trace_one]
    simp

/-- A positive semidefinite matrix of rank `r ≥ 1` whose `r` nonzero sorted eigenvalues are all
equal to `μ > 0` has `intrinsicDimension A = (A.rank : ℝ)`. -/
theorem intrinsicDimension_eq_rank_of_equal_pos_eigenvalues {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hr : 1 ≤ A.rank)
    {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ i : Fin (Fintype.card n), (i : ℕ) < A.rank → hA.isHermitian.eigenvalues₀ i = μ) :
    intrinsicDimension A = (A.rank : ℝ) := by
  have hn_pos : 0 < Fintype.card n := lt_of_lt_of_le Nat.zero_lt_one (hr.trans A.rank_le_card_width)
  have : Nonempty n := Fintype.card_pos_iff.mp hn_pos
  open scoped Matrix.Norms.L2Operator in
  have hop : ‖A‖ = μ := by
    rw [hA.l2_opNorm_eq_eigenvalues₀_zero]
    exact hμ ⟨0, hn_pos⟩ hr
  have htr : RCLike.re A.trace = (A.rank : ℝ) * μ := by
    rw [← schattenNorm_one_eq_re_trace_of_posSemidef hA, schattenNorm_one]
    let S : Finset (Fin (Fintype.card n)) :=
      Finset.univ.filter fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank)]
    have htail :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ ¬ (i : ℕ) < A.rank),
          A.toEuclideanLin.singularValues i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [singularValues_toEuclideanLin_of_posSemidef hA]
      exact hA.eigenvalues₀_eq_zero_of_rank_le le_rfl i (not_lt.mp (Finset.mem_filter.mp hi).2)
    have hhead : ∑ i ∈ S, A.toEuclideanLin.singularValues i = (S.card : ℝ) * μ := by
      calc ∑ i ∈ S, A.toEuclideanLin.singularValues i
          = ∑ _i ∈ S, μ := Finset.sum_congr rfl fun i hi ↦ by
            rw [singularValues_toEuclideanLin_of_posSemidef hA]
            exact hμ i (Finset.mem_filter.mp hi).2
        _ = (S.card : ℝ) * μ := by simp
    have hcard : S.card = A.rank := by
      simpa only [S, min_eq_right A.rank_le_card_width] using
        (Fin.card_filter_val_lt :
          (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank).card =
            min (Fintype.card n) A.rank)
    rw [htail, add_zero, show Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank)
        = S from rfl, hhead, hcard]
  open scoped Matrix.Norms.L2Operator in
  rw [intrinsicDimension_def, htr, hop, mul_div_cancel_right₀ _ hμ_pos.ne']

/-- Every orthogonal projection matrix (`IsStarProjection A`, i.e. `A * A = A` and `Aᴴ = A`)
satisfies `intrinsicDimension A = RCLike.re A.trace = (A.rank : ℝ)`. -/
theorem intrinsicDimension_of_isStarProjection {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsStarProjection A) :
    intrinsicDimension A = RCLike.re A.trace ∧ intrinsicDimension A = (A.rank : ℝ) := by
  have htr : RCLike.re A.trace = (A.rank : ℝ) := isStarProjection_re_trace_eq_rank hA
  rcases eq_or_ne A 0 with rfl | hAne
  · simp
  · open scoped Matrix.Norms.L2Operator in
    have hop : ‖A‖ = 1 := l2_opNorm_eq_one_of_isStarProjection_ne_zero hA hAne
    have hid : intrinsicDimension A = RCLike.re A.trace := by
      rw [intrinsicDimension_def, hop, div_one]
    exact ⟨hid, hid.trans htr⟩

/-- The intrinsic dimension of a positive semidefinite block matrix is bounded above by the sum of
the intrinsic dimensions of its diagonal blocks:
`intrinsicDimension (fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂) ≤`
`intrinsicDimension A₁₁ + intrinsicDimension A₂₂`. -/
theorem intrinsicDimension_fromBlocks_le {𝕜 k l : Type*} [RCLike 𝕜]
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    {A₁₁ : Matrix k k 𝕜} {A₁₂ : Matrix k l 𝕜} {A₂₂ : Matrix l l 𝕜}
    (hA : (fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂).PosSemidef) :
    intrinsicDimension (fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂) ≤
      intrinsicDimension A₁₁ + intrinsicDimension A₂₂ := by
  have h11 : A₁₁.PosSemidef := by simpa only [toBlocks_fromBlocks₁₁] using hA.toBlocks₁₁
  have h22 : A₂₂.PosSemidef := by simpa only [toBlocks_fromBlocks₂₂] using hA.toBlocks₂₂
  set M := fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂
  rcases eq_or_ne M 0 with hM0 | hMne
  · rw [hM0, intrinsicDimension_zero]
    exact add_nonneg (intrinsicDimension_nonneg_of_posSemidef h11)
      (intrinsicDimension_nonneg_of_posSemidef h22)
  · open scoped Matrix.Norms.L2Operator in
    have htr : RCLike.re M.trace = RCLike.re A₁₁.trace + RCLike.re A₂₂.trace := by
      simp [M, trace, Fintype.sum_sum_type]
    have h11_div : RCLike.re A₁₁.trace / ‖M‖ ≤ intrinsicDimension A₁₁ := by
      rcases eq_or_ne A₁₁ 0 with rfl | h11ne
      · simp
      · have h11_pos : 0 < ‖A₁₁‖ := norm_pos_iff.mpr h11ne
        rw [intrinsicDimension_def]
        exact div_le_div_of_nonneg_left (re_trace_nonneg_of_posSemidef h11) h11_pos
          (l2_opNorm_le_fromBlocks_left A₁₁ A₁₂ A₁₂ᴴ A₂₂)
    have h22_div : RCLike.re A₂₂.trace / ‖M‖ ≤ intrinsicDimension A₂₂ := by
      rcases eq_or_ne A₂₂ 0 with rfl | h22ne
      · simp
      · have h22_pos : 0 < ‖A₂₂‖ := norm_pos_iff.mpr h22ne
        rw [intrinsicDimension_def]
        exact div_le_div_of_nonneg_left (re_trace_nonneg_of_posSemidef h22) h22_pos
          (l2_opNorm_le_fromBlocks_right A₁₁ A₁₂ A₁₂ᴴ A₂₂)
    rw [intrinsicDimension_def, htr, add_div]
    exact add_le_add h11_div h22_div

end IntrinsicDimensionProps

/-! ### Section 2.3: Relations Between Intrinsic Dimension and Stable Rank -/

section Relations

/-- For any matrix `A : Matrix m n 𝕜`, the intrinsic dimension of `Aᴴ * A` equals `stableRank A`.
-/
theorem intrinsicDimension_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    intrinsicDimension (Aᴴ * A) = stableRank A := by
  open scoped Matrix.Norms.L2Operator in
  rw [intrinsicDimension_def, ← frobenius_norm_sq_eq_re_trace_conjTranspose_mul A,
    l2_opNorm_conjTranspose_mul_self A, ← sq, stableRank_def]

/-- For any matrix `A : Matrix m n 𝕜`, the intrinsic dimension of `A * Aᴴ` equals `stableRank A`.
-/
theorem intrinsicDimension_mul_conjTranspose_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    intrinsicDimension (A * Aᴴ) = stableRank A := by
  simpa only [conjTranspose_conjTranspose, stableRank_conjTranspose] using
    intrinsicDimension_conjTranspose_mul_self Aᴴ

open scoped MatrixOrder in
/-- For any positive semidefinite matrix `A : Matrix n n 𝕜`, the intrinsic dimension of `A` equals
the stable rank of its positive semidefinite square root `CFC.sqrt A`. -/
theorem intrinsicDimension_eq_stableRank_sqrt {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    intrinsicDimension A = stableRank (CFC.sqrt A) := by
  have hS : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hmul : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [hS.isHermitian.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have h := intrinsicDimension_conjTranspose_mul_self (CFC.sqrt A)
  rwa [hmul] at h

end Relations

end Papers.arxiv_2407_21594
