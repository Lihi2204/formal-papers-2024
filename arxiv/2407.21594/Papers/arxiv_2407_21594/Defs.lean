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

public import PaperLib.Analysis.Matrix.SchattenNorm

import Papers.arxiv_2407_21594.SchattenAux

/-!
# Stable Rank, Intrinsic Dimension, and `p`-Stable Rank Definitions

This module defines the matrix **stable rank** `Papers.«arxiv-2407.21594».stableRank`,
**intrinsic dimension** `Papers.«arxiv-2407.21594».intrinsicDimension`, real-exponent
**`p`-stable rank** `Papers.«arxiv-2407.21594».pStableRank`, and extended-exponent
**`p`-stable rank** `Papers.«arxiv-2407.21594».pStableRankENN` for real and complex matrices over
`[RCLike 𝕜]`, together with their definitional, scaling, and conjugate-transpose APIs, following
Sections 2.1, 2.2, and 5.2 of Ilse C. F. Ipsen and Arvind K. Saibaba, *Stable Rank and Intrinsic
Dimension of Real and Complex Matrices* (`arXiv:2407.21594v2`).

All definitions operate directly on Mathlib's `Matrix`, `Matrix.Norms.Frobenius`,
`Matrix.Norms.L2Operator`, and `Matrix.schattenNorm`.

## Main declarations

- **Stable rank (Section 2.1)**:
  - `Papers.«arxiv-2407.21594».stableRank`, `stableRank_def`, `stableRank_zero`,
    `stableRank_nonneg`, `stableRank_eq_zero_iff`, `stableRank_smul_of_ne_zero`,
    `stableRank_conjTranspose`, `stableRank_eq_schattenNorm_two_sq_div`.
- **Intrinsic dimension (Section 2.2)**:
  - `Papers.«arxiv-2407.21594».intrinsicDimension`, `intrinsicDimension_def`,
    `intrinsicDimension_zero`, `intrinsicDimension_nonneg_of_posSemidef`,
    `intrinsicDimension_smul_of_pos`, `intrinsicDimension_eq_zero_iff_of_posSemidef`.
- **`p`-stable rank (Section 5.2)**:
  - `Papers.«arxiv-2407.21594».pStableRank`, `pStableRank_def`, `pStableRank_zero`,
    `pStableRank_nonneg`, `pStableRank_eq_zero_iff`, `pStableRank_rpow_one_div`,
    `pStableRank_smul_of_ne_zero`, `pStableRank_conjTranspose`,
    `pStableRank_eq_sum_singularValues_div`.
  - `Papers.«arxiv-2407.21594».pStableRankENN`, `pStableRankENN_def`,
    `pStableRankENN_zero_exp`, `pStableRankENN_top_exp`, `pStableRankENN_top_eq_one`,
    `pStableRankENN_ofReal`, `pStableRankENN_zero_matrix`.

## Source correspondence

Corresponds to `arXiv:2407.21594v2` (Ipsen and Saibaba):
- Section 2.1 (`\label{s_st}`): `stableRank`.
- Section 2.2 (`\label{s_id}`): `intrinsicDimension`.
- Section 5.2 (`\label{d_pstable}` and remark on `p = 0, ∞`): `pStableRank`, `pStableRankENN`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21594

open Matrix
open scoped ComplexOrder ENNReal Matrix

/-! ### Core Definitions: Stable Rank, Intrinsic Dimension, and `p`-Stable Rank -/

section StableRankDef

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The **stable rank** of a matrix `A : Matrix m n 𝕜`, defined as `‖A‖_F ^ 2 / ‖A‖_2 ^ 2`
(taking the value `0` at `A = 0` by totalized division). -/
def stableRank (A : Matrix m n 𝕜) : ℝ :=
  (@Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm A) ^ 2 /
    (@Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A) ^ 2

/-- Definitional expansion of `stableRank`. -/
theorem stableRank_def (A : Matrix m n 𝕜) :
    stableRank A =
      (@Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm A) ^ 2 /
        (@Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A) ^ 2 := by rfl

/-- The stable rank of the zero matrix is `0`. -/
@[simp, grind =]
theorem stableRank_zero : stableRank (0 : Matrix m n 𝕜) = 0 := by
  have h0 : @Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm 0 = 0 := by
    open scoped Matrix.Norms.Frobenius in exact norm_zero
  rw [stableRank_def, h0]
  simp

/-- The stable rank of any matrix is nonnegative. -/
theorem stableRank_nonneg (A : Matrix m n 𝕜) : 0 ≤ stableRank A := by
  rw [stableRank_def]; positivity

/-- The stable rank of a matrix vanishes if and only if the matrix is zero. -/
@[simp]
theorem stableRank_eq_zero_iff {A : Matrix m n 𝕜} : stableRank A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ stableRank_zero⟩
  rw [stableRank_def, div_eq_zero_iff] at h
  rcases h with hf | hop
  · open scoped Matrix.Norms.Frobenius in
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hf)
  · open scoped Matrix.Norms.L2Operator in
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hop)

/-- Scale invariance of the stable rank for nonzero scalars `c ≠ 0`. -/
theorem stableRank_smul_of_ne_zero {c : 𝕜} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    stableRank (c • A) = stableRank A := by
  rw [stableRank_def, stableRank_def]
  have hf :
      @Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm (c • A) =
        ‖c‖ * @Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm A := by
    open scoped Matrix.Norms.Frobenius in exact norm_smul c A
  have hop :
      @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm (c • A) =
        ‖c‖ * @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A := by
    open scoped Matrix.Norms.L2Operator in exact norm_smul c A
  rw [hf, hop, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

/-- Conjugate-transpose invariance of the stable rank. -/
@[simp]
theorem stableRank_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) :
    stableRank Aᴴ = stableRank A := by
  rw [stableRank_def, stableRank_def]
  have hf :
      @Norm.norm (Matrix n m 𝕜) frobeniusSeminormedAddCommGroup.toNorm Aᴴ =
        @Norm.norm (Matrix m n 𝕜) frobeniusSeminormedAddCommGroup.toNorm A := by
    open scoped Matrix.Norms.Frobenius in exact frobenius_norm_conjTranspose A
  have hop :
      @Norm.norm (Matrix n m 𝕜) instL2OpNormedAddCommGroup.toNorm Aᴴ =
        @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A := by
    open scoped Matrix.Norms.L2Operator in exact l2_opNorm_conjTranspose A
  rw [hf, hop]

/-- Expression for `stableRank` in terms of the Schatten `2`-norm and Euclidean operator norm. -/
theorem stableRank_eq_schattenNorm_two_sq_div (A : Matrix m n 𝕜) :
    open scoped Matrix.Norms.L2Operator in
    stableRank A = schattenNorm 2 A ^ 2 / ‖A‖ ^ 2 := by
  rw [stableRank_def, schattenNorm_two_eq_frobenius]

end StableRankDef

section IntrinsicDimensionDef

open scoped Matrix.Norms.L2Operator

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The **intrinsic dimension** of a square matrix `A : Matrix n n 𝕜`, defined as
`re Tr(A) / ‖A‖` under `Matrix.Norms.L2Operator` (taking the value `0` at `A = 0` by totalized
division; intended for Hermitian positive semidefinite matrices). -/
def intrinsicDimension (A : Matrix n n 𝕜) : ℝ :=
  RCLike.re A.trace / ‖A‖

/-- Definitional expansion of `intrinsicDimension`. -/
theorem intrinsicDimension_def (A : Matrix n n 𝕜) :
    intrinsicDimension A = RCLike.re A.trace / ‖A‖ := by rfl

/-- The intrinsic dimension of the zero matrix is `0`. -/
@[simp, grind =]
theorem intrinsicDimension_zero : intrinsicDimension (0 : Matrix n n 𝕜) = 0 := by
  simp [intrinsicDimension_def]

/-- The intrinsic dimension of a positive semidefinite matrix is nonnegative. -/
theorem intrinsicDimension_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 ≤ intrinsicDimension A :=
  div_nonneg (re_trace_nonneg_of_posSemidef hA) (norm_nonneg A)

/-- Positive real scaling preserves `intrinsicDimension`. -/
theorem intrinsicDimension_smul_of_pos {c : ℝ} (hc : 0 < c) (A : Matrix n n 𝕜) :
    intrinsicDimension ((c : 𝕜) • A) = intrinsicDimension A := by
  rw [intrinsicDimension_def, intrinsicDimension_def, trace_smul, smul_eq_mul,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
    norm_smul, RCLike.norm_ofReal, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- For a positive semidefinite matrix `A`, `intrinsicDimension A = 0 ↔ A = 0`. -/
theorem intrinsicDimension_eq_zero_iff_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    intrinsicDimension A = 0 ↔ A = 0 := by
  rw [intrinsicDimension_def, div_eq_zero_iff, re_trace_eq_zero_iff_of_posSemidef hA,
    norm_eq_zero, or_self]

end IntrinsicDimensionDef

section PStableRankDef

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The **`p`-stable rank** of a matrix `A : Matrix m n 𝕜` for real exponent `p`, defined as
`(schattenNorm p A) ^ p / ‖A‖ ^ p` under `Matrix.Norms.L2Operator` (taking the value `0` at
`A = 0` for `p > 0`). -/
def pStableRank (p : ℝ) (A : Matrix m n 𝕜) : ℝ :=
  (schattenNorm p A) ^ p / ‖A‖ ^ p

/-- Definitional expansion of `pStableRank`. -/
theorem pStableRank_def (p : ℝ) (A : Matrix m n 𝕜) :
    pStableRank p A = (schattenNorm p A) ^ p / ‖A‖ ^ p := by rfl

/-- The `p`-stable rank of the zero matrix is `0` for `p > 0`. -/
@[simp]
theorem pStableRank_zero {p : ℝ} (hp : 0 < p) : pStableRank p (0 : Matrix m n 𝕜) = 0 := by
  simp [pStableRank_def, schattenNorm_zero hp, Real.zero_rpow hp.ne']

/-- The `p`-stable rank of any matrix is nonnegative for every real exponent `p`. -/
theorem pStableRank_nonneg (p : ℝ) (A : Matrix m n 𝕜) : 0 ≤ pStableRank p A :=
  div_nonneg (Real.rpow_nonneg (schattenNorm_nonneg p A) p) (Real.rpow_nonneg (norm_nonneg A) p)

/-- For `p > 0`, the `p`-stable rank vanishes if and only if the matrix is zero. -/
@[simp]
theorem pStableRank_eq_zero_iff {p : ℝ} (hp : 0 < p) {A : Matrix m n 𝕜} :
    pStableRank p A = 0 ↔ A = 0 := by
  rw [pStableRank_def, div_eq_zero_iff,
    Real.rpow_eq_zero (schattenNorm_nonneg p A) hp.ne',
    Real.rpow_eq_zero (norm_nonneg A) hp.ne',
    schattenNorm_eq_zero_iff hp, norm_eq_zero, or_self]

/-- The `p`-th root of `pStableRank p A` equals `schattenNorm p A / ‖A‖` for `p > 0` and
every matrix `A` (including `A = 0`). -/
theorem pStableRank_rpow_one_div {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    (pStableRank p A) ^ (1 / p) = schattenNorm p A / ‖A‖ := by
  rw [pStableRank_def,
    Real.div_rpow (Real.rpow_nonneg (schattenNorm_nonneg p A) p)
      (Real.rpow_nonneg (norm_nonneg A) p),
    ← Real.rpow_mul (schattenNorm_nonneg p A), ← Real.rpow_mul (norm_nonneg A),
    mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one]

/-- Scale invariance of `pStableRank` for `p > 0` and nonzero scalars `c ≠ 0`. -/
theorem pStableRank_smul_of_ne_zero {p : ℝ} (hp : 0 < p) {c : 𝕜} (hc : c ≠ 0)
    (A : Matrix m n 𝕜) : pStableRank p (c • A) = pStableRank p A := by
  rw [pStableRank_def, pStableRank_def, schattenNorm_smul hp c A, norm_smul,
    Real.mul_rpow (norm_nonneg c) (schattenNorm_nonneg p A),
    Real.mul_rpow (norm_nonneg c) (norm_nonneg A),
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) p).ne']

/-- Conjugate-transpose invariance of `pStableRank` for `p > 0`. -/
@[simp]
theorem pStableRank_conjTranspose [DecidableEq m] {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    pStableRank p Aᴴ = pStableRank p A := by
  rw [pStableRank_def, pStableRank_def, schattenNorm_conjTranspose hp, l2_opNorm_conjTranspose]

/-- Singular-value ratio expansion of `pStableRank` for `p > 0` and nonzero `A`:
`pStableRank p A = ∑ i, (σᵢ(A) / ‖A‖) ^ p`. -/
theorem pStableRank_eq_sum_singularValues_div {p : ℝ} (hp : 0 < p) {A : Matrix m n 𝕜}
    (hA : A ≠ 0) :
    pStableRank p A =
      ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i / ‖A‖) ^ p := by
  have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hsum_nonneg :
      0 ≤ ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun (i : Fin (Fintype.card n)) _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p
  rw [pStableRank_def, schattenNorm_def, ← Real.rpow_mul hsum_nonneg,
    one_div_mul_cancel hp.ne', Real.rpow_one, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.div_rpow (A.toEuclideanLin.singularValues_nonneg i) hAn.le]

/-- Extended-exponent **`p`-stable rank** for `p ∈ [0, ∞]`: equals `A.rank` at `p = 0`,
`if A = 0 then 0 else 1` at `p = ∞`, and `pStableRank p.toReal A` for `0 < p < ∞`. -/
def pStableRankENN (p : ℝ≥0∞) (A : Matrix m n 𝕜) : ℝ :=
  if p = 0 then (A.rank : ℝ)
  else if p = ⊤ then (if A = 0 then 0 else 1)
  else pStableRank p.toReal A

/-- Definitional expansion of `pStableRankENN`. -/
theorem pStableRankENN_def (p : ℝ≥0∞) (A : Matrix m n 𝕜) :
    pStableRankENN p A =
      if p = 0 then (A.rank : ℝ)
      else if p = ⊤ then (if A = 0 then 0 else 1)
      else pStableRank p.toReal A := by rfl

/-- At `p = 0`, `pStableRankENN` recovers the classical matrix rank. -/
@[simp]
theorem pStableRankENN_zero_exp (A : Matrix m n 𝕜) : pStableRankENN 0 A = (A.rank : ℝ) := by
  simp [pStableRankENN_def]

/-- At `p = ∞`, `pStableRankENN` equals `0` for `A = 0` and `1` for `A ≠ 0`. -/
@[simp]
theorem pStableRankENN_top_exp (A : Matrix m n 𝕜) :
    pStableRankENN ⊤ A = if A = 0 then 0 else 1 := by
  simp [pStableRankENN_def]

/-- At `p = ∞`, every nonzero matrix has `pStableRankENN ⊤ A = 1`. -/
theorem pStableRankENN_top_eq_one {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    pStableRankENN ⊤ A = 1 := by
  simp [hA]

/-- For finite positive `p : ℝ`, `pStableRankENN (ENNReal.ofReal p) A = pStableRank p A`. -/
@[simp]
theorem pStableRankENN_ofReal {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    pStableRankENN (ENNReal.ofReal p) A = pStableRank p A := by
  rw [pStableRankENN_def, ite_eq_right (ENNReal.ofReal_pos.mpr hp).ne',
    ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]

/-- For any `p > 0` in `ℝ≥0∞`, the extended `p`-stable rank of the zero matrix is `0`. -/
theorem pStableRankENN_zero_matrix {p : ℝ≥0∞} (hp : 0 < p) :
    pStableRankENN p (0 : Matrix m n 𝕜) = 0 := by
  rw [pStableRankENN_def, ite_eq_right hp.ne']
  by_cases htop : p = ⊤
  · simp [htop]
  · rw [ite_eq_right htop]
    exact pStableRank_zero (ENNReal.toReal_pos hp.ne' htop)

end PStableRankDef

end Papers.arxiv_2407_21594
