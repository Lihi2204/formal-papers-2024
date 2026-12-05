module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Gouveia, Amy Wiebe, "A Yannakakis-type
   theorem for lifts of affine semigroups", arXiv:2407.14764, https://arxiv.org/abs/2407.14764,
   DOI: https://doi.org/10.1137/24m1683470. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegRank

/-!
# Nonnegative Integer Factorizations, Rank Separation, and Block Entry-Sum Bounds

Transposed nonnegative integer factorizations, semiring rank comparisons, low-rank separating
examples, and `2 × 2` block entry-sum lower bounds for nonnegative integer rank under standard
Lean axioms:
- transposed nonnegative integer factorizations `Bᵀ * C = A` (`HasNonnegIntFactorization`) and
  outer-product / `sInf` characterizations of `Matrix.nonnegIntRank`;
- the rank hierarchy `\mathrm{rank}(A) ≤ \mathrm{rank}^+(A) ≤ \mathrm{rank}_{\mathbb{Z}}^+(A)` and
  low-rank equality `\mathrm{rank}^+(A) = \mathrm{rank}(A)` whenever `\mathrm{rank}(A) ≤ 2`;
- the `3 × 3` nonnegative integer matrix `integerGapMatrix` (`[[2, 1, 0], [1, 1, 1], [0, 1, 2]]`)
  witnessing `\mathrm{rank}(A) = \mathrm{rank}^+(A) = 2 < 3 = \mathrm{rank}_{\mathbb{Z}}^+(A)`;
- the `2 × 2` block entry-sum lower bound `r + 1 ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank` for
  `0 < r`, together with a `1 × 1`-block counterexample at `r = 0` and a positive witness at
  `r = 1`.

## Main declarations

- `Papers.«arxiv-2407.14764».HasNonnegIntFactorization`,
  `Papers.«arxiv-2407.14764».hasNonnegIntFactorization_iff`,
  `Papers.«arxiv-2407.14764».hasNonnegIntFactorization_iff_sum_vecMulVec`,
  `Papers.«arxiv-2407.14764».exists_hasNonnegIntFactorization`,
  `Papers.«arxiv-2407.14764».nonnegIntRank_le_iff_hasNonnegIntFactorization`,
  `Papers.«arxiv-2407.14764».nonnegIntRank_eq_sInf_transpose_mul`
- `Papers.«arxiv-2407.14764».rank_le_nonnegRank_and_nonnegRank_le_nonnegIntRank`,
  `Papers.«arxiv-2407.14764».nonnegRank_map_natCast_eq_rank_of_rank_le_two`
- `Papers.«arxiv-2407.14764».integerGapMatrix`,
  `Papers.«arxiv-2407.14764».integerGapMatrix_apply`,
  `Papers.«arxiv-2407.14764».integerGapMatrix_eq_mul_real`,
  `Papers.«arxiv-2407.14764».rank_map_natCast_integerGapMatrix`,
  `Papers.«arxiv-2407.14764».nonnegRank_map_natCast_integerGapMatrix`,
  `Papers.«arxiv-2407.14764».nonnegIntRank_integerGapMatrix`,
  `Papers.«arxiv-2407.14764».integerGapMatrix_rank_separation`
- `Papers.«arxiv-2407.14764».lt_nonnegIntRank_fromBlocks_of_entrySum`,
  `Papers.«arxiv-2407.14764».lt_nonnegIntRank_fromBlocks_of_eq_of_entrySum`,
  `Papers.«arxiv-2407.14764».nonnegIntRank_fromBlocks_ge_succ_of_entrySum`,
  `Papers.«arxiv-2407.14764».lem_normbound_false_at_zero`,
  `Papers.«arxiv-2407.14764».nonnegIntRank_fromBlocks_one_witness`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- Definition 4.5 (`\label{def:nnintrank}`, lines 397–399): `HasNonnegIntFactorization`,
  `hasNonnegIntFactorization_def`, `hasNonnegIntFactorization_iff`,
  `hasNonnegIntFactorization_iff_sum_vecMulVec`, `exists_hasNonnegIntFactorization`,
  `nonnegIntRank_le_iff_hasNonnegIntFactorization`, `nonnegIntRank_eq_sInf_transpose_mul`.
- Section 5 (`\label{sec:nn_int_rank}`), Lemma 5.1 (lines 579–582):
  `rank_le_nonnegRank_and_nonnegRank_le_nonnegIntRank`.
- Low-rank equality (line 586): `nonnegRank_map_natCast_eq_rank_of_rank_le_two`.
- Example 5.2 (lines 588–605): `integerGapMatrix`, `integerGapMatrix_apply`,
  `integerGapMatrix_eq_mul_real`, `rank_map_natCast_integerGapMatrix`,
  `nonnegRank_map_natCast_integerGapMatrix`, `nonnegIntRank_integerGapMatrix`,
  `integerGapMatrix_rank_separation`.
- Lemma 5.5 (`\label{lem:normbound}`, lines 694–730):
  `lt_nonnegIntRank_fromBlocks_of_entrySum`, `lt_nonnegIntRank_fromBlocks_of_eq_of_entrySum`,
  `nonnegIntRank_fromBlocks_ge_succ_of_entrySum`, `lem_normbound_false_at_zero`,
  `nonnegIntRank_fromBlocks_one_witness`.

## Formalization notes

- Lemma 5.5 (`\label{lem:normbound}`, lines 694–698 of `arXiv:2407.14764`) omits the positivity
  hypothesis `0 < r` (`r ≥ 1`). At `r = 0`, taking four `1 × 1` zero blocks
  `A₁ = A₂ = B₁ = B₂ = 0 : Matrix (Fin 1) (Fin 1) ℕ` satisfies
  `A₁.nonnegIntRank = A₂.nonnegIntRank = 0` and `(0 + 2) * (0 + 2) ≤ 0 + 4`, whereas
  `(fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank = 0 < 1` (`lem_normbound_false_at_zero`). Including
  `0 < r` yields the valid bound (`lt_nonnegIntRank_fromBlocks_of_entrySum`,
  `lt_nonnegIntRank_fromBlocks_of_eq_of_entrySum`, `nonnegIntRank_fromBlocks_ge_succ_of_entrySum`),
  which applies directly in Proposition 5.6 since the diagonal blocks there have nonnegative
  integer rank at least `2`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14764

open Matrix
open scoped NNReal

/-! ### 1. Transposed Nonnegative Integer Factorizations and Rank Hierarchy -/

section NonnegIntFactorizations

variable {m n : Type*}

/-- A nonnegative integer matrix `A : Matrix m n ℕ` admits a nonnegative integer factorization of
size `r` in transposed form if `Bᵀ * C = A` for some `B : Matrix (Fin r) m ℕ` and
`C : Matrix (Fin r) n ℕ`. -/
def HasNonnegIntFactorization (A : Matrix m n ℕ) (r : ℕ) : Prop :=
  ∃ (B : Matrix (Fin r) m ℕ) (C : Matrix (Fin r) n ℕ), Bᵀ * C = A

theorem hasNonnegIntFactorization_def (A : Matrix m n ℕ) (r : ℕ) :
    HasNonnegIntFactorization A r ↔
      ∃ (B : Matrix (Fin r) m ℕ) (C : Matrix (Fin r) n ℕ), Bᵀ * C = A :=
  Iff.rfl

@[simp, grind =]
theorem hasNonnegIntFactorization_iff (A : Matrix m n ℕ) (r : ℕ) :
    HasNonnegIntFactorization A r ↔ A.HasFactorizationOfSize r :=
  (hasFactorizationOfSize_iff_transpose_mul A r).symm

/-- Transposed nonnegative integer factorizations of size `r` correspond to decompositions of `A`
as a sum of `r` outer products `∑ k : Fin r, vecMulVec (u k) (v k)` over `ℕ`. -/
theorem hasNonnegIntFactorization_iff_sum_vecMulVec (A : Matrix m n ℕ) (r : ℕ) :
    HasNonnegIntFactorization A r ↔
      ∃ (u : Fin r → m → ℕ) (v : Fin r → n → ℕ), ∑ k, vecMulVec (u k) (v k) = A := by
  rw [hasNonnegIntFactorization_iff, hasFactorizationOfSize_iff_sum_vecMulVec]

/-- Every nonnegative integer matrix with finite column index type admits a transposed nonnegative
integer factorization of some finite inner size `r : ℕ`. -/
theorem exists_hasNonnegIntFactorization [Finite n] (A : Matrix m n ℕ) :
    ∃ r, HasNonnegIntFactorization A r := by
  simpa using exists_hasFactorizationOfSize A

/-- A nonnegative integer matrix has `A.nonnegIntRank ≤ r` if and only if it admits a transposed
nonnegative integer factorization of size `r`. -/
theorem nonnegIntRank_le_iff_hasNonnegIntFactorization [Finite n] {A : Matrix m n ℕ} {r : ℕ} :
    A.nonnegIntRank ≤ r ↔ HasNonnegIntFactorization A r := by
  rw [nonnegIntRank_le_iff, hasNonnegIntFactorization_iff]

/-- Characterization of `Matrix.nonnegIntRank` on `Fin n × Fin m` matrices as the infimum of inner
sizes `r : ℕ` of transposed nonnegative integer factorizations `Bᵀ * C = A`. -/
theorem nonnegIntRank_eq_sInf_transpose_mul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ) :
    A.nonnegIntRank = sInf {r : ℕ |
      ∃ (B : Matrix (Fin r) (Fin n) ℕ) (C : Matrix (Fin r) (Fin m) ℕ), Bᵀ * C = A} := by
  rw [nonnegIntRank_def, factorizationRank_def]
  congr 1
  ext r
  exact hasFactorizationOfSize_iff_transpose_mul A r

/-- For every `n × m` nonnegative integer matrix `A`, its real rank is at most its nonnegative real
rank, which in turn is at most its nonnegative integer rank. -/
theorem rank_le_nonnegRank_and_nonnegRank_le_nonnegIntRank {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℕ) :
    (A.map Nat.cast : Matrix (Fin n) (Fin m) ℝ).rank ≤
        (A.map Nat.cast : Matrix (Fin n) (Fin m) ℝ≥0).nonnegRank ∧
      (A.map Nat.cast : Matrix (Fin n) (Fin m) ℝ≥0).nonnegRank ≤ A.nonnegIntRank :=
  ⟨rank_map_natCast_le_nonnegRank A, nonnegRank_map_natCast_le_nonnegIntRank A⟩

/-- If an `n × m` nonnegative integer matrix `A` has real rank at most `2`, then its nonnegative
real rank coincides with its real rank. -/
theorem nonnegRank_map_natCast_eq_rank_of_rank_le_two {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℕ)
    (hA : (A.map Nat.cast : Matrix (Fin n) (Fin m) ℝ).rank ≤ 2) :
    (A.map Nat.cast : Matrix (Fin n) (Fin m) ℝ≥0).nonnegRank =
      (A.map Nat.cast : Matrix (Fin n) (Fin m) ℝ).rank := by
  have hcast :
      ((A.map Nat.cast : Matrix (Fin n) (Fin m) ℝ≥0).map NNReal.toReal) =
        (A.map Nat.cast : Matrix (Fin n) (Fin m) ℝ) := by
    ext i j
    simp
  rw [← hcast] at hA ⊢
  exact nonnegRank_eq_rank_of_rank_le_two _ hA

end NonnegIntFactorizations

/-! ### 2. Rank-`2` Separating Matrix (`2 = 2 < 3`) -/

section IntegerGapMatrix

/-- The `3 × 3` nonnegative integer matrix `[[2, 1, 0], [1, 1, 1], [0, 1, 2]]` separating
nonnegative real rank (`2`) from nonnegative integer rank (`3`). -/
def integerGapMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  of fun i j ↦
    match i, j with
    | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2

theorem integerGapMatrix_def :
    integerGapMatrix =
      of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
        | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
        | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2 :=
  rfl

@[simp, grind =]
theorem integerGapMatrix_apply (i j : Fin 3) :
    integerGapMatrix i j =
      match i, j with
      | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2 :=
  rfl

/-- Explicit size-`2` entrywise-nonnegative real factorization of `integerGapMatrix` as
`[[1, 0], [1 / 2, 1 / 2], [0, 1]] * [[2, 1, 0], [0, 1, 2]]`. -/
theorem integerGapMatrix_eq_mul_real :
    (integerGapMatrix.map Nat.cast : Matrix (Fin 3) (Fin 3) ℝ) =
      (of fun (i : Fin 3) (k : Fin 2) ↦
        match i, k with
        | 0, 0 => (1 : ℝ) | 0, 1 => 0
        | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
        | 2, 0 => 0 | 2, 1 => 1) *
      (of fun (k : Fin 2) (j : Fin 3) ↦
        match k, j with
        | 0, 0 => (2 : ℝ) | 0, 1 => 1 | 0, 2 => 0
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- The `3 × 3` matrix `integerGapMatrix` has real rank `2`. -/
theorem rank_map_natCast_integerGapMatrix :
    (integerGapMatrix.map (Nat.cast : ℕ → ℝ)).rank = 2 := by
  apply le_antisymm
  · rw [← factorizationRank_eq_rank, factorizationRank_le_iff]
    refine ⟨of fun (i : Fin 3) (k : Fin 2) ↦
        match i, k with
        | 0, 0 => (1 : ℝ) | 0, 1 => 0
        | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
        | 2, 0 => 0 | 2, 1 => 1,
      of fun (k : Fin 2) (j : Fin 3) ↦
        match k, j with
        | 0, 0 => (2 : ℝ) | 0, 1 => 1 | 0, 2 => 0
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2,
      integerGapMatrix_eq_mul_real.symm⟩
  · let M : Matrix (Fin 2) (Fin 2) ℝ :=
      (integerGapMatrix.map (Nat.cast : ℕ → ℝ)).submatrix Fin.castSucc Fin.castSucc
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num [M]
    have hrkM : M.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
    exact hrkM ▸ Matrix.rank_submatrix_le _ Fin.castSucc Fin.castSucc

/-- The `3 × 3` matrix `integerGapMatrix` has nonnegative real rank `2`. -/
theorem nonnegRank_map_natCast_integerGapMatrix :
    (integerGapMatrix.map (Nat.cast : ℕ → ℝ≥0)).nonnegRank = 2 := by
  rw [nonnegRank_map_natCast_eq_rank_of_rank_le_two _ rank_map_natCast_integerGapMatrix.le,
    rank_map_natCast_integerGapMatrix]

private lemma not_two_term_nat_decomp_integerGapMatrix
    {u₁ u₂ v₁ v₂ : Fin 3 → ℕ}
    (h : vecMulVec u₁ v₁ + vecMulVec u₂ v₂ = integerGapMatrix)
    (h₂ : u₂ 1 * v₂ 1 = 0) : False := by
  have entry : ∀ i j : Fin 3, u₁ i * v₁ j + u₂ i * v₂ j = integerGapMatrix i j := fun i j ↦ by
    simpa [Matrix.add_apply, vecMulVec_apply] using congr_fun (congr_fun h i) j
  have h00 : u₁ 0 * v₁ 0 + u₂ 0 * v₂ 0 = 2 := entry 0 0
  have h01 : u₁ 0 * v₁ 1 + u₂ 0 * v₂ 1 = 1 := entry 0 1
  have h02 : u₁ 0 * v₁ 2 + u₂ 0 * v₂ 2 = 0 := entry 0 2
  have h10 : u₁ 1 * v₁ 0 + u₂ 1 * v₂ 0 = 1 := entry 1 0
  have h12 : u₁ 1 * v₁ 2 + u₂ 1 * v₂ 2 = 1 := entry 1 2
  have h20 : u₁ 2 * v₁ 0 + u₂ 2 * v₂ 0 = 0 := entry 2 0
  have h21 : u₁ 2 * v₁ 1 + u₂ 2 * v₂ 1 = 1 := entry 2 1
  have h22 : u₁ 2 * v₁ 2 + u₂ 2 * v₂ 2 = 2 := entry 2 2
  rcases Nat.mul_eq_zero.mp h₂ with hu₂1 | hv₂1
  · rw [hu₂1, zero_mul, add_zero] at h10 h12
    have hv₁0 : v₁ 0 ≠ 0 := right_ne_zero_of_mul (by omega : u₁ 1 * v₁ 0 ≠ 0)
    have hv₁2 : v₁ 2 ≠ 0 := right_ne_zero_of_mul (by omega : u₁ 1 * v₁ 2 ≠ 0)
    have hu₁0 : u₁ 0 = 0 := (Nat.mul_eq_zero.mp (by omega : u₁ 0 * v₁ 2 = 0)).resolve_right hv₁2
    have hu₁2 : u₁ 2 = 0 := (Nat.mul_eq_zero.mp (by omega : u₁ 2 * v₁ 0 = 0)).resolve_right hv₁0
    rw [hu₁0, zero_mul, zero_add] at h00 h02
    rw [hu₁2, zero_mul, zero_add] at h22
    have hu₂0 : u₂ 0 ≠ 0 := left_ne_zero_of_mul (by omega : u₂ 0 * v₂ 0 ≠ 0)
    have hv₂2 : v₂ 2 ≠ 0 := right_ne_zero_of_mul (by omega : u₂ 2 * v₂ 2 ≠ 0)
    exact mul_ne_zero hu₂0 hv₂2 h02
  · rw [hv₂1, mul_zero, add_zero] at h01 h21
    have hu₁0 : u₁ 0 ≠ 0 := left_ne_zero_of_mul (by omega : u₁ 0 * v₁ 1 ≠ 0)
    have hu₁2 : u₁ 2 ≠ 0 := left_ne_zero_of_mul (by omega : u₁ 2 * v₁ 1 ≠ 0)
    have hv₁2 : v₁ 2 = 0 := (Nat.mul_eq_zero.mp (by omega : u₁ 0 * v₁ 2 = 0)).resolve_left hu₁0
    have hv₁0 : v₁ 0 = 0 := (Nat.mul_eq_zero.mp (by omega : u₁ 2 * v₁ 0 = 0)).resolve_left hu₁2
    rw [hv₁0, mul_zero, zero_add] at h00
    rw [hv₁2, mul_zero, zero_add] at h02 h22
    have hu₂0 : u₂ 0 ≠ 0 := left_ne_zero_of_mul (by omega : u₂ 0 * v₂ 0 ≠ 0)
    have hv₂2 : v₂ 2 ≠ 0 := right_ne_zero_of_mul (by omega : u₂ 2 * v₂ 2 ≠ 0)
    exact mul_ne_zero hu₂0 hv₂2 h02

/-- The `3 × 3` matrix `integerGapMatrix` has nonnegative integer rank `3`, strictly exceeding its
nonnegative real rank `2`. -/
theorem nonnegIntRank_integerGapMatrix :
    integerGapMatrix.nonnegIntRank = 3 := by
  apply le_antisymm (by simpa using nonnegIntRank_le_card_right integerGapMatrix)
  rw [← not_lt, Nat.lt_succ_iff, nonnegIntRank_le_iff, hasFactorizationOfSize_iff_sum_vecMulVec]
  rintro ⟨u, v, hsum⟩
  rw [Fin.sum_univ_two] at hsum
  have h11 : u 0 1 * v 0 1 + u 1 1 * v 1 1 = 1 := by
    simpa [Matrix.add_apply, vecMulVec_apply] using congr_fun (congr_fun hsum 1) 1
  rcases (by omega : u 1 1 * v 1 1 = 0 ∨ u 0 1 * v 0 1 = 0) with h1 | h0
  · exact not_two_term_nat_decomp_integerGapMatrix hsum h1
  · rw [add_comm] at hsum
    exact not_two_term_nat_decomp_integerGapMatrix hsum h0

/-- Complete rank separation for `integerGapMatrix`: its real rank is `2`, its nonnegative real
rank is `2`, and its nonnegative integer rank is `3`. -/
theorem integerGapMatrix_rank_separation :
    (integerGapMatrix.map Nat.cast : Matrix (Fin 3) (Fin 3) ℝ).rank = 2 ∧
      (integerGapMatrix.map Nat.cast : Matrix (Fin 3) (Fin 3) ℝ≥0).nonnegRank = 2 ∧
      integerGapMatrix.nonnegIntRank = 3 :=
  ⟨rank_map_natCast_integerGapMatrix, nonnegRank_map_natCast_integerGapMatrix,
    nonnegIntRank_integerGapMatrix⟩

end IntegerGapMatrix

/-! ### 3. `2 × 2` Block Entry-Sum Lower Bound, `r = 0` Counterexample, and `r = 1` Witness -/

section BlockEntrySumBound

variable {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]

private lemma one_le_factors_of_one_le_mul {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 1 ≤ a * b) : 1 ≤ a ∧ 1 ≤ b := by
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [show a = 0 by omega, zero_mul] at hab
    omega
  · by_contra h
    rw [show b = 0 by omega, mul_zero] at hab
    omega

/-- Block entry-sum lower bound for nonnegative integer rank: if `0 < r` and a `2 × 2` nonnegative
integer block matrix `A = fromBlocks A₁ B₁ B₂ A₂` satisfies `r ≤ A₁.nonnegIntRank`,
`r ≤ A₂.nonnegIntRank`, and `(A₁.entrySum + 2) * (A₂.entrySum + 2) ≤ A.entrySum + 4`, then
`r + 1 ≤ A.nonnegIntRank`. -/
theorem lt_nonnegIntRank_fromBlocks_of_entrySum {r : ℕ} (hr : 0 < r)
    {A₁ : Matrix m₁ n₁ ℕ} {B₁ : Matrix m₁ n₂ ℕ}
    {B₂ : Matrix m₂ n₁ ℕ} {A₂ : Matrix m₂ n₂ ℕ}
    (hA₁ : r ≤ A₁.nonnegIntRank) (hA₂ : r ≤ A₂.nonnegIntRank)
    (hsum : (A₁.entrySum + 2) * (A₂.entrySum + 2) ≤ (fromBlocks A₁ B₁ B₂ A₂).entrySum + 4) :
    r + 1 ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank := by
  set A := fromBlocks A₁ B₁ B₂ A₂
  by_contra hlt
  push Not at hlt
  rcases (hasFactorizationOfSize_iff_sum_vecMulVec A r).mp
    (nonnegIntRank_le_iff.mp (Nat.lt_succ_iff.mp hlt)) with ⟨u, v, huv⟩
  let a : Fin r → m₁ → ℕ := fun k i ↦ u k (Sum.inl i)
  let b : Fin r → m₂ → ℕ := fun k i ↦ u k (Sum.inr i)
  let c : Fin r → n₁ → ℕ := fun k j ↦ v k (Sum.inl j)
  let d : Fin r → n₂ → ℕ := fun k j ↦ v k (Sum.inr j)
  have hA₁_decomp : ∑ k : Fin r, vecMulVec (a k) (c k) = A₁ := Matrix.ext fun i j ↦ by
    simpa [A, a, c, Matrix.sum_apply, vecMulVec_apply] using
      congr_fun (congr_fun huv (Sum.inl i)) (Sum.inl j)
  have hA₂_decomp : ∑ k : Fin r, vecMulVec (b k) (d k) = A₂ := Matrix.ext fun i j ↦ by
    simpa [A, b, d, Matrix.sum_apply, vecMulVec_apply] using
      congr_fun (congr_fun huv (Sum.inr i)) (Sum.inr j)
  have hac_ne := ne_zero_of_sum_vecMulVec_eq_of_le_factorizationRank hA₁ hA₁_decomp
  have hbd_ne := ne_zero_of_sum_vecMulVec_eq_of_le_factorizationRank hA₂ hA₂_decomp
  let α : Fin r → ℤ := fun k ↦ ((∑ i : m₁, a k i : ℕ) : ℤ)
  let β : Fin r → ℤ := fun k ↦ ((∑ i : m₂, b k i : ℕ) : ℤ)
  let γ : Fin r → ℤ := fun k ↦ ((∑ j : n₁, c k j : ℕ) : ℤ)
  let δ : Fin r → ℤ := fun k ↦ ((∑ j : n₂, d k j : ℕ) : ℤ)
  have hαγ_pos : ∀ k : Fin r, 1 ≤ α k * γ k := fun k ↦ by
    have hp := entrySum_pos_iff.mpr (hac_ne k)
    rw [entrySum_vecMulVec] at hp
    dsimp only [α, γ]
    exact_mod_cast hp
  have hβδ_pos : ∀ k : Fin r, 1 ≤ β k * δ k := fun k ↦ by
    have hp := entrySum_pos_iff.mpr (hbd_ne k)
    rw [entrySum_vecMulVec] at hp
    dsimp only [β, δ]
    exact_mod_cast hp
  have hpt : ∀ k : Fin r,
      (α k + β k) * (γ k + δ k) ≤ (α k * γ k + 1) * (β k * δ k + 1) := by
    intro k
    rcases one_le_factors_of_one_le_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hαγ_pos k) with
      ⟨hα, hγ⟩
    rcases one_le_factors_of_one_le_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hβδ_pos k) with
      ⟨hβ, hδ⟩
    have hprod : 0 ≤ (α k * δ k - 1) * (β k * γ k - 1) :=
      mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hα hδ))
        (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hβ hγ))
    linarith [show (α k * γ k + 1) * (β k * δ k + 1) - (α k + β k) * (γ k + δ k) =
      (α k * δ k - 1) * (β k * γ k - 1) by ring]
  let S₁ : ℤ := A₁.entrySum
  let S₂ : ℤ := A₂.entrySum
  have hS₁ : ∑ k : Fin r, α k * γ k = S₁ := by
    have hnat : ∑ k : Fin r, (∑ i, a k i) * (∑ j, c k j) = A₁.entrySum := by
      rw [← hA₁_decomp, entrySum_sum]
      simp [entrySum_vecMulVec]
    dsimp only [α, γ, S₁]
    exact_mod_cast hnat
  have hS₂ : ∑ k : Fin r, β k * δ k = S₂ := by
    have hnat : ∑ k : Fin r, (∑ i, b k i) * (∑ j, d k j) = A₂.entrySum := by
      rw [← hA₂_decomp, entrySum_sum]
      simp [entrySum_vecMulVec]
    dsimp only [β, δ, S₂]
    exact_mod_cast hnat
  have hSA : (A.entrySum : ℤ) = ∑ k : Fin r, (α k + β k) * (γ k + δ k) := by
    have hnat : A.entrySum =
        ∑ k : Fin r, ((∑ i, a k i) + (∑ i, b k i)) * ((∑ j, c k j) + (∑ j, d k j)) := by
      rw [← huv, entrySum_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [entrySum_vecMulVec, Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [α, β, γ, δ]
    exact_mod_cast hnat
  let x : Fin r → ℤ := fun k ↦ α k * γ k - 1
  let y : Fin r → ℤ := fun k ↦ β k * δ k - 1
  have hx_nonneg : ∀ k : Fin r, 0 ≤ x k := fun k ↦ sub_nonneg.mpr (hαγ_pos k)
  have hy_nonneg : ∀ k : Fin r, 0 ≤ y k := fun k ↦ sub_nonneg.mpr (hβδ_pos k)
  let X : ℤ := ∑ k : Fin r, x k
  let Y : ℤ := ∑ k : Fin r, y k
  have hX : X = S₁ - r := by simp [X, x, Finset.sum_sub_distrib, hS₁]
  have hY : Y = S₂ - r := by simp [Y, y, Finset.sum_sub_distrib, hS₂]
  have hX_nonneg : 0 ≤ X := Finset.sum_nonneg fun k _ ↦ hx_nonneg k
  have hY_nonneg : 0 ≤ Y := Finset.sum_nonneg fun k _ ↦ hy_nonneg k
  have hxy_le : ∑ k : Fin r, x k * y k ≤ X * Y := by
    calc
      ∑ k : Fin r, x k * y k ≤ ∑ k : Fin r, x k * Y :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun l _ ↦ hy_nonneg l) (Finset.mem_univ k)) (hx_nonneg k)
      _ = X * Y := by rw [← Finset.sum_mul]
  have hA_upper : (A.entrySum : ℤ) ≤ (S₁ + 2) * (S₂ + 2) - 4 - r * (S₁ + S₂ - r) := by
    calc
      (A.entrySum : ℤ) = ∑ k : Fin r, (α k + β k) * (γ k + δ k) := hSA
      _ ≤ ∑ k : Fin r, (α k * γ k + 1) * (β k * δ k + 1) := Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ∑ k : Fin r, (x k + 2) * (y k + 2) :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp [x, y]; ring
      _ = (∑ k : Fin r, x k * y k) + 2 * X + 2 * Y + 4 * r := by
        have hexp : ∀ k : Fin r, (x k + 2) * (y k + 2) = x k * y k + 2 * x k + 2 * y k + 4 :=
          fun k ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [X, Y]
        ring
      _ ≤ X * Y + 2 * X + 2 * Y + 4 * r := by linarith
      _ = (S₁ + 2) * (S₂ + 2) - 4 - r * (S₁ + S₂ - r) := by rw [hX, hY]; ring
  have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hgap : (1 : ℤ) ≤ r * (S₁ + S₂ - r) :=
    one_le_mul_of_one_le_of_one_le hrZ (by linarith)
  have hsumZ : (S₁ + 2) * (S₂ + 2) ≤ (A.entrySum : ℤ) + 4 := by
    dsimp only [S₁, S₂]
    exact_mod_cast hsum
  linarith

/-- Equal-rank specialization of the `2 × 2` block entry-sum lower bound: if `0 < r`,
`A₁.nonnegIntRank = r`, `A₂.nonnegIntRank = r`, and
`(A₁.entrySum + 2) * (A₂.entrySum + 2) ≤ (fromBlocks A₁ B₁ B₂ A₂).entrySum + 4`, then
`r + 1 ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank`. -/
theorem lt_nonnegIntRank_fromBlocks_of_eq_of_entrySum {r : ℕ} (hr : 0 < r)
    {A₁ : Matrix m₁ n₁ ℕ} {B₁ : Matrix m₁ n₂ ℕ}
    {B₂ : Matrix m₂ n₁ ℕ} {A₂ : Matrix m₂ n₂ ℕ}
    (hA₁ : A₁.nonnegIntRank = r) (hA₂ : A₂.nonnegIntRank = r)
    (hsum : (A₁.entrySum + 2) * (A₂.entrySum + 2) ≤ (fromBlocks A₁ B₁ B₂ A₂).entrySum + 4) :
    r + 1 ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank :=
  lt_nonnegIntRank_fromBlocks_of_entrySum hr hA₁.ge hA₂.ge hsum

end BlockEntrySumBound

section FinBlockAndSharpness

/-- Block entry-sum lower bound on `Fin`-indexed nonnegative integer matrices: when `0 < r`,
`A₁.nonnegIntRank = r`, `A₂.nonnegIntRank = r`, and
`(A₁.entrySum + 2) * (A₂.entrySum + 2) ≤ (fromBlocks A₁ B₁ B₂ A₂).entrySum + 4`, the block matrix
satisfies `r + 1 ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank`. -/
theorem nonnegIntRank_fromBlocks_ge_succ_of_entrySum {n₁ m₁ n₂ m₂ r : ℕ} (hr : 0 < r)
    {A₁ : Matrix (Fin n₁) (Fin m₁) ℕ} {B₁ : Matrix (Fin n₁) (Fin m₂) ℕ}
    {B₂ : Matrix (Fin n₂) (Fin m₁) ℕ} {A₂ : Matrix (Fin n₂) (Fin m₂) ℕ}
    (hA₁ : A₁.nonnegIntRank = r) (hA₂ : A₂.nonnegIntRank = r)
    (hsum : (A₁.entrySum + 2) * (A₂.entrySum + 2) ≤ (fromBlocks A₁ B₁ B₂ A₂).entrySum + 4) :
    r + 1 ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank :=
  lt_nonnegIntRank_fromBlocks_of_eq_of_entrySum hr hA₁ hA₂ hsum

/-- Disproof at `r = 0` of the unguarded block entry-sum rank lower bound: four `1 × 1` zero
blocks satisfy `A₁.nonnegIntRank = 0`, `A₂.nonnegIntRank = 0`, and
`(A₁.entrySum + 2) * (A₂.entrySum + 2) ≤ (fromBlocks A₁ B₁ B₂ A₂).entrySum + 4`, while
`¬ (0 + 1 ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank)`. -/
theorem lem_normbound_false_at_zero :
    ∃ (A₁ A₂ B₁ B₂ : Matrix (Fin 1) (Fin 1) ℕ),
      A₁.nonnegIntRank = 0 ∧
        A₂.nonnegIntRank = 0 ∧
        (A₁.entrySum + 2) * (A₂.entrySum + 2) ≤ (fromBlocks A₁ B₁ B₂ A₂).entrySum + 4 ∧
        ¬ (0 + 1 ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank) := by
  refine ⟨0, 0, 0, 0, nonnegIntRank_zero, nonnegIntRank_zero, by simp, ?_⟩
  have hzero :
      fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℕ) (0 : Matrix (Fin 1) (Fin 1) ℕ)
        (0 : Matrix (Fin 1) (Fin 1) ℕ) (0 : Matrix (Fin 1) (Fin 1) ℕ) = 0 := by
    ext (_ | _) (_ | _) <;> rfl
  rw [hzero, nonnegIntRank_zero]
  omega

/-- Non-vacuity witness at `r = 1` for `lt_nonnegIntRank_fromBlocks_of_eq_of_entrySum`: taking
`A₁ = A₂ = [[1]]` and `B₁ = B₂ = [[2]]` satisfies all hypotheses at `r = 1` and achieves
`nonnegIntRank = 2`. -/
theorem nonnegIntRank_fromBlocks_one_witness :
    let A₁ : Matrix (Fin 1) (Fin 1) ℕ := of fun _ _ ↦ 1
    let B : Matrix (Fin 1) (Fin 1) ℕ := of fun _ _ ↦ 2
    A₁.nonnegIntRank = 1 ∧
      (A₁.entrySum + 2) * (A₁.entrySum + 2) ≤ (fromBlocks A₁ B B A₁).entrySum + 4 ∧
      (fromBlocks A₁ B B A₁).nonnegIntRank = 2 := by
  dsimp only
  have hA₁_ne : (of fun _ _ : Fin 1 ↦ (1 : ℕ)) ≠ 0 := fun h ↦ by
    simpa using congr_fun (congr_fun h 0) 0
  have hA₁_rk : (of fun _ _ : Fin 1 ↦ (1 : ℕ)).nonnegIntRank = 1 :=
    le_antisymm (by simpa using nonnegIntRank_le_card_right (of fun _ _ : Fin 1 ↦ (1 : ℕ)))
      (nonnegIntRank_pos_iff.mpr hA₁_ne)
  have hsum :
      ((of fun _ _ : Fin 1 ↦ (1 : ℕ)).entrySum + 2) *
          ((of fun _ _ : Fin 1 ↦ (1 : ℕ)).entrySum + 2) ≤
        (fromBlocks (of fun _ _ : Fin 1 ↦ (1 : ℕ)) (of fun _ _ : Fin 1 ↦ (2 : ℕ))
          (of fun _ _ : Fin 1 ↦ (2 : ℕ)) (of fun _ _ : Fin 1 ↦ (1 : ℕ))).entrySum + 4 := by
    simp [entrySum_def]
  refine ⟨hA₁_rk, hsum, le_antisymm ?_ ?_⟩
  · simpa using nonnegIntRank_le_card_right
      (fromBlocks (of fun _ _ : Fin 1 ↦ (1 : ℕ)) (of fun _ _ : Fin 1 ↦ (2 : ℕ))
        (of fun _ _ : Fin 1 ↦ (2 : ℕ)) (of fun _ _ : Fin 1 ↦ (1 : ℕ)))
  · exact lt_nonnegIntRank_fromBlocks_of_eq_of_entrySum Nat.one_pos hA₁_rk hA₁_rk hsum

end FinBlockAndSharpness

end Papers.arxiv_2407_14764
