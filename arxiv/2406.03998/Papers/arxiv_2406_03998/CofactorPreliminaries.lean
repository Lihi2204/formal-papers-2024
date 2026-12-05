module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Remm,
   "Déterminant d'une matrice carrée", arXiv:2406.03998,
   https://arxiv.org/abs/2406.03998v1 (2024). Original paper copyright (c) 2024
   Elisabeth Remm, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cofactor Preliminaries, Singular Cofactor Rank, and a Rank-Two `4 × 4` Example

Formalization (under standard Lean axioms) of the introduction and Section 1 (*"Quelques rappels
et matrice des cofacteurs"*) of Elisabeth Remm, *"Déterminant d'une matrice carrée"*
(`arXiv:2406.03998v1`). Building on `PaperLib.LinearAlgebra.Matrix.CofactorMinor` and
`PaperLib.LinearAlgebra.Matrix.Adjugate`, this module establishes the column and row Laplace
cofactor expansions on `Matrix (Fin (m + 1)) (Fin (m + 1)) R`, the inverse formula via the
transposed cofactor matrix and singular annihilation identities, the corank-one and corank-two
characterizations of `Matrix.cofactor` over a field (including kernel spanning and row
proportionality), and the complete analysis of the `4 × 4` singular example matrix
`remmExampleMatrix`.

## Main declarations

* `Papers.arxiv_2406_03998.det_eq_sum_entry_mul_cofactor_col`,
  `Papers.arxiv_2406_03998.det_eq_sum_entry_mul_cofactor_row`,
  `Papers.arxiv_2406_03998.det_eq_sum_mul_cofactor_col`,
  `Papers.arxiv_2406_03998.det_eq_sum_mul_cofactor_row`: column and row Laplace cofactor
  expansions of `a.det` over any commutative ring.
* `Papers.arxiv_2406_03998.mul_cofactor_transpose_eq_zero_of_det_eq_zero`,
  `Papers.arxiv_2406_03998.cofactor_transpose_mul_eq_zero_of_det_eq_zero`: two-sided annihilation
  between a singular square matrix and the transpose of its cofactor matrix over any commutative
  ring.
* `Papers.arxiv_2406_03998.isUnit_iff_det_ne_zero`,
  `Papers.arxiv_2406_03998.inv_eq_inv_det_smul_cofactor_transpose`: invertibility criterion and
  explicit inverse formula `(a.det)⁻¹ • a.cofactorᵀ` over a field.
* `Papers.arxiv_2406_03998.cofactor_ne_zero_iff_rank_add_one_eq_of_det_eq_zero`,
  `Papers.arxiv_2406_03998.cofactor_ne_zero_iff_rank_eq_sub_one_of_det_eq_zero`,
  `Papers.arxiv_2406_03998.finrank_ker_eq_one_of_rank_add_one_eq`,
  `Papers.arxiv_2406_03998.span_rows_cofactor_eq_ker`,
  `Papers.arxiv_2406_03998.rank_cofactor_eq_one_of_rank_add_one_eq`,
  `Papers.arxiv_2406_03998.exists_ker_generator_rows_cofactor_proportional`,
  `Papers.arxiv_2406_03998.exists_smul_row_cofactor_of_row_ne_zero`,
  `Papers.arxiv_2406_03998.cofactor_eq_zero_iff_rank_add_two_le`,
  `Papers.arxiv_2406_03998.rank_le_sub_two_of_cofactor_eq_zero`: singular cofactor
  characterizations in corank one and corank at least two over a field.
* `Papers.arxiv_2406_03998.remmExampleMatrix` (with `remmExampleMatrix_def`,
  `remmExampleMatrix_map`, and all 16 `@[simp, grind =]` entry lemmas), `det_remmExampleMatrix`,
  `cofactor_remmExampleMatrix`, `adjugate_remmExampleMatrix`, `rank_remmExampleMatrix_le_two`,
  `rank_remmExampleMatrix`: the `4 × 4` singular matrix with vanishing cofactor matrix and exact
  rank `2` over every field.

## Source correspondence

* `main.tex`, Introduction and Section 1 (*"Quelques rappels et
  matrice des cofacteurs"*):
  - Laplace cofactor expansions (`main.tex` lines 200–202, 218–219):
    `det_eq_sum_mul_cofactor_col`, `det_eq_sum_mul_cofactor_row`,
    `det_eq_sum_entry_mul_cofactor_col`, `det_eq_sum_entry_mul_cofactor_row` (building on
    `Matrix.cofactor_eq_sign_mul_minor_det`).
  - Fundamental cofactor identity, inverse formula, and singular annihilation (`main.tex` lines
    204–209, 220–222): `isUnit_iff_det_ne_zero`, `inv_eq_inv_det_smul_cofactor_transpose`,
    `mul_cofactor_transpose_eq_zero_of_det_eq_zero`,
    `cofactor_transpose_mul_eq_zero_of_det_eq_zero` (building on `Matrix.mul_cofactor_transpose`
    and `Matrix.cofactor_transpose_mul`).
  - Singular cofactor rank, kernel generation, row proportionality, and corank-two vanishing
    (`main.tex` line 223): `cofactor_ne_zero_iff_rank_add_one_eq_of_det_eq_zero`,
    `cofactor_ne_zero_iff_rank_eq_sub_one_of_det_eq_zero`, `finrank_ker_eq_one_of_rank_add_one_eq`,
    `span_rows_cofactor_eq_ker`, `rank_cofactor_eq_one_of_rank_add_one_eq`,
    `exists_ker_generator_rows_cofactor_proportional`, `exists_smul_row_cofactor_of_row_ne_zero`,
    `cofactor_eq_zero_iff_rank_add_two_le`, `rank_le_sub_two_of_cofactor_eq_zero`.
  - Explicit `4 × 4` singular example (`main.tex` lines 225–236): `remmExampleMatrix`,
    `det_remmExampleMatrix`, `cofactor_remmExampleMatrix`, `adjugate_remmExampleMatrix`,
    `rank_remmExampleMatrix_le_two`, `rank_remmExampleMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_03998

open Matrix

/-! ### 1. Column and row cofactor Laplace formulas -/

section LaplaceCofactor

variable {R : Type*} [CommRing R]

/-- Laplace expansion of the determinant of an `(m + 1) × (m + 1)` matrix along column `j` in
terms of the cofactor matrix `Matrix.cofactor`. -/
theorem det_eq_sum_entry_mul_cofactor_col {m : ℕ} (a : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (j : Fin (m + 1)) :
    a.det = ∑ i : Fin (m + 1), a i j * a.cofactor i j := by
  rw [a.det_succ_column j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cofactor_eq_sign_mul_minor_det]
  ring

/-- Laplace expansion of the determinant of an `(m + 1) × (m + 1)` matrix along row `i` in terms
of the cofactor matrix `Matrix.cofactor`. -/
theorem det_eq_sum_entry_mul_cofactor_row {m : ℕ} (a : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (i : Fin (m + 1)) :
    a.det = ∑ j : Fin (m + 1), a i j * a.cofactor i j := by
  rw [a.det_succ_row i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cofactor_eq_sign_mul_minor_det]
  ring

/-- Signed-minor Laplace expansion of the determinant of an `(m + 1) × (m + 1)` matrix along
column `j` (note that `((i : ℕ) + 1) + ((j : ℕ) + 1) = ((i : ℕ) + (j : ℕ)) + 2`, so the `0`-based
sign `(-1) ^ (i + j)` coincides with the `1`-based sign). -/
theorem det_eq_sum_mul_cofactor_col {m : ℕ} (a : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (j : Fin (m + 1)) :
    a.det = ∑ i : Fin (m + 1),
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * a i j * (a.submatrix i.succAbove j.succAbove).det := by
  rw [det_eq_sum_entry_mul_cofactor_col a j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cofactor_eq_sign_mul_minor_det]
  ring

/-- Signed-minor Laplace expansion of the determinant of an `(m + 1) × (m + 1)` matrix along
row `i`. -/
theorem det_eq_sum_mul_cofactor_row {m : ℕ} (a : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (i : Fin (m + 1)) :
    a.det = ∑ j : Fin (m + 1),
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * a i j * (a.submatrix i.succAbove j.succAbove).det := by
  rw [det_eq_sum_entry_mul_cofactor_row a i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cofactor_eq_sign_mul_minor_det]
  ring

end LaplaceCofactor

/-! ### 2. Inverse via transposed cofactor matrix and singular annihilation -/

section SingularAnnihilation

variable {R : Type*} [CommRing R]

/-- If a square matrix `a` over a commutative ring is singular (`a.det = 0`), multiplying `a` on
the right by the transpose of its cofactor matrix gives `0`. -/
theorem mul_cofactor_transpose_eq_zero_of_det_eq_zero {n : ℕ} {a : Matrix (Fin n) (Fin n) R}
    (ha : a.det = 0) :
    a * a.cofactorᵀ = 0 := by
  rw [mul_cofactor_transpose, ha, zero_smul]

/-- If a square matrix `a` over a commutative ring is singular (`a.det = 0`), multiplying `a` on
the left by the transpose of its cofactor matrix gives `0`. -/
theorem cofactor_transpose_mul_eq_zero_of_det_eq_zero {n : ℕ} {a : Matrix (Fin n) (Fin n) R}
    (ha : a.det = 0) :
    a.cofactorᵀ * a = 0 := by
  rw [cofactor_transpose_mul, ha, zero_smul]

end SingularAnnihilation

section CofactorInverse

variable {K : Type*} [Field K]

/-- Over a field, a square matrix `a` is invertible (`IsUnit a`) if and only if `a.det ≠ 0`. -/
theorem isUnit_iff_det_ne_zero {n : ℕ} {a : Matrix (Fin n) (Fin n) K} :
    IsUnit a ↔ a.det ≠ 0 := by
  rw [a.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Over a field, if `a : Matrix (Fin n) (Fin n) K` has nonzero determinant, then its inverse is
given by `(a.det)⁻¹ • a.cofactorᵀ`. -/
theorem inv_eq_inv_det_smul_cofactor_transpose {n : ℕ} {a : Matrix (Fin n) (Fin n) K}
    (ha : a.det ≠ 0) :
    a⁻¹ = (a.det)⁻¹ • a.cofactorᵀ := by
  refine inv_eq_right_inv ?_
  rw [mul_smul_comm, mul_cofactor_transpose, smul_smul, inv_mul_cancel₀ ha, one_smul]

end CofactorInverse

/-! ### 3. Singular rank, corank-one kernel spanning, and corank-two vanishing over a field -/

section SingularCofactorRank

variable {K : Type*} [Field K]

/-- Over a field, for a singular `n × n` matrix `a` (`a.det = 0`), its cofactor matrix is nonzero
if and only if `a.rank + 1 = n`. -/
theorem cofactor_ne_zero_iff_rank_add_one_eq_of_det_eq_zero {n : ℕ}
    {a : Matrix (Fin n) (Fin n) K} (ha : a.det = 0) :
    a.cofactor ≠ 0 ↔ a.rank + 1 = n := by
  have h := rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero (A := a)
  rw [Fintype.card_fin, ← cofactor_transpose_eq_adjugate, ne_eq, transpose_eq_zero] at h
  exact ⟨fun hne ↦ h.mpr ⟨ha, hne⟩, fun hr ↦ (h.mp hr).2⟩

/-- Over a field, for a singular `n × n` matrix `a` (`a.det = 0`) with `1 ≤ n`, its cofactor
matrix is nonzero if and only if `a.rank = n - 1`. -/
theorem cofactor_ne_zero_iff_rank_eq_sub_one_of_det_eq_zero {n : ℕ}
    {a : Matrix (Fin n) (Fin n) K} (hn : 1 ≤ n) (ha : a.det = 0) :
    a.cofactor ≠ 0 ↔ a.rank = n - 1 := by
  rw [cofactor_ne_zero_iff_rank_add_one_eq_of_det_eq_zero ha]
  refine ⟨fun h ↦ (Nat.add_sub_cancel a.rank 1).symm.trans (congrArg (· - 1) h), fun h ↦ ?_⟩
  rw [h, Nat.sub_add_cancel hn]

/-- Over a field, if an `n × n` matrix `a` satisfies `a.rank + 1 = n`, then its right kernel
`LinearMap.ker a.mulVecLin` has dimension `1`. -/
theorem finrank_ker_eq_one_of_rank_add_one_eq {n : ℕ} {a : Matrix (Fin n) (Fin n) K}
    (ha : a.rank + 1 = n) :
    Module.finrank K (LinearMap.ker a.mulVecLin) = 1 := by
  have hbal := a.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
  omega

/-- Over a field, if an `n × n` matrix `a` satisfies `a.rank + 1 = n`, then the rows of
`a.cofactor` span the right kernel `LinearMap.ker a.mulVecLin`. -/
theorem span_rows_cofactor_eq_ker {n : ℕ} {a : Matrix (Fin n) (Fin n) K}
    (ha : a.rank + 1 = n) :
    Submodule.span K (Set.range (fun i : Fin n ↦ a.cofactor i)) =
      LinearMap.ker a.mulVecLin := by
  have hcol : (fun i : Fin n ↦ a.cofactor i) = a.adjugate.col := by
    ext i j
    simp [cofactor_apply]
  have ha' : a.rank + 1 = Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  rw [hcol, ← Matrix.range_mulVecLin, range_mulVecLin_adjugate_eq_ker ha']

/-- Over a field, if an `n × n` matrix `a` satisfies `a.rank + 1 = n`, then its cofactor matrix
has rank `1`. -/
theorem rank_cofactor_eq_one_of_rank_add_one_eq {n : ℕ} {a : Matrix (Fin n) (Fin n) K}
    (ha : a.rank + 1 = n) :
    a.cofactor.rank = 1 := by
  have ha' : a.rank + 1 = Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  rw [cofactor_def, rank_transpose, rank_adjugate_eq_one_of_rank_add_one_eq_card ha']

/-- Over a field, if an `n × n` matrix `a` satisfies `a.rank + 1 = n`, there exists a nonzero
right-kernel generator `w : Fin n → K` (`a *ᵥ w = 0`) to which every row of `a.cofactor` is
proportional. -/
theorem exists_ker_generator_rows_cofactor_proportional {n : ℕ} {a : Matrix (Fin n) (Fin n) K}
    (ha : a.rank + 1 = n) :
    ∃ w : Fin n → K, w ≠ 0 ∧ a *ᵥ w = 0 ∧ ∀ i : Fin n, ∃ c : K, a.cofactor i = c • w := by
  have ha' : a.rank + 1 = Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  obtain ⟨u, v, hu_ne, _, hu_ker, _, huv⟩ :=
    exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card ha'
  refine ⟨u, hu_ne, hu_ker, fun i ↦ ⟨v i, ?_⟩⟩
  ext j
  rw [cofactor_apply, huv, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Over a field, if `a : Matrix (Fin n) (Fin n) K` satisfies `a.rank + 1 = n` and row `i₀` of
`a.cofactor` is nonzero, then every row of `a.cofactor` is a scalar multiple of row `i₀`. -/
theorem exists_smul_row_cofactor_of_row_ne_zero {n : ℕ} {a : Matrix (Fin n) (Fin n) K}
    {i₀ : Fin n} (ha : a.rank + 1 = n) (hi₀ : a.cofactor i₀ ≠ 0) (i : Fin n) :
    ∃ c : K, a.cofactor i = c • a.cofactor i₀ := by
  obtain ⟨w, _, _, hprop⟩ := exists_ker_generator_rows_cofactor_proportional ha
  obtain ⟨c₀, hc₀⟩ := hprop i₀
  obtain ⟨c, hc⟩ := hprop i
  have hc₀_ne : c₀ ≠ 0 := by
    rintro rfl
    exact hi₀ (by simp [hc₀])
  refine ⟨c * c₀⁻¹, ?_⟩
  rw [hc, hc₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]

/-- Over a field, when `1 ≤ n`, the cofactor matrix of `a : Matrix (Fin n) (Fin n) K` vanishes if
and only if `a.rank + 2 ≤ n`. -/
theorem cofactor_eq_zero_iff_rank_add_two_le {n : ℕ} {a : Matrix (Fin n) (Fin n) K} (hn : 1 ≤ n) :
    a.cofactor = 0 ↔ a.rank + 2 ≤ n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [cofactor_def, transpose_eq_zero, adjugate_eq_zero_iff, Fintype.card_fin]

/-- Over a field, when `1 ≤ n` and `a.cofactor = 0`, one has `a.rank + 2 ≤ n` (in particular
`2 ≤ n`, avoiding `ℕ` subtraction truncation) and therefore `a.rank ≤ n - 2`. -/
theorem rank_le_sub_two_of_cofactor_eq_zero {n : ℕ} {a : Matrix (Fin n) (Fin n) K} (hn : 1 ≤ n)
    (ha : a.cofactor = 0) :
    a.rank ≤ n - 2 := by
  have hle := (cofactor_eq_zero_iff_rank_add_two_le hn).mp ha
  omega

end SingularCofactorRank

/-! ### 4. Explicit `4 × 4` singular example matrix (`remmExampleMatrix`) -/

section RemmExampleMatrixRing

/-- The explicit `4 × 4` singular matrix over a commutative ring `R` with rows `(1, -1, 1, 0)`,
`(0, 1, 1, 1)`, `(0, 0, 0, 0)`, and `(1, 1, 3, 2)`, whose cofactor matrix vanishes identically and
whose rank over every field is `2`. -/
def remmExampleMatrix (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, -1, 1, 0], ![0, 1, 1, 1], ![0, 0, 0, 0], ![1, 1, 3, 2]]

/-- Definitional equation for `remmExampleMatrix`. -/
theorem remmExampleMatrix_def (R : Type*) [CommRing R] :
    remmExampleMatrix R =
      Matrix.of ![![1, -1, 1, 0], ![0, 1, 1, 1], ![0, 0, 0, 0], ![1, 1, 3, 2]] :=
  rfl

section Entries

variable {R : Type*} [CommRing R]

@[simp, grind =] theorem remmExampleMatrix_zero_zero : remmExampleMatrix R 0 0 = 1 := rfl
@[simp, grind =] theorem remmExampleMatrix_zero_one : remmExampleMatrix R 0 1 = -1 := rfl
@[simp, grind =] theorem remmExampleMatrix_zero_two : remmExampleMatrix R 0 2 = 1 := rfl
@[simp, grind =] theorem remmExampleMatrix_zero_three : remmExampleMatrix R 0 3 = 0 := rfl
@[simp, grind =] theorem remmExampleMatrix_one_zero : remmExampleMatrix R 1 0 = 0 := rfl
@[simp, grind =] theorem remmExampleMatrix_one_one : remmExampleMatrix R 1 1 = 1 := rfl
@[simp, grind =] theorem remmExampleMatrix_one_two : remmExampleMatrix R 1 2 = 1 := rfl
@[simp, grind =] theorem remmExampleMatrix_one_three : remmExampleMatrix R 1 3 = 1 := rfl
@[simp, grind =] theorem remmExampleMatrix_two_zero : remmExampleMatrix R 2 0 = 0 := rfl
@[simp, grind =] theorem remmExampleMatrix_two_one : remmExampleMatrix R 2 1 = 0 := rfl
@[simp, grind =] theorem remmExampleMatrix_two_two : remmExampleMatrix R 2 2 = 0 := rfl
@[simp, grind =] theorem remmExampleMatrix_two_three : remmExampleMatrix R 2 3 = 0 := rfl
@[simp, grind =] theorem remmExampleMatrix_three_zero : remmExampleMatrix R 3 0 = 1 := rfl
@[simp, grind =] theorem remmExampleMatrix_three_one : remmExampleMatrix R 3 1 = 1 := rfl
@[simp, grind =] theorem remmExampleMatrix_three_two : remmExampleMatrix R 3 2 = 3 := rfl
@[simp, grind =] theorem remmExampleMatrix_three_three : remmExampleMatrix R 3 3 = 2 := rfl

end Entries

/-- Applying a ring homomorphism entrywise maps `remmExampleMatrix R` to `remmExampleMatrix S`. -/
theorem remmExampleMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (remmExampleMatrix R).map f = remmExampleMatrix S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [map_ofNat]

private lemma cofactor_remmExampleMatrix_int : (remmExampleMatrix ℤ).cofactor = 0 := by
  ext i j
  rw [cofactor_eq_sign_mul_minor_det, det_fin_three]
  fin_cases i <;> fin_cases j <;> decide

section OverCommRing

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, `remmExampleMatrix R` has determinant `0`. -/
@[simp]
theorem det_remmExampleMatrix : (remmExampleMatrix R).det = 0 := by
  rw [det_eq_sum_entry_mul_cofactor_row (remmExampleMatrix R) 2]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : remmExampleMatrix R 2 j = 0 := by fin_cases j <;> simp
  rw [hj, zero_mul]

/-- Over any commutative ring `R`, the cofactor matrix of `remmExampleMatrix R` vanishes
identically. -/
@[simp]
theorem cofactor_remmExampleMatrix : (remmExampleMatrix R).cofactor = 0 := by
  rw [← remmExampleMatrix_map (Int.castRingHom R), cofactor_map, cofactor_remmExampleMatrix_int]
  ext i j
  simp

/-- Over any commutative ring `R`, the adjugate matrix of `remmExampleMatrix R` vanishes
identically. -/
@[simp]
theorem adjugate_remmExampleMatrix : (remmExampleMatrix R).adjugate = 0 := by
  rw [← cofactor_transpose_eq_adjugate, cofactor_remmExampleMatrix, transpose_zero]

end OverCommRing

end RemmExampleMatrixRing

section RemmExampleMatrixField

variable {K : Type*} [Field K]

/-- Over any field `K`, `remmExampleMatrix K` has rank at most `2`, deduced from the vanishing of
its cofactor matrix. -/
theorem rank_remmExampleMatrix_le_two : (remmExampleMatrix K).rank ≤ 2 :=
  rank_le_sub_two_of_cofactor_eq_zero (by decide : 1 ≤ 4) cofactor_remmExampleMatrix

/-- Over any field `K` (of arbitrary characteristic), `remmExampleMatrix K` has rank `2`. -/
@[simp]
theorem rank_remmExampleMatrix : (remmExampleMatrix K).rank = 2 := by
  refine le_antisymm rank_remmExampleMatrix_le_two ?_
  let emb : Fin 2 → Fin 4 := Fin.castLE (by decide : 2 ≤ 4)
  have hdet : ((remmExampleMatrix K).submatrix emb emb).det ≠ 0 := by
    rw [det_fin_two]
    simp [emb]
  have hsub_rank : ((remmExampleMatrix K).submatrix emb emb).rank = 2 := by
    simpa using rank_of_det_ne_zero hdet
  exact hsub_rank ▸ rank_submatrix_le (remmExampleMatrix K) emb emb

end RemmExampleMatrixField

end Papers.arxiv_2406_03998
