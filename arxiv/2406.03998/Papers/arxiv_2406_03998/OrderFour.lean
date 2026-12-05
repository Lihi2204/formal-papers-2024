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

public import PaperLib.LinearAlgebra.Determinant.CompoundAdjugate
public import Papers.arxiv_2406_03998.CofactorPreliminaries

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import PaperLib.LinearAlgebra.Matrix.CofactorMinor
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Determinants and Compound Matrices of Order `4`

Formalization (under standard Lean axioms) of Section 2 (*"Déterminant d'une matrice d'ordre
$4$"*, `main.tex` lines 238–562) of Elisabeth Remm, *"Déterminant d'une matrice carrée"*
(`arXiv:2406.03998v1`).

## Main declarations and source correspondence

* `2 × 2` minors and Laplace expansion (`main.tex` lines 248–291): `submatrixTwo`, `minorTwo`,
  `complSubmatrixTwo`, `complMinorTwo`, `det_fin_four_eq_sum_minorTwo`,
  `det_fin_four_row_zero_one`.
* `6 × 6` compound matrix and compound adjugate (`main.tex` lines 293–332): `mTwoFour`,
  `mTwoFourTilde`, `mTwoFour_mul_mTwoFourTilde`, `mTwoFourTilde_mul_mTwoFour`,
  `mTwoFour_mul_mTwoFourTilde_eq_zero`, `inv_mTwoFour`.
* Worked example and rank-`2` kernel matrix (`main.tex` lines 335–405):
  `mTwoFour_remmExampleMatrix`, `rank_mTwoFour_remmExampleMatrix`,
  `mTwoFourTilde_remmExampleMatrix`, `rankTwoKernelMatrix`,
  `remmExampleMatrix_mul_rankTwoKernelMatrix`, `span_cols_rankTwoKernelMatrix_remmExampleMatrix`,
  `mul_rankTwoKernelMatrix_eq_zero_of_rank_le_two`,
  `mul_rankTwoKernelMatrix_eq_zero_of_rank_eq_two`.
* Determinant `det m₂(a) = (det a)^3`, homomorphisms on `GL`, `SL`, `SO`, diagonal image
  criterion, and kernel `{±1}` (`main.tex` lines 409–484): `det_mTwoFour`, `phiTwoFourHom`,
  `diagonal_pair_prod_eq_of_mTwoFour_eq_diagonal`, `exists_phiTwoFourHom_eq_diagonal_iff`,
  `not_exists_phiTwoFourHom_eq_diagonal_real`, `mem_ker_phiTwoFourHom_iff`, `phiTwoFourHomSL`,
  `phiTwoFourHomSO`.
* Order-`3` compound matrix `m₃(a)` and double-iteration law (`main.tex` lines 488–561):
  `mThreeFour`, `mThreeFourTilde`, `mul_mThreeFourTilde`, `det_mThreeFour`, `phiThreeFourHom`,
  `phiThreeFourHomSL`, `phiThreeFourHomSO`, `mThreeFour_of_mem_specialOrthogonalGroup`,
  `mThreeFour_mThreeFour`, `phiThreeFourHomSL_involutive`, `phiThreeFourHomSO_involutive`.

## Formalization Notes

* `main.tex` lines 307, 309, 314: `mTwoFourTilde a` prints `+M_{13}^{23}` at `(3, 5)` and
  `-M_{13}^{13}` at `(5, 5)` (1-based) instead of `-M_{13}^{23}` and `+M_{13}^{13}`, and line 314
  omits the transpose on `m₂(a)` in `I_{6,2} · J · m₂(a)ᵀ · J · I_{6,2}`.
* `main.tex` lines 464–472: over a general field `K` (such as `ℝ`), `μ₁ μ₆ = μ₂ μ₅ = μ₃ μ₄`
  requires `μ₁ μ₂ / μ₄` to be a square in `K`; `not_exists_phiTwoFourHom_eq_diagonal_real`
  exhibits `diag(-1, 1, 1, 1, 1, -1)` over `ℝ` as a counterexample.
* `main.tex` lines 472–477: `φ₂ : GL(4, K) → GL(6, K)` is not globally injective;
  `mem_ker_phiTwoFourHom_iff` proves `ker(φ₂) = {±I₄}` over every integral domain.
* `main.tex` line 492: entry `(1, 2)` of `m₃(a)` is printed as `M_{124}^{124}` instead of
  `M_{123}^{124}`.
-/

@[expose] public section

namespace Papers.arxiv_2406_03998

open Matrix

/-! ### 1. Explicit `2 × 2` submatrices and minors on `Fin 4` -/

section MinorsTwoFour

private def complPairTuple (i₁ i₂ : Fin 4) : Fin 2 → Fin 4 :=
  match (i₁, i₂) with
  | (0, 1) => ![2, 3] | (0, 2) => ![1, 3] | (0, 3) => ![1, 2]
  | (1, 2) => ![0, 3] | (1, 3) => ![0, 2] | _ => ![0, 1]

private lemma complPair_orderEmbOfFin {i₁ i₂ : Fin 4} (hi : i₁ < i₂)
    (h : ({i₁, i₂} : Finset (Fin 4))ᶜ.card = 2) :
    (({i₁, i₂} : Finset (Fin 4))ᶜ.orderEmbOfFin h : Fin 2 → Fin 4) = complPairTuple i₁ i₂ := by
  refine (Finset.orderEmbOfFin_unique h ?_ ?_).symm
  · intro r; fin_cases i₁ <;> fin_cases i₂ <;> simp at hi <;> fin_cases r <;> decide
  · rw [Fin.strictMono_iff_lt_succ]
    intro r; fin_cases i₁ <;> fin_cases i₂ <;> simp at hi <;> fin_cases r <;> decide

/-- The `2 × 2` submatrix `a_{(i₁ i₂, j₁ j₂)}` formed by rows `i₁ < i₂` and columns `j₁ < j₂`. -/
def submatrixTwo {α : Type*} (a : Matrix (Fin 4) (Fin 4) α) {i₁ i₂ j₁ j₂ : Fin 4}
    (_hi : i₁ < i₂) (_hj : j₁ < j₂) : Matrix (Fin 2) (Fin 2) α :=
  a.submatrix ![i₁, i₂] ![j₁, j₂]

/-- Definitional equation for `submatrixTwo`. -/
theorem submatrixTwo_def {α : Type*} (a : Matrix (Fin 4) (Fin 4) α) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : submatrixTwo a hi hj = a.submatrix ![i₁, i₂] ![j₁, j₂] := rfl

@[simp, grind =]
theorem submatrixTwo_apply {α : Type*} (a : Matrix (Fin 4) (Fin 4) α) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) (r c : Fin 2) :
    submatrixTwo a hi hj r c = a (![i₁, i₂] r) (![j₁, j₂] c) := rfl

/-- The complementary `2 × 2` submatrix obtained by deleting rows `i₁ < i₂` and columns
`j₁ < j₂` in increasing order. -/
def complSubmatrixTwo {α : Type*} (a : Matrix (Fin 4) (Fin 4) α) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : Matrix (Fin 2) (Fin 2) α :=
  a.submatrix
    (({i₁, i₂} : Finset (Fin 4))ᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hi.ne]))
    (({j₁, j₂} : Finset (Fin 4))ᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hj.ne]))

/-- Definitional equation for `complSubmatrixTwo`. -/
theorem complSubmatrixTwo_def {α : Type*} (a : Matrix (Fin 4) (Fin 4) α) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    complSubmatrixTwo a hi hj = a.submatrix
      (({i₁, i₂} : Finset (Fin 4))ᶜ.orderEmbOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hi.ne]))
      (({j₁, j₂} : Finset (Fin 4))ᶜ.orderEmbOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hj.ne])) := rfl

@[simp, grind =]
theorem complSubmatrixTwo_apply {α : Type*} (a : Matrix (Fin 4) (Fin 4) α) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) (r c : Fin 2) :
    complSubmatrixTwo a hi hj r c =
      a (({i₁, i₂} : Finset (Fin 4))ᶜ.orderEmbOfFin
          (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hi.ne]) r)
        (({j₁, j₂} : Finset (Fin 4))ᶜ.orderEmbOfFin
          (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hj.ne]) c) := rfl

/-- Explicit evaluation of `submatrixTwo` at `(0, 1)` and `(0, 1)`. -/
theorem submatrixTwo_zero_one_zero_one {α : Type*} (a : Matrix (Fin 4) (Fin 4) α) :
    submatrixTwo a (by decide : (0 : Fin 4) < 1) (by decide : (0 : Fin 4) < 1) =
      Matrix.of ![![a 0 0, a 0 1], ![a 1 0, a 1 1]] := by
  ext r c; fin_cases r <;> fin_cases c <;> rfl

/-- Explicit evaluation of `complSubmatrixTwo` at `(0, 1)` and `(0, 1)`. -/
theorem complSubmatrixTwo_zero_one_zero_one {α : Type*} (a : Matrix (Fin 4) (Fin 4) α) :
    complSubmatrixTwo a (by decide : (0 : Fin 4) < 1) (by decide : (0 : Fin 4) < 1) =
      submatrixTwo a (by decide : (2 : Fin 4) < 3) (by decide : (2 : Fin 4) < 3) := by
  rw [complSubmatrixTwo_def, submatrixTwo_def,
    complPair_orderEmbOfFin (by decide : (0 : Fin 4) < 1)]; rfl

/-- Explicit evaluation of `complSubmatrixTwo` at `(2, 3)` and `(2, 3)`. -/
theorem complSubmatrixTwo_two_three_two_three {α : Type*} (a : Matrix (Fin 4) (Fin 4) α) :
    complSubmatrixTwo a (by decide : (2 : Fin 4) < 3) (by decide : (2 : Fin 4) < 3) =
      submatrixTwo a (by decide : (0 : Fin 4) < 1) (by decide : (0 : Fin 4) < 1) := by
  rw [complSubmatrixTwo_def, submatrixTwo_def,
    complPair_orderEmbOfFin (by decide : (2 : Fin 4) < 3)]; rfl

variable {R : Type*} [CommRing R]

/-- The `2 × 2` minor `M_{i₁ i₂}^{j₁ j₂} = det a_{(i₁ i₂, j₁ j₂)}`. -/
def minorTwo (a : Matrix (Fin 4) (Fin 4) R) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : R := (submatrixTwo a hi hj).det

/-- Definitional equation for `minorTwo`. -/
theorem minorTwo_def (a : Matrix (Fin 4) (Fin 4) R) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : minorTwo a hi hj = (submatrixTwo a hi hj).det := rfl

@[simp, grind =]
theorem minorTwo_apply (a : Matrix (Fin 4) (Fin 4) R) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    minorTwo a hi hj = a i₁ j₁ * a i₂ j₂ - a i₁ j₂ * a i₂ j₁ := by
  rw [minorTwo_def, submatrixTwo_def, det_fin_two]; rfl

/-- Ring homomorphisms commute with `minorTwo`. -/
theorem map_minorTwo {S : Type*} [CommRing S] (φ : R →+* S) (a : Matrix (Fin 4) (Fin 4) R)
    {i₁ i₂ j₁ j₂ : Fin 4} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    φ (minorTwo a hi hj) = minorTwo (a.map φ) hi hj := by simp [minorTwo_apply]

/-- The complementary `2 × 2` minor `det (complSubmatrixTwo a hi hj)`. -/
def complMinorTwo (a : Matrix (Fin 4) (Fin 4) R) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : R := (complSubmatrixTwo a hi hj).det

/-- Definitional equation for `complMinorTwo`. -/
theorem complMinorTwo_def (a : Matrix (Fin 4) (Fin 4) R) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : complMinorTwo a hi hj = (complSubmatrixTwo a hi hj).det := rfl

private lemma complMinorTwo_eval (a : Matrix (Fin 4) (Fin 4) R) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    complMinorTwo a hi hj = (a.submatrix (complPairTuple i₁ i₂) (complPairTuple j₁ j₂)).det := by
  rw [complMinorTwo_def, complSubmatrixTwo_def, complPair_orderEmbOfFin hi,
    complPair_orderEmbOfFin hj]

@[simp]
theorem complMinorTwo_zero_one_zero_one (a : Matrix (Fin 4) (Fin 4) R) :
    complMinorTwo a (by decide : (0 : Fin 4) < 1) (by decide : (0 : Fin 4) < 1) =
      minorTwo a (by decide : (2 : Fin 4) < 3) (by decide : (2 : Fin 4) < 3) := by
  rw [complMinorTwo_def, complSubmatrixTwo_zero_one_zero_one, minorTwo_def]

@[simp]
theorem complMinorTwo_two_three_two_three (a : Matrix (Fin 4) (Fin 4) R) :
    complMinorTwo a (by decide : (2 : Fin 4) < 3) (by decide : (2 : Fin 4) < 3) =
      minorTwo a (by decide : (0 : Fin 4) < 1) (by decide : (0 : Fin 4) < 1) := by
  rw [complMinorTwo_def, complSubmatrixTwo_two_three_two_three, minorTwo_def]

end MinorsTwoFour

/-! ### 2. Laplace expansion by `2 × 2` minors for `4 × 4` matrices -/

section LaplaceTwoFour

variable {R : Type*} [CommRing R]

/-- Lexicographically ordered list of strictly increasing pairs in `Fin 4`. -/
def pairFourList : Fin 6 → {q : Fin 4 × Fin 4 // q.1 < q.2} :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]

/-- Inverse index of a strictly increasing pair in `Fin 4`. -/
def pairFourIndex (p : {q : Fin 4 × Fin 4 // q.1 < q.2}) : Fin 6 :=
  match p.1 with
  | (0, 1) => 0 | (0, 2) => 1 | (0, 3) => 2
  | (1, 2) => 3 | (1, 3) => 4 | (2, 3) => 5 | _ => 0

/-- Equivalence between `Fin 6` and strictly increasing pairs in `Fin 4`. -/
def finSixEquivPairFour : Fin 6 ≃ {q : Fin 4 × Fin 4 // q.1 < q.2} where
  toFun := pairFourList
  invFun := pairFourIndex
  left_inv r := by fin_cases r <;> rfl
  right_inv := by
    rintro ⟨⟨j₁, j₂⟩, hj⟩; fin_cases j₁ <;> fin_cases j₂ <;> simp at hj <;> rfl

/-- **Theorem (`main.tex` lines 266–268).** Laplace expansion of a `4 × 4` determinant along any
pair of rows `i₁ < i₂` in terms of `2 × 2` minors and their complementary minors. -/
theorem det_fin_four_eq_sum_minorTwo (a : Matrix (Fin 4) (Fin 4) R) {i₁ i₂ : Fin 4}
    (hi : i₁ < i₂) :
    a.det = ∑ p : {q : Fin 4 × Fin 4 // q.1 < q.2},
      (-1 : R) ^ ((i₁ : ℕ) + (i₂ : ℕ) + (p.1.1 : ℕ) + (p.1.2 : ℕ)) *
        minorTwo a hi p.2 * complMinorTwo a hi p.2 := by
  rw [← finSixEquivPairFour.sum_comp, Fin.sum_univ_six, det_fin_four]
  simp only [finSixEquivPairFour, pairFourList, minorTwo_apply, complMinorTwo_eval,
    complPairTuple, det_fin_two, submatrix_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> simp at hi <;> norm_num <;> ring

/-- **Explicit `6`-term expansion for `(i₁, i₂) = (0, 1)` (`main.tex` line 272).** -/
theorem det_fin_four_row_zero_one (a : Matrix (Fin 4) (Fin 4) R) :
    a.det =
      minorTwo a (by decide : (0 : Fin 4) < 1) (by decide : (0 : Fin 4) < 1) *
        minorTwo a (by decide : (2 : Fin 4) < 3) (by decide : (2 : Fin 4) < 3) -
      minorTwo a (by decide : (0 : Fin 4) < 1) (by decide : (0 : Fin 4) < 2) *
        minorTwo a (by decide : (2 : Fin 4) < 3) (by decide : (1 : Fin 4) < 3) +
      minorTwo a (by decide : (0 : Fin 4) < 1) (by decide : (0 : Fin 4) < 3) *
        minorTwo a (by decide : (2 : Fin 4) < 3) (by decide : (1 : Fin 4) < 2) +
      minorTwo a (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) *
        minorTwo a (by decide : (2 : Fin 4) < 3) (by decide : (0 : Fin 4) < 3) -
      minorTwo a (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) *
        minorTwo a (by decide : (2 : Fin 4) < 3) (by decide : (0 : Fin 4) < 2) +
      minorTwo a (by decide : (0 : Fin 4) < 1) (by decide : (2 : Fin 4) < 3) *
        minorTwo a (by decide : (2 : Fin 4) < 3) (by decide : (0 : Fin 4) < 1) := by
  rw [det_fin_four_eq_sum_minorTwo a (by decide : (0 : Fin 4) < 1),
    ← finSixEquivPairFour.sum_comp, Fin.sum_univ_six]
  simp only [finSixEquivPairFour, pairFourList, minorTwo_apply, complMinorTwo_eval,
    complPairTuple, det_fin_two, submatrix_apply]
  norm_num; ring

end LaplaceTwoFour

/-! ### 3. Order-`2` compound matrix `mTwoFour` and compound adjugate `mTwoFourTilde` -/

section CompoundTwoFour

variable {R : Type*} [CommRing R]

/-- Canonical index equivalence between `Fin 6` and `Fin (Nat.choose 4 2)`. -/
def sixChooseFourTwo : Fin 6 ≃ Fin (Nat.choose 4 2) := finCongr (by decide : 6 = Nat.choose 4 2)

/-- The `6 × 6` order-`2` compound matrix `m₂(a)` indexed lexicographically. -/
noncomputable def mTwoFour (a : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  (lexCompound 2 a).submatrix sixChooseFourTwo sixChooseFourTwo

/-- Definitional equation for `mTwoFour`. -/
theorem mTwoFour_def (a : Matrix (Fin 4) (Fin 4) R) :
    mTwoFour a = (lexCompound 2 a).submatrix sixChooseFourTwo sixChooseFourTwo := rfl

@[simp, grind =]
theorem mTwoFour_apply (a : Matrix (Fin 4) (Fin 4) R) (r c : Fin 6) :
    mTwoFour a r c = (a.submatrix (Set.powersetCard.lexOrderEmb 4 2 (sixChooseFourTwo r))
      (Set.powersetCard.lexOrderEmb 4 2 (sixChooseFourTwo c))).det := rfl

private lemma coe_lexOrderEmb_sixChooseFourTwo (r : Fin 6) :
    (Set.powersetCard.lexOrderEmb 4 2 (sixChooseFourTwo r) : Fin 2 → Fin 4) =
      ![(finSixEquivPairFour r).1.1, (finSixEquivPairFour r).1.2] := by
  fin_cases r
  · exact Set.powersetCard.coe_lexOrderEmb_four_two_zero
  · exact Set.powersetCard.coe_lexOrderEmb_four_two_one
  · exact Set.powersetCard.coe_lexOrderEmb_four_two_two
  · exact Set.powersetCard.coe_lexOrderEmb_four_two_three
  · exact Set.powersetCard.coe_lexOrderEmb_four_two_four
  · exact Set.powersetCard.coe_lexOrderEmb_four_two_five

/-- Entrywise formula for `mTwoFour a r c` in terms of `minorTwo`. -/
theorem mTwoFour_apply_eq_minorTwo (a : Matrix (Fin 4) (Fin 4) R) (r c : Fin 6) :
    mTwoFour a r c = minorTwo a (finSixEquivPairFour r).2 (finSixEquivPairFour c).2 := by
  rw [mTwoFour_apply, minorTwo_def, submatrixTwo_def, coe_lexOrderEmb_sixChooseFourTwo,
    coe_lexOrderEmb_sixChooseFourTwo]

/-- The `6 × 6` compound adjugate `\widetilde{m₂(a)}` satisfying
`mTwoFour a * mTwoFourTilde a = a.det • 1`. -/
noncomputable def mTwoFourTilde (a : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  (lexCompoundAdjugate 2 (by decide : 2 ≤ 4) a).submatrix sixChooseFourTwo sixChooseFourTwo

/-- Definitional equation for `mTwoFourTilde`. -/
theorem mTwoFourTilde_def (a : Matrix (Fin 4) (Fin 4) R) :
    mTwoFourTilde a = (lexCompoundAdjugate 2 (by decide : 2 ≤ 4) a).submatrix
      sixChooseFourTwo sixChooseFourTwo := rfl

@[simp, grind =]
theorem mTwoFourTilde_apply (a : Matrix (Fin 4) (Fin 4) R) (r c : Fin 6) :
    mTwoFourTilde a r c =
      lexCompoundAdjugate 2 (by decide : 2 ≤ 4) a (sixChooseFourTwo r) (sixChooseFourTwo c) := rfl

/-- Alternating sign vector `![1, -1, 1, 1, -1, 1]` on `2`-element subsets of `Fin 4`. -/
def signSixTwo (r : Fin 6) : R := (![1, -1, 1, 1, -1, 1] : Fin 6 → R) r

private lemma signSixTwo_eq (r : Fin 6) :
    ((Set.powersetCard.sign
        ((Set.powersetCard.lexFinChooseEquiv 4 2).symm (sixChooseFourTwo r)) : ℤ) : R) =
      signSixTwo r := by
  rw [Set.powersetCard.sign_eq_neg_one_pow_sum]
  have hval : ((Set.powersetCard.lexFinChooseEquiv 4 2).symm (sixChooseFourTwo r)).val =
      Finset.univ.map (Set.powersetCard.lexOrderEmb 4 2 (sixChooseFourTwo r)).toEmbedding := rfl
  rw [hval, Finset.sum_map, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RelEmbedding.coe_toEmbedding, coe_lexOrderEmb_sixChooseFourTwo]
  fin_cases r <;> norm_num [signSixTwo, finSixEquivPairFour, pairFourList]

/-- Entrywise formula for `mTwoFourTilde a r c` in terms of signed complementary `2 × 2` minors. -/
theorem mTwoFourTilde_apply_eq_minorTwo (a : Matrix (Fin 4) (Fin 4) R) (r c : Fin 6) :
    mTwoFourTilde a r c = signSixTwo r * signSixTwo c *
      minorTwo a (finSixEquivPairFour c.rev).2 (finSixEquivPairFour r.rev).2 := by
  rw [mTwoFourTilde_apply, lexCompoundAdjugate_apply, signSixTwo_eq, signSixTwo_eq,
    lexComplCompound_apply_eq_lexCompound]
  have hrev (q : Fin 6) :
      Fin.cast (Nat.choose_symm (by decide : 2 ≤ 4)).symm (sixChooseFourTwo q).rev =
        sixChooseFourTwo q.rev := by fin_cases q <;> rfl
  rw [hrev c, hrev r]
  change signSixTwo r * mTwoFour a c.rev r.rev * signSixTwo c = _
  rw [mTwoFour_apply_eq_minorTwo]; ring

@[simp]
theorem mTwoFour_one : mTwoFour (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  rw [mTwoFour_def, lexCompound_one, submatrix_one_equiv]

theorem mTwoFour_mul (a b : Matrix (Fin 4) (Fin 4) R) :
    mTwoFour (a * b) = mTwoFour a * mTwoFour b := by
  rw [mTwoFour_def, lexCompound_mul, ← submatrix_mul_equiv _ _ _ sixChooseFourTwo]; rfl

@[simp]
theorem mTwoFour_transpose (a : Matrix (Fin 4) (Fin 4) R) : mTwoFour aᵀ = (mTwoFour a)ᵀ := by
  ext r c
  rw [mTwoFour_apply, transpose_apply, mTwoFour_apply, ← transpose_submatrix, det_transpose]

theorem map_mTwoFour {S : Type*} [CommRing S] (φ : R →+* S) (a : Matrix (Fin 4) (Fin 4) R) :
    (mTwoFour a).map φ = mTwoFour (a.map φ) := by
  ext r c
  rw [map_apply, mTwoFour_apply_eq_minorTwo, mTwoFour_apply_eq_minorTwo, map_minorTwo]

theorem map_mTwoFourTilde {S : Type*} [CommRing S] (φ : R →+* S)
    (a : Matrix (Fin 4) (Fin 4) R) : (mTwoFourTilde a).map φ = mTwoFourTilde (a.map φ) := by
  ext r c
  rw [map_apply, mTwoFourTilde_apply_eq_minorTwo, mTwoFourTilde_apply_eq_minorTwo, map_mul,
    map_mul, map_minorTwo]
  have hs (q : Fin 6) : φ (signSixTwo q) = signSixTwo q := by fin_cases q <;> simp [signSixTwo]
  rw [hs r, hs c]

/-- **Right compound adjugate identity (`main.tex` equation `(m2)`, line 328).** -/
theorem mTwoFour_mul_mTwoFourTilde (a : Matrix (Fin 4) (Fin 4) R) :
    mTwoFour a * mTwoFourTilde a = a.det • 1 := by
  rw [mTwoFour_def, mTwoFourTilde_def, submatrix_mul_equiv _ _ _ sixChooseFourTwo,
    lexCompound_mul_lexCompoundAdjugate (by decide : 2 ≤ 4) a]
  ext r c; simp [submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- **Left compound adjugate identity.** -/
theorem mTwoFourTilde_mul_mTwoFour (a : Matrix (Fin 4) (Fin 4) R) :
    mTwoFourTilde a * mTwoFour a = a.det • 1 := by
  rw [mTwoFourTilde_def, mTwoFour_def, submatrix_mul_equiv _ _ _ sixChooseFourTwo,
    lexCompoundAdjugate_mul_lexCompound (by decide : 2 ≤ 4) a]
  ext r c; simp [submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- Singular annihilation on the right (`main.tex` line 331). -/
theorem mTwoFour_mul_mTwoFourTilde_eq_zero {a : Matrix (Fin 4) (Fin 4) R} (ha : a.det = 0) :
    mTwoFour a * mTwoFourTilde a = 0 := by rw [mTwoFour_mul_mTwoFourTilde, ha, zero_smul]

/-- Singular annihilation on the left. -/
theorem mTwoFourTilde_mul_mTwoFour_eq_zero {a : Matrix (Fin 4) (Fin 4) R} (ha : a.det = 0) :
    mTwoFourTilde a * mTwoFour a = 0 := by rw [mTwoFourTilde_mul_mTwoFour, ha, zero_smul]

/-- Inverse of `mTwoFour a` over a field when `a.det ≠ 0` (`main.tex` line 332). -/
theorem inv_mTwoFour {K : Type*} [Field K] {a : Matrix (Fin 4) (Fin 4) K} (ha : a.det ≠ 0) :
    (mTwoFour a)⁻¹ = (a.det)⁻¹ • mTwoFourTilde a := by
  refine inv_eq_right_inv ?_
  rw [mul_smul_comm, mTwoFour_mul_mTwoFourTilde, smul_smul, inv_mul_cancel₀ ha, one_smul]

end CompoundTwoFour

/-! ### 4. Worked `4 × 4` example and rank-`2` kernel annihilator matrix -/

section WorkedExampleAndRankTwoKernel

private lemma mTwoFour_remmExampleMatrix_int :
    mTwoFour (remmExampleMatrix ℤ) =
      Matrix.of ![![1, 1, 1, -2, -1, 1], ![0, 0, 0, 0, 0, 0], ![2, 2, 2, -4, -2, 2],
                 ![0, 0, 0, 0, 0, 0], ![-1, -1, -1, 2, 1, -1], ![0, 0, 0, 0, 0, 0]] := by
  ext r c; rw [mTwoFour_apply_eq_minorTwo]; fin_cases r <;> fin_cases c <;> decide

private lemma mTwoFourTilde_remmExampleMatrix_int :
    mTwoFourTilde (remmExampleMatrix ℤ) =
      Matrix.of ![![0, 1, 0, 2, 0, 1], ![0, 1, 0, 2, 0, 1], ![0, -2, 0, -4, 0, -2],
                 ![0, 1, 0, 2, 0, 1], ![0, -1, 0, -2, 0, -1], ![0, 1, 0, 2, 0, 1]] := by
  ext r c; rw [mTwoFourTilde_apply_eq_minorTwo]; fin_cases r <;> fin_cases c <;> decide

/-- **Worked example (`main.tex` lines 337–345).** Explicit `6 × 6` order-`2` compound matrix of
`remmExampleMatrix R` over any commutative ring `R`. -/
theorem mTwoFour_remmExampleMatrix (R : Type*) [CommRing R] :
    mTwoFour (remmExampleMatrix R) =
      Matrix.of ![![1, 1, 1, -2, -1, 1], ![0, 0, 0, 0, 0, 0], ![2, 2, 2, -4, -2, 2],
                 ![0, 0, 0, 0, 0, 0], ![-1, -1, -1, 2, 1, -1], ![0, 0, 0, 0, 0, 0]] := by
  rw [← remmExampleMatrix_map (Int.castRingHom R), ← map_mTwoFour, mTwoFour_remmExampleMatrix_int]
  ext r c; fin_cases r <;> fin_cases c <;> simp

/-- **Worked example (`main.tex` line 346).** `mTwoFour (remmExampleMatrix K)` has rank `1`. -/
@[simp]
theorem rank_mTwoFour_remmExampleMatrix (K : Type*) [Field K] :
    (mTwoFour (remmExampleMatrix K)).rank = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of ![![1], ![0], ![2], ![0], ![-1], ![0]],
      Matrix.of ![![1, 1, 1, -2, -1, 1]], ?_⟩
    rw [mTwoFour_remmExampleMatrix]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]; norm_num
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨![0], Function.injective_of_subsingleton _⟩,
      ⟨![0], Function.injective_of_subsingleton _⟩, ?_⟩
    rw [det_fin_one, submatrix_apply, mTwoFour_remmExampleMatrix]; simp

/-- **Worked example (`main.tex` lines 347–356).** Explicit `6 × 6` compound adjugate
`\widetilde{m₂(a)}` of `remmExampleMatrix R`. -/
theorem mTwoFourTilde_remmExampleMatrix (R : Type*) [CommRing R] :
    mTwoFourTilde (remmExampleMatrix R) =
      Matrix.of ![![0, 1, 0, 2, 0, 1], ![0, 1, 0, 2, 0, 1], ![0, -2, 0, -4, 0, -2],
                 ![0, 1, 0, 2, 0, 1], ![0, -1, 0, -2, 0, -1], ![0, 1, 0, 2, 0, 1]] := by
  rw [← remmExampleMatrix_map (Int.castRingHom R), ← map_mTwoFourTilde,
    mTwoFourTilde_remmExampleMatrix_int]
  ext r c; fin_cases r <;> fin_cases c <;> simp

/-- Verification that `m₂(a) · \widetilde{m₂(a)} = 0` for `remmExampleMatrix R`
(`main.tex` line 357). -/
theorem mTwoFour_mul_mTwoFourTilde_remmExampleMatrix_eq_zero (R : Type*) [CommRing R] :
    mTwoFour (remmExampleMatrix R) * mTwoFourTilde (remmExampleMatrix R) = 0 :=
  mTwoFour_mul_mTwoFourTilde_eq_zero det_remmExampleMatrix

/-- The order-`2` cofactor annihilator matrix based on rows `i₁ < i₂` (`main.tex` lines 398–403),
whose columns lie in `ker a` whenever `rank a ≤ 2`. -/
def rankTwoKernelMatrix {R : Type*} [CommRing R] (a : Matrix (Fin 4) (Fin 4) R)
    {i₁ i₂ : Fin 4} (hi : i₁ < i₂) : Matrix (Fin 4) (Fin 4) R :=
  let m01 := minorTwo a hi (by decide : (0 : Fin 4) < 1)
  let m02 := minorTwo a hi (by decide : (0 : Fin 4) < 2)
  let m03 := minorTwo a hi (by decide : (0 : Fin 4) < 3)
  let m12 := minorTwo a hi (by decide : (1 : Fin 4) < 2)
  let m13 := minorTwo a hi (by decide : (1 : Fin 4) < 3)
  let m23 := minorTwo a hi (by decide : (2 : Fin 4) < 3)
  Matrix.of ![![m12, m13, m23, 0], ![-m02, -m03, 0, m23],
             ![m01, 0, -m03, -m13], ![0, m01, m02, m12]]

/-- Definitional equation for `rankTwoKernelMatrix`. -/
theorem rankTwoKernelMatrix_def {R : Type*} [CommRing R] (a : Matrix (Fin 4) (Fin 4) R)
    {i₁ i₂ : Fin 4} (hi : i₁ < i₂) :
    rankTwoKernelMatrix a hi =
      let m01 := minorTwo a hi (by decide : (0 : Fin 4) < 1)
      let m02 := minorTwo a hi (by decide : (0 : Fin 4) < 2)
      let m03 := minorTwo a hi (by decide : (0 : Fin 4) < 3)
      let m12 := minorTwo a hi (by decide : (1 : Fin 4) < 2)
      let m13 := minorTwo a hi (by decide : (1 : Fin 4) < 3)
      let m23 := minorTwo a hi (by decide : (2 : Fin 4) < 3)
      Matrix.of ![![m12, m13, m23, 0], ![-m02, -m03, 0, m23],
                 ![m01, 0, -m03, -m13], ![0, m01, m02, m12]] := rfl

/-- Explicit evaluation of `rankTwoKernelMatrix (remmExampleMatrix R)` at `(0, 1)`
(`main.tex` lines 375–380). -/
theorem rankTwoKernelMatrix_remmExampleMatrix (R : Type*) [CommRing R] :
    rankTwoKernelMatrix (remmExampleMatrix R) (by decide : (0 : Fin 4) < 1) =
      Matrix.of ![![-2, -1, 1, 0], ![-1, -1, 0, 1], ![1, 0, -1, 1], ![0, 1, 1, -2]] := by
  ext r c; rw [rankTwoKernelMatrix_def]
  fin_cases r <;> fin_cases c <;> simp [minorTwo_apply] <;> norm_num

/-- Verification that `remmExampleMatrix R * rankTwoKernelMatrix (remmExampleMatrix R) _ = 0`
(`main.tex` lines 359–381). -/
theorem remmExampleMatrix_mul_rankTwoKernelMatrix (R : Type*) [CommRing R] :
    remmExampleMatrix R *
      rankTwoKernelMatrix (remmExampleMatrix R) (by decide : (0 : Fin 4) < 1) = 0 := by
  rw [rankTwoKernelMatrix_remmExampleMatrix]
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- **Worked example kernel spanning (`main.tex` lines 382–389).** Over any field `K`, the
columns of `rankTwoKernelMatrix (remmExampleMatrix K)` span
`LinearMap.ker (remmExampleMatrix K).mulVecLin`. -/
theorem span_cols_rankTwoKernelMatrix_remmExampleMatrix (K : Type*) [Field K] :
    Submodule.span K
        (Set.range (rankTwoKernelMatrix (remmExampleMatrix K) (by decide : (0 : Fin 4) < 1)).col) =
      LinearMap.ker (remmExampleMatrix K).mulVecLin := by
  set W := rankTwoKernelMatrix (remmExampleMatrix K) (by decide : (0 : Fin 4) < 1)
  have hle :
      Submodule.span K (Set.range W.col) ≤ LinearMap.ker (remmExampleMatrix K).mulVecLin := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    have h := congrFun (congrFun (remmExampleMatrix_mul_rankTwoKernelMatrix K) i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hker_dim : Module.finrank K (LinearMap.ker (remmExampleMatrix K).mulVecLin) = 2 := by
    have hbal := LinearMap.finrank_range_add_finrank_ker (remmExampleMatrix K).mulVecLin
    rw [← Matrix.rank, rank_remmExampleMatrix, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hbal
    omega
  have hspan_le : Module.finrank K (Submodule.span K (Set.range W.col)) ≤ 2 :=
    hker_dim ▸ Submodule.finrank_mono hle
  have hli : LinearIndependent K (![W.col 0, W.col 1] : Fin 2 → Fin 4 → K) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp [W, rankTwoKernelMatrix_remmExampleMatrix, Fin.sum_univ_two] at h0 h1
    intro i; fin_cases i
    · simp only [Fin.zero_eta]; linear_combination -h0 + h1
    · simp only [Fin.mk_one]; linear_combination h0 - 2 * h1
  have hspan_ge : 2 ≤ Module.finrank K (Submodule.span K (Set.range W.col)) := by
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = Module.finrank K (Submodule.span K (Set.range (![W.col 0, W.col 1] : Fin 2 → _))) :=
          (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank K (Submodule.span K (Set.range W.col)) := by
          refine Submodule.finrank_mono (Submodule.span_mono ?_)
          rintro _ ⟨i, rfl⟩; fin_cases i
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
  omega

private lemma det_three_row_zero_eq_zero_of_rank_le_two {K : Type*} [Field K]
    {a : Matrix (Fin 4) (Fin 4) K} (ha : a.rank ≤ 2) (k i₁ i₂ : Fin 4) (hi : i₁ < i₂)
    {j₀ j₁ j₂ : Fin 4} (hj01 : j₀ < j₁) (hj12 : j₁ < j₂) :
    (a.submatrix ![k, i₁, i₂] ![j₀, j₁, j₂]).det = 0 := by
  by_cases hk1 : k = i₁
  · subst hk1; exact det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 1) (by ext c; rfl)
  by_cases hk2 : k = i₂
  · subst hk2; exact det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 2) (by ext c; rfl)
  let r : Fin 3 ↪ Fin 4 := ⟨![k, i₁, i₂], by
    intro u v huv; fin_cases u <;> fin_cases v <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        zero_ne_one, one_ne_zero, Fin.reduceEq] at huv ⊢
    · exact absurd huv hk1
    · exact absurd huv hk2
    · exact absurd huv.symm hk1
    · exact absurd huv hi.ne
    · exact absurd huv.symm hk2
    · exact absurd huv.symm hi.ne⟩
  let c : Fin 3 ↪ Fin 4 := ⟨![j₀, j₁, j₂], by
    intro u v huv; fin_cases u <;> fin_cases v <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        zero_ne_one, one_ne_zero, Fin.reduceEq] at huv ⊢
    · exact absurd huv hj01.ne
    · exact absurd huv (hj01.trans hj12).ne
    · exact absurd huv.symm hj01.ne
    · exact absurd huv hj12.ne
    · exact absurd huv.symm (hj01.trans hj12).ne
    · exact absurd huv.symm hj12.ne⟩
  exact (Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp ha) r c

/-- **Proposition (`main.tex` lines 394–405).** Over any field `K`, if `a.rank ≤ 2`, then
`a * rankTwoKernelMatrix a hi = 0` for every pair of rows `i₁ < i₂`. -/
theorem mul_rankTwoKernelMatrix_eq_zero_of_rank_le_two {K : Type*} [Field K]
    {a : Matrix (Fin 4) (Fin 4) K} (ha : a.rank ≤ 2) {i₁ i₂ : Fin 4} (hi : i₁ < i₂) :
    a * rankTwoKernelMatrix a hi = 0 := by
  ext k col
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply, rankTwoKernelMatrix_def]
  fin_cases col
  · have h := det_three_row_zero_eq_zero_of_rank_le_two ha k i₁ i₂ hi
      (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)
    rw [det_fin_three] at h
    have h' : a k 0 * a i₁ 1 * a i₂ 2 - a k 0 * a i₁ 2 * a i₂ 1 -
        a k 1 * a i₁ 0 * a i₂ 2 + a k 1 * a i₁ 2 * a i₂ 0 +
        a k 2 * a i₁ 0 * a i₂ 1 - a k 2 * a i₁ 1 * a i₂ 0 = 0 := by simpa [submatrix_apply] using h
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta,
      minorTwo_apply, mul_zero, add_zero]
    linear_combination h'
  · have h := det_three_row_zero_eq_zero_of_rank_le_two ha k i₁ i₂ hi
      (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3)
    rw [det_fin_three] at h
    have h' : a k 0 * a i₁ 1 * a i₂ 3 - a k 0 * a i₁ 3 * a i₂ 1 -
        a k 1 * a i₁ 0 * a i₂ 3 + a k 1 * a i₁ 3 * a i₂ 0 +
        a k 3 * a i₁ 0 * a i₂ 1 - a k 3 * a i₁ 1 * a i₂ 0 = 0 := by simpa [submatrix_apply] using h
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one,
      minorTwo_apply, mul_zero, add_zero]
    linear_combination h'
  · have h := det_three_row_zero_eq_zero_of_rank_le_two ha k i₁ i₂ hi
      (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
    rw [det_fin_three] at h
    have h' : a k 0 * a i₁ 2 * a i₂ 3 - a k 0 * a i₁ 3 * a i₂ 2 -
        a k 2 * a i₁ 0 * a i₂ 3 + a k 2 * a i₁ 3 * a i₂ 0 +
        a k 3 * a i₁ 0 * a i₂ 2 - a k 3 * a i₁ 2 * a i₂ 0 = 0 := by simpa [submatrix_apply] using h
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk,
      minorTwo_apply, mul_zero]
    linear_combination h'
  · have h := det_three_row_zero_eq_zero_of_rank_le_two ha k i₁ i₂ hi
      (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
    rw [det_fin_three] at h
    have h' : a k 1 * a i₁ 2 * a i₂ 3 - a k 1 * a i₁ 3 * a i₂ 2 -
        a k 2 * a i₁ 1 * a i₂ 3 + a k 2 * a i₁ 3 * a i₂ 1 +
        a k 3 * a i₁ 1 * a i₂ 2 - a k 3 * a i₁ 2 * a i₂ 1 = 0 := by simpa [submatrix_apply] using h
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk,
      minorTwo_apply, mul_zero, zero_add]
    linear_combination h'

/-- **Proposition (`main.tex` line 395, exact rank-`2` statement).** If `a.rank = 2`, then
`a * rankTwoKernelMatrix a hi = 0`. -/
theorem mul_rankTwoKernelMatrix_eq_zero_of_rank_eq_two {K : Type*} [Field K]
    {a : Matrix (Fin 4) (Fin 4) K} (ha : a.rank = 2) {i₁ i₂ : Fin 4} (hi : i₁ < i₂) :
    a * rankTwoKernelMatrix a hi = 0 := mul_rankTwoKernelMatrix_eq_zero_of_rank_le_two ha.le hi

end WorkedExampleAndRankTwoKernel

/-! ### 5. Determinant of `mTwoFour`, group homomorphisms, diagonal criterion, and kernel `{±1}` -/

section HomomorphismTwoFour

variable {R : Type*} [CommRing R]

/-- **Proposition (`main.tex` lines 412–414).** `(mTwoFour a).det = a.det ^ 3` over any
commutative ring `R`. -/
theorem det_mTwoFour (a : Matrix (Fin 4) (Fin 4) R) : (mTwoFour a).det = a.det ^ 3 := by
  rw [mTwoFour_def, det_submatrix_equiv_self, det_lexCompound (by decide : 1 ≤ 2)]; norm_num

/-- **Proposition (`main.tex` lines 456–460).** Group homomorphism `φ₂ : GL(4, R) →* GL(6, R)`. -/
noncomputable def phiTwoFourHom : GL (Fin 4) R →* GL (Fin 6) R where
  toFun g :=
    { val := mTwoFour (g : Matrix (Fin 4) (Fin 4) R)
      inv := mTwoFour (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R)
      val_inv := by rw [← mTwoFour_mul, Units.mul_inv, mTwoFour_one]
      inv_val := by rw [← mTwoFour_mul, Units.inv_mul, mTwoFour_one] }
  map_one' := Units.ext mTwoFour_one
  map_mul' g h := Units.ext
    (mTwoFour_mul (g : Matrix (Fin 4) (Fin 4) R) (h : Matrix (Fin 4) (Fin 4) R))

@[simp]
theorem coe_phiTwoFourHom (g : GL (Fin 4) R) :
    (phiTwoFourHom g : Matrix (Fin 6) (Fin 6) R) = mTwoFour (g : Matrix (Fin 4) (Fin 4) R) := rfl

/-- **Diagonal Plücker necessity (`main.tex` line 464).** If `mTwoFour a = Matrix.diagonal μ`,
then `μ 0 * μ 5 = μ 1 * μ 4 = μ 2 * μ 3 = a.det`. -/
theorem diagonal_pair_prod_eq_of_mTwoFour_eq_diagonal {a : Matrix (Fin 4) (Fin 4) R}
    {μ : Fin 6 → R} (h : mTwoFour a = Matrix.diagonal μ) :
    μ 0 * μ 5 = a.det ∧ μ 1 * μ 4 = a.det ∧ μ 2 * μ 3 = a.det ∧
      μ 0 * μ 5 = μ 1 * μ 4 ∧ μ 0 * μ 5 = μ 2 * μ 3 := by
  have hid := mTwoFour_mul_mTwoFourTilde a
  rw [h] at hid
  have h00 := congrFun (congrFun hid 0) 0
  have h11 := congrFun (congrFun hid 1) 1
  have h22 := congrFun (congrFun hid 2) 2
  rw [Matrix.diagonal_mul, mTwoFourTilde_apply_eq_minorTwo,
    ← mTwoFour_apply_eq_minorTwo, h] at h00 h11 h22
  have h00' : μ 0 * μ 5 = a.det := by simpa [Matrix.smul_apply, signSixTwo, Fin.rev] using h00
  have h11' : μ 1 * μ 4 = a.det := by simpa [Matrix.smul_apply, signSixTwo, Fin.rev] using h11
  have h22' : μ 2 * μ 3 = a.det := by simpa [Matrix.smul_apply, signSixTwo, Fin.rev] using h22
  exact ⟨h00', h11', h22', h00'.trans h11'.symm, h00'.trans h22'.symm⟩

/-- **Diagonal image criterion (`main.tex` lines 463–472).** Over any field `K`, when
`∏ r, μ r ≠ 0` and `μ 0 * μ 1 / μ 3` is a square in `K`, `Matrix.diagonal μ` is in the image of
`phiTwoFourHom` iff `μ 0 * μ 5 = μ 1 * μ 4` and `μ 0 * μ 5 = μ 2 * μ 3`. -/
theorem exists_phiTwoFourHom_eq_diagonal_iff {K : Type*} [Field K] {μ : Fin 6 → K}
    (hprod : ∏ r, μ r ≠ 0) (hsq : ∃ t : K, t ^ 2 = μ 0 * μ 1 / μ 3) :
    (∃ g : GL (Fin 4) K, (phiTwoFourHom g : Matrix (Fin 6) (Fin 6) K) = Matrix.diagonal μ) ↔
      μ 0 * μ 5 = μ 1 * μ 4 ∧ μ 0 * μ 5 = μ 2 * μ 3 := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, ?_⟩
  · have h := diagonal_pair_prod_eq_of_mTwoFour_eq_diagonal (by simpa using hg)
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · rintro ⟨h05_14, h05_23⟩
    have hμ : ∀ r : Fin 6, μ r ≠ 0 := fun r hr ↦
      hprod (Finset.prod_eq_zero (Finset.mem_univ r) hr)
    obtain ⟨t, ht⟩ := hsq
    have ht_ne : t ≠ 0 := by
      intro ht0; rw [ht0, zero_pow (by decide : 2 ≠ 0)] at ht
      exact div_ne_zero (mul_ne_zero (hμ 0) (hμ 1)) (hμ 3) ht.symm
    let d : Fin 4 → K := ![t, μ 0 / t, μ 1 / t, μ 2 / t]
    have hdet_ne : (Matrix.diagonal d).det ≠ 0 := by
      rw [det_diagonal, Finset.prod_ne_zero_iff]
      intro i _; fin_cases i
      · exact ht_ne
      · exact div_ne_zero (hμ 0) ht_ne
      · exact div_ne_zero (hμ 1) ht_ne
      · exact div_ne_zero (hμ 2) ht_ne
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det (Matrix.diagonal d)).mpr hdet_ne.isUnit
    refine ⟨g, ?_⟩
    rw [coe_phiTwoFourHom, hg]
    ext r c; rw [mTwoFour_apply_eq_minorTwo, minorTwo_apply]
    have ht_sq : t ^ 2 * μ 3 = μ 0 * μ 1 := by rw [ht, div_mul_cancel₀ _ (hμ 3)]
    have hμ4 : μ 0 * μ 2 = t ^ 2 * μ 4 := by
      have h1 : (μ 0 * μ 1) * μ 4 = (μ 0 * μ 2) * μ 3 := by
        calc (μ 0 * μ 1) * μ 4 = μ 0 * (μ 1 * μ 4) := by ring
          _ = μ 0 * (μ 2 * μ 3) := by rw [← h05_14, h05_23]
          _ = (μ 0 * μ 2) * μ 3 := by ring
      rw [← ht_sq] at h1; exact (mul_left_cancel₀ (hμ 3) (by linear_combination h1)).symm
    have hμ5 : μ 1 * μ 2 = t ^ 2 * μ 5 := by
      have h1 : (μ 0 * μ 1) * μ 5 = (μ 1 * μ 2) * μ 3 := by
        calc (μ 0 * μ 1) * μ 5 = μ 1 * (μ 0 * μ 5) := by ring
          _ = μ 1 * (μ 2 * μ 3) := by rw [h05_23]
          _ = (μ 1 * μ 2) * μ 3 := by ring
      rw [← ht_sq] at h1; exact (mul_left_cancel₀ (hμ 3) (by linear_combination h1)).symm
    fin_cases r <;> fin_cases c <;> simp [d, finSixEquivPairFour, pairFourList]
    · field_simp
    · field_simp
    · field_simp
    · field_simp; exact ht_sq.symm
    · field_simp; exact hμ4
    · field_simp; exact hμ5

/-- **Counterexample over `ℝ` (`main.tex` line 464).** `diag(-1, 1, 1, 1, 1, -1)` satisfies
`∏ r, μ r ≠ 0` and `μ 0 * μ 5 = μ 1 * μ 4 = μ 2 * μ 3 = 1`, yet is not in `range phiTwoFourHom`. -/
theorem not_exists_phiTwoFourHom_eq_diagonal_real :
    let μ : Fin 6 → ℝ := ![-1, 1, 1, 1, 1, -1]
    (∏ r, μ r ≠ 0) ∧ μ 0 * μ 5 = μ 1 * μ 4 ∧ μ 0 * μ 5 = μ 2 * μ 3 ∧
      ¬ ∃ g : GL (Fin 4) ℝ, (phiTwoFourHom g : Matrix (Fin 6) (Fin 6) ℝ) = Matrix.diagonal μ := by
  intro μ
  refine ⟨by simp [μ, Fin.prod_univ_six], by norm_num [μ], by norm_num [μ], ?_⟩
  rintro ⟨g, hg⟩
  let a : Matrix (Fin 4) (Fin 4) ℝ := g
  have hm (r c : Fin 6) : mTwoFour a r c = if r = c then μ r else 0 := by
    rw [show mTwoFour a = Matrix.diagonal μ from hg, Matrix.diagonal_apply]
  have hm00 : a 0 0 * a 1 1 - a 0 1 * a 1 0 = -1 := by
    have h := hm 0 0; rw [mTwoFour_apply_eq_minorTwo, minorTwo_apply] at h
    simpa [finSixEquivPairFour, pairFourList, μ] using h
  have hm01 : a 0 0 * a 1 2 - a 0 2 * a 1 0 = 0 := by
    have h := hm 0 1; rw [mTwoFour_apply_eq_minorTwo, minorTwo_apply] at h
    simpa [finSixEquivPairFour, pairFourList] using h
  have hm03 : a 0 1 * a 1 2 - a 0 2 * a 1 1 = 0 := by
    have h := hm 0 3; rw [mTwoFour_apply_eq_minorTwo, minorTwo_apply] at h
    simpa [finSixEquivPairFour, pairFourList] using h
  have hm11 : a 0 0 * a 2 2 - a 0 2 * a 2 0 = 1 := by
    have h := hm 1 1; rw [mTwoFour_apply_eq_minorTwo, minorTwo_apply] at h
    simpa [finSixEquivPairFour, pairFourList, μ] using h
  have hm10 : a 0 0 * a 2 1 - a 0 1 * a 2 0 = 0 := by
    have h := hm 1 0; rw [mTwoFour_apply_eq_minorTwo, minorTwo_apply] at h
    simpa [finSixEquivPairFour, pairFourList] using h
  have hm13 : a 0 1 * a 2 2 - a 0 2 * a 2 1 = 0 := by
    have h := hm 1 3; rw [mTwoFour_apply_eq_minorTwo, minorTwo_apply] at h
    simpa [finSixEquivPairFour, pairFourList] using h
  have hm33 : a 1 1 * a 2 2 - a 1 2 * a 2 1 = 1 := by
    have h := hm 3 3; rw [mTwoFour_apply_eq_minorTwo, minorTwo_apply] at h
    simpa [finSixEquivPairFour, pairFourList, μ] using h
  have ha02 : a 0 2 = 0 := by linear_combination a 0 2 * hm00 + a 0 0 * hm03 - a 0 1 * hm01
  have ha12 : a 1 2 = 0 := by linear_combination a 1 2 * hm00 + a 1 0 * hm03 - a 1 1 * hm01
  have ha01 : a 0 1 = 0 := by linear_combination -a 0 1 * hm11 + a 0 0 * hm13 + a 0 2 * hm10
  rw [ha01, zero_mul, sub_zero] at hm00
  rw [ha02, zero_mul, sub_zero] at hm11
  rw [ha12, zero_mul, sub_zero] at hm33
  have hsq : (a 0 0 * a 2 2) ^ 2 = -(a 2 2 ^ 2) := by
    have h1 : (a 0 0 * a 2 2) ^ 2 =
        (a 0 0 * a 1 1) * (a 0 0 * a 2 2) * (a 2 2 * a 2 2) -
          a 0 0 ^ 2 * a 2 2 ^ 2 * (a 1 1 * a 2 2 - 1) := by ring
    rw [h1, hm00, hm11, hm33]; ring
  nlinarith [sq_nonneg (a 0 0 * a 2 2), sq_nonneg (a 2 2)]

/-- **Exact kernel of `phiTwoFourHom` (`main.tex` lines 472–477).** Over any integral domain `R`,
`g ∈ (phiTwoFourHom (R := R)).ker` iff `(g : Matrix (Fin 4) (Fin 4) R) = 1` or `-1`. -/
theorem mem_ker_phiTwoFourHom_iff [IsDomain R] (g : GL (Fin 4) R) :
    g ∈ (phiTwoFourHom (R := R)).ker ↔
      (g : Matrix (Fin 4) (Fin 4) R) = 1 ∨ (g : Matrix (Fin 4) (Fin 4) R) = -1 := by
  have hker : g ∈ (phiTwoFourHom (R := R)).ker ↔
      g ∈ (GeneralLinearGroup.lexCompoundHom (R := R) (n := 4) 2).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff, Units.ext_iff, coe_phiTwoFourHom,
      GeneralLinearGroup.coe_lexCompoundHom, Units.val_one, Units.val_one]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext r c
      have h' := congrFun (congrFun h (sixChooseFourTwo.symm r)) (sixChooseFourTwo.symm c)
      simpa [mTwoFour_def, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using h'
    · rw [mTwoFour_def, h, submatrix_one_equiv (α := R) sixChooseFourTwo]
  rw [hker,
    GeneralLinearGroup.mem_ker_lexCompoundHom_iff (by decide : 1 ≤ 2) (by decide : 2 + 1 ≤ 4)]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc2, hgc⟩
    rcases sq_eq_one_iff.mp hc2 with rfl | rfl
    · exact Or.inl (by simpa using hgc)
    · exact Or.inr (by simpa using hgc)
  · rintro (hg1 | hg2)
    · exact ⟨1, one_pow 2, by simpa using hg1⟩
    · exact ⟨-1, neg_one_sq, by simpa using hg2⟩

/-- `-1` lies in `(phiTwoFourHom (R := R)).ker` over every commutative ring `R`. -/
theorem neg_one_mem_ker_phiTwoFourHom : (-1 : GL (Fin 4) R) ∈ (phiTwoFourHom (R := R)).ker := by
  rw [MonoidHom.mem_ker, Units.ext_iff, coe_phiTwoFourHom, Units.val_neg (1 : GL (Fin 4) R),
    Units.val_one]
  ext r c; rw [mTwoFour_apply_eq_minorTwo, minorTwo_apply]
  fin_cases r <;> fin_cases c <;> simp [Matrix.neg_apply, finSixEquivPairFour, pairFourList]

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, `phiTwoFourHom` is not injective. -/
theorem not_injective_phiTwoFourHom (h2 : (2 : R) ≠ 0) :
    ¬ Function.Injective (phiTwoFourHom (R := R)) := by
  intro hinj
  have h1 : (-1 : GL (Fin 4) R) = 1 :=
    hinj ((MonoidHom.mem_ker.mp (neg_one_mem_ker_phiTwoFourHom (R := R))).trans
      (map_one phiTwoFourHom).symm)
  have hval : ((-1 : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) =
      (1 : Matrix (Fin 4) (Fin 4) R) := congrArg Units.val h1
  rw [Units.val_neg (1 : GL (Fin 4) R), Units.val_one] at hval
  have h00 := congrFun (congrFun hval 0) 0
  simp only [Matrix.neg_apply, Matrix.one_apply, ↓reduceIte] at h00
  exact h2 (by linear_combination -h00)

/-- **Proposition (`main.tex` line 481).** Restriction of `φ₂` to `SpecialLinearGroup`. -/
noncomputable def phiTwoFourHomSL :
    SpecialLinearGroup (Fin 4) R →* SpecialLinearGroup (Fin 6) R where
  toFun g := ⟨mTwoFour (g : Matrix (Fin 4) (Fin 4) R), by rw [det_mTwoFour, g.2, one_pow]⟩
  map_one' := Subtype.ext mTwoFour_one
  map_mul' g h := Subtype.ext
    (mTwoFour_mul (g : Matrix (Fin 4) (Fin 4) R) (h : Matrix (Fin 4) (Fin 4) R))

@[simp]
theorem coe_phiTwoFourHomSL (g : SpecialLinearGroup (Fin 4) R) :
    (phiTwoFourHomSL g : Matrix (Fin 6) (Fin 6) R) = mTwoFour (g : Matrix (Fin 4) (Fin 4) R) := rfl

section OrthogonalTwoFour

attribute [local instance] starRingOfComm

/-- **Proposition (`main.tex` line 482).** Restriction of `φ₂` to `specialOrthogonalGroup`. -/
noncomputable def phiTwoFourHomSO :
    specialOrthogonalGroup (Fin 4) R →* specialOrthogonalGroup (Fin 6) R where
  toFun g := ⟨mTwoFour (g : Matrix (Fin 4) (Fin 4) R), by
    have hg := g.2
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hg ⊢
    exact ⟨by rw [← mTwoFour_transpose, ← mTwoFour_mul, hg.1, mTwoFour_one],
      by rw [det_mTwoFour, hg.2, one_pow]⟩⟩
  map_one' := Subtype.ext mTwoFour_one
  map_mul' g h := Subtype.ext
    (mTwoFour_mul (g : Matrix (Fin 4) (Fin 4) R) (h : Matrix (Fin 4) (Fin 4) R))

@[simp]
theorem coe_phiTwoFourHomSO (g : specialOrthogonalGroup (Fin 4) R) :
    (phiTwoFourHomSO g : Matrix (Fin 6) (Fin 6) R) = mTwoFour (g : Matrix (Fin 4) (Fin 4) R) := rfl

end OrthogonalTwoFour

end HomomorphismTwoFour

/-! ### 6. Order-`3` compound matrix `mThreeFour` on `4 × 4` matrices -/

section CompoundThreeFour

variable {R : Type*} [CommRing R]

/-- The `4 × 4` order-`3` compound matrix `m₃(a)` indexed lexicographically. -/
noncomputable def mThreeFour (a : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  lexCodimOneCompound (by decide : 1 ≤ 4) a

/-- Definitional equation for `mThreeFour`. -/
theorem mThreeFour_def (a : Matrix (Fin 4) (Fin 4) R) :
    mThreeFour a = lexCodimOneCompound (by decide : 1 ≤ 4) a := rfl

@[simp, grind =]
theorem mThreeFour_apply (a : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    mThreeFour a i j = lexCompound 3 a
      (Fin.cast (by decide : 4 = Nat.choose 4 3) i)
      (Fin.cast (by decide : 4 = Nat.choose 4 3) j) := rfl

/-- The `4 × 4` compound adjugate `\widetilde{m₃(a)} = I_{4,2} · J · (m₃(a))ᵀ · J · I_{4,2}`
(`main.tex` line 499). -/
noncomputable def mThreeFourTilde (a : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal (fun i : Fin 4 ↦ (-1 : R) ^ (i : ℕ)) *
    revMatrix 4 R * (mThreeFour a)ᵀ * revMatrix 4 R *
    Matrix.diagonal (fun i : Fin 4 ↦ (-1 : R) ^ (i : ℕ))

/-- Definitional equation for `mThreeFourTilde`. -/
theorem mThreeFourTilde_def (a : Matrix (Fin 4) (Fin 4) R) :
    mThreeFourTilde a = Matrix.diagonal (fun i : Fin 4 ↦ (-1 : R) ^ (i : ℕ)) *
      revMatrix 4 R * (mThreeFour a)ᵀ * revMatrix 4 R *
      Matrix.diagonal (fun i : Fin 4 ↦ (-1 : R) ^ (i : ℕ)) := rfl

/-- `mThreeFourTilde a` coincides with `a.adjugate`. -/
theorem mThreeFourTilde_eq_adjugate (a : Matrix (Fin 4) (Fin 4) R) :
    mThreeFourTilde a = a.adjugate := (adjugate_eq_lexCodimOneCompound (by decide : 1 ≤ 4) a).symm

/-- `a · \widetilde{m₃(a)} = (det a) I₄` (`main.tex` line 513). -/
theorem mul_mThreeFourTilde (a : Matrix (Fin 4) (Fin 4) R) :
    a * mThreeFourTilde a = a.det • 1 := by rw [mThreeFourTilde_eq_adjugate, mul_adjugate]

/-- `\widetilde{m₃(a)} · a = (det a) I₄`. -/
theorem mThreeFourTilde_mul (a : Matrix (Fin 4) (Fin 4) R) :
    mThreeFourTilde a * a = a.det • 1 := by rw [mThreeFourTilde_eq_adjugate, adjugate_mul]

/-- `det m₃(a) = (det a)^3` (`main.tex` line 515). -/
theorem det_mThreeFour (a : Matrix (Fin 4) (Fin 4) R) : (mThreeFour a).det = a.det ^ 3 :=
  det_lexCodimOneCompound (by decide : 1 ≤ 4) a

@[simp]
theorem mThreeFour_one : mThreeFour (1 : Matrix (Fin 4) (Fin 4) R) = 1 :=
  lexCodimOneCompound_one (by decide : 1 ≤ 4)

theorem mThreeFour_mul (a b : Matrix (Fin 4) (Fin 4) R) :
    mThreeFour (a * b) = mThreeFour a * mThreeFour b :=
  lexCodimOneCompound_mul (by decide : 1 ≤ 4) a b

@[simp]
theorem mThreeFour_transpose (a : Matrix (Fin 4) (Fin 4) R) : mThreeFour aᵀ = (mThreeFour a)ᵀ :=
  lexCodimOneCompound_transpose (by decide : 1 ≤ 4) a

/-- **Proposition (`main.tex` lines 518–520).** Group homomorphism `g ↦ mThreeFour g` on `GL`. -/
noncomputable def phiThreeFourHom : GL (Fin 4) R →* GL (Fin 4) R where
  toFun g :=
    { val := mThreeFour (g : Matrix (Fin 4) (Fin 4) R)
      inv := mThreeFour (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R)
      val_inv := by rw [← mThreeFour_mul, Units.mul_inv, mThreeFour_one]
      inv_val := by rw [← mThreeFour_mul, Units.inv_mul, mThreeFour_one] }
  map_one' := Units.ext mThreeFour_one
  map_mul' g h := Units.ext
    (mThreeFour_mul (g : Matrix (Fin 4) (Fin 4) R) (h : Matrix (Fin 4) (Fin 4) R))

@[simp]
theorem coe_phiThreeFourHom (g : GL (Fin 4) R) :
    (phiThreeFourHom g : Matrix (Fin 4) (Fin 4) R) =
      mThreeFour (g : Matrix (Fin 4) (Fin 4) R) := rfl

/-- **Corollary (`main.tex` line 532).** Restriction of `mThreeFour` to `SpecialLinearGroup`. -/
noncomputable def phiThreeFourHomSL :
    SpecialLinearGroup (Fin 4) R →* SpecialLinearGroup (Fin 4) R where
  toFun g := ⟨mThreeFour (g : Matrix (Fin 4) (Fin 4) R), by rw [det_mThreeFour, g.2, one_pow]⟩
  map_one' := Subtype.ext mThreeFour_one
  map_mul' g h := Subtype.ext
    (mThreeFour_mul (g : Matrix (Fin 4) (Fin 4) R) (h : Matrix (Fin 4) (Fin 4) R))

@[simp]
theorem coe_phiThreeFourHomSL (g : SpecialLinearGroup (Fin 4) R) :
    (phiThreeFourHomSL g : Matrix (Fin 4) (Fin 4) R) =
      mThreeFour (g : Matrix (Fin 4) (Fin 4) R) := rfl

section OrthogonalThreeFour

attribute [local instance] starRingOfComm

/-- **Corollary (`main.tex` line 533).** Restriction of `mThreeFour` to
`specialOrthogonalGroup`. -/
noncomputable def phiThreeFourHomSO :
    specialOrthogonalGroup (Fin 4) R →* specialOrthogonalGroup (Fin 4) R where
  toFun g := ⟨mThreeFour (g : Matrix (Fin 4) (Fin 4) R), by
    have hg := g.2
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hg ⊢
    exact ⟨by rw [← mThreeFour_transpose, ← mThreeFour_mul, hg.1, mThreeFour_one],
      by rw [det_mThreeFour, hg.2, one_pow]⟩⟩
  map_one' := Subtype.ext mThreeFour_one
  map_mul' g h := Subtype.ext
    (mThreeFour_mul (g : Matrix (Fin 4) (Fin 4) R) (h : Matrix (Fin 4) (Fin 4) R))

@[simp]
theorem coe_phiThreeFourHomSO (g : specialOrthogonalGroup (Fin 4) R) :
    (phiThreeFourHomSO g : Matrix (Fin 4) (Fin 4) R) =
      mThreeFour (g : Matrix (Fin 4) (Fin 4) R) := rfl

/-- Explicit conjugation formula `m₃(a) = I_{4,2} · J · a · J · I_{4,2}` for `a ∈ SO(4, R)`
(`main.tex` line 537). -/
theorem mThreeFour_of_mem_specialOrthogonalGroup {a : Matrix (Fin 4) (Fin 4) R}
    (ha : a ∈ specialOrthogonalGroup (Fin 4) R) :
    mThreeFour a = Matrix.diagonal (fun i : Fin 4 ↦ (-1 : R) ^ (i : ℕ)) *
      revMatrix 4 R * a * revMatrix 4 R * Matrix.diagonal (fun i : Fin 4 ↦ (-1 : R) ^ (i : ℕ)) := by
  have hadj := adjugate_eq_lexCodimOneCompound (by decide : 1 ≤ 4) a
  have hmul : a * aᵀ = 1 := by
    have h1 := ((mem_specialOrthogonalGroup_iff).mp ha).1; rwa [mem_orthogonalGroup_iff] at h1
  have hdet : a.det = 1 := ((mem_specialOrthogonalGroup_iff).mp ha).2
  have hadj_eq : a.adjugate = aᵀ := by
    calc a.adjugate = a.adjugate * (a * aᵀ) := by rw [hmul, Matrix.mul_one]
      _ = (a.adjugate * a) * aᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = aᵀ := by rw [adjugate_mul, hdet, one_smul, Matrix.one_mul]
  set D : Matrix (Fin 4) (Fin 4) R := Matrix.diagonal fun i : Fin 4 ↦ (-1 : R) ^ (i : ℕ)
  set J : Matrix (Fin 4) (Fin 4) R := revMatrix 4 R
  have hD2 : D * D = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin 4) (α := R) with i
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hJ2 : J * J = 1 := revMatrix_mul_self 4 R
  have hJD : J * D = -(D * J) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, J, revMatrix_apply] <;> norm_num
  have hDJ : D * J = -(J * D) := by rw [hJD, neg_neg]
  have hstep : J * D * (D * J * (mThreeFour a)ᵀ * J * D) * D * J = (mThreeFour a)ᵀ := by
    calc J * D * (D * J * (mThreeFour a)ᵀ * J * D) * D * J
        = J * (D * D) * J * (mThreeFour a)ᵀ * J * (D * D) * J := by simp only [Matrix.mul_assoc]
      _ = (J * J) * (mThreeFour a)ᵀ * (J * J) := by
          rw [hD2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (mThreeFour a)ᵀ := by rw [hJ2, Matrix.one_mul, Matrix.mul_one]
  have htrans : (mThreeFour a)ᵀ = J * D * aᵀ * D * J := by
    rw [← hstep, show D * J * (mThreeFour a)ᵀ * J * D = a.adjugate from hadj.symm, hadj_eq]
  apply transpose_injective; rw [htrans]; symm
  calc (D * J * a * J * D)ᵀ
      = Dᵀ * Jᵀ * aᵀ * Jᵀ * Dᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = (D * J) * aᵀ * (J * D) := by
        rw [diagonal_transpose, transpose_revMatrix]; simp only [D, J, Matrix.mul_assoc]
    _ = (-(J * D)) * aᵀ * (J * D) := by rw [hDJ]
    _ = -(J * D * aᵀ * (-(D * J))) := by rw [neg_mul, neg_mul, hJD]
    _ = J * D * aᵀ * D * J := by rw [mul_neg, neg_neg]; simp only [Matrix.mul_assoc]

/-- **Involutive property on `SO(4, R)` (`main.tex` lines 538–543).** -/
theorem phiThreeFourHomSO_involutive (g : specialOrthogonalGroup (Fin 4) R) :
    phiThreeFourHomSO (phiThreeFourHomSO g) = g := by
  ext i j; rw [coe_phiThreeFourHomSO, coe_phiThreeFourHomSO]
  have h := lexCodimOneCompound_lexCodimOneCompound (by decide : 1 ≤ 4) (by decide : 2 ≤ 4)
    (g : Matrix (Fin 4) (Fin 4) R)
  have hdet : (g : Matrix (Fin 4) (Fin 4) R).det = 1 :=
    ((mem_specialOrthogonalGroup_iff).mp g.2).2
  change lexCodimOneCompound (by decide : 1 ≤ 4)
    (lexCodimOneCompound (by decide : 1 ≤ 4) (g : Matrix (Fin 4) (Fin 4) R)) i j = _
  rw [h, hdet, one_pow, one_smul]

end OrthogonalThreeFour

/-- **Proposition (`main.tex` lines 545–549).** Double iteration of `mThreeFour` satisfies
`mThreeFour (mThreeFour a) = a.det ^ 2 • a` over every commutative ring `R`. -/
theorem mThreeFour_mThreeFour (a : Matrix (Fin 4) (Fin 4) R) :
    mThreeFour (mThreeFour a) = a.det ^ 2 • a :=
  lexCodimOneCompound_lexCodimOneCompound (by decide : 1 ≤ 4) (by decide : 2 ≤ 4) a

/-- Double iteration of `phiThreeFourHom` on `GL (Fin 4) R` (`main.tex` line 547). -/
theorem phiThreeFourHom_phiThreeFourHom (g : GL (Fin 4) R) :
    (phiThreeFourHom (phiThreeFourHom g) : Matrix (Fin 4) (Fin 4) R) =
      (g : Matrix (Fin 4) (Fin 4) R).det ^ 2 • (g : Matrix (Fin 4) (Fin 4) R) :=
  mThreeFour_mThreeFour (g : Matrix (Fin 4) (Fin 4) R)

/-- **Involutive property on `SL(4, R)` (`main.tex` line 548).** -/
theorem phiThreeFourHomSL_involutive (g : SpecialLinearGroup (Fin 4) R) :
    phiThreeFourHomSL (phiThreeFourHomSL g) = g := by
  ext i j
  rw [coe_phiThreeFourHomSL, coe_phiThreeFourHomSL, mThreeFour_mThreeFour, g.2, one_pow, one_smul]

end CompoundThreeFour

end Papers.arxiv_2406_03998
