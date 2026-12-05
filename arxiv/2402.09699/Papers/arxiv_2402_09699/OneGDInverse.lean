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

public import Papers.arxiv_2402_09699.CoreNilpotent
public import Papers.arxiv_2402_09699.Preliminaries

import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# 1GD Generalized Inverses, Characterizations, and Binary Relation

This module formalizes the first part of Section 3 of Maharana, Sahoo, and Thome
(`arXiv:2402.09699v1`) on the **1GD inverse** $A^{1\mathrm{GD}} = A^- A A^{\mathrm{GD}}$ of
complex square matrices and the associated binary relation $\leq^{1\mathrm{GD}}$ in Lean with
standard axioms:

1. **Definition and `4 × 4` example**: `oneGDInverse`, `IsOneGDInverse`, and the index-`2` `4 × 4`
   example (`example32A`, `example32Inner`, `example32GD`), verifying that the printed `(4, 4)`
   entry `1` differs from the actual `0` and does not lie in $A\{1\mathrm{GD}\}$.
2. **Projector, subspace, rank, and `(B, C)` characterizations**: reflexive `{1,2}`-inverse
   property, power absorption, oblique projections via `Matrix.projAlong`, uniqueness and
   `List.TFAE` characterizations via range, kernel, outer inverses, and algebraic equations,
   Carlson–Haynsworth–Markham rank equation, and `(A^- A, A A^{GD})`-inverse identification.
3. **Binary relation `≤^{1GD}` and partial order coincidence**: `IsOneGDLe`, reduction to
   `IsOneDLe` and `IsLeftSharpLe`, coincidence with `leftSharpPartialOrder` on `GroupMatrix n`,
   and the five-way `List.TFAE` projector characterization.

## Main declarations

* `Papers.arxiv_2402_09699.oneGDInverse`, `IsOneGDInverse`, `example32A`,
  `example32_oneGDInverse_eq`, `example32_not_isOneGDInverse_printed`.
* `Papers.arxiv_2402_09699.isReflexiveInverse_oneGDInverse`, `pow_mul_oneGDInverse`,
  `oneGDInverse_mul_pow`, `mul_oneGDInverse_eq_projAlong`, `oneGDInverse_mul_eq_projAlong`,
  `eq_oneGDInverse_iff_mul_eq_projAlong_and_range_le`, `tfae_eq_oneGDInverse_range`,
  `tfae_eq_oneGDInverse_ker`, `tfae_eq_oneGDInverse_outer`, `tfae_eq_oneGDInverse_algebraic`,
  `oneGDInverse_rank_fromBlocks`, `isBCInverse_oneGDInverse`.
* `Papers.arxiv_2402_09699.IsOneGDLe`, `isOneDLe_of_isOneGDLe`, `isLeftSharpLe_of_isOneGDLe`,
  `isOneGDLe_iff_isLeftSharpLe`, `oneGDPartialOrder`, `oneGDPartialOrder_eq_leftSharpPartialOrder`,
  `tfae_isOneGDLe`.

## Source correspondence

* Section 3 (`Manuscript_LAMA-2023-0455.tex`, `arXiv:2402.09699v1`, lines 552–681):
  - Definition 3.1 & Example 3.2 (lines 556–583): `oneGDInverse`, `IsOneGDInverse`, `example32*`.
  - Theorems 3.3–3.10 (lines 584–648): `isReflexiveInverse_oneGDInverse`, `mul_oneGDInverse`,
    `oneGDInverse_mul`, `range_oneGDInverse`, `ker_oneGDInverse`, `pow_mul_oneGDInverse`,
    `oneGDInverse_mul_pow`, `mul_oneGDInverse_eq_projAlong`, `oneGDInverse_mul_eq_projAlong`,
    `eq_oneGDInverse_iff_mul_eq_projAlong_and_range_le`, `existsUnique_oneGDInverse_projAlong`,
    `tfae_eq_oneGDInverse_range`, `tfae_eq_oneGDInverse_ker`, `tfae_eq_oneGDInverse_outer`,
    `isOuterInverseWith_oneGDInverse`, `tfae_eq_oneGDInverse_algebraic`,
    `oneGDInverse_block_idempotents`, `oneGDInverse_rank_fromBlocks`, `isBCInverse_oneGDInverse`.
  - Subsection 3.1 (lines 650–681): `IsOneGDLe`, `isOneDLe_of_isOneGDLe`,
    `isLeftSharpLe_of_isOneGDLe`, `isOneGDLe_iff_isLeftSharpLe`, `isOneGDLe_antisymm`,
    `isOneGDLe_trans`, `oneGDPartialOrder`, `oneGDPartialOrder_eq_leftSharpPartialOrder`,
    `tfae_isOneGDLe`.

## Formalization Notes

* Example 3.2 (lines 577–582): displayed $A^{1\mathrm{GD}}$ prints `1` at `(4, 4)` instead of
  `0` (`example32_oneGDInverse_ne_printed`) and is not in $A\{1\mathrm{GD}\}$
  (`example32_not_isOneGDInverse_printed`).
* Theorem 3.15 (line 675): item `(i)` prints `$A <^{1\mathrm{GD}} B$` where
  `$A \leq^{1\mathrm{GD}} B$` (`IsOneGDLe`) is intended.
-/

@[expose] public section

namespace Papers.arxiv_2402_09699

open Matrix PaperLib
open scoped ComplexOrder

/-! ### 1. Definition of the 1GD inverse and concrete `4 × 4` example -/

section OneGDInverseDef

variable {n : Type*} [Fintype n]

/-- The **1GD inverse** $A^{1\mathrm{GD}} = G_{\mathrm{in}} A G_{\mathrm{gd}}$ of a complex
square matrix `A : Matrix n n ℂ` associated with an inner `{1}`-inverse `G_in` and a G-Drazin
inverse `G_gd`. -/
def oneGDInverse (A G_in G_gd : Matrix n n ℂ) : Matrix n n ℂ := G_in * A * G_gd

/-- Definitional unfolding of `oneGDInverse`. -/
theorem oneGDInverse_def (A G_in G_gd : Matrix n n ℂ) :
    oneGDInverse A G_in G_gd = G_in * A * G_gd := rfl

/-- A matrix `X : Matrix n n ℂ` is a **1GD inverse** of `A` (`X ∈ A{1GD}`) if there exist an
inner `{1}`-inverse `G_in` of `A` and a G-Drazin inverse `G_gd` of `A` (requiring `[DecidableEq n]`
for `drazinIndex A`) such that `X = oneGDInverse A G_in G_gd`. -/
def IsOneGDInverse [DecidableEq n] (A X : Matrix n n ℂ) : Prop :=
  ∃ G_in G_gd, A.IsInnerInverse G_in ∧ IsGDrazinInverse A G_gd ∧ X = oneGDInverse A G_in G_gd

/-- Definitional unfolding of `IsOneGDInverse`. -/
theorem isOneGDInverse_def [DecidableEq n] (A X : Matrix n n ℂ) :
    IsOneGDInverse A X ↔
      ∃ G_in G_gd, A.IsInnerInverse G_in ∧ IsGDrazinInverse A G_gd ∧
        X = oneGDInverse A G_in G_gd :=
  Iff.rfl

/-- Characterization of `IsOneGDInverse`. -/
@[simp, grind =]
theorem isOneGDInverse_iff [DecidableEq n] {A X : Matrix n n ℂ} :
    IsOneGDInverse A X ↔
      ∃ G_in G_gd, A.IsInnerInverse G_in ∧ IsGDrazinInverse A G_gd ∧
        X = oneGDInverse A G_in G_gd :=
  Iff.rfl

/-- For any inner `{1}`-inverse `G_in` and G-Drazin inverse `G_gd` of `A`,
`oneGDInverse A G_in G_gd` satisfies `IsOneGDInverse A`. -/
theorem isOneGDInverse_oneGDInverse [DecidableEq n] {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    IsOneGDInverse A (oneGDInverse A G_in G_gd) :=
  ⟨G_in, G_gd, hin, hgd, rfl⟩

/-- Conjugate transposition reverses the order of factors in `oneGDInverse`. -/
@[simp, grind =]
theorem oneGDInverse_conjTranspose (A G_in G_gd : Matrix n n ℂ) :
    (oneGDInverse A G_in G_gd)ᴴ = G_gdᴴ * Aᴴ * G_inᴴ := by
  rw [oneGDInverse_def, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]

end OneGDInverseDef

section Example32

/-- The `4 × 4` index-`2` complex matrix `A` from the illustrative Section 3 example. -/
def example32A : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 0]]

/-- The fixed inner `{1}`-inverse `A⁻` of `example32A`. -/
def example32Inner : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, -1, -1, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]]

/-- The fixed G-Drazin inverse `A^{GD}` of `example32A`. -/
def example32GD : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, -1, -1, 2], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]]

/-- The actual product `example32Inner * example32A * example32GD`, having `(4, 4)` entry `0`. -/
def example32OneGD : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, -1, -1, 2], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]]

/-- The matrix printed in the Section 3 example with `1` in the `(4, 4)` entry. -/
def example32PrintedOneGD : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, -1, -1, 2], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 1]]

private lemma example32A_sq :
    example32A ^ 2 =
      Matrix.of ![![(1 : ℂ), 1, 2, 2], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example32A, sq, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma example32A_cube :
    example32A ^ 3 =
      Matrix.of ![![(1 : ℂ), 1, 3, 2], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]] := by
  rw [pow_succ, example32A_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example32A, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma example32_rank_eq_two_of_entry {a : ℂ} (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : M = Matrix.of ![![1, 1, a, 2], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]]) :
    M.rank = 2 := by
  let L : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of ![![1, 0], ![0, 0], ![0, 1], ![0, 0]]
  let R : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of ![![1, 1, a, 2], ![0, 0, 1, 0]]
  have hfac : M = L * R := by
    rw [hM]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hle : M.rank ≤ 2 := by
    rw [hfac]; exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, a], ![0, 1]]
  have hS : S.rank = 2 := by
    refine Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
    simp [S, Matrix.det_fin_two]
  have hsub : S =
      (Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 0, 1, 0]] * M) *
        Matrix.of ![![(1 : ℂ), 0], ![0, 0], ![0, 1], ![0, 0]] := by
    rw [hM]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_four]
  have hge : 2 ≤ M.rank := by
    rw [← hS, hsub]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle hge

private lemma example32A_rank : example32A.rank = 3 := by
  let L : Matrix (Fin 4) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  let R : Matrix (Fin 3) (Fin 4) ℂ :=
    Matrix.of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0]]
  have hfac : example32A = L * R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example32A, L, R, Matrix.mul_apply, Fin.sum_univ_three]
  have hle : example32A.rank ≤ 3 := by
    rw [hfac]; exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  let S : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 1, 1], ![0, 0, 1], ![0, 1, 0]]
  have hS : S.rank = 3 := by
    refine Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
    simp [S, Matrix.det_fin_three]
  have hsub : S =
      (Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]] * example32A) *
        Matrix.of ![![(1 : ℂ), 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, example32A, Matrix.mul_apply, Fin.sum_univ_four]
  have hge : 3 ≤ example32A.rank := by
    rw [← hS, hsub]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle hge

/-- The Drazin index of `example32A` is `2`. -/
theorem example32_drazinIndex : drazinIndex example32A = 2 := by
  have h2 : (example32A ^ 2).rank = 2 := example32_rank_eq_two_of_entry _ example32A_sq
  have h3 : (example32A ^ 3).rank = 2 := example32_rank_eq_two_of_entry _ example32A_cube
  have hle : drazinIndex example32A ≤ 2 :=
    Matrix.drazinIndex_le_iff_rank_pow_eq.mpr (h2.trans h3.symm)
  have hnot : ¬ drazinIndex example32A ≤ 1 := by
    intro h1
    have hEq := Matrix.drazinIndex_le_iff_rank_pow_eq.mp h1
    rw [pow_one, example32A_rank, h2] at hEq
    omega
  omega

/-- `example32Inner` is an inner `{1}`-inverse of `example32A`. -/
theorem example32_isInnerInverse : example32A.IsInnerInverse example32Inner := by
  rw [Matrix.isInnerInverse_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example32A, example32Inner, Matrix.mul_apply, Fin.sum_univ_four]

/-- `example32GD` is a G-Drazin inverse of `example32A`. -/
theorem example32_isGDrazinInverse : IsGDrazinInverse example32A example32GD := by
  rw [isGDrazinInverse_iff, Matrix.isInnerInverse_iff, example32_drazinIndex]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [example32A, example32GD, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [example32A_cube, example32A_sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example32GD, Matrix.mul_apply, Fin.sum_univ_four]; ring
  · rw [example32A_cube, example32A_sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example32GD, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The actual 1GD inverse `oneGDInverse example32A example32Inner example32GD` equals
`example32OneGD` (with `(4, 4)` entry `0`). -/
theorem example32_oneGDInverse_eq :
    oneGDInverse example32A example32Inner example32GD = example32OneGD := by
  rw [oneGDInverse_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example32A, example32Inner, example32GD, example32OneGD,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- The `(4, 4)` entry (`Fin 3, Fin 3`) of `oneGDInverse example32A example32Inner example32GD` is
`0`, differing from the `1` printed in `example32PrintedOneGD`. -/
theorem example32_oneGDInverse_ne_printed :
    oneGDInverse example32A example32Inner example32GD ≠ example32PrintedOneGD := by
  intro h
  have h33 := congrFun (congrFun h 3) 3
  rw [example32_oneGDInverse_eq] at h33
  simp [example32OneGD, example32PrintedOneGD] at h33

/-- Moreover, `example32PrintedOneGD` is not a 1GD inverse of `example32A` for any choice of
`G_in` and `G_gd`, since `example32A ^ 3 * example32PrintedOneGD ≠ example32A ^ 2`. -/
theorem example32_not_isOneGDInverse_printed :
    ¬ IsOneGDInverse example32A example32PrintedOneGD := by
  rintro ⟨G_in, G_gd, hin, hgd, hX⟩
  have hpow : example32A ^ 3 * example32PrintedOneGD = example32A ^ 2 := by
    calc example32A ^ 3 * example32PrintedOneGD
        = (example32A ^ 2 * (example32A * G_in * example32A)) * G_gd := by
            rw [hX, oneGDInverse_def, pow_succ example32A 2]; simp only [Matrix.mul_assoc]
      _ = example32A ^ (2 + 1) * G_gd := by rw [hin.mul_mul_eq_self, ← pow_succ]
      _ = example32A ^ 2 := by simpa only [example32_drazinIndex] using hgd.pow_succ_drazinIndex_mul
  have h03 := congrFun (congrFun hpow 0) 3
  rw [example32A_cube, example32A_sq] at h03
  simp [example32PrintedOneGD, Matrix.mul_apply, Fin.sum_univ_four] at h03

end Example32

/-! ### 2. Algebraic, projection, range/kernel, rank, and `(B, C)`-inverse characterizations -/

section OneGDAlgebraic

variable {n : Type*} [Fintype n]

/-- Left multiplication of `oneGDInverse A G_in G_gd` by `A` recovers `A * G_gd`. -/
theorem mul_oneGDInverse {A G_in G_gd : Matrix n n ℂ} (hin : A.IsInnerInverse G_in) :
    A * oneGDInverse A G_in G_gd = A * G_gd := by
  rw [oneGDInverse_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hin.mul_mul_eq_self]

end OneGDAlgebraic

section OneGDCharacterizations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Left power absorption `A ^ m * oneGDInverse A G_in G_gd = A ^ m * G_gd` for `1 ≤ m`. -/
theorem pow_mul_oneGDInverse {A G_in G_gd : Matrix n n ℂ} (hin : A.IsInnerInverse G_in)
    {m : ℕ} (hm : 1 ≤ m) :
    A ^ m * oneGDInverse A G_in G_gd = A ^ m * G_gd := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [pow_succ, Matrix.mul_assoc, mul_oneGDInverse hin, ← Matrix.mul_assoc, ← pow_succ]

/-- Right multiplication of `oneGDInverse A G_in G_gd` by `A` recovers `G_in * A`. -/
theorem oneGDInverse_mul {A G_in G_gd : Matrix n n ℂ} (hgd : IsGDrazinInverse A G_gd) :
    oneGDInverse A G_in G_gd * A = G_in * A := by
  rw [oneGDInverse_def, Matrix.mul_assoc G_in A G_gd, Matrix.mul_assoc, hgd.mul_mul_eq_self]

/-- Every 1GD inverse `oneGDInverse A G_in G_gd` is a reflexive `{1,2}`-inverse of `A`. -/
theorem isReflexiveInverse_oneGDInverse {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    A.IsReflexiveInverse (oneGDInverse A G_in G_gd) := by
  rw [Matrix.isReflexiveInverse_iff]
  exact ⟨by rw [mul_oneGDInverse hin, hgd.mul_mul_eq_self],
    by rw [oneGDInverse_mul hgd, Matrix.mul_assoc, mul_oneGDInverse hin, ← Matrix.mul_assoc,
      oneGDInverse_def]⟩

/-- The column space of `oneGDInverse A G_in G_gd` equals `LinearMap.range (G_in * A).mulVecLin`.
-/
theorem range_oneGDInverse {A G_in G_gd : Matrix n n ℂ} (_hin : A.IsInnerInverse G_in)
    (hgd : IsGDrazinInverse A G_gd) :
    LinearMap.range (oneGDInverse A G_in G_gd).mulVecLin =
      LinearMap.range (G_in * A).mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [oneGDInverse_def, mulVecLin_mul]
    exact LinearMap.range_comp_le_range G_gd.mulVecLin (G_in * A).mulVecLin
  · rw [← oneGDInverse_mul hgd, mulVecLin_mul]
    exact LinearMap.range_comp_le_range A.mulVecLin (oneGDInverse A G_in G_gd).mulVecLin

/-- The null space of `oneGDInverse A G_in G_gd` equals `LinearMap.ker (A * G_gd).mulVecLin`. -/
theorem ker_oneGDInverse {A G_in G_gd : Matrix n n ℂ} (hin : A.IsInnerInverse G_in)
    (_hgd : IsGDrazinInverse A G_gd) :
    LinearMap.ker (oneGDInverse A G_in G_gd).mulVecLin =
      LinearMap.ker (A * G_gd).mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [← mul_oneGDInverse hin, mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp (oneGDInverse A G_in G_gd).mulVecLin A.mulVecLin
  · calc LinearMap.ker (A * G_gd).mulVecLin
        ≤ LinearMap.ker (G_in.mulVecLin ∘ₗ (A * G_gd).mulVecLin) :=
            LinearMap.ker_le_ker_comp (A * G_gd).mulVecLin G_in.mulVecLin
      _ = LinearMap.ker (oneGDInverse A G_in G_gd).mulVecLin := by
            rw [← mulVecLin_mul, ← Matrix.mul_assoc, oneGDInverse_def]

/-- Right power absorption `oneGDInverse A G_in G_gd * A ^ m = G_in * A ^ m` for `1 ≤ m`. -/
theorem oneGDInverse_mul_pow {A G_in G_gd : Matrix n n ℂ} (hgd : IsGDrazinInverse A G_gd)
    {m : ℕ} (hm : 1 ≤ m) :
    oneGDInverse A G_in G_gd * A ^ m = G_in * A ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [pow_succ', ← Matrix.mul_assoc, oneGDInverse_mul hgd, Matrix.mul_assoc, ← pow_succ']

/-- `A * oneGDInverse A G_in G_gd` is the oblique projection onto `LinearMap.range A.mulVecLin`
along `LinearMap.ker (A * G_gd).mulVecLin`. -/
theorem mul_oneGDInverse_eq_projAlong {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    A * oneGDInverse A G_in G_gd =
      Matrix.projAlong (LinearMap.range A.mulVecLin) (LinearMap.ker (A * G_gd).mulVecLin)
        (isCompl_range_ker_mul_of_isInnerInverse hgd.isInnerInverse) :=
  (mul_oneGDInverse hin).trans (mul_eq_projAlong_of_isInnerInverse hgd.isInnerInverse)

/-- `oneGDInverse A G_in G_gd * A` is the oblique projection onto
`LinearMap.range (G_in * A).mulVecLin` along `LinearMap.ker A.mulVecLin`. -/
theorem oneGDInverse_mul_eq_projAlong {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    oneGDInverse A G_in G_gd * A =
      Matrix.projAlong (LinearMap.range (G_in * A).mulVecLin) (LinearMap.ker A.mulVecLin)
        (isCompl_range_mul_ker_of_isInnerInverse hin) :=
  (oneGDInverse_mul hgd).trans (mul_left_eq_projAlong_of_isInnerInverse hin)

/-- **Geometric projector characterization of `oneGDInverse`**: `X = oneGDInverse A G_in G_gd` if
and only if `A * X` is the oblique projection onto `LinearMap.range A.mulVecLin` along
`LinearMap.ker (A * G_gd).mulVecLin` and `LinearMap.range X.mulVecLin ≤
LinearMap.range (G_in * A).mulVecLin`. -/
theorem eq_oneGDInverse_iff_mul_eq_projAlong_and_range_le {A G_in G_gd X : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    X = oneGDInverse A G_in G_gd ↔
      A * X =
          Matrix.projAlong (LinearMap.range A.mulVecLin) (LinearMap.ker (A * G_gd).mulVecLin)
            (isCompl_range_ker_mul_of_isInnerInverse hgd.isInnerInverse) ∧
        LinearMap.range X.mulVecLin ≤ LinearMap.range (G_in * A).mulVecLin := by
  refine ⟨?_, fun ⟨hAX, hr⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨mul_oneGDInverse_eq_projAlong hin hgd, le_of_eq (range_oneGDInverse hin hgd)⟩
  · have hAX' : A * X = A * G_gd :=
      hAX.trans (mul_eq_projAlong_of_isInnerInverse hgd.isInnerInverse).symm
    have hGX : (G_in * A) * X = X :=
      mul_eq_right_of_mul_self_eq_of_range_le hin.isIdempotentElem_mul_right hr
    calc X = G_in * (A * X) := by rw [← Matrix.mul_assoc, hGX]
      _ = oneGDInverse A G_in G_gd := by rw [hAX', ← Matrix.mul_assoc, oneGDInverse_def]

/-- **Uniqueness form of the geometric projector characterization**: there exists a unique matrix
`X` satisfying `A * X = projAlong ...` and `range X ≤ range (G_in * A)`. -/
theorem existsUnique_oneGDInverse_projAlong {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    ∃! X : Matrix n n ℂ,
      A * X =
          Matrix.projAlong (LinearMap.range A.mulVecLin) (LinearMap.ker (A * G_gd).mulVecLin)
            (isCompl_range_ker_mul_of_isInnerInverse hgd.isInnerInverse) ∧
        LinearMap.range X.mulVecLin ≤ LinearMap.range (G_in * A).mulVecLin :=
  ⟨oneGDInverse A G_in G_gd,
    (eq_oneGDInverse_iff_mul_eq_projAlong_and_range_le hin hgd).mp rfl,
    fun _ hX ↦ (eq_oneGDInverse_iff_mul_eq_projAlong_and_range_le hin hgd).mpr hX⟩

/-- **Range-space characterizations of `oneGDInverse`**: equivalence of
`X = oneGDInverse A G_in G_gd` with `A * X = A * G_gd` (or `G_gd * A * X = G_gd * A * G_gd`) and
`range X = range (G_in * A)`. -/
theorem tfae_eq_oneGDInverse_range {A G_in G_gd X : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    List.TFAE
      [ X = oneGDInverse A G_in G_gd,
        A * X = A * G_gd ∧ LinearMap.range X.mulVecLin = LinearMap.range (G_in * A).mulVecLin,
        G_gd * A * X = G_gd * A * G_gd ∧
          LinearMap.range X.mulVecLin = LinearMap.range (G_in * A).mulVecLin ] := by
  tfae_have 1 → 2 := by
    rintro rfl; exact ⟨mul_oneGDInverse hin, range_oneGDInverse hin hgd⟩
  tfae_have 2 → 3 := by
    rintro ⟨hAX, hr⟩; exact ⟨by rw [Matrix.mul_assoc, hAX, ← Matrix.mul_assoc], hr⟩
  tfae_have 3 → 2 := by
    rintro ⟨hGAX, hr⟩
    refine ⟨?_, hr⟩
    calc A * X = A * (G_gd * A * X) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
            hgd.mul_mul_eq_self]
      _ = A * G_gd := by
            rw [hGAX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgd.mul_mul_eq_self]
  tfae_have 2 → 1 := by
    rintro ⟨hAX, hr⟩
    exact (eq_oneGDInverse_iff_mul_eq_projAlong_and_range_le hin hgd).mpr
      ⟨hAX.trans (mul_eq_projAlong_of_isInnerInverse hgd.isInnerInverse), le_of_eq hr⟩
  tfae_finish

/-- **Null-space characterizations of `oneGDInverse`**: equivalence of
`X = oneGDInverse A G_in G_gd` with `X * A = G_in * A` (or `X * A * G_in = G_in * A * G_in`) and
`ker X = ker (A * G_gd)`. -/
theorem tfae_eq_oneGDInverse_ker {A G_in G_gd X : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    List.TFAE
      [ X = oneGDInverse A G_in G_gd,
        X * A = G_in * A ∧ LinearMap.ker X.mulVecLin = LinearMap.ker (A * G_gd).mulVecLin,
        X * A * G_in = G_in * A * G_in ∧
          LinearMap.ker X.mulVecLin = LinearMap.ker (A * G_gd).mulVecLin ] := by
  tfae_have 1 → 2 := by
    rintro rfl; exact ⟨oneGDInverse_mul hgd, ker_oneGDInverse hin hgd⟩
  tfae_have 2 → 3 := by rintro ⟨hXA, hk⟩; exact ⟨by rw [hXA], hk⟩
  tfae_have 3 → 2 := by
    rintro ⟨hXAG, hk⟩
    refine ⟨?_, hk⟩
    calc X * A = X * (A * G_in * A) := by rw [hin.mul_mul_eq_self]
      _ = (X * A * G_in) * A := by simp only [Matrix.mul_assoc]
      _ = G_in * (A * G_in * A) := by rw [hXAG]; simp only [Matrix.mul_assoc]
      _ = G_in * A := by rw [hin.mul_mul_eq_self]
  tfae_have 2 → 1 := by
    rintro ⟨hXA, hk⟩
    have hXAG : X * (A * G_gd) = X :=
      mul_eq_left_of_mul_self_eq_of_ker_le hgd.isInnerInverse.isIdempotentElem_mul_left hk.ge
    calc X = (X * A) * G_gd := by rw [Matrix.mul_assoc, hXAG]
      _ = oneGDInverse A G_in G_gd := by rw [hXA, oneGDInverse_def]
  tfae_finish

/-- `oneGDInverse A G_in G_gd` is the outer `{2}`-inverse of `A` with prescribed range
`LinearMap.range (G_in * A).mulVecLin` and prescribed kernel `LinearMap.ker (A * G_gd).mulVecLin`.
-/
theorem isOuterInverseWith_oneGDInverse {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    A.IsOuterInverseWith (LinearMap.range (G_in * A).mulVecLin)
      (LinearMap.ker (A * G_gd).mulVecLin) (oneGDInverse A G_in G_gd) :=
  Matrix.isOuterInverseWith_iff.mpr
    ⟨(isReflexiveInverse_oneGDInverse hin hgd).isOuterInverse,
      range_oneGDInverse hin hgd, ker_oneGDInverse hin hgd⟩

/-- **Outer-inverse characterizations of `oneGDInverse`**: equivalence of
`X = oneGDInverse A G_in G_gd` with `X * A * X = X` plus prescribed range/kernel or prescribed
products `X * A = G_in * A` and `A * X = A * G_gd`. -/
theorem tfae_eq_oneGDInverse_outer {A G_in G_gd X : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    List.TFAE
      [ X = oneGDInverse A G_in G_gd,
        X * A * X = X ∧
          LinearMap.range X.mulVecLin = LinearMap.range (G_in * A).mulVecLin ∧
          LinearMap.ker X.mulVecLin = LinearMap.ker (A * G_gd).mulVecLin,
        X * A * X = X ∧ X * A = G_in * A ∧ A * X = A * G_gd ] := by
  tfae_have 1 → 2 := by
    rintro rfl; exact Matrix.isOuterInverseWith_iff.mp (isOuterInverseWith_oneGDInverse hin hgd)
  tfae_have 2 → 1 := fun h ↦
    (Matrix.isOuterInverseWith_iff.mpr h).unique (isOuterInverseWith_oneGDInverse hin hgd)
  tfae_have 1 → 3 := by
    rintro rfl
    exact ⟨(isReflexiveInverse_oneGDInverse hin hgd).isOuterInverse.mul_mul_eq_right,
      oneGDInverse_mul hgd, mul_oneGDInverse hin⟩
  tfae_have 3 → 1 := by
    rintro ⟨hXAX, hXA, hAX⟩
    calc X = (X * A) * X := hXAX.symm
      _ = G_in * (A * X) := by rw [hXA, Matrix.mul_assoc]
      _ = oneGDInverse A G_in G_gd := by rw [hAX, ← Matrix.mul_assoc, oneGDInverse_def]
  tfae_finish

/-- **Algebraic equation characterizations of `oneGDInverse`**: four-way equivalence characterizing
`X = oneGDInverse A G_in G_gd` by reflexive, outer, and absorption equations. -/
theorem tfae_eq_oneGDInverse_algebraic {A G_in G_gd X : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    List.TFAE
      [ X = oneGDInverse A G_in G_gd,
        X * A * X = X ∧ X * A = G_in * A ∧ A * X = A * G_gd ∧ A * X * A = A,
        X * A * X = X ∧ X * A = G_in * A ∧ A * X = A * G_gd,
        G_in * A * X = X ∧ X * A = G_in * A ∧ A * X = A * G_gd ∧ X * A * G_gd = X ] := by
  tfae_have 1 → 2 := by
    rintro rfl
    have href := isReflexiveInverse_oneGDInverse hin hgd
    exact ⟨href.isOuterInverse.mul_mul_eq_right, oneGDInverse_mul hgd, mul_oneGDInverse hin,
      href.isInnerInverse.mul_mul_eq_self⟩
  tfae_have 2 → 3 := fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩
  tfae_have 3 → 4 := by
    rintro ⟨hXAX, hXA, hAX⟩
    refine ⟨?_, hXA, hAX, ?_⟩
    · rw [← hXA, hXAX]
    · rw [Matrix.mul_assoc X A G_gd, ← hAX, ← Matrix.mul_assoc, hXAX]
  tfae_have 4 → 1 := by
    rintro ⟨hGAX, _, hAX, _⟩
    calc X = G_in * (A * X) := by rw [← Matrix.mul_assoc, hGAX]
      _ = oneGDInverse A G_in G_gd := by rw [hAX, ← Matrix.mul_assoc, oneGDInverse_def]
  tfae_finish

/-- Explicit idempotent-annihilation equations satisfied by `M = 1 - A * oneGDInverse A G_in G_gd`
and `N = 1 - oneGDInverse A G_in G_gd * A`. -/
theorem oneGDInverse_block_idempotents {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    let X := oneGDInverse A G_in G_gd
    let M := 1 - A * X
    let N := 1 - X * A
    M * M = M ∧ N * N = N ∧
      G_in * A ^ drazinIndex A * M = 0 ∧
      M * A ^ drazinIndex A = 0 ∧
      N * G_in * A ^ drazinIndex A = 0 ∧
      A ^ drazinIndex A * N = 0 := by
  intro X M N
  have href := isReflexiveInverse_oneGDInverse hin hgd
  have hGA_unit : drazinIndex A = 0 → G_in * A = 1 := fun hk0 ↦ by
    have hAdet :=
      (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.drazinIndex_eq_zero_iff_isUnit.mp hk0)
    calc G_in * A = A⁻¹ * (A * G_in * A) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAdet,
              Matrix.one_mul]
      _ = 1 := by rw [hin.mul_mul_eq_self, Matrix.nonsing_inv_mul A hAdet]
  refine ⟨href.isInnerInverse.isIdempotentElem_mul_left.one_sub.eq,
    href.isInnerInverse.isIdempotentElem_mul_right.one_sub.eq, ?_, ?_, ?_, ?_⟩
  · dsimp [M, X]; rw [mul_oneGDInverse hin, Matrix.mul_sub, Matrix.mul_one]
    calc G_in * A ^ drazinIndex A - G_in * A ^ drazinIndex A * (A * G_gd)
        = G_in * A ^ drazinIndex A - G_in * (A ^ (drazinIndex A + 1) * G_gd) := by
            rw [pow_succ]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hgd.pow_succ_drazinIndex_mul, sub_self]
  · dsimp [M, X]; rw [mul_oneGDInverse hin]
    rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | hkpos
    · have hAG : A * G_gd = 1 := by
        simpa only [hk0, zero_add, pow_one, pow_zero] using hgd.pow_succ_drazinIndex_mul
      rw [hk0, pow_zero, Matrix.mul_one, hAG, sub_self]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hkpos)
      rw [hr, pow_succ', Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc (A * G_gd),
        hgd.mul_mul_eq_self, sub_self]
  · dsimp [N, X]; rw [oneGDInverse_mul hgd]
    rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | hkpos
    · rw [hGA_unit hk0, sub_self, Matrix.zero_mul, Matrix.zero_mul]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hkpos)
      calc (1 - G_in * A) * G_in * A ^ drazinIndex A
          = G_in * (A * A ^ r) - G_in * (A * G_in * A) * A ^ r := by
              rw [hr, pow_succ', Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hin.mul_mul_eq_self, Matrix.mul_assoc G_in A (A ^ r), sub_self]
  · dsimp [N, X]; rw [oneGDInverse_mul hgd]
    rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | hkpos
    · rw [hk0, pow_zero, Matrix.one_mul, hGA_unit hk0, sub_self]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hkpos)
      calc A ^ drazinIndex A * (1 - G_in * A)
          = A ^ (r + 1) - A ^ r * (A * G_in * A) := by
              rw [hr, pow_succ, Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hin.mul_mul_eq_self, ← pow_succ, sub_self]

/-- Explicit block rank identity `(Matrix.fromBlocks A (1 - M) (1 - N) X).rank = A.rank` for
`X = oneGDInverse A G_in G_gd`, `M = 1 - A * X`, and `N = 1 - X * A`. -/
theorem oneGDInverse_rank_fromBlocks {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    let X := oneGDInverse A G_in G_gd
    let M := 1 - A * X
    let N := 1 - X * A
    (Matrix.fromBlocks A (1 - M) (1 - N) X).rank = A.rank := by
  intro X M N
  have href := isReflexiveInverse_oneGDInverse hin hgd
  rw [sub_sub_cancel 1 (A * X), sub_sub_cancel 1 (X * A)]
  have hC : (X * A) * X * A = X * A := by
    calc (X * A) * X * A = (X * A * X) * A := by rw [Matrix.mul_assoc]
      _ = X * A := by rw [href.isOuterInverse.mul_mul_eq_right]
  have hB : A * X * (A * X) = A * X := by
    rw [← Matrix.mul_assoc, href.isInnerInverse.mul_mul_eq_self]
  have hr := Matrix.rank_fromBlocks_of_mul_eq (G := X) X hC hB
  have hzero : X - (X * A) * X * (A * X) = 0 := by
    rw [href.isOuterInverse.mul_mul_eq_right, ← Matrix.mul_assoc,
      href.isOuterInverse.mul_mul_eq_right, sub_self]
  rwa [hzero, Matrix.rank_zero, add_zero] at hr

/-- Existential packaging of the block idempotent-annihilation and rank-equation characterization
for 1GD inverses. -/
theorem oneGDInverse_exists_block_rank {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    ∃ M N X : Matrix n n ℂ,
      M * M = M ∧ N * N = N ∧
        G_in * A ^ drazinIndex A * M = 0 ∧
        M * A ^ drazinIndex A = 0 ∧
        N * G_in * A ^ drazinIndex A = 0 ∧
        A ^ drazinIndex A * N = 0 ∧
        (Matrix.fromBlocks A (1 - M) (1 - N) X).rank = A.rank := by
  obtain ⟨hMM, hNN, hGM, hMAk, hNG, hAkN⟩ := oneGDInverse_block_idempotents hin hgd
  exact ⟨1 - A * oneGDInverse A G_in G_gd, 1 - oneGDInverse A G_in G_gd * A,
    oneGDInverse A G_in G_gd, hMM, hNN, hGM, hMAk, hNG, hAkN,
    oneGDInverse_rank_fromBlocks hin hgd⟩

/-- `oneGDInverse A G_in G_gd` is the `(G_in * A, A * G_gd)`-inverse of `A`. -/
theorem isBCInverse_oneGDInverse {A G_in G_gd : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) (hgd : IsGDrazinInverse A G_gd) :
    IsBCInverse A (G_in * A) (A * G_gd) (oneGDInverse A G_in G_gd) := by
  rw [isBCInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc oneGDInverse A G_in G_gd * A * (G_in * A)
        = G_in * (A * G_in * A) := by rw [oneGDInverse_mul hgd]; simp only [Matrix.mul_assoc]
      _ = G_in * A := by rw [hin.mul_mul_eq_self]
  · calc (A * G_gd) * A * oneGDInverse A G_in G_gd
        = (A * G_gd * A) * G_gd := by
            rw [Matrix.mul_assoc (A * G_gd), mul_oneGDInverse hin]; simp only [Matrix.mul_assoc]
      _ = A * G_gd := by rw [hgd.mul_mul_eq_self]
  · calc LinearMap.ker (A * G_gd).mulVecLin
        ≤ LinearMap.ker (G_in.mulVecLin ∘ₗ (A * G_gd).mulVecLin) :=
            LinearMap.ker_le_ker_comp (A * G_gd).mulVecLin G_in.mulVecLin
      _ = LinearMap.ker (oneGDInverse A G_in G_gd).mulVecLin := by
            rw [← mulVecLin_mul, ← Matrix.mul_assoc, oneGDInverse_def]
  · rw [oneGDInverse_def, mulVecLin_mul]
    exact LinearMap.range_comp_le_range G_gd.mulVecLin (G_in * A).mulVecLin

end OneGDCharacterizations

/-! ### 3. Binary relation `≤^{1GD}` and coincidence with the left sharp partial order -/

section OneGDRelation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Binary relation $A \leq^{1\mathrm{GD}} B$ on `Matrix n n ℂ`: there exists a 1GD inverse `X`
of `A` such that `A * X = B * X` and `X * A = X * B`. -/
def IsOneGDLe (A B : Matrix n n ℂ) : Prop :=
  ∃ X, IsOneGDInverse A X ∧ A * X = B * X ∧ X * A = X * B

/-- Definitional unfolding of `IsOneGDLe`. -/
theorem isOneGDLe_def (A B : Matrix n n ℂ) :
    IsOneGDLe A B ↔ ∃ X, IsOneGDInverse A X ∧ A * X = B * X ∧ X * A = X * B := Iff.rfl

/-- Characterization of `IsOneGDLe`. -/
@[simp, grind =]
theorem isOneGDLe_iff {A B : Matrix n n ℂ} :
    IsOneGDLe A B ↔ ∃ X, IsOneGDInverse A X ∧ A * X = B * X ∧ X * A = X * B := Iff.rfl

/-- Reflexivity of `IsOneGDLe` for every `A : Matrix n n ℂ`. -/
theorem isOneGDLe_refl (A : Matrix n n ℂ) : IsOneGDLe A A := by
  obtain ⟨G_gd, hgd⟩ := exists_isGDrazinInverse A
  exact ⟨oneGDInverse A A.pinv G_gd,
    isOneGDInverse_oneGDInverse (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse hgd, rfl, rfl⟩

/-- If `IsOneGDLe A B` ($A \leq^{1\mathrm{GD}} B$), then `IsOneDLe A B` ($A \leq^{-,D} B$). -/
theorem isOneDLe_of_isOneGDLe {A B : Matrix n n ℂ} (h : IsOneGDLe A B) : IsOneDLe A B := by
  obtain ⟨_, ⟨G_in, G_gd, hin, hgd, rfl⟩, hAXB, hXAB⟩ := h
  refine ⟨oneDInverse A G_in, isOneDInverse_oneDInverse hin, ?_, ?_⟩
  · calc A * oneDInverse A G_in
        = (A * G_in * A) * drazinInverse A := by rw [oneDInverse_def]; simp only [Matrix.mul_assoc]
      _ = A * (G_gd * A * drazinInverse A) := by
            rw [hin.mul_mul_eq_self, hgd.mul_mul_drazinInverse]
      _ = (A * oneGDInverse A G_in G_gd) * A * drazinInverse A := by
            rw [mul_oneGDInverse hin]; simp only [Matrix.mul_assoc]
      _ = (B * oneGDInverse A G_in G_gd) * A * drazinInverse A := by rw [hAXB]
      _ = B * (G_in * A * (G_gd * A * drazinInverse A)) := by
            rw [oneGDInverse_def]; simp only [Matrix.mul_assoc]
      _ = B * oneDInverse A G_in := by rw [hgd.mul_mul_drazinInverse, oneDInverse_def]
  · calc oneDInverse A G_in * A
        = G_in * A * (drazinInverse A * A * G_gd) * A := by
            rw [oneDInverse_def, hgd.drazinInverse_mul_mul]
      _ = G_in * A * drazinInverse A * (A * G_in * A) * G_gd * A := by
            rw [hin.mul_mul_eq_self]; simp only [Matrix.mul_assoc]
      _ = (G_in * A * drazinInverse A * A) * (oneGDInverse A G_in G_gd * A) := by
            rw [oneGDInverse_def]; simp only [Matrix.mul_assoc]
      _ = (G_in * A * drazinInverse A * A) * (oneGDInverse A G_in G_gd * B) := by rw [hXAB]
      _ = G_in * A * drazinInverse A * (A * G_in * A) * G_gd * B := by
            rw [oneGDInverse_def]; simp only [Matrix.mul_assoc]
      _ = oneDInverse A G_in * B := by
            rw [hin.mul_mul_eq_self]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (drazinInverse A) A (G_gd * B),
              ← Matrix.mul_assoc (drazinInverse A * A) G_gd B, hgd.drazinInverse_mul_mul,
              oneDInverse_def]
            simp only [Matrix.mul_assoc]

/-- If `drazinIndex A ≤ 1` and `IsOneGDLe A B` ($A \leq^{1\mathrm{GD}} B$), then
`IsLeftSharpLe A B` ($A {\#}\leq B$). -/
theorem isLeftSharpLe_of_isOneGDLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (h : IsOneGDLe A B) : IsLeftSharpLe A B :=
  isLeftSharpLe_of_isOneDLe hA (isOneDLe_of_isOneGDLe h)

/-- When `drazinIndex A ≤ 1`, `IsOneGDLe A B` holds if and only if `IsLeftSharpLe A B`. -/
theorem isOneGDLe_iff_isLeftSharpLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1) :
    IsOneGDLe A B ↔ IsLeftSharpLe A B := by
  refine ⟨isLeftSharpLe_of_isOneGDLe hA, fun h ↦ ?_⟩
  obtain ⟨G_in, hin, hAG, _⟩ := exists_isInnerInverse_of_isLeftSharpLe hA h
  have hgd := isGDrazinInverse_drazinInverse_of_drazinIndex_le_one hA
  refine ⟨oneGDInverse A G_in (drazinInverse A), isOneGDInverse_oneGDInverse hin hgd, ?_, ?_⟩
  · calc A * oneGDInverse A G_in (drazinInverse A)
        = (A * G_in) * (A * drazinInverse A) := by
            rw [oneGDInverse_def]; simp only [Matrix.mul_assoc]
      _ = B * oneGDInverse A G_in (drazinInverse A) := by
            rw [hAG, oneGDInverse_def]; simp only [Matrix.mul_assoc]
  · have hdB : drazinInverse A * B = drazinInverse A * A := by
      calc drazinInverse A * B
          = drazinInverse A ^ 2 * (A * B) := by
              rw [← Matrix.mul_assoc, Matrix.drazinInverse_sq_mul_self]
        _ = drazinInverse A * A := by
              rw [← h.1, sq A, ← Matrix.mul_assoc, Matrix.drazinInverse_sq_mul_self]
    rw [oneGDInverse_def, Matrix.mul_assoc (G_in * A), ← hdB]
    simp only [Matrix.mul_assoc]

/-- Antisymmetry of `IsOneGDLe` when `drazinIndex A ≤ 1`. -/
theorem isOneGDLe_antisymm {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (hAB : IsOneGDLe A B) (hBA : IsOneGDLe B A) : A = B := by
  obtain ⟨hsq, _⟩ := isLeftSharpLe_of_isOneGDLe hA hAB
  obtain ⟨Y, ⟨G_in, G_gd, hin, hgd, rfl⟩, hBYA, _⟩ := hBA
  have hB_eq : B = A * (oneGDInverse B G_in G_gd * B) := by
    calc B = B * oneGDInverse B G_in G_gd * B :=
            (isReflexiveInverse_oneGDInverse hin hgd).isInnerInverse.mul_mul_eq_self.symm
      _ = A * (oneGDInverse B G_in G_gd * B) := by rw [hBYA, Matrix.mul_assoc]
  have hrange : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [hB_eq, mulVecLin_mul]; exact LinearMap.range_comp_le_range _ A.mulVecLin
  have hABA : A * drazinInverse A * A = A :=
    (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hA).mul_drazinInverse_mul
  have hAAB : A * A.pinv * B = B := Matrix.range_le_iff_mul_pinv_mul.mp hrange
  have h1 : A * drazinInverse A * B = A := by
    calc A * drazinInverse A * B
        = drazinInverse A * A ^ 2 := by
            rw [Matrix.mul_drazinInverse_comm, Matrix.mul_assoc, ← hsq]
      _ = A := by rw [sq, ← Matrix.mul_assoc, ← Matrix.mul_drazinInverse_comm, hABA]
  have h2 : A * drazinInverse A * B = B := by
    calc A * drazinInverse A * B
        = A * drazinInverse A * (A * A.pinv * B) := by rw [hAAB]
      _ = B := by rw [← Matrix.mul_assoc (A * drazinInverse A), ← Matrix.mul_assoc, hABA, hAAB]
  exact h1.symm.trans h2

/-- Transitivity of `IsOneGDLe` on index-at-most-`1` matrices. -/
theorem isOneGDLe_trans {A B C : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (hB : drazinIndex B ≤ 1) (hAB : IsOneGDLe A B) (hBC : IsOneGDLe B C) : IsOneGDLe A C :=
  (isOneGDLe_iff_isLeftSharpLe hA).mpr
    (isLeftSharpLe_trans hA ((isOneGDLe_iff_isLeftSharpLe hA).mp hAB)
      ((isOneGDLe_iff_isLeftSharpLe hB).mp hBC))

/-- **Five-way projector characterization of `IsOneGDLe`**: equivalence of `IsOneGDLe A B` with
the absorption equations `A = B * G_in * A = A * G_gd * B`, `A = B * X * A = A * X * B`, and the
idempotent factorizations `A = P * B = B * Q` (where the source theorem prints `<^{1GD}` in item
(i) for `≤^{1GD}`). -/
theorem tfae_isOneGDLe {A B : Matrix n n ℂ} :
    List.TFAE
      [ IsOneGDLe A B,
        ∃ G_in G_gd, A.IsInnerInverse G_in ∧ IsGDrazinInverse A G_gd ∧
          A = B * G_in * A ∧ A = A * G_gd * B,
        ∃ X, IsOneGDInverse A X ∧ A = B * X * A ∧ A = A * X * B,
        ∃ G_in G_gd P Q, A.IsInnerInverse G_in ∧ IsGDrazinInverse A G_gd ∧
          P * P = P ∧ Q * Q = Q ∧
          LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin ∧
          LinearMap.ker P.mulVecLin = LinearMap.ker (A * G_gd).mulVecLin ∧
          LinearMap.range Q.mulVecLin = LinearMap.range (G_in * A).mulVecLin ∧
          LinearMap.ker Q.mulVecLin = LinearMap.ker A.mulVecLin ∧
          A = P * B ∧ A = B * Q,
        ∃ X P Q, IsOneGDInverse A X ∧
          P * P = P ∧ Q * Q = Q ∧
          LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin ∧
          LinearMap.ker P.mulVecLin = LinearMap.ker X.mulVecLin ∧
          LinearMap.range Q.mulVecLin = LinearMap.range X.mulVecLin ∧
          LinearMap.ker Q.mulVecLin = LinearMap.ker A.mulVecLin ∧
          A = P * B ∧ A = B * Q ] := by
  tfae_have 1 → 2 := by
    rintro ⟨_, ⟨G_in, G_gd, hin, hgd, rfl⟩, hAXB, hXAB⟩
    have href := (isReflexiveInverse_oneGDInverse hin hgd).isInnerInverse.mul_mul_eq_self
    refine ⟨G_in, G_gd, hin, hgd, ?_, ?_⟩
    · calc A = (B * oneGDInverse A G_in G_gd) * A := by rw [← hAXB, href]
        _ = B * G_in * A := by rw [Matrix.mul_assoc, oneGDInverse_mul hgd, ← Matrix.mul_assoc]
    · calc A = A * (oneGDInverse A G_in G_gd * A) := by rw [← Matrix.mul_assoc, href]
        _ = A * G_gd * B := by rw [hXAB, ← Matrix.mul_assoc, mul_oneGDInverse hin]
  tfae_have 2 → 3 := by
    rintro ⟨G_in, G_gd, hin, hgd, h1, h2⟩
    refine ⟨oneGDInverse A G_in G_gd, isOneGDInverse_oneGDInverse hin hgd, ?_, ?_⟩
    · rw [Matrix.mul_assoc B, oneGDInverse_mul hgd, ← Matrix.mul_assoc, ← h1]
    · rw [mul_oneGDInverse hin, ← h2]
  tfae_have 3 → 1 := by
    rintro ⟨X, ⟨G_in, G_gd, hin, hgd, rfl⟩, hBXA, hAXB⟩
    have hXAX := (isReflexiveInverse_oneGDInverse hin hgd).isOuterInverse.mul_mul_eq_right
    refine ⟨oneGDInverse A G_in G_gd, isOneGDInverse_oneGDInverse hin hgd, ?_, ?_⟩
    · calc A * oneGDInverse A G_in G_gd
          = (B * oneGDInverse A G_in G_gd * A) * oneGDInverse A G_in G_gd := by rw [← hBXA]
        _ = B * oneGDInverse A G_in G_gd := by
              rw [Matrix.mul_assoc B, Matrix.mul_assoc B, hXAX]
    · calc oneGDInverse A G_in G_gd * A
          = oneGDInverse A G_in G_gd * (A * oneGDInverse A G_in G_gd * B) := by rw [← hAXB]
        _ = oneGDInverse A G_in G_gd * B := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXAX]
  tfae_have 1 → 4 := by
    rintro ⟨_, ⟨G_in, G_gd, hin, hgd, rfl⟩, hAXB, hXAB⟩
    let X := oneGDInverse A G_in G_gd
    let P := A * X; let Q := X * A
    have href := isReflexiveInverse_oneGDInverse hin hgd
    refine ⟨G_in, G_gd, P, Q, hin, hgd, href.isInnerInverse.isIdempotentElem_mul_left.eq,
      href.isInnerInverse.isIdempotentElem_mul_right.eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [P, X]; rw [mul_oneGDInverse hin]
      exact range_mul_of_isInnerInverse hgd.isInnerInverse
    · dsimp [P, X]; rw [mul_oneGDInverse hin]
    · dsimp [Q, X]; rw [oneGDInverse_mul hgd]
    · dsimp [Q, X]; rw [oneGDInverse_mul hgd]; exact ker_mul_of_isInnerInverse hin
    · calc A = A * (X * A) := by rw [← Matrix.mul_assoc, href.isInnerInverse.mul_mul_eq_self]
        _ = P * B := by rw [hXAB, ← Matrix.mul_assoc]
    · calc A = (A * X) * A := href.isInnerInverse.mul_mul_eq_self.symm
        _ = B * Q := by rw [hAXB, Matrix.mul_assoc]
  tfae_have 4 → 1 := by
    rintro ⟨G_in, G_gd, P, Q, hin, hgd, hPP, hQQ, hrP, hkP, hrQ, hkQ, hPB, hBQ⟩
    let X := oneGDInverse A G_in G_gd
    have href := isReflexiveInverse_oneGDInverse hin hgd
    have hP_eq : P = A * X :=
      ((Matrix.eq_projAlong_iff
        (isCompl_range_ker_mul_of_isInnerInverse hgd.isInnerInverse)).mp ⟨hPP, hrP, hkP⟩).trans
        (mul_oneGDInverse_eq_projAlong hin hgd).symm
    have hQ_eq : Q = X * A :=
      ((Matrix.eq_projAlong_iff
        (isCompl_range_mul_ker_of_isInnerInverse hin)).mp ⟨hQQ, hrQ, hkQ⟩).trans
        (oneGDInverse_mul_eq_projAlong hin hgd).symm
    refine ⟨X, isOneGDInverse_oneGDInverse hin hgd, ?_, ?_⟩
    · calc A * X = (B * Q) * X := by rw [← hBQ]
        _ = B * (X * A * X) := by rw [hQ_eq, Matrix.mul_assoc]
        _ = B * X := by rw [href.isOuterInverse.mul_mul_eq_right]
    · calc X * A = X * (P * B) := by rw [← hPB]
        _ = (X * A * X) * B := by rw [hP_eq]; simp only [Matrix.mul_assoc]
        _ = X * B := by rw [href.isOuterInverse.mul_mul_eq_right]
  tfae_have 4 → 5 := by
    rintro ⟨G_in, G_gd, P, Q, hin, hgd, hPP, hQQ, hrP, hkP, hrQ, hkQ, hPB, hBQ⟩
    refine ⟨oneGDInverse A G_in G_gd, P, Q, isOneGDInverse_oneGDInverse hin hgd,
      hPP, hQQ, hrP, ?_, ?_, hkQ, hPB, hBQ⟩
    · rwa [ker_oneGDInverse hin hgd]
    · rwa [range_oneGDInverse hin hgd]
  tfae_have 5 → 4 := by
    rintro ⟨_, P, Q, ⟨G_in, G_gd, hin, hgd, rfl⟩, hPP, hQQ, hrP, hkP, hrQ, hkQ, hPB, hBQ⟩
    refine ⟨G_in, G_gd, P, Q, hin, hgd, hPP, hQQ, hrP, ?_, ?_, hkQ, hPB, hBQ⟩
    · rwa [← ker_oneGDInverse hin hgd]
    · rwa [← range_oneGDInverse hin hgd]
  tfae_finish

end OneGDRelation

section OneGDGroupMatrixOrder

/-- The **1GD partial order** on `GroupMatrix n` ($\mathbb{C}^{\mathrm{GM}}_n$), coinciding with
`leftSharpPartialOrder n`. -/
@[instance_reducible] def oneGDPartialOrder (n : Type*) [Fintype n] [DecidableEq n] :
    PartialOrder (GroupMatrix n) where
  le A B := IsOneGDLe A.1 B.1
  lt A B := IsOneGDLe A.1 B.1 ∧ ¬ IsOneGDLe B.1 A.1
  le_refl A := by exact isOneGDLe_refl A.1
  le_trans A B C hAB hBC := by exact isOneGDLe_trans A.2 B.2 hAB hBC
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm A B hAB hBA := by exact Subtype.ext (isOneGDLe_antisymm A.2 hAB hBA)

/-- Definitional unfolding of `(oneGDPartialOrder n).le`. -/
theorem oneGDPartialOrder_le_def {n : Type*} [Fintype n] [DecidableEq n] (A B : GroupMatrix n) :
    (oneGDPartialOrder n).le A B ↔ IsOneGDLe A.1 B.1 := Iff.rfl

/-- Characterization of `(oneGDPartialOrder n).le`. -/
@[simp, grind =]
theorem oneGDPartialOrder_le_iff {n : Type*} [Fintype n] [DecidableEq n] {A B : GroupMatrix n} :
    (oneGDPartialOrder n).le A B ↔ IsOneGDLe A.1 B.1 := Iff.rfl

/-- On `GroupMatrix n`, `oneGDPartialOrder n` equals `leftSharpPartialOrder n`. -/
theorem oneGDPartialOrder_eq_leftSharpPartialOrder {n : Type*} [Fintype n] [DecidableEq n] :
    oneGDPartialOrder n = leftSharpPartialOrder n := by
  apply PartialOrder.ext
  intro A B
  exact isOneGDLe_iff_isLeftSharpLe A.2

end OneGDGroupMatrixOrder

end Papers.arxiv_2402_09699
