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
# The `GD1` Generalized Inverse and Induced Partial Order

Formalization of Section 2 (`GD1 inverse`) and Subsection 2.1 of Maharana, Sahoo, and Thome
(`arXiv:2402.09699v1`) under standard Lean axioms (core–nilpotent block decompositions of
Subsection 2.2 are formalized in `Papers.arxiv_2402_09699.GD1BlockDecomp`):

1. **Definition, separation example, and basic properties**: `gdOneInverse` ($G_{\mathrm{gd}} A
   G_{\mathrm{in}}$), `IsGDOneInverse`, the `4 × 4` index-`2` separation example, and reflexive,
   power-absorption, and oblique-projector properties (`Matrix.projAlong`).
2. **Projector, range/kernel, outer-inverse, algebraic, rank, and `(B, C)` characterizations**:
   unique oblique-projection characterization, `List.TFAE` characterizations, block rank
   equation via `Matrix.rank_fromBlocks_of_mul_eq`, and identification with the
   `(G_gd * A, A * G_in)`-inverse.
3. **The binary relation `≤^{GD1}`**: `IsGDOneLe`, implications to `IsDOneLe` and
   `IsRightSharpLe`, equivalence with `IsRightSharpLe` when `drazinIndex A ≤ 1`,
   `gdOnePartialOrder` on `GroupMatrix n` matching `rightSharpPartialOrder`, and five-way
   idempotent characterization (`tfae_isGDOneLe`).

## Main declarations

* `gdOneInverse`, `IsGDOneInverse`, `example22A`, `example22GD1`.
* `isReflexiveInverse_gdOneInverse`, `mul_gdOneInverse_eq_projAlong`,
  `gdOneInverse_mul_eq_projAlong`, `eq_gdOneInverse_iff_mul_eq_projAlong_and_range_le`,
  `tfae_eq_gdOneInverse_range`, `tfae_eq_gdOneInverse_ker`, `tfae_eq_gdOneInverse_outer`,
  `tfae_eq_gdOneInverse_algebraic`, `rank_fromBlocks_gdOneInverse`, `isBCInverse_gdOneInverse`.
* `IsGDOneLe`, `isDOneLe_of_isGDOneLe`, `isRightSharpLe_iff_isGDOneLe`, `gdOnePartialOrder`,
  `gdOnePartialOrder_eq_rightSharpPartialOrder`, `tfae_isGDOneLe`.

## Source correspondence

* Section 2 (`Manuscript_LAMA-2023-0455.tex`, `arXiv:2402.09699v1`, lines 118–475):
  Def. 2.1, Ex. 2.2, Thms. 2.3–2.10 (`\label{theorem-1}`..`\label{thm5}`),
  and Subsec. 2.1 (Def. 2.11–Thm. 2.15).
-/

@[expose] public section

namespace Papers.arxiv_2402_09699

open Matrix PaperLib
open scoped ComplexOrder

/-! ### 1. Definition and concrete separation example -/

section Definition21

variable {n : Type*} [Fintype n]

/-- The **GD1 inverse** $A^{\mathrm{GD}1} = G_{\mathrm{gd}} A G_{\mathrm{in}}$. -/
def gdOneInverse (A G_gd G_in : Matrix n n ℂ) : Matrix n n ℂ := G_gd * A * G_in

/-- Definitional unfolding of `gdOneInverse`. -/
theorem gdOneInverse_def (A G_gd G_in : Matrix n n ℂ) :
    gdOneInverse A G_gd G_in = G_gd * A * G_in := rfl

variable [DecidableEq n]

/-- `X` is a **GD1 inverse** of `A` if `X = gdOneInverse A G_gd G_in` with `G_gd ∈ A{GD}` and
`G_in ∈ A{1}`. -/
def IsGDOneInverse (A X : Matrix n n ℂ) : Prop :=
  ∃ G_gd G_in, IsGDrazinInverse A G_gd ∧ A.IsInnerInverse G_in ∧ X = gdOneInverse A G_gd G_in

/-- Definitional unfolding of `IsGDOneInverse`. -/
theorem isGDOneInverse_def (A X : Matrix n n ℂ) :
    IsGDOneInverse A X ↔
      ∃ G_gd G_in, IsGDrazinInverse A G_gd ∧ A.IsInnerInverse G_in ∧
        X = gdOneInverse A G_gd G_in := Iff.rfl

@[simp, grind =]
theorem isGDOneInverse_iff {A X : Matrix n n ℂ} :
    IsGDOneInverse A X ↔
      ∃ G_gd G_in, IsGDrazinInverse A G_gd ∧ A.IsInnerInverse G_in ∧
        X = gdOneInverse A G_gd G_in := Iff.rfl

/-- `gdOneInverse A G_gd G_in` is a GD1 inverse whenever `G_gd ∈ A{GD}` and `G_in ∈ A{1}`. -/
theorem isGDOneInverse_gdOneInverse {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    IsGDOneInverse A (gdOneInverse A G_gd G_in) := ⟨G_gd, G_in, hgd, hin, rfl⟩

end Definition21

section Example22

/-- Concrete `4 × 4` index-`2` complex matrix from the `GD1` separation example. -/
def example22A : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]
/-- Concrete inner `{1}`-inverse of `example22A`. -/
def example22Inner : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 1, 1], ![0, -1, -1, 0], ![0, 1, 1, -1], ![0, 1, -1, -1]]
/-- Concrete G-Drazin inverse of `example22A`. -/
def example22GD : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 1, 0, 1]]
/-- Concrete `GD1` inverse `gdOneInverse example22A example22GD example22Inner`. -/
def example22GD1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 1, 1], ![0, 0, 0, 0], ![0, 1, -1, -1], ![0, 1, -1, -1]]
/-- Moore–Penrose pseudoinverse of `example22A`. -/
def example22Pinv : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0]]
/-- Drazin inverse (and coinciding `DMP`, `MPD`, Core–EP, and `CMP` inverses) of `example22A`. -/
def example22Drazin : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

private lemma example22A_sq : example22A ^ 2 = example22Drazin := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [example22A, example22Drazin, Matrix.mul_apply, Fin.sum_univ_four]

private lemma example22A_pow_three : example22A ^ 3 = example22Drazin := by
  rw [pow_succ, example22A_sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [example22A, example22Drazin, Matrix.mul_apply, Fin.sum_univ_four]

private lemma isDrazinInverseOf_example22Drazin :
    IsDrazinInverseOf example22A example22Drazin 2 := by
  rw [isDrazinInverseOf_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [example22A, example22Drazin, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [example22A, example22Drazin, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [example22A_sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [example22A, example22Drazin, Matrix.mul_apply, Fin.sum_univ_four]

/-- The Drazin inverse of `example22A` is `example22Drazin`. -/
theorem drazinInverse_example22A : drazinInverse example22A = example22Drazin :=
  isDrazinInverseOf_example22Drazin.eq_drazinInverse.symm

/-- The Drazin index of `example22A` is `2`. -/
theorem drazinIndex_example22A : drazinIndex example22A = 2 := by
  have hle := isDrazinInverseOf_example22Drazin.drazinIndex_le
  have hgt : ¬ drazinIndex example22A ≤ 1 := by
    intro hle1
    have hmul := (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hle1).mul_drazinInverse_mul
    rw [drazinInverse_example22A] at hmul
    have h13 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 1 3) hmul
    simp [example22A, example22Drazin, Matrix.mul_apply, Fin.sum_univ_four] at h13
  omega

/-- `example22Inner` is an inner `{1}`-inverse of `example22A`. -/
theorem isInnerInverse_example22Inner : example22A.IsInnerInverse example22Inner := by
  rw [Matrix.isInnerInverse_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [example22A, example22Inner, Matrix.mul_apply, Fin.sum_univ_four]

/-- `example22GD` is a G-Drazin inverse of `example22A`. -/
theorem isGDrazinInverse_example22GD : IsGDrazinInverse example22A example22GD := by
  rw [isGDrazinInverse_iff, Matrix.isInnerInverse_iff, drazinIndex_example22A,
    example22A_pow_three, example22A_sq]
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [example22A, example22GD, example22Drazin, Matrix.mul_apply, Fin.sum_univ_four])

/-- `gdOneInverse example22A example22GD example22Inner` evaluates to `example22GD1`. -/
theorem gdOneInverse_example22_eq :
    gdOneInverse example22A example22GD example22Inner = example22GD1 := by
  rw [gdOneInverse_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [example22A, example22GD, example22Inner, example22GD1, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- The Moore–Penrose pseudoinverse of `example22A` is `example22Pinv`. -/
theorem pinv_example22A : example22A.pinv = example22Pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr
    ⟨?_, ?_, Matrix.IsHermitian.ext fun i j ↦ ?_, Matrix.IsHermitian.ext fun i j ↦ ?_⟩) <;>
    first
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [example22A, example22Pinv, Matrix.mul_apply, Fin.sum_univ_four])
    | (fin_cases i <;> fin_cases j <;>
        simp [example22A, example22Pinv, Matrix.mul_apply, Fin.sum_univ_four])

/-- `example22A.dmpInverse` coincides with `example22Drazin`. -/
theorem dmpInverse_example22A : example22A.dmpInverse = example22Drazin := by
  rw [Matrix.dmpInverse_def, drazinInverse_example22A, pinv_example22A]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example22A, example22Drazin, example22Pinv, Matrix.mul_apply, Fin.sum_univ_four]

/-- `example22A.mpdInverse` coincides with `example22Drazin`. -/
theorem mpdInverse_example22A : example22A.mpdInverse = example22Drazin := by
  rw [Matrix.mpdInverse_def, drazinInverse_example22A, pinv_example22A]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example22A, example22Drazin, example22Pinv, Matrix.mul_apply, Fin.sum_univ_four]

/-- `example22A.coreEPInverse` coincides with `example22Drazin`. -/
theorem coreEPInverse_example22A : example22A.coreEPInverse = example22Drazin := by
  have hDpinv : example22Drazin.pinv = example22Drazin := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr
      ⟨?_, ?_, Matrix.IsHermitian.ext fun i j ↦ ?_, Matrix.IsHermitian.ext fun i j ↦ ?_⟩) <;>
      first
      | (ext i j; fin_cases i <;> fin_cases j <;>
          simp [example22Drazin, Matrix.mul_apply, Fin.sum_univ_four])
      | (fin_cases i <;> fin_cases j <;>
          simp [example22Drazin, Matrix.mul_apply, Fin.sum_univ_four])
  rw [Matrix.coreEPInverse_def, drazinInverse_example22A, drazinIndex_example22A, example22A_sq,
    hDpinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example22Drazin, Matrix.mul_apply, Fin.sum_univ_four]

/-- `example22A.cmpInverse` coincides with `example22Drazin`. -/
theorem cmpInverse_example22A : example22A.cmpInverse = example22Drazin := by
  rw [Matrix.cmpInverse_def, Matrix.corePart_def, drazinInverse_example22A, pinv_example22A]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example22A, example22Drazin, example22Pinv, Matrix.mul_apply, Fin.sum_univ_four]

/-- `example22GD1` is distinct from `example22Pinv`. -/
theorem example22GD1_ne_example22Pinv : example22GD1 ≠ example22Pinv := by
  intro h; have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 2) h
  simp [example22GD1, example22Pinv] at h02

/-- `example22GD1` is distinct from `example22Drazin`. -/
theorem example22GD1_ne_example22Drazin : example22GD1 ≠ example22Drazin := by
  intro h; have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 2) h
  simp [example22GD1, example22Drazin] at h02

end Example22

/-! ### 2. Basic, projector, range, kernel, outer-inverse, algebraic, rank, and `(B, C)` results -/

section Theorem23Basic

variable {n : Type*} [Fintype n]

/-- Right multiplication of `gdOneInverse A G_gd G_in` by `A` equals `G_gd * A`. -/
theorem gdOneInverse_mul {A G_gd G_in : Matrix n n ℂ} (hin : A.IsInnerInverse G_in) :
    gdOneInverse A G_gd G_in * A = G_gd * A := by
  rw [gdOneInverse_def, Matrix.mul_assoc G_gd A G_in, Matrix.mul_assoc, hin.mul_mul_eq_self]

/-- The column space of `gdOneInverse A G_gd G_in` equals `LinearMap.range (G_gd * A).mulVecLin`.
-/
theorem range_gdOneInverse {A G_gd G_in : Matrix n n ℂ} (hin : A.IsInnerInverse G_in) :
    LinearMap.range (gdOneInverse A G_gd G_in).mulVecLin =
      LinearMap.range (G_gd * A).mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [gdOneInverse_def, mulVecLin_mul]
    exact LinearMap.range_comp_le_range G_in.mulVecLin (G_gd * A).mulVecLin
  · conv_lhs => rw [← gdOneInverse_mul hin]
    rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range A.mulVecLin _

end Theorem23Basic

section Theorem23

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For `m ≥ 1` and `G_in ∈ A{1}`, `gdOneInverse A G_gd G_in * A ^ m = G_gd * A ^ m`. -/
theorem gdOneInverse_mul_pow {A G_gd G_in : Matrix n n ℂ} (hin : A.IsInnerInverse G_in)
    {m : ℕ} (hm : 1 ≤ m) : gdOneInverse A G_gd G_in * A ^ m = G_gd * A ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [pow_succ' A k, ← Matrix.mul_assoc, gdOneInverse_mul hin, Matrix.mul_assoc]

/-- Left multiplication of `gdOneInverse A G_gd G_in` by `A` equals `A * G_in`. -/
theorem mul_gdOneInverse {A G_gd G_in : Matrix n n ℂ} (hgd : IsGDrazinInverse A G_gd) :
    A * gdOneInverse A G_gd G_in = A * G_in := by
  rw [gdOneInverse_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgd.mul_mul_eq_self]

/-- Every GD1 inverse `gdOneInverse A G_gd G_in` is a reflexive `{1,2}`-inverse of `A`. -/
theorem isReflexiveInverse_gdOneInverse {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    A.IsReflexiveInverse (gdOneInverse A G_gd G_in) := by
  rw [Matrix.isReflexiveInverse_iff]
  refine ⟨by rw [mul_gdOneInverse hgd, hin.mul_mul_eq_self], ?_⟩
  rw [gdOneInverse_mul hin, gdOneInverse_def, ← Matrix.mul_assoc (G_gd * A),
    Matrix.mul_assoc G_gd A (G_gd * A), ← Matrix.mul_assoc A G_gd A, hgd.mul_mul_eq_self]

/-- The null space of `gdOneInverse A G_gd G_in` equals `LinearMap.ker (A * G_in).mulVecLin`. -/
theorem ker_gdOneInverse {A G_gd G_in : Matrix n n ℂ} (hgd : IsGDrazinInverse A G_gd) :
    LinearMap.ker (gdOneInverse A G_gd G_in).mulVecLin =
      LinearMap.ker (A * G_in).mulVecLin := by
  refine le_antisymm ?_ ?_
  · conv_rhs => rw [← mul_gdOneInverse hgd]
    rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp _ A.mulVecLin
  · rw [gdOneInverse_def, Matrix.mul_assoc G_gd A G_in, mulVecLin_mul G_gd (A * G_in)]
    exact LinearMap.ker_le_ker_comp (A * G_in).mulVecLin G_gd.mulVecLin

/-- For `m ≥ 1` and `G_gd ∈ A{GD}`, `A ^ m * gdOneInverse A G_gd G_in = A ^ m * G_in`. -/
theorem pow_mul_gdOneInverse {A G_gd G_in : Matrix n n ℂ} (hgd : IsGDrazinInverse A G_gd)
    {m : ℕ} (hm : 1 ≤ m) : A ^ m * gdOneInverse A G_gd G_in = A ^ m * G_in := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [pow_succ A k, Matrix.mul_assoc, mul_gdOneInverse hgd, ← Matrix.mul_assoc]

/-- `A * gdOneInverse A G_gd G_in` is the oblique projection onto `range A` along `ker (A * G_in)`.
-/
theorem mul_gdOneInverse_eq_projAlong {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    A * gdOneInverse A G_gd G_in =
      Matrix.projAlong (LinearMap.range A.mulVecLin) (LinearMap.ker (A * G_in).mulVecLin)
        (isCompl_range_ker_mul_of_isInnerInverse hin) :=
  (mul_gdOneInverse hgd).trans (mul_eq_projAlong_of_isInnerInverse hin)

/-- `gdOneInverse A G_gd G_in * A` is the oblique projection onto `range (G_gd * A)` along `ker A`.
-/
theorem gdOneInverse_mul_eq_projAlong {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    gdOneInverse A G_gd G_in * A =
      Matrix.projAlong (LinearMap.range (G_gd * A).mulVecLin) (LinearMap.ker A.mulVecLin)
        (isCompl_range_mul_ker_of_isInnerInverse hgd.isInnerInverse) :=
  (gdOneInverse_mul hin).trans (mul_left_eq_projAlong_of_isInnerInverse hgd.isInnerInverse)

end Theorem23

section Theorems24to28

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unique oblique-projection characterization of `gdOneInverse A G_gd G_in`. -/
theorem eq_gdOneInverse_iff_mul_eq_projAlong_and_range_le {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    X = gdOneInverse A G_gd G_in ↔
      A * X = Matrix.projAlong (LinearMap.range A.mulVecLin) (LinearMap.ker (A * G_in).mulVecLin)
          (isCompl_range_ker_mul_of_isInnerInverse hin) ∧
        LinearMap.range X.mulVecLin ≤ LinearMap.range (G_gd * A).mulVecLin := by
  refine ⟨fun h ↦ ?_, fun ⟨hAX, hrX⟩ ↦ ?_⟩
  · subst h; refine ⟨mul_gdOneInverse_eq_projAlong hgd hin, ?_⟩
    rw [gdOneInverse_def, mulVecLin_mul]
    exact LinearMap.range_comp_le_range G_in.mulVecLin (G_gd * A).mulVecLin
  · rw [← mul_eq_projAlong_of_isInnerInverse hin] at hAX
    have hGX := mul_eq_right_of_mul_self_eq_of_range_le
      hgd.isInnerInverse.isIdempotentElem_mul_right hrX
    calc X = G_gd * (A * X) := by rw [← Matrix.mul_assoc, hGX]
      _ = gdOneInverse A G_gd G_in := by rw [hAX, gdOneInverse_def, Matrix.mul_assoc]

/-- Existence and uniqueness for the oblique-projection system of `gdOneInverse A G_gd G_in`. -/
theorem existsUnique_gdOneInverse_projAlong {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    ∃! X : Matrix n n ℂ,
      A * X = Matrix.projAlong (LinearMap.range A.mulVecLin) (LinearMap.ker (A * G_in).mulVecLin)
          (isCompl_range_ker_mul_of_isInnerInverse hin) ∧
        LinearMap.range X.mulVecLin ≤ LinearMap.range (G_gd * A).mulVecLin :=
  ⟨gdOneInverse A G_gd G_in, (eq_gdOneInverse_iff_mul_eq_projAlong_and_range_le hgd hin).mp rfl,
    fun _ h ↦ (eq_gdOneInverse_iff_mul_eq_projAlong_and_range_le hgd hin).mpr h⟩

/-- Three-way range characterization of `gdOneInverse A G_gd G_in`. -/
theorem tfae_eq_gdOneInverse_range {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    List.TFAE [
      X = gdOneInverse A G_gd G_in,
      A * X = A * G_in ∧ LinearMap.range X.mulVecLin = LinearMap.range (G_gd * A).mulVecLin,
      G_in * A * X = G_in * A * G_in ∧
        LinearMap.range X.mulVecLin = LinearMap.range (G_gd * A).mulVecLin
    ] := by
  tfae_have 1 → 2 := by rintro rfl; exact ⟨mul_gdOneInverse hgd, range_gdOneInverse hin⟩
  tfae_have 2 → 3 := fun ⟨hAX, hr⟩ ↦ ⟨by rw [Matrix.mul_assoc, hAX, ← Matrix.mul_assoc], hr⟩
  tfae_have 3 → 1 := by
    rintro ⟨hGAX, hr⟩
    have hAX : A * X = A * G_in := by
      calc A * X = (A * G_in * A) * X := by rw [hin.mul_mul_eq_self]
        _ = (A * G_in * A) * G_in := by simp only [Matrix.mul_assoc, hGAX]
        _ = A * G_in := by rw [hin.mul_mul_eq_self]
    rw [eq_gdOneInverse_iff_mul_eq_projAlong_and_range_le hgd hin,
      ← mul_eq_projAlong_of_isInnerInverse hin]
    exact ⟨hAX, hr.le⟩
  tfae_finish

/-- Equational and range characterization `X = gdOneInverse A G_gd G_in`. -/
theorem eq_gdOneInverse_iff_mul_eq_and_range_eq {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    X = gdOneInverse A G_gd G_in ↔
      A * X = A * G_in ∧ LinearMap.range X.mulVecLin = LinearMap.range (G_gd * A).mulVecLin :=
  (tfae_eq_gdOneInverse_range hgd hin).out 1 2

/-- Inner-premultiplied equational and range characterization `X = gdOneInverse A G_gd G_in`. -/
theorem eq_gdOneInverse_iff_inner_mul_eq_and_range_eq {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    X = gdOneInverse A G_gd G_in ↔
      G_in * A * X = G_in * A * G_in ∧
        LinearMap.range X.mulVecLin = LinearMap.range (G_gd * A).mulVecLin :=
  (tfae_eq_gdOneInverse_range hgd hin).out 1 3

/-- Three-way kernel characterization of `gdOneInverse A G_gd G_in`. -/
theorem tfae_eq_gdOneInverse_ker {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    List.TFAE [
      X = gdOneInverse A G_gd G_in,
      X * A = G_gd * A ∧ LinearMap.ker X.mulVecLin = LinearMap.ker (A * G_in).mulVecLin,
      X * A * G_gd = G_gd * A * G_gd ∧
        LinearMap.ker X.mulVecLin = LinearMap.ker (A * G_in).mulVecLin
    ] := by
  tfae_have 1 → 2 := by rintro rfl; exact ⟨gdOneInverse_mul hin, ker_gdOneInverse hgd⟩
  tfae_have 2 → 3 := fun ⟨hXA, hk⟩ ↦ ⟨by rw [hXA], hk⟩
  tfae_have 3 → 1 := by
    rintro ⟨hXAG, hk⟩
    have hXA : X * A = G_gd * A := by
      calc X * A = X * (A * G_gd * A) := by rw [hgd.mul_mul_eq_self]
        _ = G_gd * (A * G_gd * A) := by
            rw [← Matrix.mul_assoc X (A * G_gd) A, ← Matrix.mul_assoc X A G_gd, hXAG]
            simp only [Matrix.mul_assoc]
        _ = G_gd * A := by rw [hgd.mul_mul_eq_self]
    have hXAGin := mul_eq_left_of_mul_self_eq_of_ker_le hin.isIdempotentElem_mul_left hk.symm.le
    calc X = X * (A * G_in) := hXAGin.symm
      _ = gdOneInverse A G_gd G_in := by rw [← Matrix.mul_assoc, hXA, gdOneInverse_def]
  tfae_finish

/-- Equational and kernel characterization `X = gdOneInverse A G_gd G_in`. -/
theorem eq_gdOneInverse_iff_mul_self_eq_and_ker_eq {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    X = gdOneInverse A G_gd G_in ↔
      X * A = G_gd * A ∧ LinearMap.ker X.mulVecLin = LinearMap.ker (A * G_in).mulVecLin :=
  (tfae_eq_gdOneInverse_ker hgd hin).out 1 2

/-- G-Drazin-postmultiplied equational and kernel characterization. -/
theorem eq_gdOneInverse_iff_mul_self_gd_eq_and_ker_eq {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    X = gdOneInverse A G_gd G_in ↔
      X * A * G_gd = G_gd * A * G_gd ∧
        LinearMap.ker X.mulVecLin = LinearMap.ker (A * G_in).mulVecLin :=
  (tfae_eq_gdOneInverse_ker hgd hin).out 1 3

/-- `gdOneInverse A G_gd G_in` is the outer `{2}`-inverse with range `range (G_gd * A)` and kernel
`ker (A * G_in)`. -/
theorem isOuterInverseWith_gdOneInverse {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    A.IsOuterInverseWith (LinearMap.range (G_gd * A).mulVecLin)
      (LinearMap.ker (A * G_in).mulVecLin) (gdOneInverse A G_gd G_in) :=
  Matrix.isOuterInverseWith_iff.mpr
    ⟨(isReflexiveInverse_gdOneInverse hgd hin).isOuterInverse,
      range_gdOneInverse hin, ker_gdOneInverse hgd⟩

/-- Outer-inverse characterization of `gdOneInverse A G_gd G_in`. -/
theorem tfae_eq_gdOneInverse_outer {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    List.TFAE [
      X = gdOneInverse A G_gd G_in,
      X * A * X = X ∧ LinearMap.range X.mulVecLin = LinearMap.range (G_gd * A).mulVecLin ∧
        LinearMap.ker X.mulVecLin = LinearMap.ker (A * G_in).mulVecLin,
      X * A * X = X ∧ X * A = G_gd * A ∧ A * X = A * G_in
    ] := by
  tfae_have 1 → 2 := by
    rintro rfl; exact Matrix.isOuterInverseWith_iff.mp (isOuterInverseWith_gdOneInverse hgd hin)
  tfae_have 2 → 3 := by
    rintro ⟨hXAX, hr, hk⟩
    have hAGX : (A * G_in) * (1 - A * X) = 0 := by
      ext i j
      have hv : (A * G_in).mulVecLin ((1 - A * X) *ᵥ Pi.single j 1) = 0 := by
        rw [← LinearMap.mem_ker, ← hk, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec,
          Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hXAX, sub_self, zero_mulVec]
      have h0 : ((A * G_in) *ᵥ (1 - A * X).col j) i = 0 := by
        simpa only [mulVecLin_apply, mulVec_single_one, Pi.zero_apply] using congrFun hv i
      exact h0
    have hAX : A * X = A * G_in := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc,
        hin.mul_mul_eq_self] at hAGX
      exact hAGX.symm
    have hGX := mul_eq_right_of_mul_self_eq_of_range_le
      hgd.isInnerInverse.isIdempotentElem_mul_right hr.le
    have hXA : X * A = G_gd * A := by
      calc X * A = (G_gd * A * X) * A := by rw [hGX]
        _ = G_gd * (A * G_in) * A := by simp only [Matrix.mul_assoc, hAX]
        _ = G_gd * A := by rw [Matrix.mul_assoc, hin.mul_mul_eq_self]
    exact ⟨hXAX, hXA, hAX⟩
  tfae_have 3 → 1 := fun ⟨hXAX, hXA, hAX⟩ ↦ by
    calc X = (X * A) * X := hXAX.symm
      _ = gdOneInverse A G_gd G_in := by
          rw [hXA, Matrix.mul_assoc, hAX, ← Matrix.mul_assoc, gdOneInverse_def]
  tfae_finish

/-- Equivalence between `X = gdOneInverse A G_gd G_in` and `IsOuterInverseWith`. -/
theorem eq_gdOneInverse_iff_outer_range_ker {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    X = gdOneInverse A G_gd G_in ↔
      X * A * X = X ∧ LinearMap.range X.mulVecLin = LinearMap.range (G_gd * A).mulVecLin ∧
        LinearMap.ker X.mulVecLin = LinearMap.ker (A * G_in).mulVecLin :=
  (tfae_eq_gdOneInverse_outer hgd hin).out 1 2

/-- Three-equation outer-inverse characterization of `gdOneInverse A G_gd G_in`. -/
theorem eq_gdOneInverse_iff_outer_mul_self_eq_mul_eq {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    X = gdOneInverse A G_gd G_in ↔ X * A * X = X ∧ X * A = G_gd * A ∧ A * X = A * G_in :=
  (tfae_eq_gdOneInverse_outer hgd hin).out 1 3

/-- Four-way algebraic characterization of `gdOneInverse A G_gd G_in`. -/
theorem tfae_eq_gdOneInverse_algebraic {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    List.TFAE [
      X = gdOneInverse A G_gd G_in,
      X * A * X = X ∧ X * A = G_gd * A ∧ A * X = A * G_in ∧ A * X * A = A,
      X * A * X = X ∧ X * A = G_gd * A ∧ A * X = A * G_in,
      G_gd * A * X = X ∧ X * A = G_gd * A ∧ A * X = A * G_in ∧ X * A * G_in = X
    ] := by
  tfae_have 1 → 2 := by
    rintro rfl; have href := isReflexiveInverse_gdOneInverse hgd hin
    exact ⟨href.isOuterInverse, gdOneInverse_mul hin, mul_gdOneInverse hgd, href.isInnerInverse⟩
  tfae_have 2 → 3 := fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩
  tfae_have 3 → 4 := fun ⟨hXAX, hXA, hAX⟩ ↦
    ⟨by rw [← hXA, hXAX], hXA, hAX, by rw [Matrix.mul_assoc, ← hAX, ← Matrix.mul_assoc, hXAX]⟩
  tfae_have 4 → 1 := fun ⟨hGAX, _, hAX, _⟩ ↦ by
    calc X = G_gd * (A * X) := by rw [← Matrix.mul_assoc, hGAX]
      _ = gdOneInverse A G_gd G_in := by rw [hAX, gdOneInverse_def, Matrix.mul_assoc]
  tfae_finish

end Theorems24to28

section Theorems29and210

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `1 - A * gdOneInverse A G_gd G_in` is idempotent. -/
theorem isIdempotentElem_one_sub_mul_gdOneInverse {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    IsIdempotentElem (1 - A * gdOneInverse A G_gd G_in) := by
  rw [mul_gdOneInverse hgd]; exact IsIdempotentElem.one_sub hin.isIdempotentElem_mul_left

/-- `1 - gdOneInverse A G_gd G_in * A` is idempotent. -/
theorem isIdempotentElem_one_sub_gdOneInverse_mul {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    IsIdempotentElem (1 - gdOneInverse A G_gd G_in * A) := by
  rw [gdOneInverse_mul hin]
  exact IsIdempotentElem.one_sub hgd.isInnerInverse.isIdempotentElem_mul_right

/-- Index-power right annihilation `A ^ drazinIndex A * G_in * (1 - A * X) = 0`. -/
theorem pow_drazinIndex_mul_inner_mul_one_sub_mul_gdOneInverse {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    A ^ drazinIndex A * G_in * (1 - A * gdOneInverse A G_gd G_in) = 0 := by
  rw [mul_gdOneInverse hgd]
  rcases eq_or_ne (drazinIndex A) 0 with hk0 | hkne
  · have hu := Matrix.drazinIndex_eq_zero_iff_isUnit.mp hk0
    rw [(Matrix.isInnerInverse_iff_eq_inv hu).mp hin,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hu), sub_self, Matrix.mul_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    rw [hm, pow_succ, Matrix.mul_assoc (A ^ m) A G_in, Matrix.mul_assoc (A ^ m),
      Matrix.mul_sub, Matrix.mul_one, hin.isIdempotentElem_mul_left, sub_self, Matrix.mul_zero]

/-- Index-power left annihilation `(1 - A * gdOneInverse A G_gd G_in) * A ^ drazinIndex A = 0`. -/
theorem one_sub_mul_gdOneInverse_mul_pow_drazinIndex {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    (1 - A * gdOneInverse A G_gd G_in) * A ^ drazinIndex A = 0 := by
  rw [mul_gdOneInverse hgd]
  rcases eq_or_ne (drazinIndex A) 0 with hk0 | hkne
  · have hu := Matrix.drazinIndex_eq_zero_iff_isUnit.mp hk0
    rw [(Matrix.isInnerInverse_iff_eq_inv hu).mp hin,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hu), sub_self, Matrix.zero_mul]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    rw [hm, pow_succ', ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hin.mul_mul_eq_self,
      sub_self, Matrix.zero_mul]

/-- Index-power left annihilation `(1 - X * A) * A ^ drazinIndex A * G_in = 0`. -/
theorem one_sub_gdOneInverse_mul_mul_pow_drazinIndex_mul_inner {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    (1 - gdOneInverse A G_gd G_in * A) * A ^ drazinIndex A * G_in = 0 := by
  rw [gdOneInverse_mul hin, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc G_gd A,
    ← pow_succ', hgd.mul_pow_succ_drazinIndex, sub_self, Matrix.zero_mul]

/-- Index-power right annihilation `A ^ drazinIndex A * (1 - gdOneInverse A G_gd G_in * A) = 0`. -/
theorem pow_drazinIndex_mul_one_sub_gdOneInverse_mul {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    A ^ drazinIndex A * (1 - gdOneInverse A G_gd G_in * A) = 0 := by
  rw [gdOneInverse_mul hin]
  rcases eq_or_ne (drazinIndex A) 0 with hk0 | hkne
  · have hu := Matrix.drazinIndex_eq_zero_iff_isUnit.mp hk0
    rw [(Matrix.isInnerInverse_iff_eq_inv hu).mp hgd.isInnerInverse,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hu), sub_self, Matrix.mul_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    rw [hm, pow_succ, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (A ^ m) A (G_gd * A),
      ← Matrix.mul_assoc A G_gd A, hgd.mul_mul_eq_self, sub_self]

/-- Block rank identity `(fromBlocks A (A * X) (X * A) X).rank = A.rank` for
`X = gdOneInverse A G_gd G_in`. -/
theorem rank_fromBlocks_mul_gdOneInverse {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    let X := gdOneInverse A G_gd G_in
    (Matrix.fromBlocks A (A * X) (X * A) X).rank = A.rank := by
  intro X; have href := isReflexiveInverse_gdOneInverse hgd hin
  have hL : (X * A) * X * A = X * A := by rw [href.isOuterInverse.mul_mul_eq_right]
  have hR : A * X * (A * X) = A * X := by
    rw [← Matrix.mul_assoc (A * X) A X, href.isInnerInverse.mul_mul_eq_self]
  have hschur : X - (X * A) * X * (A * X) = 0 := by
    rw [href.isOuterInverse.mul_mul_eq_right, ← Matrix.mul_assoc X A X,
      href.isOuterInverse.mul_mul_eq_right, sub_self]
  rw [Matrix.rank_fromBlocks_of_mul_eq X hL hR, hschur, Matrix.rank_zero, add_zero]

/-- Block rank equation `(Matrix.fromBlocks A (1 - M) (1 - N) X).rank = A.rank` for
`M = 1 - A * X`, `N = 1 - X * A`, and `X = gdOneInverse A G_gd G_in`. -/
theorem rank_fromBlocks_gdOneInverse {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    let X := gdOneInverse A G_gd G_in; let M := 1 - A * X; let N := 1 - X * A
    (Matrix.fromBlocks A (1 - M) (1 - N) X).rank = A.rank := by
  intro X M N
  rw [show 1 - M = A * X from sub_sub_cancel 1 _, show 1 - N = X * A from sub_sub_cancel 1 _]
  exact rank_fromBlocks_mul_gdOneInverse hgd hin

/-- Existence of idempotents `M, N` and `X` solving the index-power annihilation equations and
block rank equation for a fixed inner `{1}`-inverse `G_in`. -/
theorem exists_idempotent_and_rank_fromBlocks_eq_of_isInnerInverse {A G_in : Matrix n n ℂ}
    (hin : A.IsInnerInverse G_in) :
    ∃ M N X : Matrix n n ℂ,
      M * M = M ∧ N * N = N ∧ A ^ drazinIndex A * G_in * M = 0 ∧
        M * A ^ drazinIndex A = 0 ∧ N * A ^ drazinIndex A * G_in = 0 ∧
        A ^ drazinIndex A * N = 0 ∧ (Matrix.fromBlocks A (1 - M) (1 - N) X).rank = A.rank := by
  obtain ⟨G_gd, hgd⟩ := exists_isGDrazinInverse A
  let X := gdOneInverse A G_gd G_in
  exact ⟨1 - A * X, 1 - X * A, X, (isIdempotentElem_one_sub_mul_gdOneInverse hgd hin).eq,
    (isIdempotentElem_one_sub_gdOneInverse_mul hgd hin).eq,
    pow_drazinIndex_mul_inner_mul_one_sub_mul_gdOneInverse hgd hin,
    one_sub_mul_gdOneInverse_mul_pow_drazinIndex hgd hin,
    one_sub_gdOneInverse_mul_mul_pow_drazinIndex_mul_inner hgd hin,
    pow_drazinIndex_mul_one_sub_gdOneInverse_mul hgd hin, rank_fromBlocks_gdOneInverse hgd hin⟩

/-- `gdOneInverse A G_gd G_in` is the `(G_gd * A, A * G_in)`-inverse of `A`. -/
theorem isBCInverse_gdOneInverse {A G_gd G_in : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in) :
    IsBCInverse A (G_gd * A) (A * G_in) (gdOneInverse A G_gd G_in) := by
  rw [isBCInverse_iff]
  refine ⟨?_, ?_, le_of_eq (ker_gdOneInverse hgd).symm, le_of_eq (range_gdOneInverse hin)⟩
  · rw [gdOneInverse_mul hin, Matrix.mul_assoc G_gd A (G_gd * A), ← Matrix.mul_assoc A G_gd A,
      hgd.mul_mul_eq_self]
  · rw [Matrix.mul_assoc (A * G_in), mul_gdOneInverse hgd, ← Matrix.mul_assoc,
      hin.mul_mul_eq_self]

/-- Any `(G_gd * A, A * G_in)`-inverse of `A` equals `gdOneInverse A G_gd G_in`. -/
theorem eq_gdOneInverse_of_isBCInverse {A G_gd G_in X : Matrix n n ℂ}
    (hgd : IsGDrazinInverse A G_gd) (hin : A.IsInnerInverse G_in)
    (hbc : IsBCInverse A (G_gd * A) (A * G_in) X) : X = gdOneInverse A G_gd G_in :=
  hbc.unique (isBCInverse_gdOneInverse hgd hin)

end Theorems29and210

/-! ### 3. The binary relation `≤^{GD1}` and right sharp partial order equivalence -/

section BinaryRelation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Binary relation $A \leq^{\mathrm{GD}1} B$: there exists `X ∈ A{GD1}` with `A * X = B * X` and
`X * A = X * B`. -/
def IsGDOneLe (A B : Matrix n n ℂ) : Prop :=
  ∃ X, IsGDOneInverse A X ∧ A * X = B * X ∧ X * A = X * B

/-- Definitional unfolding of `IsGDOneLe`. -/
theorem isGDOneLe_def (A B : Matrix n n ℂ) :
    IsGDOneLe A B ↔ ∃ X, IsGDOneInverse A X ∧ A * X = B * X ∧ X * A = X * B := Iff.rfl

@[simp, grind =]
theorem isGDOneLe_iff {A B : Matrix n n ℂ} :
    IsGDOneLe A B ↔ ∃ X, IsGDOneInverse A X ∧ A * X = B * X ∧ X * A = X * B := Iff.rfl

/-- Reflexivity of `IsGDOneLe`. -/
theorem isGDOneLe_refl (A : Matrix n n ℂ) : IsGDOneLe A A := by
  obtain ⟨G_gd, hgd⟩ := exists_isGDrazinInverse A
  exact ⟨gdOneInverse A G_gd A.pinv,
    isGDOneInverse_gdOneInverse hgd (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse, rfl, rfl⟩

/-- `IsGDOneLe A B` implies `IsDOneLe A B` ($A \leq^{\mathrm{GD}1} B \Rightarrow A \leq^{D,-} B$).
-/
theorem isDOneLe_of_isGDOneLe {A B : Matrix n n ℂ} (h : IsGDOneLe A B) : IsDOneLe A B := by
  obtain ⟨_, ⟨G_gd, G_in, hgd, hin, rfl⟩, hAX, hXA⟩ := h
  refine ⟨dOneInverse A G_in, isDOneInverse_dOneInverse hin, ?_, ?_⟩
  · calc dOneInverse A G_in * A = drazinInverse A * A := dOneInverse_mul_of_isInnerInverse hin
      _ = (drazinInverse A * A * G_gd) * (A * G_in * A) := by
          rw [hgd.drazinInverse_mul_mul, hin.mul_mul_eq_self]
      _ = (drazinInverse A * A * G_gd) * A * G_in * B := by
          have h1 : drazinInverse A * A * (gdOneInverse A G_gd G_in * A) =
              drazinInverse A * A * (gdOneInverse A G_gd G_in * B) := by rw [hXA]
          simpa only [gdOneInverse_def, Matrix.mul_assoc] using h1
      _ = dOneInverse A G_in * B := by rw [hgd.drazinInverse_mul_mul, dOneInverse_def]
  · calc A * dOneInverse A G_in
        = (A * gdOneInverse A G_gd G_in) * (A * dOneInverse A G_in) := by
          rw [mul_gdOneInverse hgd, ← Matrix.mul_assoc, hin.mul_mul_eq_self]
      _ = B * ((gdOneInverse A G_gd G_in * A) * dOneInverse A G_in) := by
          rw [hAX, Matrix.mul_assoc B, ← Matrix.mul_assoc (gdOneInverse A G_gd G_in)]
      _ = B * ((G_gd * A * drazinInverse A) * A * G_in) := by
          rw [gdOneInverse_mul hin, dOneInverse_def]; simp only [Matrix.mul_assoc]
      _ = B * dOneInverse A G_in := by rw [hgd.mul_mul_drazinInverse, dOneInverse_def]

/-- When `drazinIndex A ≤ 1`, `IsGDOneLe A B` implies `IsRightSharpLe A B`. -/
theorem isRightSharpLe_of_isGDOneLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (h : IsGDOneLe A B) : IsRightSharpLe A B :=
  isRightSharpLe_of_isDOneLe hA (isDOneLe_of_isGDOneLe h)

/-- When `drazinIndex A ≤ 1`, `IsRightSharpLe A B ↔ IsGDOneLe A B`. -/
theorem isRightSharpLe_iff_isGDOneLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1) :
    IsRightSharpLe A B ↔ IsGDOneLe A B := by
  refine ⟨fun h ↦ ?_, isRightSharpLe_of_isGDOneLe hA⟩
  obtain ⟨G_in, hin, _, hGinA⟩ := exists_isInnerInverse_of_isRightSharpLe hA h
  obtain ⟨G_gd, hgd⟩ := exists_isGDrazinInverse A
  have hcomm := hgd.commute_of_drazinIndex_le_one hA
  refine ⟨gdOneInverse A G_gd G_in, isGDOneInverse_gdOneInverse hgd hin, ?_, ?_⟩
  · calc A * gdOneInverse A G_gd G_in = A * G_in := mul_gdOneInverse hgd
      _ = (A * G_gd * A) * G_in := by rw [hgd.mul_mul_eq_self]
      _ = B * (A * G_gd) * G_in := by
          rw [Matrix.mul_assoc A G_gd A, ← hcomm, ← Matrix.mul_assoc A A G_gd, ← sq, h.1,
            Matrix.mul_assoc B A G_gd]
      _ = B * gdOneInverse A G_gd G_in := by
          rw [hcomm, gdOneInverse_def]; simp only [Matrix.mul_assoc]
  · calc gdOneInverse A G_gd G_in * A = G_gd * A * (G_in * A) := by
          rw [gdOneInverse_mul hin, ← Matrix.mul_assoc (G_gd * A) G_in A,
            Matrix.mul_assoc G_gd A G_in, Matrix.mul_assoc G_gd (A * G_in) A,
            hin.mul_mul_eq_self]
      _ = gdOneInverse A G_gd G_in * B := by
          rw [hGinA, gdOneInverse_def, Matrix.mul_assoc (G_gd * A) G_in B]

/-- Antisymmetry of `IsGDOneLe` when `drazinIndex A ≤ 1`. -/
theorem isGDOneLe_antisymm {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (hAB : IsGDOneLe A B) (hBA : IsGDOneLe B A) : A = B := by
  have hsq : A ^ 2 = B * A := (isRightSharpLe_of_isGDOneLe hA hAB).1
  obtain ⟨_, ⟨G_gd, G_in, hgdB, hinB, rfl⟩, hBY_AY, hYB_YA⟩ := hBA
  let Y := gdOneInverse B G_gd G_in
  have hBfac : B = A * Y * A := by
    calc B = (B * Y) * B := (isReflexiveInverse_gdOneInverse hgdB hinB).isInnerInverse.symm
      _ = A * (Y * B) := by rw [hBY_AY, Matrix.mul_assoc]
      _ = A * Y * A := by rw [hYB_YA, Matrix.mul_assoc]
  have hABA := (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hA).mul_drazinInverse_mul
  have hmv : ∀ x : n → ℂ, B *ᵥ x = A *ᵥ x := fun x ↦ by
    have hsplit : x = (A * drazinInverse A) *ᵥ x + (x - (A * drazinInverse A) *ᵥ x) := by abel
    have hu : B *ᵥ ((A * drazinInverse A) *ᵥ x) = A *ᵥ ((A * drazinInverse A) *ᵥ x) := by
      rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc B, ← hsq, sq, Matrix.mul_assoc]
    have hAker : A *ᵥ (x - (A * drazinInverse A) *ᵥ x) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, Matrix.mul_drazinInverse_comm,
        ← Matrix.mul_assoc A (drazinInverse A) A, hABA, sub_self]
    have hw : B *ᵥ (x - (A * drazinInverse A) *ᵥ x) = 0 := by
      rw [hBfac, ← mulVec_mulVec, hAker, mulVec_zero]
    conv_lhs => rw [hsplit, mulVec_add, hu, hw, add_zero]
    conv_rhs => rw [hsplit, mulVec_add, hAker, add_zero]
  classical
  ext i j
  simpa only [mulVec_single_one, col_apply] using (congrFun (hmv (Pi.single j 1)) i).symm

/-- Transitivity of `IsGDOneLe` when `drazinIndex A ≤ 1`. -/
theorem isGDOneLe_trans {A B C : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (hAB : IsGDOneLe A B) (hBC : IsGDOneLe B C) : IsGDOneLe A C := by
  obtain ⟨hsqAB, hkerAB⟩ :=
    isRightSharpLe_iff_sq_eq_and_ker_le.mp (isRightSharpLe_of_isGDOneLe hA hAB)
  obtain ⟨_, ⟨G_gd, G_in, hgdB, hinB, rfl⟩, hBY_CY, hYB_YC⟩ := hBC
  let Y := gdOneInverse B G_gd G_in
  have hBfac : B = (B * Y) * C := by
    rw [Matrix.mul_assoc, ← hYB_YC, ← Matrix.mul_assoc,
      (isReflexiveInverse_gdOneInverse hgdB hinB).isInnerInverse]
  have hkerBC : LinearMap.ker C.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rw [hBfac, mulVecLin_mul]; exact LinearMap.ker_le_ker_comp C.mulVecLin (B * Y).mulVecLin
  have hpow : ∀ m : ℕ, B ^ m * A = A ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ B m, Matrix.mul_assoc (B ^ m) B A, ← hsqAB, sq,
        ← Matrix.mul_assoc (B ^ m) A A, ih, ← pow_succ A (m + 1)]
  have hABA := (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hA).mul_drazinInverse_mul
  have hAdraz : ∀ m : ℕ, A ^ (m + 1) * drazinInverse A ^ m = A := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc A ^ (m + 2) * drazinInverse A ^ (m + 1)
          = A ^ m * (A * (A * drazinInverse A)) * drazinInverse A ^ m := by
              rw [pow_succ A (m + 1), pow_succ A m, pow_succ' (drazinInverse A) m]
              simp only [Matrix.mul_assoc]
        _ = A := by
            rw [Matrix.mul_drazinInverse_comm, ← Matrix.mul_assoc A (drazinInverse A) A, hABA,
              ← pow_succ A m, ih]
  let k : ℕ := drazinIndex B
  have hA_eq : A = B ^ k * A * drazinInverse A ^ k := by rw [hpow k, hAdraz k]
  have hCBk : C * B ^ k = B * B ^ k := by
    have hYBk : Y * B ^ (k + 1) = B ^ k := by
      rw [gdOneInverse_mul_pow hinB (Nat.succ_pos k), hgdB.mul_pow_succ_drazinIndex]
    calc C * B ^ k = (C * Y) * B ^ (k + 1) := by rw [Matrix.mul_assoc, hYBk]
      _ = B * B ^ k := by dsimp only [Y]; rw [← hBY_CY, Matrix.mul_assoc, hYBk]
  have hCA : A ^ 2 = C * A := by
    symm
    calc C * A = C * (B ^ k * A * drazinInverse A ^ k) := by
          conv_lhs => rw [hA_eq]
      _ = (C * B ^ k) * A * drazinInverse A ^ k := by simp only [Matrix.mul_assoc]
      _ = B * A := by rw [hCBk]; simp only [Matrix.mul_assoc, ← hA_eq]
      _ = A ^ 2 := hsqAB.symm
  exact (isRightSharpLe_iff_isGDOneLe hA).mp
    (isRightSharpLe_iff_sq_eq_and_ker_le.mpr ⟨hCA, hkerBC.trans hkerAB⟩)

/-- Five-way idempotent and subspace characterization of `IsGDOneLe A B`. -/
theorem tfae_isGDOneLe {A B : Matrix n n ℂ} :
    List.TFAE [
      IsGDOneLe A B,
      ∃ G_gd G_in, IsGDrazinInverse A G_gd ∧ A.IsInnerInverse G_in ∧
        A = A * G_in * B ∧ A = B * G_gd * A,
      ∃ X, IsGDOneInverse A X ∧ A = A * X * B ∧ A = B * X * A,
      ∃ P Q G_gd G_in : Matrix n n ℂ, P * P = P ∧ Q * Q = Q ∧
        IsGDrazinInverse A G_gd ∧ A.IsInnerInverse G_in ∧
        LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin ∧
        LinearMap.ker P.mulVecLin = LinearMap.ker (A * G_in).mulVecLin ∧
        LinearMap.range Q.mulVecLin = LinearMap.range (G_gd * A).mulVecLin ∧
        LinearMap.ker Q.mulVecLin = LinearMap.ker A.mulVecLin ∧ A = P * B ∧ A = B * Q,
      ∃ P Q X : Matrix n n ℂ, P * P = P ∧ Q * Q = Q ∧ IsGDOneInverse A X ∧
        LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin ∧
        LinearMap.ker P.mulVecLin = LinearMap.ker X.mulVecLin ∧
        LinearMap.range Q.mulVecLin = LinearMap.range X.mulVecLin ∧
        LinearMap.ker Q.mulVecLin = LinearMap.ker A.mulVecLin ∧ A = P * B ∧ A = B * Q
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨_, ⟨G_gd, G_in, hgd, hin, rfl⟩, hAX, hXA⟩
    refine ⟨G_gd, G_in, hgd, hin, ?_, ?_⟩
    · calc A = A * (gdOneInverse A G_gd G_in * A) := by
            rw [gdOneInverse_mul hin, ← Matrix.mul_assoc, hgd.mul_mul_eq_self]
        _ = A * G_in * B := by
            rw [hXA, gdOneInverse_def, ← Matrix.mul_assoc A (G_gd * A * G_in) B,
              ← Matrix.mul_assoc A (G_gd * A) G_in, ← Matrix.mul_assoc A G_gd A,
              hgd.mul_mul_eq_self]
    · calc A = (A * gdOneInverse A G_gd G_in) * A := by
            rw [mul_gdOneInverse hgd, hin.mul_mul_eq_self]
        _ = B * G_gd * A := by
            rw [hAX, Matrix.mul_assoc B (gdOneInverse A G_gd G_in) A, gdOneInverse_mul hin,
              ← Matrix.mul_assoc B G_gd A]
  tfae_have 2 → 3 := fun ⟨G_gd, G_in, hgd, hin, h1, h2⟩ ↦
    ⟨gdOneInverse A G_gd G_in, isGDOneInverse_gdOneInverse hgd hin,
      by rw [mul_gdOneInverse hgd, ← h1],
      by rw [Matrix.mul_assoc B (gdOneInverse A G_gd G_in) A, gdOneInverse_mul hin,
        ← Matrix.mul_assoc B G_gd A, ← h2]⟩
  tfae_have 3 → 1 := by
    rintro ⟨_, ⟨G_gd, G_in, hgd, hin, rfl⟩, hAXB, hBXA⟩
    have hXAX := (isReflexiveInverse_gdOneInverse hgd hin).isOuterInverse
    refine ⟨gdOneInverse A G_gd G_in, isGDOneInverse_gdOneInverse hgd hin, ?_, ?_⟩
    · conv_rhs =>
        rw [← hXAX, ← Matrix.mul_assoc B (_ * A) _, ← Matrix.mul_assoc B _ A, ← hBXA]
    · conv_rhs =>
        rw [← hXAX, Matrix.mul_assoc (_ * A) _ B, Matrix.mul_assoc _ A (_ * B),
          ← Matrix.mul_assoc A _ B, ← hAXB]
  tfae_have 1 → 4 := by
    rintro ⟨_, ⟨G_gd, G_in, hgd, hin, rfl⟩, hAX, hXA⟩
    let X := gdOneInverse A G_gd G_in
    refine ⟨A * X, X * A, G_gd, G_in,
      by rw [mul_gdOneInverse hgd]; exact hin.isIdempotentElem_mul_left,
      by rw [gdOneInverse_mul hin]; exact hgd.isInnerInverse.isIdempotentElem_mul_right,
      hgd, hin, by rw [mul_gdOneInverse hgd]; exact range_mul_of_isInnerInverse hin,
      by rw [mul_gdOneInverse hgd], by rw [gdOneInverse_mul hin],
      by rw [gdOneInverse_mul hin]; exact ker_mul_of_isInnerInverse hgd.isInnerInverse,
      by rw [Matrix.mul_assoc A X B, ← hXA, ← Matrix.mul_assoc A X A, mul_gdOneInverse hgd,
        hin.mul_mul_eq_self],
      by rw [← Matrix.mul_assoc B X A, ← hAX, mul_gdOneInverse hgd, hin.mul_mul_eq_self]⟩
  tfae_have 4 → 5 :=
    fun ⟨P, Q, G_gd, G_in, hP, hQ, hgd, hin, hrP, hkP, hrQ, hkQ, hPB, hBQ⟩ ↦
      ⟨P, Q, gdOneInverse A G_gd G_in, hP, hQ, isGDOneInverse_gdOneInverse hgd hin,
        hrP, hkP.trans (ker_gdOneInverse hgd).symm, hrQ.trans (range_gdOneInverse hin).symm, hkQ,
        hPB, hBQ⟩
  tfae_have 5 → 1 := by
    rintro ⟨P, Q, _, hP, hQ, ⟨G_gd, G_in, hgd, hin, rfl⟩, hrP, hkP, hrQ, hkQ, hPB, hBQ⟩
    have hPX : P = A * gdOneInverse A G_gd G_in := by
      rw [mul_gdOneInverse_eq_projAlong hgd hin]
      exact (Matrix.eq_projAlong_iff (isCompl_range_ker_mul_of_isInnerInverse hin)).mp
        ⟨hP, hrP, hkP.trans (ker_gdOneInverse hgd)⟩
    have hQX : Q = gdOneInverse A G_gd G_in * A := by
      rw [gdOneInverse_mul_eq_projAlong hgd hin]
      exact (Matrix.eq_projAlong_iff
        (isCompl_range_mul_ker_of_isInnerInverse hgd.isInnerInverse)).mp
        ⟨hQ, hrQ.trans (range_gdOneInverse hin), hkQ⟩
    have hXAX := (isReflexiveInverse_gdOneInverse hgd hin).isOuterInverse
    refine ⟨gdOneInverse A G_gd G_in, isGDOneInverse_gdOneInverse hgd hin, ?_, ?_⟩
    · conv_rhs => rw [← hXAX, ← Matrix.mul_assoc B (_ * A) _, ← hQX, ← hBQ]
    · conv_rhs =>
        rw [← hXAX, Matrix.mul_assoc (_ * A) _ B, Matrix.mul_assoc _ A (_ * B),
          ← Matrix.mul_assoc A _ B, ← hPX, ← hPB]
  tfae_finish

end BinaryRelation

section GD1PartialOrder

/-- The **GD1 partial order** on `GroupMatrix n`, coinciding with `rightSharpPartialOrder n`. -/
@[instance_reducible] def gdOnePartialOrder (n : Type*) [Fintype n] [DecidableEq n] :
    PartialOrder (GroupMatrix n) where
  le A B := IsGDOneLe A.1 B.1
  lt A B := IsGDOneLe A.1 B.1 ∧ ¬ IsGDOneLe B.1 A.1
  le_refl A := by exact isGDOneLe_refl A.1
  le_trans A B C hAB hBC := by exact isGDOneLe_trans A.2 hAB hBC
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm A B hAB hBA := by exact Subtype.ext (isGDOneLe_antisymm A.2 hAB hBA)

/-- Definitional unfolding of `(gdOnePartialOrder n).le`. -/
theorem gdOnePartialOrder_le_def {n : Type*} [Fintype n] [DecidableEq n] (A B : GroupMatrix n) :
    (gdOnePartialOrder n).le A B ↔ IsGDOneLe A.1 B.1 := Iff.rfl

@[simp, grind =]
theorem gdOnePartialOrder_le_iff {n : Type*} [Fintype n] [DecidableEq n] {A B : GroupMatrix n} :
    (gdOnePartialOrder n).le A B ↔ IsGDOneLe A.1 B.1 := Iff.rfl

/-- `gdOnePartialOrder n` equals `rightSharpPartialOrder n` on `GroupMatrix n`. -/
theorem gdOnePartialOrder_eq_rightSharpPartialOrder (n : Type*) [Fintype n] [DecidableEq n] :
    gdOnePartialOrder n = rightSharpPartialOrder n := by
  ext A B; exact (isRightSharpLe_iff_isGDOneLe A.2).symm

end GD1PartialOrder

end Papers.arxiv_2402_09699
