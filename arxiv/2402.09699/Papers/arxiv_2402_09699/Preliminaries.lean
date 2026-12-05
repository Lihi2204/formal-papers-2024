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

public import PaperLib.LinearAlgebra.Matrix.CoreEP.CompositeInverses
public import Mathlib.Analysis.Complex.Basic

/-!
# Preliminaries on Composite Generalized Inverses, G-Drazin Inverses, and Sharp Partial Orders

This module formalizes the introductory background and preliminary results of Maharana, Sahoo, and
Thome (`arXiv:2402.09699v1`) for complex matrices under standard Lean axioms:

1. **Composite generalized inverses (`1MP`, `MP1`, `2MP`, `MP2`, `C2MP`, `DMP`, `MPD`, `1D`,
   `D1`)**: operator constructions, membership predicates, and bridge theorems identifying
   `Matrix.dmpInverse`, `Matrix.mpdInverse`, and `Matrix.cmpInverse` at `drazinInverse A`.
2. **G-Drazin inverses (`IsGDrazinInverse`) and oblique projectors**: Wang–Liu's definition,
   universal existence via `canonicalGDrazinInverse`, `2 × 2` non-uniqueness, the
   Coll–Lattanzi–Thome two-equation characterization, Drazin absorption, group-index specialization,
   and `Matrix.projAlong` identities induced by inner inverses.
3. **`(B, C)`-inverses (`IsBCInverse`)**: Drazin's matrix `(B, C)`-inverse predicate and uniqueness.
4. **Sharp partial orders (`IsLeftSharpLe`, `IsRightSharpLe`) and `GroupMatrix`**: duality,
   reflexivity, antisymmetry, and transitivity on index-at-most-`1` matrices, packaged as
   `PartialOrder` structures on `GroupMatrix n` ($\mathbb{C}^{\mathrm{GM}}_n$).
5. **Relations `≤^{D,-}` and `≤^{-,D}`**: sharp-order bridges and inner-inverse alignment witnesses.

## Main declarations

* `Papers.arxiv_2402_09699.oneMPInverse`, `Papers.arxiv_2402_09699.IsOneMPInverse`,
  `Papers.arxiv_2402_09699.mpOneInverse`, `Papers.arxiv_2402_09699.IsMPOneInverse`,
  `Papers.arxiv_2402_09699.twoMPInverse`, `Papers.arxiv_2402_09699.IsTwoMPInverse`,
  `Papers.arxiv_2402_09699.mpTwoInverse`, `Papers.arxiv_2402_09699.IsMPTwoInverse`,
  `Papers.arxiv_2402_09699.cTwoMPInverse`, `Papers.arxiv_2402_09699.IsCTwoMPInverse`,
  `Papers.arxiv_2402_09699.oneDInverse`, `Papers.arxiv_2402_09699.IsOneDInverse`,
  `Papers.arxiv_2402_09699.dOneInverse`, `Papers.arxiv_2402_09699.IsDOneInverse`.
* `Papers.arxiv_2402_09699.IsGDrazinInverse`, `Papers.arxiv_2402_09699.canonicalGDrazinInverse`,
  `Papers.arxiv_2402_09699.isGDrazinInverse_canonicalGDrazinInverse`,
  `Papers.arxiv_2402_09699.exists_isGDrazinInverse`,
  `Papers.arxiv_2402_09699.exists_ne_isGDrazinInverse_fin_two`,
  `Papers.arxiv_2402_09699.isGDrazinInverse_iff_isInnerInverse_and_commute_pow`,
  `Papers.arxiv_2402_09699.mul_eq_projAlong_of_isInnerInverse`,
  `Papers.arxiv_2402_09699.mul_left_eq_projAlong_of_isInnerInverse`.
* `Papers.arxiv_2402_09699.IsBCInverse`, `Papers.arxiv_2402_09699.IsBCInverse.unique`,
  `Papers.arxiv_2402_09699.IsLeftSharpLe`, `Papers.arxiv_2402_09699.IsRightSharpLe`,
  `Papers.arxiv_2402_09699.GroupMatrix`, `Papers.arxiv_2402_09699.leftSharpPartialOrder`,
  `Papers.arxiv_2402_09699.rightSharpPartialOrder`.
* `Papers.arxiv_2402_09699.IsDOneLe`, `Papers.arxiv_2402_09699.IsOneDLe`,
  `Papers.arxiv_2402_09699.isRightSharpLe_of_isDOneLe`,
  `Papers.arxiv_2402_09699.isLeftSharpLe_of_isOneDLe`,
  `Papers.arxiv_2402_09699.exists_isInnerInverse_of_isRightSharpLe`,
  `Papers.arxiv_2402_09699.exists_isInnerInverse_of_isLeftSharpLe`.

## Source correspondence

* Section `\label{sec1}` (`Manuscript_LAMA-2023-0455.tex`, `arXiv:2402.09699v1`):
  - Composite generalized inverses: `oneMPInverse`, `IsOneMPInverse`, `mpOneInverse`,
    `IsMPOneInverse`, `twoMPInverse`, `IsTwoMPInverse`, `mpTwoInverse`, `IsMPTwoInverse`,
    `cTwoMPInverse`, `IsCTwoMPInverse`, `dmpInverse_eq_twoMPInverse_drazinInverse`,
    `isTwoMPInverse_dmpInverse`, `mpdInverse_eq_mpTwoInverse_drazinInverse`,
    `isMPTwoInverse_mpdInverse`, `cmpInverse_eq_cTwoMPInverse_drazinInverse`,
    `isCTwoMPInverse_cmpInverse`, `oneDInverse`, `IsOneDInverse`, `dOneInverse`, `IsDOneInverse`.
  - Equation `\label{GD_inverse}`: `IsGDrazinInverse`, `canonicalGDrazinInverse`,
    `isGDrazinInverse_canonicalGDrazinInverse`, `exists_isGDrazinInverse`,
    `exists_ne_isGDrazinInverse_fin_two`, `isGDrazinInverse_iff_isInnerInverse_and_commute_pow`.
  - Definition `\label{BC-invofA}`: `IsBCInverse`, `IsBCInverse.unique`.
  - Definition `\label{sharp-def}` and $\mathbb{C}^{\mathrm{GM}}_n$: `IsLeftSharpLe`,
    `IsRightSharpLe`, `isRightSharpLe_iff_conjTranspose`, `GroupMatrix`, `leftSharpPartialOrder`,
    `rightSharpPartialOrder`.
  - Relation $\leq^{D,-}$, and `\label{corminus}`: `IsDOneLe`, `IsOneDLe`,
    `isRightSharpLe_of_isDOneLe`, `isLeftSharpLe_of_isOneDLe`,
    `exists_isInnerInverse_of_isRightSharpLe`, `exists_isInnerInverse_of_isLeftSharpLe`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_09699

open Matrix PaperLib
open scoped ComplexOrder

/-! ### 1. Rectangular composite generalized inverses (`1MP`, `MP1`, `2MP`, `MP2`, `C2MP`) -/

section RectangularCompositeInverses

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The **1MP inverse** $A^{1\mathrm{MP}} = G A A^\dagger$ of `A` associated with `G`. -/
noncomputable def oneMPInverse (A : Matrix m n ℂ) (G : Matrix n m ℂ) : Matrix n m ℂ :=
  G * A * A.pinv
theorem oneMPInverse_def (A : Matrix m n ℂ) (G : Matrix n m ℂ) :
    oneMPInverse A G = G * A * A.pinv := rfl
/-- `X` is a **1MP inverse** of `A` if `X = oneMPInverse A G` for some `{1}`-inverse `G` of `A`. -/
def IsOneMPInverse (A : Matrix m n ℂ) (X : Matrix n m ℂ) : Prop :=
  ∃ G, A.IsInnerInverse G ∧ X = oneMPInverse A G
theorem isOneMPInverse_def (A : Matrix m n ℂ) (X : Matrix n m ℂ) :
    IsOneMPInverse A X ↔ ∃ G, A.IsInnerInverse G ∧ X = oneMPInverse A G := Iff.rfl
@[simp, grind =] theorem isOneMPInverse_iff {A : Matrix m n ℂ} {X : Matrix n m ℂ} :
    IsOneMPInverse A X ↔ ∃ G, A.IsInnerInverse G ∧ X = oneMPInverse A G := Iff.rfl
/-- For any inner `{1}`-inverse `G` of `A`, `oneMPInverse A G` satisfies `IsOneMPInverse A`. -/
theorem isOneMPInverse_oneMPInverse {A : Matrix m n ℂ} {G : Matrix n m ℂ}
    (hG : A.IsInnerInverse G) : IsOneMPInverse A (oneMPInverse A G) := ⟨G, hG, rfl⟩
/-- Every 1MP inverse `oneMPInverse A G` (`G ∈ A{1}`) is a reflexive `{1,2}`-inverse of `A`. -/
theorem isReflexiveInverse_oneMPInverse {A : Matrix m n ℂ} {G : Matrix n m ℂ}
    (hG : A.IsInnerInverse G) : A.IsReflexiveInverse (oneMPInverse A G) := by
  rw [Matrix.isReflexiveInverse_iff, oneMPInverse_def]
  refine ⟨?_, ?_⟩
  · calc A * (G * A * A.pinv) * A = (A * G * A) * A.pinv * A := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hG.mul_mul_eq_self, Matrix.mul_pinv_mul_self]
  · calc (G * A * A.pinv) * A * (G * A * A.pinv)
        = G * (A * A.pinv * A) * G * A * A.pinv := by simp only [Matrix.mul_assoc]
      _ = G * (A * G * A) * A.pinv := by rw [Matrix.mul_pinv_mul_self]; simp only [Matrix.mul_assoc]
      _ = G * A * A.pinv := by rw [hG.mul_mul_eq_self]

/-- The **MP1 inverse** $A^{\mathrm{MP}1} = A^\dagger A G$ of `A` associated with `G`. -/
noncomputable def mpOneInverse (A : Matrix m n ℂ) (G : Matrix n m ℂ) : Matrix n m ℂ :=
  A.pinv * A * G
theorem mpOneInverse_def (A : Matrix m n ℂ) (G : Matrix n m ℂ) :
    mpOneInverse A G = A.pinv * A * G := rfl
/-- `X` is an **MP1 inverse** of `A` if `X = mpOneInverse A G` for some `{1}`-inverse `G` of `A`. -/
def IsMPOneInverse (A : Matrix m n ℂ) (X : Matrix n m ℂ) : Prop :=
  ∃ G, A.IsInnerInverse G ∧ X = mpOneInverse A G
theorem isMPOneInverse_def (A : Matrix m n ℂ) (X : Matrix n m ℂ) :
    IsMPOneInverse A X ↔ ∃ G, A.IsInnerInverse G ∧ X = mpOneInverse A G := Iff.rfl
@[simp, grind =] theorem isMPOneInverse_iff {A : Matrix m n ℂ} {X : Matrix n m ℂ} :
    IsMPOneInverse A X ↔ ∃ G, A.IsInnerInverse G ∧ X = mpOneInverse A G := Iff.rfl
/-- For any inner `{1}`-inverse `G` of `A`, `mpOneInverse A G` satisfies `IsMPOneInverse A`. -/
theorem isMPOneInverse_mpOneInverse {A : Matrix m n ℂ} {G : Matrix n m ℂ}
    (hG : A.IsInnerInverse G) : IsMPOneInverse A (mpOneInverse A G) := ⟨G, hG, rfl⟩
/-- Every MP1 inverse `mpOneInverse A G` (`G ∈ A{1}`) is a reflexive `{1,2}`-inverse of `A`. -/
theorem isReflexiveInverse_mpOneInverse {A : Matrix m n ℂ} {G : Matrix n m ℂ}
    (hG : A.IsInnerInverse G) : A.IsReflexiveInverse (mpOneInverse A G) := by
  rw [Matrix.isReflexiveInverse_iff, mpOneInverse_def]
  refine ⟨?_, ?_⟩
  · calc A * (A.pinv * A * G) * A = (A * A.pinv * A) * G * A := by simp only [Matrix.mul_assoc]
      _ = A := by rw [Matrix.mul_pinv_mul_self, hG.mul_mul_eq_self]
  · calc (A.pinv * A * G) * A * (A.pinv * A * G)
        = A.pinv * (A * G * A) * A.pinv * A * G := by simp only [Matrix.mul_assoc]
      _ = A.pinv * (A * A.pinv * A) * G := by rw [hG.mul_mul_eq_self]; simp only [Matrix.mul_assoc]
      _ = A.pinv * A * G := by rw [Matrix.mul_pinv_mul_self]

/-- The **2MP inverse** $A^{2\mathrm{MP}} = G A A^\dagger$ of `A` associated with `G`. -/
noncomputable def twoMPInverse (A : Matrix m n ℂ) (G : Matrix n m ℂ) : Matrix n m ℂ :=
  G * A * A.pinv
theorem twoMPInverse_def (A : Matrix m n ℂ) (G : Matrix n m ℂ) :
    twoMPInverse A G = G * A * A.pinv := rfl
/-- `X` is a **2MP inverse** of `A` if `X = twoMPInverse A G` for some `{2}`-inverse `G` of `A`. -/
def IsTwoMPInverse (A : Matrix m n ℂ) (X : Matrix n m ℂ) : Prop :=
  ∃ G, A.IsOuterInverse G ∧ X = twoMPInverse A G
theorem isTwoMPInverse_def (A : Matrix m n ℂ) (X : Matrix n m ℂ) :
    IsTwoMPInverse A X ↔ ∃ G, A.IsOuterInverse G ∧ X = twoMPInverse A G := Iff.rfl
@[simp, grind =] theorem isTwoMPInverse_iff {A : Matrix m n ℂ} {X : Matrix n m ℂ} :
    IsTwoMPInverse A X ↔ ∃ G, A.IsOuterInverse G ∧ X = twoMPInverse A G := Iff.rfl
/-- Every 1MP inverse of `A` is also a 2MP inverse of `A`, witnessed by `G * A * G`. -/
theorem IsOneMPInverse.isTwoMPInverse {A : Matrix m n ℂ} {X : Matrix n m ℂ}
    (h : IsOneMPInverse A X) : IsTwoMPInverse A X := by
  rcases h with ⟨G, hG, rfl⟩
  refine ⟨G * A * G, hG.isReflexiveInverse_mul_mul.isOuterInverse, ?_⟩
  calc oneMPInverse A G
      = G * (A * G * A) * A.pinv := by rw [oneMPInverse_def, hG.mul_mul_eq_self]
    _ = twoMPInverse A (G * A * G) := by rw [twoMPInverse_def]; simp only [Matrix.mul_assoc]

/-- The **MP2 inverse** $A^{\mathrm{MP}2} = A^\dagger A G$ of `A` associated with `G`. -/
noncomputable def mpTwoInverse (A : Matrix m n ℂ) (G : Matrix n m ℂ) : Matrix n m ℂ :=
  A.pinv * A * G
theorem mpTwoInverse_def (A : Matrix m n ℂ) (G : Matrix n m ℂ) :
    mpTwoInverse A G = A.pinv * A * G := rfl
/-- `X` is an **MP2 inverse** of `A` if `X = mpTwoInverse A G` for some `{2}`-inverse `G` of `A`. -/
def IsMPTwoInverse (A : Matrix m n ℂ) (X : Matrix n m ℂ) : Prop :=
  ∃ G, A.IsOuterInverse G ∧ X = mpTwoInverse A G
theorem isMPTwoInverse_def (A : Matrix m n ℂ) (X : Matrix n m ℂ) :
    IsMPTwoInverse A X ↔ ∃ G, A.IsOuterInverse G ∧ X = mpTwoInverse A G := Iff.rfl
@[simp, grind =] theorem isMPTwoInverse_iff {A : Matrix m n ℂ} {X : Matrix n m ℂ} :
    IsMPTwoInverse A X ↔ ∃ G, A.IsOuterInverse G ∧ X = mpTwoInverse A G := Iff.rfl
/-- Every MP1 inverse of `A` is also an MP2 inverse of `A`, witnessed by `G * A * G`. -/
theorem IsMPOneInverse.isMPTwoInverse {A : Matrix m n ℂ} {X : Matrix n m ℂ}
    (h : IsMPOneInverse A X) : IsMPTwoInverse A X := by
  rcases h with ⟨G, hG, rfl⟩
  refine ⟨G * A * G, hG.isReflexiveInverse_mul_mul.isOuterInverse, ?_⟩
  calc A.pinv * A * G = A.pinv * (A * G * A) * G := by rw [hG.mul_mul_eq_self]
    _ = mpTwoInverse A (G * A * G) := by rw [mpTwoInverse_def]; simp only [Matrix.mul_assoc]

/-- The **C2MP inverse** $A^{\mathrm{C2MP}} = A^\dagger A G A A^\dagger$ of `A` associated with `G`.
-/
noncomputable def cTwoMPInverse (A : Matrix m n ℂ) (G : Matrix n m ℂ) : Matrix n m ℂ :=
  A.pinv * A * G * A * A.pinv
theorem cTwoMPInverse_def (A : Matrix m n ℂ) (G : Matrix n m ℂ) :
    cTwoMPInverse A G = A.pinv * A * G * A * A.pinv := rfl
/-- `X` is a **C2MP inverse** of `A` if `X = cTwoMPInverse A G` for some `{2}`-inverse `G`. -/
def IsCTwoMPInverse (A : Matrix m n ℂ) (X : Matrix n m ℂ) : Prop :=
  ∃ G, A.IsOuterInverse G ∧ X = cTwoMPInverse A G
theorem isCTwoMPInverse_def (A : Matrix m n ℂ) (X : Matrix n m ℂ) :
    IsCTwoMPInverse A X ↔ ∃ G, A.IsOuterInverse G ∧ X = cTwoMPInverse A G := Iff.rfl
@[simp, grind =] theorem isCTwoMPInverse_iff {A : Matrix m n ℂ} {X : Matrix n m ℂ} :
    IsCTwoMPInverse A X ↔ ∃ G, A.IsOuterInverse G ∧ X = cTwoMPInverse A G := Iff.rfl

end RectangularCompositeInverses

/-! ### 2. Square composite inverses: `DMP`, `MPD`, `CMP`, `1D`, and `D1` -/

section SquareCompositeInverses

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `A.dmpInverse` coincides with `twoMPInverse A (drazinInverse A)`. -/
theorem dmpInverse_eq_twoMPInverse_drazinInverse (A : Matrix n n ℂ) :
    A.dmpInverse = twoMPInverse A (drazinInverse A) := by
  rw [Matrix.dmpInverse_def, twoMPInverse_def]
/-- For every square matrix `A : Matrix n n ℂ`, `A.dmpInverse` is a 2MP inverse of `A`. -/
theorem isTwoMPInverse_dmpInverse (A : Matrix n n ℂ) : IsTwoMPInverse A A.dmpInverse :=
  ⟨drazinInverse A, Matrix.isOuterInverse_iff.mpr (drazinInverse_mul_self A),
    dmpInverse_eq_twoMPInverse_drazinInverse A⟩
/-- `A.mpdInverse` coincides with `mpTwoInverse A (drazinInverse A)`. -/
theorem mpdInverse_eq_mpTwoInverse_drazinInverse (A : Matrix n n ℂ) :
    A.mpdInverse = mpTwoInverse A (drazinInverse A) := by
  rw [Matrix.mpdInverse_def, mpTwoInverse_def]
/-- For every square matrix `A : Matrix n n ℂ`, `A.mpdInverse` is an MP2 inverse of `A`. -/
theorem isMPTwoInverse_mpdInverse (A : Matrix n n ℂ) : IsMPTwoInverse A A.mpdInverse :=
  ⟨drazinInverse A, Matrix.isOuterInverse_iff.mpr (drazinInverse_mul_self A),
    mpdInverse_eq_mpTwoInverse_drazinInverse A⟩
/-- The CMP inverse `A.cmpInverse` coincides with `cTwoMPInverse A (drazinInverse A)`. -/
theorem cmpInverse_eq_cTwoMPInverse_drazinInverse (A : Matrix n n ℂ) :
    A.cmpInverse = cTwoMPInverse A (drazinInverse A) := by
  rw [Matrix.cmpInverse_def, Matrix.corePart_def, cTwoMPInverse_def]; simp only [Matrix.mul_assoc]
/-- For every square matrix `A : Matrix n n ℂ`, `A.cmpInverse` is a C2MP inverse of `A`. -/
theorem isCTwoMPInverse_cmpInverse (A : Matrix n n ℂ) : IsCTwoMPInverse A A.cmpInverse :=
  ⟨drazinInverse A, Matrix.isOuterInverse_iff.mpr (drazinInverse_mul_self A),
    cmpInverse_eq_cTwoMPInverse_drazinInverse A⟩

/-- The **1D inverse** $A^{-,D} = G A A^D$ of `A : Matrix n n ℂ` associated with `G`. -/
noncomputable def oneDInverse (A G : Matrix n n ℂ) : Matrix n n ℂ := G * A * drazinInverse A
theorem oneDInverse_def (A G : Matrix n n ℂ) : oneDInverse A G = G * A * drazinInverse A := rfl
/-- `X` is a **1D inverse** of `A` if `X = oneDInverse A G` for some `{1}`-inverse `G` of `A`. -/
def IsOneDInverse (A X : Matrix n n ℂ) : Prop := ∃ G, A.IsInnerInverse G ∧ X = oneDInverse A G
theorem isOneDInverse_def (A X : Matrix n n ℂ) :
    IsOneDInverse A X ↔ ∃ G, A.IsInnerInverse G ∧ X = oneDInverse A G := Iff.rfl
@[simp, grind =] theorem isOneDInverse_iff {A X : Matrix n n ℂ} :
    IsOneDInverse A X ↔ ∃ G, A.IsInnerInverse G ∧ X = oneDInverse A G := Iff.rfl
/-- For any inner `{1}`-inverse `G` of `A`, `oneDInverse A G` satisfies `IsOneDInverse A`. -/
theorem isOneDInverse_oneDInverse {A G : Matrix n n ℂ} (hG : A.IsInnerInverse G) :
    IsOneDInverse A (oneDInverse A G) := ⟨G, hG, rfl⟩
/-- Left multiplication of `oneDInverse A G` by `A` recovers `A * drazinInverse A` (`G ∈ A{1}`). -/
theorem mul_oneDInverse_of_isInnerInverse {A G : Matrix n n ℂ} (hG : A.IsInnerInverse G) :
    A * oneDInverse A G = A * drazinInverse A := by
  rw [oneDInverse_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG.mul_mul_eq_self]
/-- Every 1D inverse `oneDInverse A G` (`G ∈ A{1}`) is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_oneDInverse {A G : Matrix n n ℂ} (hG : A.IsInnerInverse G) :
    A.IsOuterInverse (oneDInverse A G) := by
  rw [Matrix.isOuterInverse_iff, Matrix.mul_assoc (oneDInverse A G),
    mul_oneDInverse_of_isInnerInverse hG, oneDInverse_def]
  calc G * A * drazinInverse A * (A * drazinInverse A)
      = G * A * (drazinInverse A * A * drazinInverse A) := by simp only [Matrix.mul_assoc]
    _ = G * A * drazinInverse A := by rw [drazinInverse_mul_self]

/-- The **D1 inverse** $A^{D,-} = A^D A G$ of `A : Matrix n n ℂ` associated with `G`. -/
noncomputable def dOneInverse (A G : Matrix n n ℂ) : Matrix n n ℂ := drazinInverse A * A * G
theorem dOneInverse_def (A G : Matrix n n ℂ) : dOneInverse A G = drazinInverse A * A * G := rfl
/-- `X` is a **D1 inverse** of `A` if `X = dOneInverse A G` for some `{1}`-inverse `G` of `A`. -/
def IsDOneInverse (A X : Matrix n n ℂ) : Prop := ∃ G, A.IsInnerInverse G ∧ X = dOneInverse A G
theorem isDOneInverse_def (A X : Matrix n n ℂ) :
    IsDOneInverse A X ↔ ∃ G, A.IsInnerInverse G ∧ X = dOneInverse A G := Iff.rfl
@[simp, grind =] theorem isDOneInverse_iff {A X : Matrix n n ℂ} :
    IsDOneInverse A X ↔ ∃ G, A.IsInnerInverse G ∧ X = dOneInverse A G := Iff.rfl
/-- For any inner `{1}`-inverse `G` of `A`, `dOneInverse A G` satisfies `IsDOneInverse A`. -/
theorem isDOneInverse_dOneInverse {A G : Matrix n n ℂ} (hG : A.IsInnerInverse G) :
    IsDOneInverse A (dOneInverse A G) := ⟨G, hG, rfl⟩
/-- Right multiplication of `dOneInverse A G` by `A` recovers `drazinInverse A * A` (`G ∈ A{1}`). -/
theorem dOneInverse_mul_of_isInnerInverse {A G : Matrix n n ℂ} (hG : A.IsInnerInverse G) :
    dOneInverse A G * A = drazinInverse A * A := by
  rw [dOneInverse_def, Matrix.mul_assoc (drazinInverse A) A G, Matrix.mul_assoc,
    hG.mul_mul_eq_self]
/-- Every D1 inverse `dOneInverse A G` (`G ∈ A{1}`) is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_dOneInverse {A G : Matrix n n ℂ} (hG : A.IsInnerInverse G) :
    A.IsOuterInverse (dOneInverse A G) := by
  rw [Matrix.isOuterInverse_iff, dOneInverse_mul_of_isInnerInverse hG, dOneInverse_def]
  calc drazinInverse A * A * (drazinInverse A * A * G)
      = (drazinInverse A * A * drazinInverse A) * A * G := by simp only [Matrix.mul_assoc]
    _ = drazinInverse A * A * G := by rw [drazinInverse_mul_self]
@[simp, grind =] theorem conjTranspose_dOneInverse (A G : Matrix n n ℂ) :
    (dOneInverse A G)ᴴ = oneDInverse Aᴴ Gᴴ := by
  rw [dOneInverse_def, oneDInverse_def, conjTranspose_mul, conjTranspose_mul,
    Matrix.drazinInverse_conjTranspose, Matrix.mul_assoc]
@[simp, grind =] theorem conjTranspose_oneDInverse (A G : Matrix n n ℂ) :
    (oneDInverse A G)ᴴ = dOneInverse Aᴴ Gᴴ := by
  rw [oneDInverse_def, dOneInverse_def, conjTranspose_mul, conjTranspose_mul,
    Matrix.drazinInverse_conjTranspose, Matrix.mul_assoc]
/-- Conjugate-transpose duality between D1 and 1D inverses: `IsDOneInverse Aᴴ Xᴴ` holds if and only
if `IsOneDInverse A X`. -/
theorem isDOneInverse_conjTranspose_iff {A X : Matrix n n ℂ} :
    IsDOneInverse Aᴴ Xᴴ ↔ IsOneDInverse A X := by
  refine ⟨fun ⟨G, hG, hX⟩ ↦ ⟨Gᴴ, ?_, ?_⟩, fun ⟨G, hG, hX⟩ ↦ ⟨Gᴴ, ?_, ?_⟩⟩
  · simpa only [conjTranspose_conjTranspose] using Matrix.isInnerInverse_conjTranspose_iff.mpr hG
  · simpa only [conjTranspose_conjTranspose, conjTranspose_dOneInverse] using
      congrArg conjTranspose hX
  · exact Matrix.isInnerInverse_conjTranspose_iff.mpr hG
  · rw [hX, conjTranspose_oneDInverse]
/-- Symmetric conjugate-transpose duality between 1D and D1 inverses: `IsOneDInverse Aᴴ Xᴴ` holds if
and only if `IsDOneInverse A X`. -/
theorem isOneDInverse_conjTranspose_iff {A X : Matrix n n ℂ} :
    IsOneDInverse Aᴴ Xᴴ ↔ IsDOneInverse A X := by
  rw [← isDOneInverse_conjTranspose_iff, conjTranspose_conjTranspose, conjTranspose_conjTranspose]

end SquareCompositeInverses

/-! ### 3. G-Drazin inverses: universal existence, non-uniqueness, and characterizations -/

section GDrazinInverse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix `X : Matrix n n ℂ` is a **G-Drazin inverse** of `A : Matrix n n ℂ` (Wang–Liu) if `X`
is an inner `{1}`-inverse of `A` (`A * X * A = A`),
`X * A ^ (drazinIndex A + 1) = A ^ drazinIndex A`, and
`A ^ (drazinIndex A + 1) * X = A ^ drazinIndex A`. -/
def IsGDrazinInverse (A X : Matrix n n ℂ) : Prop :=
  A.IsInnerInverse X ∧ X * A ^ (drazinIndex A + 1) = A ^ drazinIndex A ∧
    A ^ (drazinIndex A + 1) * X = A ^ drazinIndex A
theorem isGDrazinInverse_def (A X : Matrix n n ℂ) :
    IsGDrazinInverse A X ↔
      A.IsInnerInverse X ∧ X * A ^ (drazinIndex A + 1) = A ^ drazinIndex A ∧
        A ^ (drazinIndex A + 1) * X = A ^ drazinIndex A := Iff.rfl
@[simp, grind =] theorem isGDrazinInverse_iff {A X : Matrix n n ℂ} :
    IsGDrazinInverse A X ↔
      A.IsInnerInverse X ∧ X * A ^ (drazinIndex A + 1) = A ^ drazinIndex A ∧
        A ^ (drazinIndex A + 1) * X = A ^ drazinIndex A := Iff.rfl
/-- Projects a G-Drazin inverse `X` of `A` to an inner `{1}`-inverse of `A`. -/
theorem IsGDrazinInverse.isInnerInverse {A X : Matrix n n ℂ} (h : IsGDrazinInverse A X) :
    A.IsInnerInverse X := h.1
/-- Unpacks `A * X * A = A` from `IsGDrazinInverse A X`. -/
theorem IsGDrazinInverse.mul_mul_eq_self {A X : Matrix n n ℂ} (h : IsGDrazinInverse A X) :
    A * X * A = A := h.1.mul_mul_eq_self
/-- Unpacks `X * A ^ (drazinIndex A + 1) = A ^ drazinIndex A` from `IsGDrazinInverse A X`. -/
theorem IsGDrazinInverse.mul_pow_succ_drazinIndex {A X : Matrix n n ℂ}
    (h : IsGDrazinInverse A X) : X * A ^ (drazinIndex A + 1) = A ^ drazinIndex A := h.2.1
/-- Unpacks `A ^ (drazinIndex A + 1) * X = A ^ drazinIndex A` from `IsGDrazinInverse A X`. -/
theorem IsGDrazinInverse.pow_succ_drazinIndex_mul {A X : Matrix n n ℂ}
    (h : IsGDrazinInverse A X) : A ^ (drazinIndex A + 1) * X = A ^ drazinIndex A := h.2.2
/-- For a G-Drazin inverse `X` of `A` and any `m ≥ drazinIndex A`, `X * A ^ (m + 1) = A ^ m`. -/
theorem IsGDrazinInverse.mul_pow_succ {A X : Matrix n n ℂ} (h : IsGDrazinInverse A X) {m : ℕ}
    (hm : drazinIndex A ≤ m) : X * A ^ (m + 1) = A ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  calc X * A ^ (drazinIndex A + d + 1)
      = X * A ^ (drazinIndex A + 1) * A ^ d := by rw [Nat.add_right_comm, pow_add, Matrix.mul_assoc]
    _ = A ^ (drazinIndex A + d) := by rw [h.mul_pow_succ_drazinIndex, ← pow_add]
/-- For a G-Drazin inverse `X` of `A` and any `m ≥ drazinIndex A`, `A ^ (m + 1) * X = A ^ m`. -/
theorem IsGDrazinInverse.pow_succ_mul {A X : Matrix n n ℂ} (h : IsGDrazinInverse A X) {m : ℕ}
    (hm : drazinIndex A ≤ m) : A ^ (m + 1) * X = A ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  calc A ^ (drazinIndex A + d + 1) * X
      = A ^ d * (A ^ (drazinIndex A + 1) * X) := by
          rw [add_comm (drazinIndex A) d, add_assoc, pow_add, Matrix.mul_assoc]
    _ = A ^ (drazinIndex A + d) := by rw [h.pow_succ_drazinIndex_mul, ← pow_add, add_comm]
/-- Conjugate transposition preserves `IsGDrazinInverse`. -/
theorem IsGDrazinInverse.conjTranspose {A X : Matrix n n ℂ} (h : IsGDrazinInverse A X) :
    IsGDrazinInverse Aᴴ Xᴴ := by
  refine ⟨Matrix.isInnerInverse_conjTranspose_iff.mpr h.isInnerInverse, ?_, ?_⟩
  · rw [Matrix.drazinIndex_conjTranspose, ← conjTranspose_pow, ← conjTranspose_mul,
      h.pow_succ_drazinIndex_mul, conjTranspose_pow]
  · rw [Matrix.drazinIndex_conjTranspose, ← conjTranspose_pow, ← conjTranspose_mul,
      h.mul_pow_succ_drazinIndex, conjTranspose_pow]
/-- Conjugate-transpose invariance equivalence for G-Drazin inverses. -/
theorem isGDrazinInverse_conjTranspose_iff {A X : Matrix n n ℂ} :
    IsGDrazinInverse Aᴴ Xᴴ ↔ IsGDrazinInverse A X :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
    IsGDrazinInverse.conjTranspose⟩

/-- Canonical closed-form **G-Drazin inverse** of `A : Matrix n n ℂ`, built from `drazinInverse A`,
the Fitting complement projector `1 - A * drazinInverse A`, and `A.nilpotentPart.pinv`. -/
noncomputable def canonicalGDrazinInverse (A : Matrix n n ℂ) : Matrix n n ℂ :=
  drazinInverse A + (1 - A * drazinInverse A) * A.nilpotentPart.pinv * (1 - A * drazinInverse A)
theorem canonicalGDrazinInverse_def (A : Matrix n n ℂ) :
    canonicalGDrazinInverse A = drazinInverse A +
      (1 - A * drazinInverse A) * A.nilpotentPart.pinv * (1 - A * drazinInverse A) := rfl
/-- For every square matrix `A : Matrix n n ℂ`, `canonicalGDrazinInverse A` is a G-Drazin inverse
of `A`. -/
theorem isGDrazinInverse_canonicalGDrazinInverse (A : Matrix n n ℂ) :
    IsGDrazinInverse A (canonicalGDrazinInverse A) := by
  set P : Matrix n n ℂ := A * drazinInverse A
  have hAN : A * (1 - P) = A.nilpotentPart := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nilpotentPart_def, Matrix.corePart_def,
      Matrix.mul_assoc A, ← Matrix.mul_drazinInverse_comm]
  have hNA : (1 - P) * A = A.nilpotentPart := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.nilpotentPart_def, Matrix.corePart_def]
  have hPAk : (1 - P) * A ^ (drazinIndex A + 1) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc A,
      Matrix.drazinInverse_mul_pow_succ_drazinIndex, ← pow_succ', sub_self]
  have hAkP : A ^ (drazinIndex A + 1) * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    have hP' : A ^ (drazinIndex A + 1) * P = A ^ (drazinIndex A + 1) := by
      calc A ^ (drazinIndex A + 1) * (A * drazinInverse A)
          = (A ^ (drazinIndex A + 1) * drazinInverse A) * A := by
              rw [Matrix.mul_drazinInverse_comm, ← Matrix.mul_assoc]
        _ = A ^ (drazinIndex A + 1) := by
              rw [Matrix.pow_succ_drazinIndex_mul_drazinInverse, ← pow_succ]
    rw [hP', sub_self]
  refine ⟨Matrix.isInnerInverse_iff.mpr ?_, ?_, ?_⟩
  · calc A * canonicalGDrazinInverse A * A
        = A * drazinInverse A * A + (A * (1 - P)) * A.nilpotentPart.pinv * ((1 - P) * A) := by
            rw [canonicalGDrazinInverse_def, Matrix.mul_add, Matrix.add_mul]
            simp only [P, Matrix.mul_assoc]
      _ = A.corePart + A.nilpotentPart * A.nilpotentPart.pinv * A.nilpotentPart := by
            rw [← Matrix.corePart_def, hAN, hNA, Matrix.mul_assoc A.nilpotentPart]
      _ = A := by rw [Matrix.mul_pinv_mul_self, Matrix.corePart_add_nilpotentPart]
  · rw [canonicalGDrazinInverse_def, Matrix.add_mul,
      Matrix.drazinInverse_mul_pow_succ_drazinIndex, Matrix.mul_assoc ((1 - P) * _), hPAk,
      Matrix.mul_zero, add_zero]
  · rw [canonicalGDrazinInverse_def, Matrix.mul_add,
      Matrix.pow_succ_drazinIndex_mul_drazinInverse, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAkP,
      Matrix.zero_mul, Matrix.zero_mul, add_zero]
/-- **Universal existence of G-Drazin inverses**: every square complex matrix `A : Matrix n n ℂ`
admits at least one G-Drazin inverse. -/
theorem exists_isGDrazinInverse (A : Matrix n n ℂ) : ∃ X, IsGDrazinInverse A X :=
  ⟨canonicalGDrazinInverse A, isGDrazinInverse_canonicalGDrazinInverse A⟩

private def finTwoProj : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, 0]]
private lemma finTwoProj_mul_self : finTwoProj * finTwoProj = finTwoProj := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoProj, Matrix.mul_apply, Fin.sum_univ_two]
private lemma drazinIndex_finTwoProj : drazinIndex finTwoProj = 1 := by
  have hle : drazinIndex finTwoProj ≤ 1 :=
    (IsIdempotentElem.isDrazinInverseOf_self finTwoProj_mul_self).drazinIndex_le
  have hnotUnit : ¬ IsUnit finTwoProj := by
    rintro ⟨u, hu⟩
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) (hu ▸ u.mul_inv)
    simp [finTwoProj, Matrix.mul_apply, Fin.sum_univ_two] at h11
  exact le_antisymm hle
    ((Matrix.isDrazinInvertible finTwoProj).one_le_drazinIndex_iff_not_isUnit.mpr hnotUnit)
/-- On `Matrix (Fin 2) (Fin 2) ℂ`, the projection `A = Matrix.of ![![1, 0], ![0, 0]]` is a G-Drazin
inverse of itself. -/
theorem isGDrazinInverse_self_fin_two_proj :
    IsGDrazinInverse (Matrix.of ![![(1 : ℂ), 0], ![0, 0]])
      (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]) := by
  change IsGDrazinInverse finTwoProj finTwoProj
  rw [isGDrazinInverse_iff, Matrix.isInnerInverse_iff, drazinIndex_finTwoProj, pow_one, sq,
    finTwoProj_mul_self, finTwoProj_mul_self]
  exact ⟨rfl, rfl, rfl⟩
/-- On `Matrix (Fin 2) (Fin 2) ℂ`, the identity matrix `1` is also a G-Drazin inverse of the
projection `A = Matrix.of ![![1, 0], ![0, 0]]`. -/
theorem isGDrazinInverse_one_fin_two_proj :
    IsGDrazinInverse (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]) 1 := by
  change IsGDrazinInverse finTwoProj 1
  rw [isGDrazinInverse_iff, Matrix.isInnerInverse_iff, drazinIndex_finTwoProj, pow_one, sq,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, finTwoProj_mul_self]
  exact ⟨rfl, rfl, rfl⟩
/-- **Non-uniqueness of G-Drazin inverses**: there exists a `2 × 2` complex matrix admitting two
distinct G-Drazin inverses. -/
theorem exists_ne_isGDrazinInverse_fin_two :
    ∃ A X Y : Matrix (Fin 2) (Fin 2) ℂ,
      X ≠ Y ∧ IsGDrazinInverse A X ∧ IsGDrazinInverse A Y := by
  refine ⟨Matrix.of ![![(1 : ℂ), 0], ![0, 0]], Matrix.of ![![(1 : ℂ), 0], ![0, 0]], 1, ?_,
    isGDrazinInverse_self_fin_two_proj, isGDrazinInverse_one_fin_two_proj⟩
  intro h; have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h; simp at h11

/-- For any G-Drazin inverse `X` of `A`,
`A ^ drazinIndex A * X = A ^ drazinIndex A * drazinInverse A`. -/
theorem IsGDrazinInverse.pow_drazinIndex_mul {A X : Matrix n n ℂ} (hX : IsGDrazinInverse A X) :
    A ^ drazinIndex A * X = A ^ drazinIndex A * drazinInverse A := by
  calc A ^ drazinIndex A * X
      = drazinInverse A * (A ^ (drazinIndex A + 1) * X) := by
          rw [← Matrix.mul_assoc, Matrix.drazinInverse_mul_pow_succ_drazinIndex]
    _ = A ^ drazinIndex A * drazinInverse A := by
          rw [hX.pow_succ_drazinIndex_mul,
            ((Matrix.commute_drazinInverse_self A).pow_left (drazinIndex A)).symm.eq]
/-- For any G-Drazin inverse `X` of `A`,
`X * A ^ drazinIndex A = drazinInverse A * A ^ drazinIndex A`. -/
theorem IsGDrazinInverse.mul_pow_drazinIndex {A X : Matrix n n ℂ} (hX : IsGDrazinInverse A X) :
    X * A ^ drazinIndex A = drazinInverse A * A ^ drazinIndex A := by
  calc X * A ^ drazinIndex A
      = (X * A ^ (drazinIndex A + 1)) * drazinInverse A := by
          rw [Matrix.mul_assoc, Matrix.pow_succ_drazinIndex_mul_drazinInverse]
    _ = drazinInverse A * A ^ drazinIndex A := by
          rw [hX.mul_pow_succ_drazinIndex,
            ((Matrix.commute_drazinInverse_self A).pow_left (drazinIndex A)).eq]

private lemma mul_pow_succ_of_isInnerInverse_of_commute {A X : Matrix n n ℂ}
    (hIn : A.IsInnerInverse X) (hcomm : A ^ drazinIndex A * X = X * A ^ drazinIndex A) :
    X * A ^ (drazinIndex A + 1) = A ^ drazinIndex A := by
  rcases eq_or_ne (drazinIndex A) 0 with hk0 | hkne
  · rw [hk0, zero_add, pow_one, pow_zero]
    rcases Matrix.drazinIndex_eq_zero_iff_isUnit.mp hk0 with ⟨u, rfl⟩
    calc X * (u : Matrix n n ℂ)
        = ↑u⁻¹ * ((u : Matrix n n ℂ) * X * ↑u) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hIn.mul_mul_eq_self, Units.inv_mul]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    rw [hm] at hcomm ⊢
    calc X * A ^ (m + 1 + 1)
        = (X * A ^ (m + 1)) * A := by rw [pow_succ A (m + 1), Matrix.mul_assoc]
      _ = A ^ m * (A * X * A) := by rw [← hcomm, pow_succ A m]; simp only [Matrix.mul_assoc]
      _ = A ^ (m + 1) := by rw [hIn.mul_mul_eq_self, ← pow_succ]

/-- **Coll–Lattanzi–Thome two-equation characterization of G-Drazin inverses**: `X` is a G-Drazin
inverse of `A : Matrix n n ℂ` if and only if `A.IsInnerInverse X` and `A ^ drazinIndex A` commutes
with `X`. -/
theorem isGDrazinInverse_iff_isInnerInverse_and_commute_pow {A X : Matrix n n ℂ} :
    IsGDrazinInverse A X ↔
      A.IsInnerInverse X ∧ A ^ drazinIndex A * X = X * A ^ drazinIndex A := by
  refine ⟨fun h ↦ ⟨h.isInnerInverse, ?_⟩,
    fun ⟨hIn, hcomm⟩ ↦ ⟨hIn, mul_pow_succ_of_isInnerInverse_of_commute hIn hcomm, ?_⟩⟩
  · rw [h.pow_drazinIndex_mul, h.mul_pow_drazinIndex,
      ((Matrix.commute_drazinInverse_self A).pow_left (drazinIndex A)).eq]
  · have hct := mul_pow_succ_of_isInnerInverse_of_commute
      (Matrix.isInnerInverse_conjTranspose_iff.mpr hIn) (by
        simpa only [Matrix.drazinIndex_conjTranspose, conjTranspose_mul, conjTranspose_pow] using
          (congrArg Matrix.conjTranspose hcomm).symm)
    simpa only [Matrix.drazinIndex_conjTranspose, conjTranspose_mul, conjTranspose_pow,
      conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hct

/-- Right Drazin absorption `X * A * drazinInverse A = drazinInverse A` for any G-Drazin inverse
`X` of `A`. -/
theorem IsGDrazinInverse.mul_mul_drazinInverse {A X : Matrix n n ℂ} (hX : IsGDrazinInverse A X) :
    X * A * drazinInverse A = drazinInverse A := by
  have hd := eq_pow_mul_pow_succ_of_commute_of_mul_self (Matrix.commute_drazinInverse_self A)
    (drazinInverse_mul_self A) (drazinIndex A)
  calc X * A * drazinInverse A
      = (X * (A * A ^ drazinIndex A)) * drazinInverse A ^ (drazinIndex A + 1) := by
          conv_lhs => enter [2]; rw [hd]
          simp only [Matrix.mul_assoc]
    _ = drazinInverse A := by rw [← pow_succ', hX.mul_pow_succ_drazinIndex, ← hd]
/-- Left Drazin absorption `drazinInverse A * A * X = drazinInverse A` for any G-Drazin inverse `X`
of `A`. -/
theorem IsGDrazinInverse.drazinInverse_mul_mul {A X : Matrix n n ℂ} (hX : IsGDrazinInverse A X) :
    drazinInverse A * A * X = drazinInverse A := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.drazinInverse_conjTranspose,
    Matrix.mul_assoc] using congrArg Matrix.conjTranspose hX.conjTranspose.mul_mul_drazinInverse
/-- Whenever `drazinIndex A ≤ 1`, `drazinInverse A` is itself a G-Drazin inverse of `A`. -/
theorem isGDrazinInverse_drazinInverse_of_drazinIndex_le_one {A : Matrix n n ℂ}
    (hA : drazinIndex A ≤ 1) : IsGDrazinInverse A (drazinInverse A) :=
  ⟨Matrix.isInnerInverse_iff.mpr
      (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hA).mul_drazinInverse_mul,
    Matrix.drazinInverse_mul_pow_succ_drazinIndex A,
    Matrix.pow_succ_drazinIndex_mul_drazinInverse A⟩
/-- Whenever `drazinIndex A ≤ 1` and `X` is a G-Drazin inverse of `A`,
`A * X = A * drazinInverse A`. -/
theorem IsGDrazinInverse.mul_eq_mul_drazinInverse_of_drazinIndex_le_one {A X : Matrix n n ℂ}
    (hA : drazinIndex A ≤ 1) (hX : IsGDrazinInverse A X) : A * X = A * drazinInverse A := by
  have hpow := hX.pow_drazinIndex_mul
  interval_cases drazinIndex A
  · simp only [pow_zero, Matrix.one_mul] at hpow; rw [hpow]
  · simpa only [pow_one] using hpow
/-- Whenever `drazinIndex A ≤ 1` and `X` is a G-Drazin inverse of `A`,
`X * A = drazinInverse A * A`. -/
theorem IsGDrazinInverse.mul_self_eq_drazinInverse_mul_of_drazinIndex_le_one {A X : Matrix n n ℂ}
    (hA : drazinIndex A ≤ 1) (hX : IsGDrazinInverse A X) : X * A = drazinInverse A * A := by
  have hpow := hX.mul_pow_drazinIndex
  interval_cases drazinIndex A
  · simp only [pow_zero, Matrix.mul_one] at hpow; rw [hpow]
  · simpa only [pow_one] using hpow
/-- Whenever `drazinIndex A ≤ 1`, every G-Drazin inverse `X` of `A` commutes with `A`. -/
theorem IsGDrazinInverse.commute_of_drazinIndex_le_one {A X : Matrix n n ℂ}
    (hA : drazinIndex A ≤ 1) (hX : IsGDrazinInverse A X) : A * X = X * A := by
  rw [hX.mul_eq_mul_drazinInverse_of_drazinIndex_le_one hA,
    hX.mul_self_eq_drazinInverse_mul_of_drazinIndex_le_one hA, Matrix.mul_drazinInverse_comm]

end GDrazinInverse

/-! ### 4. Idempotent and oblique-projection helpers for inner inverses -/

section ProjectorHelpers

/-- For any idempotent matrix `P : Matrix n n ℂ` (`P * P = P`), its column space and null space are
complementary subspaces of `n → ℂ`. -/
theorem isCompl_range_ker_of_mul_self_eq {n : Type*} [Fintype n] {P : Matrix n n ℂ}
    (hP : P * P = P) : IsCompl (LinearMap.range P.mulVecLin) (LinearMap.ker P.mulVecLin) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.eq_bot_iff]; rintro x ⟨⟨y, rfl⟩, hx⟩
    change P *ᵥ (P *ᵥ y) = 0 at hx; rwa [mulVec_mulVec, hP] at hx
  · rw [Submodule.eq_top_iff']; intro x
    have hmem1 : P *ᵥ x ∈ LinearMap.range P.mulVecLin := ⟨x, rfl⟩
    have hmem2 : x - P *ᵥ x ∈ LinearMap.ker P.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hP, sub_self]
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hmem1 hmem2
/-- If `P * P = P`, then `P * X = X` holds if and only if
`LinearMap.range X.mulVecLin ≤ LinearMap.range P.mulVecLin`. -/
theorem mul_eq_right_iff_range_le_of_mul_self_eq {n k : Type*} [Fintype n] [Fintype k]
    {P : Matrix n n ℂ} {X : Matrix n k ℂ} (hP : P * P = P) :
    P * X = X ↔ LinearMap.range X.mulVecLin ≤ LinearMap.range P.mulVecLin := by
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩; exact ⟨X *ᵥ v, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h]⟩
  · classical
    have hmv : ∀ v : k → ℂ, (P * X) *ᵥ v = X *ᵥ v := fun v ↦ by
      obtain ⟨w, hw⟩ := hle ⟨v, rfl⟩
      change P *ᵥ w = X *ᵥ v at hw
      rw [← mulVec_mulVec, ← hw, mulVec_mulVec, hP]
    ext i j; simpa only [mulVec_single_one, col_apply] using congrFun (hmv (Pi.single j 1)) i
/-- If `P * P = P` and `LinearMap.range X.mulVecLin ≤ LinearMap.range P.mulVecLin`, then
`P * X = X`. -/
theorem mul_eq_right_of_mul_self_eq_of_range_le {n k : Type*} [Fintype n] [Fintype k]
    {P : Matrix n n ℂ} {X : Matrix n k ℂ} (hP : P * P = P)
    (hr : LinearMap.range X.mulVecLin ≤ LinearMap.range P.mulVecLin) : P * X = X :=
  (mul_eq_right_iff_range_le_of_mul_self_eq hP).mpr hr
/-- If `P * P = P`, then `X * P = X` holds if and only if
`LinearMap.ker P.mulVecLin ≤ LinearMap.ker X.mulVecLin`. -/
theorem mul_eq_left_iff_ker_le_of_mul_self_eq {n k : Type*} [Fintype n]
    {P : Matrix n n ℂ} {X : Matrix k n ℂ} (hP : P * P = P) :
    X * P = X ↔ LinearMap.ker P.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  refine ⟨fun h v hv ↦ ?_, fun hle ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢; rw [← h, ← mulVec_mulVec, hv, mulVec_zero]
  · classical
    have hmv : ∀ v : n → ℂ, (X * P) *ᵥ v = X *ᵥ v := fun v ↦ by
      have hker : v - P *ᵥ v ∈ LinearMap.ker P.mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hP, sub_self]
      have hXker := hle hker
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, sub_eq_zero] at hXker
      exact hXker.symm
    ext i j; simpa only [mulVec_single_one, col_apply] using congrFun (hmv (Pi.single j 1)) i
/-- If `P * P = P` and `LinearMap.ker P.mulVecLin ≤ LinearMap.ker X.mulVecLin`, then
`X * P = X`. -/
theorem mul_eq_left_of_mul_self_eq_of_ker_le {n k : Type*} [Fintype n]
    {P : Matrix n n ℂ} {X : Matrix k n ℂ} (hP : P * P = P)
    (hk : LinearMap.ker P.mulVecLin ≤ LinearMap.ker X.mulVecLin) : X * P = X :=
  (mul_eq_left_iff_ker_le_of_mul_self_eq hP).mpr hk

/-- For any inner `{1}`-inverse `G` of `A`, the column space of `A * G` equals the column space of
`A`. -/
theorem range_mul_of_isInnerInverse {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {G : Matrix n m ℂ} (hG : A.IsInnerInverse G) :
    LinearMap.range (A * G).mulVecLin = LinearMap.range A.mulVecLin := by
  refine le_antisymm (by rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _) ?_
  conv_lhs => rw [← hG.mul_mul_eq_self]
  rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range A.mulVecLin (A * G).mulVecLin
/-- For any inner `{1}`-inverse `G` of `A`, the null space of `G * A` equals the null space of
`A`. -/
theorem ker_mul_of_isInnerInverse {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {G : Matrix n m ℂ} (hG : A.IsInnerInverse G) :
    LinearMap.ker (G * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  refine le_antisymm ?_ (by rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp _ _)
  conv_rhs => rw [← hG.mul_mul_assoc]
  rw [mulVecLin_mul A (G * A)]; exact LinearMap.ker_le_ker_comp (G * A).mulVecLin A.mulVecLin
/-- For any inner `{1}`-inverse `G` of `A`, `LinearMap.range A.mulVecLin` and
`LinearMap.ker (A * G).mulVecLin` are complementary subspaces. -/
theorem isCompl_range_ker_mul_of_isInnerInverse {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {G : Matrix n m ℂ} (hG : A.IsInnerInverse G) :
    IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker (A * G).mulVecLin) :=
  range_mul_of_isInnerInverse hG ▸ isCompl_range_ker_of_mul_self_eq hG.isIdempotentElem_mul_left
/-- For any inner `{1}`-inverse `G` of `A`, `A * G` is the oblique projection onto
`LinearMap.range A.mulVecLin` along `LinearMap.ker (A * G).mulVecLin`. -/
theorem mul_eq_projAlong_of_isInnerInverse {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℂ} {G : Matrix n m ℂ} (hG : A.IsInnerInverse G) :
    A * G = Matrix.projAlong (LinearMap.range A.mulVecLin) (LinearMap.ker (A * G).mulVecLin)
      (isCompl_range_ker_mul_of_isInnerInverse hG) :=
  (Matrix.eq_projAlong_iff (isCompl_range_ker_mul_of_isInnerInverse hG)).mp
    ⟨hG.isIdempotentElem_mul_left, range_mul_of_isInnerInverse hG, rfl⟩
/-- For any inner `{1}`-inverse `G` of `A`, `LinearMap.range (G * A).mulVecLin` and
`LinearMap.ker A.mulVecLin` are complementary subspaces. -/
theorem isCompl_range_mul_ker_of_isInnerInverse {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {G : Matrix n m ℂ} (hG : A.IsInnerInverse G) :
    IsCompl (LinearMap.range (G * A).mulVecLin) (LinearMap.ker A.mulVecLin) :=
  ker_mul_of_isInnerInverse hG ▸ isCompl_range_ker_of_mul_self_eq hG.isIdempotentElem_mul_right
/-- For any inner `{1}`-inverse `G` of `A`, `G * A` is the oblique projection onto
`LinearMap.range (G * A).mulVecLin` along `LinearMap.ker A.mulVecLin`. -/
theorem mul_left_eq_projAlong_of_isInnerInverse {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℂ} {G : Matrix n m ℂ} (hG : A.IsInnerInverse G) :
    G * A = Matrix.projAlong (LinearMap.range (G * A).mulVecLin) (LinearMap.ker A.mulVecLin)
      (isCompl_range_mul_ker_of_isInnerInverse hG) :=
  (Matrix.eq_projAlong_iff (isCompl_range_mul_ker_of_isInnerInverse hG)).mp
    ⟨hG.isIdempotentElem_mul_right, rfl, ker_mul_of_isInnerInverse hG⟩

end ProjectorHelpers

/-! ### 5. Drazin's `(B, C)`-inverse and uniqueness -/

section BCInverse

variable {n : Type*} [Fintype n]

/-- A matrix `X : Matrix n n ℂ` is the **`(B, C)`-inverse** of `A : Matrix n n ℂ` if
`X * A * B = B`, `C * A * X = C`, `LinearMap.ker C.mulVecLin ≤ LinearMap.ker X.mulVecLin`, and
`LinearMap.range X.mulVecLin ≤ LinearMap.range B.mulVecLin`. -/
def IsBCInverse (A B C X : Matrix n n ℂ) : Prop :=
  X * A * B = B ∧ C * A * X = C ∧ LinearMap.ker C.mulVecLin ≤ LinearMap.ker X.mulVecLin ∧
    LinearMap.range X.mulVecLin ≤ LinearMap.range B.mulVecLin
theorem isBCInverse_def (A B C X : Matrix n n ℂ) :
    IsBCInverse A B C X ↔
      X * A * B = B ∧ C * A * X = C ∧ LinearMap.ker C.mulVecLin ≤ LinearMap.ker X.mulVecLin ∧
        LinearMap.range X.mulVecLin ≤ LinearMap.range B.mulVecLin := Iff.rfl
@[simp, grind =] theorem isBCInverse_iff {A B C X : Matrix n n ℂ} :
    IsBCInverse A B C X ↔
      X * A * B = B ∧ C * A * X = C ∧ LinearMap.ker C.mulVecLin ≤ LinearMap.ker X.mulVecLin ∧
        LinearMap.range X.mulVecLin ≤ LinearMap.range B.mulVecLin := Iff.rfl
/-- Every `(B, C)`-inverse `X` of `A` is an outer `{2}`-inverse of `A`. -/
theorem IsBCInverse.isOuterInverse {A B C X : Matrix n n ℂ} (hX : IsBCInverse A B C X) :
    A.IsOuterInverse X := by
  have hBX : B * B.pinv * X = X := Matrix.range_le_iff_mul_pinv_mul.mp hX.2.2.2
  rw [Matrix.isOuterInverse_iff]
  calc X * A * X = X * A * (B * B.pinv * X) := by conv_lhs => enter [2]; rw [← hBX]
    _ = (X * A * B) * B.pinv * X := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hX.1, hBX]
/-- **Uniqueness of `(B, C)`-inverses**: for any `A B C : Matrix n n ℂ`, at most one matrix `X`
satisfies `IsBCInverse A B C X`. -/
theorem IsBCInverse.unique {A B C X Y : Matrix n n ℂ}
    (hX : IsBCInverse A B C X) (hY : IsBCInverse A B C Y) : X = Y := by
  have hBY : B * B.pinv * Y = Y := Matrix.range_le_iff_mul_pinv_mul.mp hY.2.2.2
  have hXC : X * C.pinv * C = X := Matrix.ker_le_iff_mul_pinv_mul.mp hX.2.2.1
  calc X = X * C.pinv * C := hXC.symm
    _ = X * C.pinv * (C * A * Y) := by rw [hY.2.1]
    _ = (X * C.pinv * C) * A * Y := by simp only [Matrix.mul_assoc]
    _ = X * A * (B * B.pinv * Y) := by rw [hXC, hBY]
    _ = (X * A * B) * B.pinv * Y := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hX.1, hBY]

end BCInverse

/-! ### 6. Left and right sharp partial orders and `GroupMatrix` -/

section SharpPartialOrders

variable {n : Type*} [Fintype n]

private lemma range_conjTranspose_le_iff_ker_le {X Y : Matrix n n ℂ} :
    LinearMap.range Xᴴ.mulVecLin ≤ LinearMap.range Yᴴ.mulVecLin ↔
      LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  rw [Matrix.range_le_iff_mul_pinv_mul, Matrix.ker_le_iff_mul_pinv_mul]
  have hY : Yᴴ * Yᴴ.pinv = Y.pinv * Y := by
    rw [Matrix.pinv_conjTranspose, ← conjTranspose_mul, (Matrix.isHermitian_pinv_mul Y).eq]
  rw [hY, ← conjTranspose_inj, conjTranspose_mul, conjTranspose_conjTranspose,
    (Matrix.isHermitian_pinv_mul Y).eq, ← Matrix.mul_assoc]

variable [DecidableEq n]

/-- **Left sharp relation** $A {\#}\leq B$ on `Matrix n n ℂ`: `A ^ 2 = A * B` and
`LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin`. -/
def IsLeftSharpLe (A B : Matrix n n ℂ) : Prop :=
  A ^ 2 = A * B ∧ LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin
theorem isLeftSharpLe_def (A B : Matrix n n ℂ) :
    IsLeftSharpLe A B ↔ A ^ 2 = A * B ∧ LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin :=
  Iff.rfl
@[simp, grind =] theorem isLeftSharpLe_iff {A B : Matrix n n ℂ} :
    IsLeftSharpLe A B ↔ A ^ 2 = A * B ∧ LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin :=
  Iff.rfl

/-- **Right sharp relation** $A \leq{\#} B$ on `Matrix n n ℂ`: `A ^ 2 = B * A` and
`LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range Bᴴ.mulVecLin`. -/
def IsRightSharpLe (A B : Matrix n n ℂ) : Prop :=
  A ^ 2 = B * A ∧ LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range Bᴴ.mulVecLin
theorem isRightSharpLe_def (A B : Matrix n n ℂ) :
    IsRightSharpLe A B ↔
      A ^ 2 = B * A ∧ LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range Bᴴ.mulVecLin := Iff.rfl
@[simp, grind =] theorem isRightSharpLe_iff {A B : Matrix n n ℂ} :
    IsRightSharpLe A B ↔
      A ^ 2 = B * A ∧ LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range Bᴴ.mulVecLin := Iff.rfl
/-- Kernel reformulation of `IsRightSharpLe`: `A ^ 2 = B * A` and
`LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin`. -/
theorem isRightSharpLe_iff_sq_eq_and_ker_le {A B : Matrix n n ℂ} :
    IsRightSharpLe A B ↔ A ^ 2 = B * A ∧ LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  rw [isRightSharpLe_iff, range_conjTranspose_le_iff_ker_le]
/-- **Conjugate-transpose duality between right and left sharp orders**: `IsRightSharpLe A B` holds
if and only if `IsLeftSharpLe Aᴴ Bᴴ`. -/
theorem isRightSharpLe_iff_conjTranspose {A B : Matrix n n ℂ} :
    IsRightSharpLe A B ↔ IsLeftSharpLe Aᴴ Bᴴ := by
  rw [isRightSharpLe_iff, isLeftSharpLe_iff, ← conjTranspose_pow, ← conjTranspose_mul,
    conjTranspose_inj]
/-- Symmetric conjugate-transpose duality `IsLeftSharpLe A B ↔ IsRightSharpLe Aᴴ Bᴴ`. -/
theorem isLeftSharpLe_iff_conjTranspose {A B : Matrix n n ℂ} :
    IsLeftSharpLe A B ↔ IsRightSharpLe Aᴴ Bᴴ := by
  rw [isRightSharpLe_iff_conjTranspose, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
/-- Reflexivity of `IsLeftSharpLe`. -/
theorem isLeftSharpLe_refl (A : Matrix n n ℂ) : IsLeftSharpLe A A := ⟨sq A, le_rfl⟩
/-- Reflexivity of `IsRightSharpLe`. -/
theorem isRightSharpLe_refl (A : Matrix n n ℂ) : IsRightSharpLe A A := ⟨sq A, le_rfl⟩

/-- Antisymmetry of `IsLeftSharpLe` when `drazinIndex A ≤ 1`. -/
theorem isLeftSharpLe_antisymm {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (hAB : IsLeftSharpLe A B) (hBA : IsLeftSharpLe B A) : A = B := by
  have hABA : A * drazinInverse A * A = A :=
    (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hA).mul_drazinInverse_mul
  have hAAB : A * A.pinv * B = B := Matrix.range_le_iff_mul_pinv_mul.mp hBA.2
  have h1 : A * drazinInverse A * B = A := by
    calc A * drazinInverse A * B = drazinInverse A * A ^ 2 := by
            rw [Matrix.mul_drazinInverse_comm, Matrix.mul_assoc, ← hAB.1]
      _ = A := by rw [sq, ← Matrix.mul_assoc, ← Matrix.mul_drazinInverse_comm, hABA]
  have h2 : A * drazinInverse A * B = B := by
    calc A * drazinInverse A * B = A * drazinInverse A * (A * A.pinv * B) := by rw [hAAB]
      _ = B := by rw [← Matrix.mul_assoc (A * drazinInverse A), ← Matrix.mul_assoc, hABA, hAAB]
  exact h1.symm.trans h2
/-- Antisymmetry of `IsRightSharpLe` when `drazinIndex A ≤ 1`. -/
theorem isRightSharpLe_antisymm {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (hAB : IsRightSharpLe A B) (hBA : IsRightSharpLe B A) : A = B := by
  have hA' : drazinIndex Aᴴ ≤ 1 := by rwa [Matrix.drazinIndex_conjTranspose]
  exact conjTranspose_inj.mp (isLeftSharpLe_antisymm hA'
    (isRightSharpLe_iff_conjTranspose.mp hAB) (isRightSharpLe_iff_conjTranspose.mp hBA))
/-- Transitivity of `IsLeftSharpLe` when `drazinIndex A ≤ 1`. -/
theorem isLeftSharpLe_trans {A B C : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (hAB : IsLeftSharpLe A B) (hBC : IsLeftSharpLe B C) : IsLeftSharpLe A C := by
  have hABA : A * drazinInverse A * A = A :=
    (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hA).mul_drazinInverse_mul
  have hdAB : drazinInverse A * A * B = A := by
    calc drazinInverse A * A * B = drazinInverse A * A ^ 2 := by rw [Matrix.mul_assoc, ← hAB.1]
      _ = A := by rw [sq, ← Matrix.mul_assoc, ← Matrix.mul_drazinInverse_comm, hABA]
  refine ⟨?_, hAB.2.trans hBC.2⟩
  calc A ^ 2 = (drazinInverse A * A * B) * B := by rw [hdAB, hAB.1]
    _ = drazinInverse A * A * (B * C) := by rw [Matrix.mul_assoc, ← sq, hBC.1]
    _ = A * C := by rw [← Matrix.mul_assoc, hdAB]
/-- Transitivity of `IsRightSharpLe` when `drazinIndex A ≤ 1`. -/
theorem isRightSharpLe_trans {A B C : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (hAB : IsRightSharpLe A B) (hBC : IsRightSharpLe B C) : IsRightSharpLe A C := by
  have hA' : drazinIndex Aᴴ ≤ 1 := by rwa [Matrix.drazinIndex_conjTranspose]
  exact isRightSharpLe_iff_conjTranspose.mpr (isLeftSharpLe_trans hA'
    (isRightSharpLe_iff_conjTranspose.mp hAB) (isRightSharpLe_iff_conjTranspose.mp hBC))

end SharpPartialOrders

section GroupMatrixOrders

/-- The subtype $\mathbb{C}^{\mathrm{GM}}_n$ of group-invertible `n × n` complex matrices (matrices
of Drazin index at most `1`). -/
def GroupMatrix (n : Type*) [Fintype n] [DecidableEq n] : Type _ :=
  {A : Matrix n n ℂ // drazinIndex A ≤ 1}
theorem groupMatrix_def (n : Type*) [Fintype n] [DecidableEq n] :
    GroupMatrix n = {A : Matrix n n ℂ // drazinIndex A ≤ 1} := rfl
/-- The **left sharp partial order** on `GroupMatrix n` ($\mathbb{C}^{\mathrm{GM}}_n$), given as an
explicit `PartialOrder` value rather than a global typeclass instance so that both left and right
sharp orders coexist without diamond conflicts. -/
@[instance_reducible] def leftSharpPartialOrder (n : Type*) [Fintype n] [DecidableEq n] :
    PartialOrder (GroupMatrix n) where
  le A B := IsLeftSharpLe A.1 B.1
  lt A B := IsLeftSharpLe A.1 B.1 ∧ ¬ IsLeftSharpLe B.1 A.1
  le_refl A := by exact isLeftSharpLe_refl A.1
  le_trans A B C hAB hBC := by exact isLeftSharpLe_trans A.2 hAB hBC
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm A B hAB hBA := by exact Subtype.ext (isLeftSharpLe_antisymm A.2 hAB hBA)
theorem leftSharpPartialOrder_le_def {n : Type*} [Fintype n] [DecidableEq n] (A B : GroupMatrix n) :
    (leftSharpPartialOrder n).le A B ↔ IsLeftSharpLe A.1 B.1 := Iff.rfl
@[simp, grind =] theorem leftSharpPartialOrder_le_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A B : GroupMatrix n} :
    (leftSharpPartialOrder n).le A B ↔ IsLeftSharpLe A.1 B.1 := Iff.rfl

/-- The **right sharp partial order** on `GroupMatrix n` ($\mathbb{C}^{\mathrm{GM}}_n$), given as an
explicit `PartialOrder` value rather than a global typeclass instance. -/
@[instance_reducible] def rightSharpPartialOrder (n : Type*) [Fintype n] [DecidableEq n] :
    PartialOrder (GroupMatrix n) where
  le A B := IsRightSharpLe A.1 B.1
  lt A B := IsRightSharpLe A.1 B.1 ∧ ¬ IsRightSharpLe B.1 A.1
  le_refl A := by exact isRightSharpLe_refl A.1
  le_trans A B C hAB hBC := by exact isRightSharpLe_trans A.2 hAB hBC
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm A B hAB hBA := by exact Subtype.ext (isRightSharpLe_antisymm A.2 hAB hBA)
theorem rightSharpPartialOrder_le_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : GroupMatrix n) : (rightSharpPartialOrder n).le A B ↔ IsRightSharpLe A.1 B.1 := Iff.rfl
@[simp, grind =] theorem rightSharpPartialOrder_le_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A B : GroupMatrix n} : (rightSharpPartialOrder n).le A B ↔ IsRightSharpLe A.1 B.1 := Iff.rfl

end GroupMatrixOrders

/-! ### 7. Binary relations `≤^{D,-}` and `≤^{-,D}` and sharp-order bridges -/

section DOneRelations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Binary relation $A \leq^{D,-} B$ on `Matrix n n ℂ`: there exists a D1 inverse `X` of `A` such
that `X * A = X * B` and `A * X = B * X`. -/
def IsDOneLe (A B : Matrix n n ℂ) : Prop :=
  ∃ X, IsDOneInverse A X ∧ X * A = X * B ∧ A * X = B * X
theorem isDOneLe_def (A B : Matrix n n ℂ) :
    IsDOneLe A B ↔ ∃ X, IsDOneInverse A X ∧ X * A = X * B ∧ A * X = B * X := Iff.rfl
@[simp, grind =] theorem isDOneLe_iff {A B : Matrix n n ℂ} :
    IsDOneLe A B ↔ ∃ X, IsDOneInverse A X ∧ X * A = X * B ∧ A * X = B * X := Iff.rfl

/-- Dual binary relation $A \leq^{-,D} B$ on `Matrix n n ℂ`: there exists a 1D inverse `X` of `A`
such that `A * X = B * X` and `X * A = X * B`. -/
def IsOneDLe (A B : Matrix n n ℂ) : Prop :=
  ∃ X, IsOneDInverse A X ∧ A * X = B * X ∧ X * A = X * B
theorem isOneDLe_def (A B : Matrix n n ℂ) :
    IsOneDLe A B ↔ ∃ X, IsOneDInverse A X ∧ A * X = B * X ∧ X * A = X * B := Iff.rfl
@[simp, grind =] theorem isOneDLe_iff {A B : Matrix n n ℂ} :
    IsOneDLe A B ↔ ∃ X, IsOneDInverse A X ∧ A * X = B * X ∧ X * A = X * B := Iff.rfl

/-- Conjugate-transpose duality `IsDOneLe A B ↔ IsOneDLe Aᴴ Bᴴ`. -/
theorem isDOneLe_iff_conjTranspose {A B : Matrix n n ℂ} :
    IsDOneLe A B ↔ IsOneDLe Aᴴ Bᴴ := by
  refine ⟨fun ⟨X, hX, h1, h2⟩ ↦ ⟨Xᴴ, isOneDInverse_conjTranspose_iff.mpr hX,
    by simpa only [conjTranspose_mul] using congrArg conjTranspose h1,
    by simpa only [conjTranspose_mul] using congrArg conjTranspose h2⟩,
    fun ⟨X, hX, h1, h2⟩ ↦ ⟨Xᴴ,
      by simpa only [conjTranspose_conjTranspose] using isDOneInverse_conjTranspose_iff.mpr hX,
      by simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
        congrArg conjTranspose h1,
      by simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
        congrArg conjTranspose h2⟩⟩
/-- Symmetric conjugate-transpose duality `IsOneDLe A B ↔ IsDOneLe Aᴴ Bᴴ`. -/
theorem isOneDLe_iff_conjTranspose {A B : Matrix n n ℂ} :
    IsOneDLe A B ↔ IsDOneLe Aᴴ Bᴴ := by
  rw [isDOneLe_iff_conjTranspose, conjTranspose_conjTranspose, conjTranspose_conjTranspose]

/-- If `drazinIndex A ≤ 1` and `IsDOneLe A B` ($A \leq^{D,-} B$), then `IsRightSharpLe A B`
($A \leq{\#} B$). -/
theorem isRightSharpLe_of_isDOneLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (h : IsDOneLe A B) : IsRightSharpLe A B := by
  obtain ⟨_, ⟨G, hG, rfl⟩, hXAB, hAXB⟩ := h
  have hABA : A * drazinInverse A * A = A :=
    (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hA).mul_drazinInverse_mul
  have hXA : dOneInverse A G * A = drazinInverse A * A := dOneInverse_mul_of_isInnerInverse hG
  have hBA : A ^ 2 = B * A := by
    symm
    calc B * A = B * ((A * drazinInverse A) * A) := by conv_lhs => enter [2]; rw [← hABA]
      _ = (A * dOneInverse A G) * A * A := by
          rw [Matrix.mul_drazinInverse_comm, ← hXA, ← Matrix.mul_assoc B, ← Matrix.mul_assoc, hAXB]
      _ = A ^ 2 := by rw [Matrix.mul_assoc A, hXA, ← Matrix.mul_assoc A, hABA, sq]
  have hAXB' : A = (A * dOneInverse A G) * B := by
    calc A = A * (drazinInverse A * A) := by rw [← Matrix.mul_assoc, hABA]
      _ = (A * dOneInverse A G) * B := by rw [← hXA, hXAB, ← Matrix.mul_assoc]
  refine ⟨hBA, ?_⟩
  have hct : Aᴴ = Bᴴ * (A * dOneInverse A G)ᴴ := by
    simpa only [conjTranspose_mul] using congrArg conjTranspose hAXB'
  rw [hct, mulVecLin_mul]; exact LinearMap.range_comp_le_range _ Bᴴ.mulVecLin
/-- Dual sharp-order implication: if `drazinIndex A ≤ 1` and `IsOneDLe A B` ($A \leq^{-,D} B$), then
`IsLeftSharpLe A B` ($A {\#}\leq B$). -/
theorem isLeftSharpLe_of_isOneDLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (h : IsOneDLe A B) : IsLeftSharpLe A B := by
  have hA' : drazinIndex Aᴴ ≤ 1 := by rwa [Matrix.drazinIndex_conjTranspose]
  simpa only [isRightSharpLe_iff_conjTranspose, conjTranspose_conjTranspose] using
    isRightSharpLe_of_isDOneLe hA' (isOneDLe_iff_conjTranspose.mp h)

/-- If `drazinIndex A ≤ 1` and `IsRightSharpLe A B` ($A \leq{\#} B$), then there exists an inner
`{1}`-inverse `G` of `A` satisfying `A * G = B * G` and `G * A = G * B` (explicitly witnessed by
`drazinInverse A * A * B.pinv`). -/
theorem exists_isInnerInverse_of_isRightSharpLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (h : IsRightSharpLe A B) :
    ∃ G, A.IsInnerInverse G ∧ A * G = B * G ∧ G * A = G * B := by
  obtain ⟨hsq, hker⟩ := isRightSharpLe_iff_sq_eq_and_ker_le.mp h
  have hABA : A * drazinInverse A * A = A :=
    (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hA).mul_drazinInverse_mul
  have hABB : A * B.pinv * B = A := Matrix.ker_le_iff_mul_pinv_mul.mp hker
  have hBAd : B * (A * drazinInverse A) = A := by
    calc B * (A * drazinInverse A) = A ^ 2 * drazinInverse A := by rw [← Matrix.mul_assoc, ← hsq]
      _ = A := by
          rw [sq, Matrix.mul_assoc, Matrix.mul_drazinInverse_comm, ← Matrix.mul_assoc, hABA]
  let G : Matrix n n ℂ := drazinInverse A * A * B.pinv
  have hGB : G * B = drazinInverse A * A := by
    calc drazinInverse A * A * B.pinv * B
        = drazinInverse A * (A * B.pinv * B) := by simp only [Matrix.mul_assoc]
      _ = drazinInverse A * A := by rw [hABB]
  have hGA : G * A = drazinInverse A * A := by
    calc G * A = (G * B) * (A * drazinInverse A) := by
            conv_lhs => enter [2]; rw [← hBAd]
            rw [← Matrix.mul_assoc]
      _ = (drazinInverse A * A * drazinInverse A) * A := by
            rw [hGB, Matrix.mul_drazinInverse_comm]; simp only [Matrix.mul_assoc]
      _ = drazinInverse A * A := by rw [drazinInverse_mul_self]
  have hAG : A * G = A * B.pinv := by dsimp [G]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hABA]
  have hBG : B * G = A * B.pinv := by
    calc B * (drazinInverse A * A * B.pinv)
        = (B * (A * drazinInverse A)) * B.pinv := by
            rw [Matrix.mul_drazinInverse_comm]; simp only [Matrix.mul_assoc]
      _ = A * B.pinv := by rw [hBAd]
  refine ⟨G, Matrix.isInnerInverse_iff.mpr ?_, hAG.trans hBG.symm, hGA.trans hGB.symm⟩
  rw [Matrix.mul_assoc, hGA, ← Matrix.mul_assoc, hABA]
/-- Dual inner-inverse alignment witness: if `drazinIndex A ≤ 1` and `IsLeftSharpLe A B`
($A {\#}\leq B$), then there exists an inner `{1}`-inverse `G` of `A` satisfying `A * G = B * G`
and `G * A = G * B`. -/
theorem exists_isInnerInverse_of_isLeftSharpLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1)
    (h : IsLeftSharpLe A B) :
    ∃ G, A.IsInnerInverse G ∧ A * G = B * G ∧ G * A = G * B := by
  have hA' : drazinIndex Aᴴ ≤ 1 := by rwa [Matrix.drazinIndex_conjTranspose]
  obtain ⟨G₀, hG₀, h1, h2⟩ :=
    exists_isInnerInverse_of_isRightSharpLe hA' (isLeftSharpLe_iff_conjTranspose.mp h)
  exact ⟨G₀ᴴ,
    by simpa only [conjTranspose_conjTranspose] using
      Matrix.isInnerInverse_conjTranspose_iff.mpr hG₀,
    by simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose h2,
    by simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose h1⟩

/-- Equivalence `IsDOneLe A B ↔ IsRightSharpLe A B` when `drazinIndex A ≤ 1`. -/
theorem isDOneLe_iff_isRightSharpLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1) :
    IsDOneLe A B ↔ IsRightSharpLe A B := by
  refine ⟨isRightSharpLe_of_isDOneLe hA, fun h ↦ ?_⟩
  obtain ⟨G, hG, hAG, hGA⟩ := exists_isInnerInverse_of_isRightSharpLe hA h
  have hABA : A * drazinInverse A * A = A :=
    (Matrix.isGroupInvertible_iff_drazinIndex_le_one.mpr hA).mul_drazinInverse_mul
  refine ⟨dOneInverse A G, isDOneInverse_dOneInverse hG, ?_, ?_⟩
  · rw [dOneInverse_def, Matrix.mul_assoc (drazinInverse A * A), hGA, ← Matrix.mul_assoc]
  · have hAX : A * dOneInverse A G = A * G := by
      rw [dOneInverse_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hABA]
    have hBAd : B * (drazinInverse A * A) = A := by
      calc B * (drazinInverse A * A)
          = A ^ 2 * drazinInverse A := by
              rw [← Matrix.mul_drazinInverse_comm, ← Matrix.mul_assoc, ← h.1]
        _ = A := by
              rw [sq, Matrix.mul_assoc, Matrix.mul_drazinInverse_comm, ← Matrix.mul_assoc, hABA]
    rw [hAX, dOneInverse_def, ← Matrix.mul_assoc B, hBAd]
/-- Dual equivalence `IsOneDLe A B ↔ IsLeftSharpLe A B` when `drazinIndex A ≤ 1`. -/
theorem isOneDLe_iff_isLeftSharpLe {A B : Matrix n n ℂ} (hA : drazinIndex A ≤ 1) :
    IsOneDLe A B ↔ IsLeftSharpLe A B := by
  have hA' : drazinIndex Aᴴ ≤ 1 := by rwa [Matrix.drazinIndex_conjTranspose]
  rw [isOneDLe_iff_conjTranspose, isDOneLe_iff_isRightSharpLe hA',
    ← isLeftSharpLe_iff_conjTranspose]

end DOneRelations

end Papers.arxiv_2402_09699
