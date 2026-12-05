module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. Eshmirzayev, U. Bekbaev, "A description
   of automorphisms and derivations of all two-dimensional algebras over an arbitrary field",
   arXiv:2409.08814, https://arxiv.org/abs/2409.08814. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_08814/README.md.
-/

public import Papers.arxiv_2409_08814.CanonicalAlgebras

/-!
# Canonical Classification Tags and Parameter Isomorphism Relations (`SameClass`)

This module defines the canonical classification inductive tags `ClassFormCharNe`,
`ClassFormCharTwo`, and `ClassFormCharThree` together with their structure-constants maps
`toStructMatrix`, non-trivial multiplication lemmas `isNonZeroMul`, and parameter isomorphism
relations `SameClass` for Theorems 2.5–2.7 of Sh. Eshmirzayev and U. Bekbaev, *A Description of
Automorphisms and Derivations of All Two-Dimensional Algebras over an Arbitrary Field*
(`arXiv:2409.08814`, under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2409_08814.ClassFormCharNe`,
  `Papers.arxiv_2409_08814.ClassFormCharNe.toStructMatrix`,
  `Papers.arxiv_2409_08814.ClassFormCharNe.isNonZeroMul`,
  `Papers.arxiv_2409_08814.ClassFormCharNe.SameClass`: Theorem 2.5 ($\mathrm{Char}(F) \neq 2, 3$).
- `Papers.arxiv_2409_08814.ClassFormCharTwo`,
  `Papers.arxiv_2409_08814.ClassFormCharTwo.toStructMatrix`,
  `Papers.arxiv_2409_08814.ClassFormCharTwo.isNonZeroMul`,
  `Papers.arxiv_2409_08814.ClassFormCharTwo.SameClass`: Theorem 2.6 ($\mathrm{Char}(F) = 2$).
- `Papers.arxiv_2409_08814.ClassFormCharThree`,
  `Papers.arxiv_2409_08814.ClassFormCharThree.toStructMatrix`,
  `Papers.arxiv_2409_08814.ClassFormCharThree.isNonZeroMul`,
  `Papers.arxiv_2409_08814.ClassFormCharThree.SameClass`: Theorem 2.7 ($\mathrm{Char}(F) = 3$).

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, Section 2,
Theorems 2.5–2.7 (lines 99–397).

## Formalization Notes

1. In `ClassFormCharNe.SameClass` (`a10`–`a10`, lines 154–163), $\beta'_1 = 4 - \beta_1$ and
   $\beta'_1 = \beta_1$ are included unconditionally so that $\beta_1 = 4 \simeq 0$ is captured.
2. In `ClassFormCharTwo.SameClass` (`a8`–`a10`, line 293), the Artin–Schreier shift $+ a + a^2$ is
   included in $\beta'_1 = (1 + s) s^{-1} + a + a^2$.
3. In `ClassFormCharThree.SameClass` (`a9`–`a9`, lines 357–366), $\beta'_1 = 2 \beta_1 + 1$ and
   $\beta'_1 = \beta_1$ are included unconditionally so that $\beta_1 = 1 \simeq 0$ is captured.
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra

/-- Canonical classification tag for non-trivial two-dimensional algebras over a field `F` with
$\mathrm{Char}(F) \neq 2, 3$ (Theorem 2.5). -/
inductive ClassFormCharNe (F : Type*) [Zero F] : Type _
  | a1 (α₁ α₂ α₄ β₁ : F)
  | a2 (α₁ α₄ β₂ : F) (hα₄ : α₄ ≠ 0)
  | a3 (α₁ α₄ β₂ : F)
  | a4 (β₁ β₂ : F)
  | a5 (α₁ : F)
  | a6 (α₁ α₄ : F) (hα₄ : α₄ ≠ 0)
  | a7 (α₁ α₄ : F)
  | a8 (β₁ : F)
  | a9
  | a10 (β₁ : F)
  | a11 (β₁ : F)
  | a12 (β₁ : F)

/-- Canonical classification tag for non-trivial two-dimensional algebras over a field `F` with
$\mathrm{Char}(F) = 2$ (Theorem 2.6). -/
inductive ClassFormCharTwo (F : Type*) [Zero F] [One F] : Type _
  | a1 (α₁ α₂ α₄ β₁ : F)
  | a2 (α₁ α₄ β₂ : F) (h : α₄ ≠ 0 ∨ (α₄ = 0 ∧ β₂ = 1))
  | a3 (α₁ α₄ β₂ : F)
  | a4 (α₁ β₁ β₂ : F)
  | a5 (α₁ α₄ : F) (h : α₄ ≠ 0 ∨ (α₁ = 1 ∧ α₄ = 0))
  | a6 (α₁ α₄ : F)
  | a7 (α₁ β₁ : F)
  | a8 (β₁ : F)
  | a9 (β₁ : F)
  | a10 (β₁ : F)
  | a11 (β₁ : F)

/-- Canonical classification tag for non-trivial two-dimensional algebras over a field `F` with
$\mathrm{Char}(F) = 3$ (Theorem 2.7). -/
inductive ClassFormCharThree (F : Type*) [Zero F] : Type _
  | a1 (α₁ α₂ α₄ β₁ : F)
  | a2 (α₁ α₄ β₂ : F) (hα₄ : α₄ ≠ 0)
  | a3 (α₁ α₄ β₂ : F)
  | a4 (β₁ β₂ : F)
  | a5 (α₁ : F)
  | a6 (α₁ α₄ : F) (hα₄ : α₄ ≠ 0)
  | a7 (α₁ α₄ : F)
  | a8 (β₁ : F)
  | a9 (β₁ : F)
  | a10 (β₁ : F)
  | a11 (β₁ : F)

namespace ClassFormCharNe

variable {F : Type*} [Field F]

/-- Structure-constants matrix associated to a Theorem 2.5 canonical tag. -/
@[expose] noncomputable def toStructMatrix : ClassFormCharNe F → StructMatrix F
  | a1 α₁ α₂ α₄ β₁ => algA1 α₁ α₂ α₄ β₁
  | a2 α₁ α₄ β₂ _ => algA2 α₁ α₄ β₂
  | a3 α₁ α₄ β₂ => algA3 α₁ α₄ β₂
  | a4 β₁ β₂ => algA4 β₁ β₂
  | a5 α₁ => algA5 α₁
  | a6 α₁ α₄ _ => algA6 α₁ α₄
  | a7 α₁ α₄ => algA7 α₁ α₄
  | a8 β₁ => algA8 β₁
  | a9 => algA9 F
  | a10 β₁ => algA10 β₁
  | a11 β₁ => algA11 β₁
  | a12 β₁ => algA12 β₁

theorem toStructMatrix_a1 (α₁ α₂ α₄ β₁ : F) :
    (a1 α₁ α₂ α₄ β₁).toStructMatrix = algA1 α₁ α₂ α₄ β₁ := (rfl)
theorem toStructMatrix_a2 (α₁ α₄ β₂ : F) (hα₄ : α₄ ≠ 0) :
    (a2 α₁ α₄ β₂ hα₄).toStructMatrix = algA2 α₁ α₄ β₂ := (rfl)
theorem toStructMatrix_a3 (α₁ α₄ β₂ : F) :
    (a3 α₁ α₄ β₂).toStructMatrix = algA3 α₁ α₄ β₂ := (rfl)
theorem toStructMatrix_a4 (β₁ β₂ : F) : (a4 β₁ β₂).toStructMatrix = algA4 β₁ β₂ := (rfl)
theorem toStructMatrix_a5 (α₁ : F) : (a5 α₁).toStructMatrix = algA5 α₁ := (rfl)
theorem toStructMatrix_a6 (α₁ α₄ : F) (hα₄ : α₄ ≠ 0) :
    (a6 α₁ α₄ hα₄).toStructMatrix = algA6 α₁ α₄ := (rfl)
theorem toStructMatrix_a7 (α₁ α₄ : F) : (a7 α₁ α₄).toStructMatrix = algA7 α₁ α₄ := (rfl)
theorem toStructMatrix_a8 (β₁ : F) : (a8 β₁).toStructMatrix = algA8 β₁ := (rfl)
theorem toStructMatrix_a9 : (a9 (F := F)).toStructMatrix = algA9 F := (rfl)
theorem toStructMatrix_a10 (β₁ : F) : (a10 β₁).toStructMatrix = algA10 β₁ := (rfl)
theorem toStructMatrix_a11 (β₁ : F) : (a11 β₁).toStructMatrix = algA11 β₁ := (rfl)
theorem toStructMatrix_a12 (β₁ : F) : (a12 β₁).toStructMatrix = algA12 β₁ := (rfl)

/-- Every Theorem 2.5 canonical tag defines an algebra with non-trivial multiplication. -/
theorem isNonZeroMul (c : ClassFormCharNe F) :
    NonAssocAlgebra.IsNonZeroMul c.toStructMatrix.Alg := by
  cases c with
  | a1 α₁ α₂ α₄ β₁ =>
    rw [toStructMatrix, algA1_eq_mscA1]; exact StructMatrix.isNonZeroMul_mscA1 α₁ α₂ α₄ β₁
  | a3 α₁ α₄ β₂ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]
    by_cases h : α₁ = 0
    · right; right; right; right; right; right; left; simp [h]
    · left; simpa using h
  | a7 α₁ α₄ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]
    by_cases h : α₁ = 0
    · right; right; right; right; right; left; simp [h]
    · left; simpa using h
  | a11 β₁ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]
    right; right; right; left; simp
  | _ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]
    simp

/-- Parameter isomorphism relation between Theorem 2.5 canonical tags (incorporating Erratum 1 on
`a10`–`a10` and explicit nonzero denominator guards on `a10`–`a11`). -/
@[expose] def SameClass : ClassFormCharNe F → ClassFormCharNe F → Prop
  | a1 α₁ α₂ α₄ β₁, a1 α'₁ α'₂ α'₄ β'₁ =>
    α₁ = α'₁ ∧ α₂ = α'₂ ∧ α₄ = α'₄ ∧ β₁ = β'₁
  | a2 α₁ α₄ β₂ _, a2 α'₁ α'₄ β'₂ _ =>
    α₁ = α'₁ ∧ α₄ = α'₄ ∧ β₂ = β'₂
  | a3 α₁ α₄ β₂, a3 α'₁ α'₄ β'₂ =>
    α₁ = α'₁ ∧ β₂ = β'₂ ∧ ∃ a : F, a ≠ 0 ∧ α'₄ = a ^ 2 * α₄
  | a4 β₁ β₂, a4 β'₁ β'₂ => β₁ = β'₁ ∧ β₂ = β'₂
  | a5 α₁, a5 α'₁ => α₁ = α'₁
  | a6 α₁ α₄ _, a6 α'₁ α'₄ _ => α₁ = α'₁ ∧ α₄ = α'₄
  | a7 α₁ α₄, a7 α'₁ α'₄ =>
    α₁ = α'₁ ∧ ∃ a : F, a ≠ 0 ∧ α'₄ = a ^ 2 * α₄
  | a8 β₁, a8 β'₁ => β₁ = β'₁
  | a9, a9 => True
  | a10 β₁, a10 β'₁ =>
    β'₁ = β₁ ∨ β'₁ = 4 - β₁ ∨
      ∃ a : F, 2 * a + 1 ≠ 0 ∧
        β₁ * a ^ 3 - 3 * a - 1 ≠ 0 ∧
        β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 ∧
        β₁ ^ 2 * a ^ 3 + 6 * β₁ * a ^ 2 + 3 * β₁ * a + β₁ - 2 ≠ 0 ∧
        β'₁ = (β₁ ^ 2 * a ^ 3 + 6 * β₁ * a ^ 2 + 3 * β₁ * a + β₁ - 2) ^ 2 /
          (β₁ * a ^ 2 + β₁ * a + 1) ^ 3
  | a11 β₁, a11 β'₁ =>
    (∃ b : F, b ≠ 0 ∧ β'₁ = b ^ 3 * β₁) ∨ (∃ a : F, a ≠ 0 ∧ β'₁ = a ^ 3 * β₁ ^ 2)
  | a12 β₁, a12 β'₁ =>
    ∃ a : F, a ≠ 0 ∧ β'₁ = a ^ 2 * β₁
  | a10 β₁, a11 β'₁ =>
    ∃ t : F, t ≠ 0 ∧ β'₁ ≠ 0 ∧ β'₁ ^ 2 * t ^ 6 ≠ 1 ∧
      β₁ = β'₁ * t ^ 3 + 2 + (β'₁ * t ^ 3)⁻¹
  | a11 β'₁, a10 β₁ =>
    ∃ t : F, t ≠ 0 ∧ β'₁ ≠ 0 ∧ β'₁ ^ 2 * t ^ 6 ≠ 1 ∧
      β₁ = β'₁ * t ^ 3 + 2 + (β'₁ * t ^ 3)⁻¹
  | a10 β₁, a12 β'₁ =>
    ∃ t s : F, 2 * t - 1 ≠ 0 ∧ 2 * t + 1 ≠ 0 ∧ s ≠ 0 ∧
      β₁ = 2 * (2 * t + 1) ^ 2 * (1 - t) ∧ s ^ 2 * β'₁ = 1 - t ^ 2
  | a12 β'₁, a10 β₁ =>
    ∃ t s : F, 2 * t - 1 ≠ 0 ∧ 2 * t + 1 ≠ 0 ∧ s ≠ 0 ∧
      β₁ = 2 * (2 * t + 1) ^ 2 * (1 - t) ∧ s ^ 2 * β'₁ = 1 - t ^ 2
  | a11 β₁, a12 β'₁ =>
    ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ β₁ = t ^ 3 ∧ β'₁ = -(s ^ 2)
  | a12 β'₁, a11 β₁ =>
    ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ β₁ = t ^ 3 ∧ β'₁ = -(s ^ 2)
  | _, _ => False

end ClassFormCharNe

namespace ClassFormCharTwo

variable {F : Type*} [Field F]

/-- Structure-constants matrix associated to a Theorem 2.6 canonical tag. -/
@[expose] def toStructMatrix : ClassFormCharTwo F → StructMatrix F
  | a1 α₁ α₂ α₄ β₁ => algA1Char2 α₁ α₂ α₄ β₁
  | a2 α₁ α₄ β₂ _ => algA2Char2 α₁ α₄ β₂
  | a3 α₁ α₄ β₂ => algA3Char2 α₁ α₄ β₂
  | a4 α₁ β₁ β₂ => algA4Char2 α₁ β₁ β₂
  | a5 α₁ α₄ _ => algA5Char2 α₁ α₄
  | a6 α₁ α₄ => algA6Char2 α₁ α₄
  | a7 α₁ β₁ => algA7Char2 α₁ β₁
  | a8 β₁ => algA8Char2 β₁
  | a9 β₁ => algA9Char2 β₁
  | a10 β₁ => algA10Char2 β₁
  | a11 β₁ => algA11Char2 β₁

theorem toStructMatrix_a1 (α₁ α₂ α₄ β₁ : F) :
    (a1 α₁ α₂ α₄ β₁).toStructMatrix = algA1Char2 α₁ α₂ α₄ β₁ := (rfl)
theorem toStructMatrix_a2 (α₁ α₄ β₂ : F) (h : α₄ ≠ 0 ∨ (α₄ = 0 ∧ β₂ = 1)) :
    (a2 α₁ α₄ β₂ h).toStructMatrix = algA2Char2 α₁ α₄ β₂ := (rfl)
theorem toStructMatrix_a3 (α₁ α₄ β₂ : F) :
    (a3 α₁ α₄ β₂).toStructMatrix = algA3Char2 α₁ α₄ β₂ := (rfl)
theorem toStructMatrix_a4 (α₁ β₁ β₂ : F) :
    (a4 α₁ β₁ β₂).toStructMatrix = algA4Char2 α₁ β₁ β₂ := (rfl)
theorem toStructMatrix_a5 (α₁ α₄ : F) (h : α₄ ≠ 0 ∨ (α₁ = 1 ∧ α₄ = 0)) :
    (a5 α₁ α₄ h).toStructMatrix = algA5Char2 α₁ α₄ := (rfl)
theorem toStructMatrix_a6 (α₁ α₄ : F) :
    (a6 α₁ α₄).toStructMatrix = algA6Char2 α₁ α₄ := (rfl)
theorem toStructMatrix_a7 (α₁ β₁ : F) :
    (a7 α₁ β₁).toStructMatrix = algA7Char2 α₁ β₁ := (rfl)
theorem toStructMatrix_a8 (β₁ : F) : (a8 β₁).toStructMatrix = algA8Char2 β₁ := (rfl)
theorem toStructMatrix_a9 (β₁ : F) : (a9 β₁).toStructMatrix = algA9Char2 β₁ := (rfl)
theorem toStructMatrix_a10 (β₁ : F) : (a10 β₁).toStructMatrix = algA10Char2 β₁ := (rfl)
theorem toStructMatrix_a11 (β₁ : F) : (a11 β₁).toStructMatrix = algA11Char2 β₁ := (rfl)

/-- Every Theorem 2.6 canonical tag defines an algebra with non-trivial multiplication. -/
theorem isNonZeroMul (c : ClassFormCharTwo F) :
    NonAssocAlgebra.IsNonZeroMul c.toStructMatrix.Alg := by
  cases c with
  | a1 α₁ α₂ α₄ β₁ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]
    by_cases h : α₁ = 0
    · right; right; right; right; right; right; left; simp [h]
    · left; simpa using h
  | a3 α₁ α₄ β₂ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]
    by_cases h : α₁ = 0
    · right; right; right; right; right; right; left; simp [h]
    · left; simpa using h
  | a6 α₁ α₄ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]
    by_cases h : α₁ = 0
    · right; right; right; right; right; left; simp [h]
    · left; simpa using h
  | a9 β₁ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]
    right; right; right; left; simp
  | _ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]; simp

/-- Parameter isomorphism relation between Theorem 2.6 canonical tags (incorporating Erratum 2 on
`a8`–`a10`, reflexivity on `a8`–`a8`, and explicit nonzero denominator guards on `a8`–`a9`). -/
@[expose] def SameClass : ClassFormCharTwo F → ClassFormCharTwo F → Prop
  | a1 α₁ α₂ α₄ β₁, a1 α'₁ α'₂ α'₄ β'₁ =>
    α₁ = α'₁ ∧ α₂ = α'₂ ∧ α₄ = α'₄ ∧ β₁ = β'₁
  | a2 α₁ α₄ β₂ _, a2 α'₁ α'₄ β'₂ _ =>
    α₁ = α'₁ ∧ α₄ = α'₄ ∧ β₂ = β'₂
  | a3 α₁ α₄ β₂, a3 α'₁ α'₄ β'₂ =>
    α₁ = α'₁ ∧ β₂ = β'₂ ∧ ∃ a : F, a ≠ 0 ∧ α'₄ = a ^ 2 * α₄
  | a4 α₁ β₁ β₂, a4 α'₁ β'₁ β'₂ =>
    α₁ = α'₁ ∧ β₂ = β'₂ ∧ ∃ a : F, β'₁ = β₁ + (1 + β₂) * a + a ^ 2
  | a5 α₁ α₄ _, a5 α'₁ α'₄ _ => α₁ = α'₁ ∧ α₄ = α'₄
  | a6 α₁ α₄, a6 α'₁ α'₄ =>
    α₁ = α'₁ ∧ ∃ a : F, a ≠ 0 ∧ α'₄ = a ^ 2 * α₄
  | a7 α₁ β₁, a7 α'₁ β'₁ =>
    α₁ = α'₁ ∧ ∃ a : F, β'₁ = β₁ + a * α₁ + a + a ^ 2
  | a8 β₁, a8 β'₁ =>
    β'₁ = β₁ ∨
      (β₁ ≠ 0 ∧ ∃ a : F, β₁ * a ^ 3 + a + 1 ≠ 0 ∧ β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 ∧
        β'₁ = β₁ ^ 2 * (β₁ * a ^ 3 + a + 1) ^ 2 / (β₁ * a ^ 2 + β₁ * a + 1) ^ 3)
  | a9 β₁, a9 β'₁ =>
    (∃ b : F, b ≠ 0 ∧ β'₁ = b ^ 3 * β₁) ∨ (∃ a : F, a ≠ 0 ∧ β'₁ = a ^ 3 * β₁ ^ 2)
  | a10 β₁, a10 β'₁ =>
    ∃ a : F, β'₁ = β₁ + a + a ^ 2
  | a11 β₁, a11 β'₁ =>
    ∃ a b : F, b ≠ 0 ∧ β'₁ = b ^ 2 * (β₁ + a ^ 2)
  | a8 β₁, a9 β'₁ =>
    ∃ t : F, t ≠ 0 ∧ β'₁ ≠ 0 ∧ β'₁ ^ 2 * t ^ 6 ≠ 1 ∧
      β₁ = β'₁ * t ^ 3 + (β'₁ * t ^ 3)⁻¹
  | a9 β'₁, a8 β₁ =>
    ∃ t : F, t ≠ 0 ∧ β'₁ ≠ 0 ∧ β'₁ ^ 2 * t ^ 6 ≠ 1 ∧
      β₁ = β'₁ * t ^ 3 + (β'₁ * t ^ 3)⁻¹
  | a8 β₁, a10 β'₁ =>
    ∃ s : F, s ≠ 0 ∧ s ≠ 1 ∧ β₁ = s ^ 3 + s ∧ ∃ a : F, β'₁ = (1 + s) * s⁻¹ + a + a ^ 2
  | a10 β'₁, a8 β₁ =>
    ∃ s : F, s ≠ 0 ∧ s ≠ 1 ∧ β₁ = s ^ 3 + s ∧ ∃ a : F, β'₁ = (1 + s) * s⁻¹ + a + a ^ 2
  | a9 β₁, a10 β'₁ =>
    ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ β₁ = s ^ 3 ∧ t ^ 2 + s * t + (β'₁ + 1) * s ^ 2 = 0
  | a10 β'₁, a9 β₁ =>
    ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ β₁ = s ^ 3 ∧ t ^ 2 + s * t + (β'₁ + 1) * s ^ 2 = 0
  | a8 β₁, a11 β'₁ =>
    β₁ = 0 ∧ ∃ b : F, β'₁ = b ^ 2
  | a11 β'₁, a8 β₁ =>
    β₁ = 0 ∧ ∃ b : F, β'₁ = b ^ 2
  | _, _ => False

end ClassFormCharTwo

namespace ClassFormCharThree

variable {F : Type*} [Field F]

/-- Structure-constants matrix associated to a Theorem 2.7 canonical tag. -/
@[expose] def toStructMatrix : ClassFormCharThree F → StructMatrix F
  | a1 α₁ α₂ α₄ β₁ => algA1Char3 α₁ α₂ α₄ β₁
  | a2 α₁ α₄ β₂ _ => algA2Char3 α₁ α₄ β₂
  | a3 α₁ α₄ β₂ => algA3Char3 α₁ α₄ β₂
  | a4 β₁ β₂ => algA4Char3 β₁ β₂
  | a5 α₁ => algA5Char3 α₁
  | a6 α₁ α₄ _ => algA6Char3 α₁ α₄
  | a7 α₁ α₄ => algA7Char3 α₁ α₄
  | a8 β₁ => algA8Char3 β₁
  | a9 β₁ => algA9Char3 β₁
  | a10 β₁ => algA10Char3 β₁
  | a11 β₁ => algA11Char3 β₁

@[simp, grind =] theorem toStructMatrix_a1 (α₁ α₂ α₄ β₁ : F) :
    (a1 α₁ α₂ α₄ β₁).toStructMatrix = algA1Char3 α₁ α₂ α₄ β₁ := (rfl)
@[simp, grind =] theorem toStructMatrix_a2 (α₁ α₄ β₂ : F) (hα₄ : α₄ ≠ 0) :
    (a2 α₁ α₄ β₂ hα₄).toStructMatrix = algA2Char3 α₁ α₄ β₂ := (rfl)
@[simp, grind =] theorem toStructMatrix_a3 (α₁ α₄ β₂ : F) :
    (a3 α₁ α₄ β₂).toStructMatrix = algA3Char3 α₁ α₄ β₂ := (rfl)
@[simp, grind =] theorem toStructMatrix_a4 (β₁ β₂ : F) :
    (a4 β₁ β₂).toStructMatrix = algA4Char3 β₁ β₂ := (rfl)
@[simp, grind =] theorem toStructMatrix_a5 (α₁ : F) :
    (a5 α₁).toStructMatrix = algA5Char3 α₁ := (rfl)
@[simp, grind =] theorem toStructMatrix_a6 (α₁ α₄ : F) (hα₄ : α₄ ≠ 0) :
    (a6 α₁ α₄ hα₄).toStructMatrix = algA6Char3 α₁ α₄ := (rfl)
@[simp, grind =] theorem toStructMatrix_a7 (α₁ α₄ : F) :
    (a7 α₁ α₄).toStructMatrix = algA7Char3 α₁ α₄ := (rfl)
@[simp, grind =] theorem toStructMatrix_a8 (β₁ : F) :
    (a8 β₁).toStructMatrix = algA8Char3 β₁ := (rfl)
@[simp, grind =] theorem toStructMatrix_a9 (β₁ : F) :
    (a9 β₁).toStructMatrix = algA9Char3 β₁ := (rfl)
@[simp, grind =] theorem toStructMatrix_a10 (β₁ : F) :
    (a10 β₁).toStructMatrix = algA10Char3 β₁ := (rfl)
@[simp, grind =] theorem toStructMatrix_a11 (β₁ : F) :
    (a11 β₁).toStructMatrix = algA11Char3 β₁ := (rfl)

/-- Every Theorem 2.7 canonical tag defines an algebra with non-trivial multiplication. -/
theorem isNonZeroMul (c : ClassFormCharThree F) :
    NonAssocAlgebra.IsNonZeroMul c.toStructMatrix.Alg := by
  cases c with
  | a1 α₁ α₂ α₄ β₁ =>
    rw [toStructMatrix, algA1Char3_eq, algA1_eq_mscA1]
    exact StructMatrix.isNonZeroMul_mscA1 α₁ α₂ α₄ β₁
  | a3 α₁ α₄ β₂ =>
    rw [toStructMatrix, algA3Char3_eq, StructMatrix.isNonZeroMul_alg_iff]
    by_cases h : α₁ = 0
    · right; right; right; right; right; right; left; simp [h]
    · left; simpa using h
  | a7 α₁ α₄ =>
    rw [toStructMatrix, algA7Char3_eq, StructMatrix.isNonZeroMul_alg_iff]
    by_cases h : α₁ = 0
    · right; right; right; right; right; left; simp [h]
    · left; simpa using h
  | a10 β₁ =>
    rw [toStructMatrix, algA10Char3_eq, StructMatrix.isNonZeroMul_alg_iff]
    right; right; right; left; simp
  | _ =>
    rw [toStructMatrix, StructMatrix.isNonZeroMul_alg_iff]; simp

/-- Parameter isomorphism relation between Theorem 2.7 canonical tags (incorporating Erratum 3 on
`a9`–`a9` and explicit nonzero denominator guards on `a9`–`a10`). -/
@[expose] def SameClass : ClassFormCharThree F → ClassFormCharThree F → Prop
  | a1 α₁ α₂ α₄ β₁, a1 α'₁ α'₂ α'₄ β'₁ =>
    α₁ = α'₁ ∧ α₂ = α'₂ ∧ α₄ = α'₄ ∧ β₁ = β'₁
  | a2 α₁ α₄ β₂ _, a2 α'₁ α'₄ β'₂ _ =>
    α₁ = α'₁ ∧ α₄ = α'₄ ∧ β₂ = β'₂
  | a3 α₁ α₄ β₂, a3 α'₁ α'₄ β'₂ =>
    α₁ = α'₁ ∧ β₂ = β'₂ ∧ ∃ a : F, a ≠ 0 ∧ α'₄ = a ^ 2 * α₄
  | a4 β₁ β₂, a4 β'₁ β'₂ => β₁ = β'₁ ∧ β₂ = β'₂
  | a5 α₁, a5 α'₁ => α₁ = α'₁
  | a6 α₁ α₄ _, a6 α'₁ α'₄ _ => α₁ = α'₁ ∧ α₄ = α'₄
  | a7 α₁ α₄, a7 α'₁ α'₄ =>
    α₁ = α'₁ ∧ ∃ a : F, a ≠ 0 ∧ α'₄ = a ^ 2 * α₄
  | a8 β₁, a8 β'₁ => β₁ = β'₁
  | a9 β₁, a9 β'₁ =>
    β'₁ = β₁ ∨ β'₁ = 2 * β₁ + 1 ∨
      ∃ a : F, a ≠ 1 ∧
        β₁ * a ^ 3 - 1 ≠ 0 ∧
        β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 ∧
        β₁ ^ 2 * a ^ 3 + β₁ + 1 ≠ 0 ∧
        β'₁ = (β₁ ^ 2 * a ^ 3 + β₁ + 1) ^ 2 / (β₁ * a ^ 2 + β₁ * a + 1) ^ 3
  | a10 β₁, a10 β'₁ =>
    (∃ b : F, b ≠ 0 ∧ β'₁ = b ^ 3 * β₁) ∨ (∃ a : F, a ≠ 0 ∧ β'₁ = a ^ 3 * β₁ ^ 2)
  | a11 β₁, a11 β'₁ =>
    ∃ a : F, a ≠ 0 ∧ β'₁ = a ^ 2 * β₁
  | a9 β₁, a10 β'₁ =>
    ∃ t : F, t ≠ 0 ∧ β'₁ ≠ 0 ∧ β'₁ ^ 2 * t ^ 6 ≠ 1 ∧
      β₁ = β'₁ * t ^ 3 + 2 + (β'₁ * t ^ 3)⁻¹
  | a10 β'₁, a9 β₁ =>
    ∃ t : F, t ≠ 0 ∧ β'₁ ≠ 0 ∧ β'₁ ^ 2 * t ^ 6 ≠ 1 ∧
      β₁ = β'₁ * t ^ 3 + 2 + (β'₁ * t ^ 3)⁻¹
  | a9 β₁, a11 β'₁ =>
    ∃ t s : F, t ≠ 1 ∧ t ≠ -1 ∧ s ≠ 0 ∧
      β₁ = t ^ 3 - 1 ∧ s ^ 2 * β'₁ = 1 - t ^ 2
  | a11 β'₁, a9 β₁ =>
    ∃ t s : F, t ≠ 1 ∧ t ≠ -1 ∧ s ≠ 0 ∧
      β₁ = t ^ 3 - 1 ∧ s ^ 2 * β'₁ = 1 - t ^ 2
  | a10 β₁, a11 β'₁ =>
    ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ β₁ = t ^ 3 ∧ β'₁ = -(s ^ 2)
  | a11 β'₁, a10 β₁ =>
    ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ β₁ = t ^ 3 ∧ β'₁ = -(s ^ 2)
  | _, _ => False

end ClassFormCharThree

end Papers.arxiv_2409_08814
