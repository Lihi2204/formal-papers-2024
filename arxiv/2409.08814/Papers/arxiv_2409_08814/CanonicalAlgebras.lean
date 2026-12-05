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

public import PaperLib.Algebra.TwoDimAlgebra.CanonicalForms
public import Papers.arxiv_2409_08814.TraceReductions

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical Two-Dimensional Algebras

This module defines all canonical structure-constants matrices $A_1 \dots A_{12}$ (Theorem 2.5,
$\mathrm{Char}(\mathbb{F}) \neq 2, 3$), $A_{1,2} \dots A_{11,2}$ (Theorem 2.6,
$\mathrm{Char}(\mathbb{F}) = 2$), and $A_{1,3} \dots A_{11,3}$ (Theorem 2.7,
$\mathrm{Char}(\mathbb{F}) = 3$), together with their entry, relative trace, determinant, and
cross-characteristic bridge lemmas from Sh. Eshmirzayev and U. Bekbaev, *A Description of
Automorphisms and Derivations of All Two-Dimensional Algebras over an Arbitrary Field*
(`arXiv:2409.08814`, under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2409_08814.algA1` .. `Papers.arxiv_2409_08814.algA12`: canonical
  `TwoDimAlgebra.StructMatrix` families of Theorem 2.5 ($\mathrm{Char}(\mathbb{F}) \neq 2, 3$).
- `Papers.arxiv_2409_08814.algA1Char2` .. `Papers.arxiv_2409_08814.algA11Char2`: canonical
  `TwoDimAlgebra.StructMatrix` families of Theorem 2.6 ($\mathrm{Char}(\mathbb{F}) = 2$).
- `Papers.arxiv_2409_08814.algA1Char3` .. `Papers.arxiv_2409_08814.algA11Char3`: canonical
  `TwoDimAlgebra.StructMatrix` families of Theorem 2.7 ($\mathrm{Char}(\mathbb{F}) = 3$).
- `Papers.arxiv_2409_08814.traceMatrix_algA1`, bridge equalities `algA1Char2_eq_algA1`,
  `algA2Char2_eq_algA2`, `algA3Char2_eq_algA3`, `algA5Char2_eq_algA6`, `algA6Char2_eq_algA7`,
  `algA1Char3_eq` .. `algA11Char3_eq`, and entry/trace/determinant `@[simp, grind =]` API.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, Section 2,
Theorems 2.5–2.7 (lines 99–397).
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra

/-! ### 1. Canonical structure-constants matrices of Theorems 2.5, 2.6, and 2.7 -/

section CanonicalDefs

variable {R : Type*} [CommRing R]

/-- Canonical structure-constants matrix $A_1(\alpha_1, \alpha_2, \alpha_4, \beta_1)$. -/
def algA1 (α₁ α₂ α₄ β₁ : R) : StructMatrix R := ⟨α₁, α₂, α₂ + 1, α₄, β₁, -α₁, -α₁ + 1, -α₂⟩
/-- Canonical structure-constants matrix $A_2(\alpha_1, \alpha_4, \beta_2)$. -/
def algA2 (α₁ α₄ β₂ : R) : StructMatrix R := ⟨α₁, 0, 0, α₄, 1, β₂, 1 - α₁, 0⟩
/-- Canonical structure-constants matrix $A_3(\alpha_1, \alpha_4, \beta_2)$. -/
def algA3 (α₁ α₄ β₂ : R) : StructMatrix R := ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩
/-- Canonical structure-constants matrix $A_4(\beta_1, \beta_2)$. -/
def algA4 (β₁ β₂ : R) : StructMatrix R := ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩
/-- Canonical structure-constants matrix $A_5(\alpha_1)$. -/
def algA5 (α₁ : R) : StructMatrix R := ⟨α₁, 0, 0, 0, 1, 2 * α₁ - 1, 1 - α₁, 0⟩
/-- Canonical structure-constants matrix $A_6(\alpha_1, \alpha_4)$. -/
def algA6 (α₁ α₄ : R) : StructMatrix R := ⟨α₁, 0, 0, α₄, 1, 1 - α₁, -α₁, 0⟩
/-- Canonical structure-constants matrix $A_7(\alpha_1, \alpha_4)$. -/
def algA7 (α₁ α₄ : R) : StructMatrix R := ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩
/-- Canonical structure-constants matrix $A_8(\beta_1)$. -/
def algA8 (β₁ : R) : StructMatrix R := ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩
/-- Canonical structure-constants matrix $A_{10}(\beta_1)$. -/
def algA10 (β₁ : R) : StructMatrix R := ⟨0, 1, 1, 1, β₁, 0, 0, -1⟩
/-- Canonical structure-constants matrix $A_{11}(\beta_1)$. -/
def algA11 (β₁ : R) : StructMatrix R := ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩
/-- Canonical structure-constants matrix $A_{12}(\beta_1)$. -/
def algA12 (β₁ : R) : StructMatrix R := ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩

/-- Characteristic-2 canonical matrix $A_{1,2}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$. -/
def algA1Char2 (α₁ α₂ α₄ β₁ : R) : StructMatrix R := ⟨α₁, α₂, α₂ + 1, α₄, β₁, α₁, 1 + α₁, α₂⟩
/-- Characteristic-2 canonical matrix $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$. -/
def algA2Char2 (α₁ α₄ β₂ : R) : StructMatrix R := ⟨α₁, 0, 0, α₄, 1, β₂, 1 + α₁, 0⟩
/-- Characteristic-2 canonical matrix $A_{3,2}(\alpha_1, \alpha_4, \beta_2)$. -/
def algA3Char2 (α₁ α₄ β₂ : R) : StructMatrix R := ⟨α₁, 0, 0, α₄, 0, β₂, 1 + α₁, 0⟩
/-- Characteristic-2 canonical matrix $A_{4,2}(\alpha_1, \beta_1, \beta_2)$. -/
def algA4Char2 (α₁ β₁ β₂ : R) : StructMatrix R := ⟨α₁, 1, 1, 0, β₁, β₂, 1 + α₁, 1⟩
/-- Characteristic-2 canonical matrix $A_{5,2}(\alpha_1, \alpha_4)$. -/
def algA5Char2 (α₁ α₄ : R) : StructMatrix R := ⟨α₁, 0, 0, α₄, 1, 1 + α₁, α₁, 0⟩
/-- Characteristic-2 canonical matrix $A_{6,2}(\alpha_1, \alpha_4)$. -/
def algA6Char2 (α₁ α₄ : R) : StructMatrix R := ⟨α₁, 0, 0, α₄, 0, 1 + α₁, α₁, 0⟩
/-- Characteristic-2 canonical matrix $A_{7,2}(\alpha_1, \beta_1)$. -/
def algA7Char2 (α₁ β₁ : R) : StructMatrix R := ⟨α₁, 1, 1, 0, β₁, 1 + α₁, α₁, 1⟩
/-- Characteristic-2 canonical matrix $A_{8,2}(\beta_1)$. -/
def algA8Char2 (β₁ : R) : StructMatrix R := ⟨0, 1, 1, 1, β₁, 0, 0, -1⟩
/-- Characteristic-2 canonical matrix $A_{9,2}(\beta_1)$. -/
def algA9Char2 (β₁ : R) : StructMatrix R := ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩
/-- Characteristic-2 canonical matrix $A_{10,2}(\beta_1)$. -/
def algA10Char2 (β₁ : R) : StructMatrix R := ⟨1, 1, 1, 0, β₁, 1, 1, 1⟩
/-- Characteristic-2 canonical matrix $A_{11,2}(\beta_1)$. -/
def algA11Char2 (β₁ : R) : StructMatrix R := ⟨0, 1, 1, 0, β₁, 0, 0, 1⟩

/-- Characteristic-3 canonical matrix $A_{1,3}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$. -/
def algA1Char3 (α₁ α₂ α₄ β₁ : R) : StructMatrix R := algA1 α₁ α₂ α₄ β₁
/-- Characteristic-3 canonical matrix $A_{2,3}(\alpha_1, \alpha_4, \beta_2)$. -/
def algA2Char3 (α₁ α₄ β₂ : R) : StructMatrix R := algA2 α₁ α₄ β₂
/-- Characteristic-3 canonical matrix $A_{3,3}(\alpha_1, \alpha_4, \beta_2)$. -/
def algA3Char3 (α₁ α₄ β₂ : R) : StructMatrix R := algA3 α₁ α₄ β₂
/-- Characteristic-3 canonical matrix $A_{4,3}(\beta_1, \beta_2)$. -/
def algA4Char3 (β₁ β₂ : R) : StructMatrix R := algA4 β₁ β₂
/-- Characteristic-3 canonical matrix $A_{5,3}(\alpha_1)$. -/
def algA5Char3 (α₁ : R) : StructMatrix R := algA5 α₁
/-- Characteristic-3 canonical matrix $A_{6,3}(\alpha_1, \alpha_4)$. -/
def algA6Char3 (α₁ α₄ : R) : StructMatrix R := algA6 α₁ α₄
/-- Characteristic-3 canonical matrix $A_{7,3}(\alpha_1, \alpha_4)$. -/
def algA7Char3 (α₁ α₄ : R) : StructMatrix R := algA7 α₁ α₄
/-- Characteristic-3 canonical matrix $A_{8,3}(\beta_1)$. -/
def algA8Char3 (β₁ : R) : StructMatrix R := algA8 β₁
/-- Characteristic-3 canonical matrix $A_{9,3}(\beta_1)$. -/
def algA9Char3 (β₁ : R) : StructMatrix R := algA10 β₁
/-- Characteristic-3 canonical matrix $A_{10,3}(\beta_1)$. -/
def algA10Char3 (β₁ : R) : StructMatrix R := algA11 β₁
/-- Characteristic-3 canonical matrix $A_{11,3}(\beta_1)$. -/
def algA11Char3 (β₁ : R) : StructMatrix R := algA12 β₁

end CanonicalDefs

/-- Canonical structure-constants matrix $A_9$ ($\mathrm{Char}(\mathbb{F}) \neq 2, 3$). -/
def algA9 (F : Type*) [Field F] : StructMatrix F :=
  ⟨(3 : F)⁻¹, 0, 0, 0, 1, 2 * (3 : F)⁻¹, -(3 : F)⁻¹, 0⟩

/-! ### 2. Entry, trace, determinant, and bridge API -/

section CanonicalAPI

variable {R : Type*} [CommRing R]

theorem algA1_eq_mscA1 (α₁ α₂ α₄ β₁ : R) :
    algA1 α₁ α₂ α₄ β₁ = StructMatrix.mscA1 α₁ α₂ α₄ β₁ := (rfl)
theorem algA4_eq_mscA3 (β₁ β₂ : R) : algA4 β₁ β₂ = StructMatrix.mscA3 β₁ β₂ := (rfl)
theorem algA5_eq_mscA5 (α₁ : R) : algA5 α₁ = StructMatrix.mscA5 α₁ := (rfl)
theorem algA8_eq_mscA7 (β₁ : R) : algA8 β₁ = StructMatrix.mscA7 β₁ := (rfl)
theorem algA9_eq_mscA9 (F : Type*) [Field F] : algA9 F = StructMatrix.mscA9 F := (rfl)

@[simp, grind =] theorem algA1Char3_eq (α₁ α₂ α₄ β₁ : R) :
    algA1Char3 α₁ α₂ α₄ β₁ = algA1 α₁ α₂ α₄ β₁ := (rfl)
@[simp, grind =] theorem algA2Char3_eq (α₁ α₄ β₂ : R) :
    algA2Char3 α₁ α₄ β₂ = algA2 α₁ α₄ β₂ := (rfl)
@[simp, grind =] theorem algA3Char3_eq (α₁ α₄ β₂ : R) :
    algA3Char3 α₁ α₄ β₂ = algA3 α₁ α₄ β₂ := (rfl)
@[simp, grind =] theorem algA4Char3_eq (β₁ β₂ : R) : algA4Char3 β₁ β₂ = algA4 β₁ β₂ := (rfl)
@[simp, grind =] theorem algA5Char3_eq (α₁ : R) : algA5Char3 α₁ = algA5 α₁ := (rfl)
@[simp, grind =] theorem algA6Char3_eq (α₁ α₄ : R) : algA6Char3 α₁ α₄ = algA6 α₁ α₄ := (rfl)
@[simp, grind =] theorem algA7Char3_eq (α₁ α₄ : R) : algA7Char3 α₁ α₄ = algA7 α₁ α₄ := (rfl)
@[simp, grind =] theorem algA8Char3_eq (β₁ : R) : algA8Char3 β₁ = algA8 β₁ := (rfl)
@[simp, grind =] theorem algA9Char3_eq (β₁ : R) : algA9Char3 β₁ = algA10 β₁ := (rfl)
@[simp, grind =] theorem algA10Char3_eq (β₁ : R) : algA10Char3 β₁ = algA11 β₁ := (rfl)
@[simp, grind =] theorem algA11Char3_eq (β₁ : R) : algA11Char3 β₁ = algA12 β₁ := (rfl)

theorem algA8Char2_eq_algA10 (β₁ : R) : algA8Char2 β₁ = algA10 β₁ := (rfl)
theorem algA9Char2_eq_algA11 (β₁ : R) : algA9Char2 β₁ = algA11 β₁ := (rfl)

private theorem lt1 {M : StructMatrix R} {x : R} (h : M.α₁ + M.β₂ = x) : M.leftTrace₁ = x :=
  M.leftTrace₁_def.trans h
private theorem lt2 {M : StructMatrix R} {x : R} (h : M.α₃ + M.β₄ = x) : M.leftTrace₂ = x :=
  M.leftTrace₂_def.trans h
private theorem rt1 {M : StructMatrix R} {x : R} (h : M.α₁ + M.β₃ = x) : M.rightTrace₁ = x :=
  M.rightTrace₁_def.trans h
private theorem rt2 {M : StructMatrix R} {x : R} (h : M.α₂ + M.β₄ = x) : M.rightTrace₂ = x :=
  M.rightTrace₂_def.trans h
private theorem tdet {M : StructMatrix R} {x : R}
    (h : M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁ = x) : M.traceDet = x :=
  M.traceDet_def.trans h

@[simp, grind =] theorem algA1_α₁ (α₁ α₂ α₄ β₁ : R) : (algA1 α₁ α₂ α₄ β₁).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA1_α₂ (α₁ α₂ α₄ β₁ : R) : (algA1 α₁ α₂ α₄ β₁).α₂ = α₂ := (rfl)
@[simp, grind =] theorem algA1_α₃ (α₁ α₂ α₄ β₁ : R) : (algA1 α₁ α₂ α₄ β₁).α₃ = α₂ + 1 := (rfl)
@[simp, grind =] theorem algA1_α₄ (α₁ α₂ α₄ β₁ : R) : (algA1 α₁ α₂ α₄ β₁).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA1_β₁ (α₁ α₂ α₄ β₁ : R) : (algA1 α₁ α₂ α₄ β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA1_β₂ (α₁ α₂ α₄ β₁ : R) : (algA1 α₁ α₂ α₄ β₁).β₂ = -α₁ := (rfl)
@[simp, grind =] theorem algA1_β₃ (α₁ α₂ α₄ β₁ : R) : (algA1 α₁ α₂ α₄ β₁).β₃ = -α₁ + 1 := (rfl)
@[simp, grind =] theorem algA1_β₄ (α₁ α₂ α₄ β₁ : R) : (algA1 α₁ α₂ α₄ β₁).β₄ = -α₂ := (rfl)
@[simp, grind =] theorem algA1_leftTrace₁ (α₁ α₂ α₄ β₁ : R) :
    (algA1 α₁ α₂ α₄ β₁).leftTrace₁ = 0 := lt1 (by dsimp [algA1]; ring)
@[simp, grind =] theorem algA1_leftTrace₂ (α₁ α₂ α₄ β₁ : R) :
    (algA1 α₁ α₂ α₄ β₁).leftTrace₂ = 1 := lt2 (by dsimp [algA1]; ring)
@[simp, grind =] theorem algA1_rightTrace₁ (α₁ α₂ α₄ β₁ : R) :
    (algA1 α₁ α₂ α₄ β₁).rightTrace₁ = 1 := rt1 (by dsimp [algA1]; ring)
@[simp, grind =] theorem algA1_rightTrace₂ (α₁ α₂ α₄ β₁ : R) :
    (algA1 α₁ α₂ α₄ β₁).rightTrace₂ = 0 := rt2 (by dsimp [algA1]; ring)
@[simp, grind =] theorem algA1_traceDet (α₁ α₂ α₄ β₁ : R) :
    (algA1 α₁ α₂ α₄ β₁).traceDet = -1 := tdet (by simp)
@[simp] theorem traceMatrix_algA1 (α₁ α₂ α₄ β₁ : R) : traceMatrix (algA1 α₁ α₂ α₄ β₁) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem algA2_α₁ (α₁ α₄ β₂ : R) : (algA2 α₁ α₄ β₂).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA2_α₂ (α₁ α₄ β₂ : R) : (algA2 α₁ α₄ β₂).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA2_α₃ (α₁ α₄ β₂ : R) : (algA2 α₁ α₄ β₂).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA2_α₄ (α₁ α₄ β₂ : R) : (algA2 α₁ α₄ β₂).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA2_β₁ (α₁ α₄ β₂ : R) : (algA2 α₁ α₄ β₂).β₁ = 1 := (rfl)
@[simp, grind =] theorem algA2_β₂ (α₁ α₄ β₂ : R) : (algA2 α₁ α₄ β₂).β₂ = β₂ := (rfl)
@[simp, grind =] theorem algA2_β₃ (α₁ α₄ β₂ : R) : (algA2 α₁ α₄ β₂).β₃ = 1 - α₁ := (rfl)
@[simp, grind =] theorem algA2_β₄ (α₁ α₄ β₂ : R) : (algA2 α₁ α₄ β₂).β₄ = 0 := (rfl)
@[simp, grind =] theorem algA2_leftTrace₁ (α₁ α₄ β₂ : R) :
    (algA2 α₁ α₄ β₂).leftTrace₁ = α₁ + β₂ := lt1 rfl
@[simp, grind =] theorem algA2_leftTrace₂ (α₁ α₄ β₂ : R) :
    (algA2 α₁ α₄ β₂).leftTrace₂ = 0 := lt2 (by dsimp [algA2]; ring)
@[simp, grind =] theorem algA2_rightTrace₁ (α₁ α₄ β₂ : R) :
    (algA2 α₁ α₄ β₂).rightTrace₁ = 1 := rt1 (by dsimp [algA2]; ring)
@[simp, grind =] theorem algA2_rightTrace₂ (α₁ α₄ β₂ : R) :
    (algA2 α₁ α₄ β₂).rightTrace₂ = 0 := rt2 (by dsimp [algA2]; ring)
@[simp, grind =] theorem algA2_traceDet (α₁ α₄ β₂ : R) :
    (algA2 α₁ α₄ β₂).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA3_α₁ (α₁ α₄ β₂ : R) : (algA3 α₁ α₄ β₂).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA3_α₂ (α₁ α₄ β₂ : R) : (algA3 α₁ α₄ β₂).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA3_α₃ (α₁ α₄ β₂ : R) : (algA3 α₁ α₄ β₂).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA3_α₄ (α₁ α₄ β₂ : R) : (algA3 α₁ α₄ β₂).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA3_β₁ (α₁ α₄ β₂ : R) : (algA3 α₁ α₄ β₂).β₁ = 0 := (rfl)
@[simp, grind =] theorem algA3_β₂ (α₁ α₄ β₂ : R) : (algA3 α₁ α₄ β₂).β₂ = β₂ := (rfl)
@[simp, grind =] theorem algA3_β₃ (α₁ α₄ β₂ : R) : (algA3 α₁ α₄ β₂).β₃ = 1 - α₁ := (rfl)
@[simp, grind =] theorem algA3_β₄ (α₁ α₄ β₂ : R) : (algA3 α₁ α₄ β₂).β₄ = 0 := (rfl)
@[simp, grind =] theorem algA3_leftTrace₁ (α₁ α₄ β₂ : R) :
    (algA3 α₁ α₄ β₂).leftTrace₁ = α₁ + β₂ := lt1 rfl
@[simp, grind =] theorem algA3_leftTrace₂ (α₁ α₄ β₂ : R) :
    (algA3 α₁ α₄ β₂).leftTrace₂ = 0 := lt2 (by dsimp [algA3]; ring)
@[simp, grind =] theorem algA3_rightTrace₁ (α₁ α₄ β₂ : R) :
    (algA3 α₁ α₄ β₂).rightTrace₁ = 1 := rt1 (by dsimp [algA3]; ring)
@[simp, grind =] theorem algA3_rightTrace₂ (α₁ α₄ β₂ : R) :
    (algA3 α₁ α₄ β₂).rightTrace₂ = 0 := rt2 (by dsimp [algA3]; ring)
@[simp, grind =] theorem algA3_traceDet (α₁ α₄ β₂ : R) :
    (algA3 α₁ α₄ β₂).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA4_α₁ (β₁ β₂ : R) : (algA4 β₁ β₂).α₁ = 0 := (rfl)
@[simp, grind =] theorem algA4_α₂ (β₁ β₂ : R) : (algA4 β₁ β₂).α₂ = 1 := (rfl)
@[simp, grind =] theorem algA4_α₃ (β₁ β₂ : R) : (algA4 β₁ β₂).α₃ = 1 := (rfl)
@[simp, grind =] theorem algA4_α₄ (β₁ β₂ : R) : (algA4 β₁ β₂).α₄ = 0 := (rfl)
@[simp, grind =] theorem algA4_β₁ (β₁ β₂ : R) : (algA4 β₁ β₂).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA4_β₂ (β₁ β₂ : R) : (algA4 β₁ β₂).β₂ = β₂ := (rfl)
@[simp, grind =] theorem algA4_β₃ (β₁ β₂ : R) : (algA4 β₁ β₂).β₃ = 1 := (rfl)
@[simp, grind =] theorem algA4_β₄ (β₁ β₂ : R) : (algA4 β₁ β₂).β₄ = -1 := (rfl)
@[simp, grind =] theorem algA4_leftTrace₁ (β₁ β₂ : R) :
    (algA4 β₁ β₂).leftTrace₁ = β₂ := lt1 (by dsimp [algA4]; ring)
@[simp, grind =] theorem algA4_leftTrace₂ (β₁ β₂ : R) :
    (algA4 β₁ β₂).leftTrace₂ = 0 := lt2 (by dsimp [algA4]; ring)
@[simp, grind =] theorem algA4_rightTrace₁ (β₁ β₂ : R) :
    (algA4 β₁ β₂).rightTrace₁ = 1 := rt1 (by dsimp [algA4]; ring)
@[simp, grind =] theorem algA4_rightTrace₂ (β₁ β₂ : R) :
    (algA4 β₁ β₂).rightTrace₂ = 0 := rt2 (by dsimp [algA4]; ring)
@[simp, grind =] theorem algA4_traceDet (β₁ β₂ : R) :
    (algA4 β₁ β₂).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA5_α₁ (α₁ : R) : (algA5 α₁).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA5_α₂ (α₁ : R) : (algA5 α₁).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA5_α₃ (α₁ : R) : (algA5 α₁).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA5_α₄ (α₁ : R) : (algA5 α₁).α₄ = 0 := (rfl)
@[simp, grind =] theorem algA5_β₁ (α₁ : R) : (algA5 α₁).β₁ = 1 := (rfl)
@[simp, grind =] theorem algA5_β₂ (α₁ : R) : (algA5 α₁).β₂ = 2 * α₁ - 1 := (rfl)
@[simp, grind =] theorem algA5_β₃ (α₁ : R) : (algA5 α₁).β₃ = 1 - α₁ := (rfl)
@[simp, grind =] theorem algA5_β₄ (α₁ : R) : (algA5 α₁).β₄ = 0 := (rfl)
@[simp, grind =] theorem algA5_leftTrace₁ (α₁ : R) :
    (algA5 α₁).leftTrace₁ = 3 * α₁ - 1 := lt1 (by dsimp [algA5]; ring)
@[simp, grind =] theorem algA5_leftTrace₂ (α₁ : R) :
    (algA5 α₁).leftTrace₂ = 0 := lt2 (by dsimp [algA5]; ring)
@[simp, grind =] theorem algA5_rightTrace₁ (α₁ : R) :
    (algA5 α₁).rightTrace₁ = 1 := rt1 (by dsimp [algA5]; ring)
@[simp, grind =] theorem algA5_rightTrace₂ (α₁ : R) :
    (algA5 α₁).rightTrace₂ = 0 := rt2 (by dsimp [algA5]; ring)
@[simp, grind =] theorem algA5_traceDet (α₁ : R) :
    (algA5 α₁).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA6_α₁ (α₁ α₄ : R) : (algA6 α₁ α₄).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA6_α₂ (α₁ α₄ : R) : (algA6 α₁ α₄).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA6_α₃ (α₁ α₄ : R) : (algA6 α₁ α₄).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA6_α₄ (α₁ α₄ : R) : (algA6 α₁ α₄).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA6_β₁ (α₁ α₄ : R) : (algA6 α₁ α₄).β₁ = 1 := (rfl)
@[simp, grind =] theorem algA6_β₂ (α₁ α₄ : R) : (algA6 α₁ α₄).β₂ = 1 - α₁ := (rfl)
@[simp, grind =] theorem algA6_β₃ (α₁ α₄ : R) : (algA6 α₁ α₄).β₃ = -α₁ := (rfl)
@[simp, grind =] theorem algA6_β₄ (α₁ α₄ : R) : (algA6 α₁ α₄).β₄ = 0 := (rfl)
@[simp, grind =] theorem algA6_leftTrace₁ (α₁ α₄ : R) :
    (algA6 α₁ α₄).leftTrace₁ = 1 := lt1 (by dsimp [algA6]; ring)
@[simp, grind =] theorem algA6_leftTrace₂ (α₁ α₄ : R) :
    (algA6 α₁ α₄).leftTrace₂ = 0 := lt2 (by dsimp [algA6]; ring)
@[simp, grind =] theorem algA6_rightTrace₁ (α₁ α₄ : R) :
    (algA6 α₁ α₄).rightTrace₁ = 0 := rt1 (by dsimp [algA6]; ring)
@[simp, grind =] theorem algA6_rightTrace₂ (α₁ α₄ : R) :
    (algA6 α₁ α₄).rightTrace₂ = 0 := rt2 (by dsimp [algA6]; ring)
@[simp, grind =] theorem algA6_traceDet (α₁ α₄ : R) :
    (algA6 α₁ α₄).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA7_α₁ (α₁ α₄ : R) : (algA7 α₁ α₄).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA7_α₂ (α₁ α₄ : R) : (algA7 α₁ α₄).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA7_α₃ (α₁ α₄ : R) : (algA7 α₁ α₄).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA7_α₄ (α₁ α₄ : R) : (algA7 α₁ α₄).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA7_β₁ (α₁ α₄ : R) : (algA7 α₁ α₄).β₁ = 0 := (rfl)
@[simp, grind =] theorem algA7_β₂ (α₁ α₄ : R) : (algA7 α₁ α₄).β₂ = 1 - α₁ := (rfl)
@[simp, grind =] theorem algA7_β₃ (α₁ α₄ : R) : (algA7 α₁ α₄).β₃ = -α₁ := (rfl)
@[simp, grind =] theorem algA7_β₄ (α₁ α₄ : R) : (algA7 α₁ α₄).β₄ = 0 := (rfl)
@[simp, grind =] theorem algA7_leftTrace₁ (α₁ α₄ : R) :
    (algA7 α₁ α₄).leftTrace₁ = 1 := lt1 (by dsimp [algA7]; ring)
@[simp, grind =] theorem algA7_leftTrace₂ (α₁ α₄ : R) :
    (algA7 α₁ α₄).leftTrace₂ = 0 := lt2 (by dsimp [algA7]; ring)
@[simp, grind =] theorem algA7_rightTrace₁ (α₁ α₄ : R) :
    (algA7 α₁ α₄).rightTrace₁ = 0 := rt1 (by dsimp [algA7]; ring)
@[simp, grind =] theorem algA7_rightTrace₂ (α₁ α₄ : R) :
    (algA7 α₁ α₄).rightTrace₂ = 0 := rt2 (by dsimp [algA7]; ring)
@[simp, grind =] theorem algA7_traceDet (α₁ α₄ : R) :
    (algA7 α₁ α₄).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA8_α₁ (β₁ : R) : (algA8 β₁).α₁ = 0 := (rfl)
@[simp, grind =] theorem algA8_α₂ (β₁ : R) : (algA8 β₁).α₂ = 1 := (rfl)
@[simp, grind =] theorem algA8_α₃ (β₁ : R) : (algA8 β₁).α₃ = 1 := (rfl)
@[simp, grind =] theorem algA8_α₄ (β₁ : R) : (algA8 β₁).α₄ = 0 := (rfl)
@[simp, grind =] theorem algA8_β₁ (β₁ : R) : (algA8 β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA8_β₂ (β₁ : R) : (algA8 β₁).β₂ = 1 := (rfl)
@[simp, grind =] theorem algA8_β₃ (β₁ : R) : (algA8 β₁).β₃ = 0 := (rfl)
@[simp, grind =] theorem algA8_β₄ (β₁ : R) : (algA8 β₁).β₄ = -1 := (rfl)
@[simp, grind =] theorem algA8_leftTrace₁ (β₁ : R) :
    (algA8 β₁).leftTrace₁ = 1 := lt1 (by dsimp [algA8]; ring)
@[simp, grind =] theorem algA8_leftTrace₂ (β₁ : R) :
    (algA8 β₁).leftTrace₂ = 0 := lt2 (by dsimp [algA8]; ring)
@[simp, grind =] theorem algA8_rightTrace₁ (β₁ : R) :
    (algA8 β₁).rightTrace₁ = 0 := rt1 (by dsimp [algA8]; ring)
@[simp, grind =] theorem algA8_rightTrace₂ (β₁ : R) :
    (algA8 β₁).rightTrace₂ = 0 := rt2 (by dsimp [algA8]; ring)
@[simp, grind =] theorem algA8_traceDet (β₁ : R) :
    (algA8 β₁).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA10_α₁ (β₁ : R) : (algA10 β₁).α₁ = 0 := (rfl)
@[simp, grind =] theorem algA10_α₂ (β₁ : R) : (algA10 β₁).α₂ = 1 := (rfl)
@[simp, grind =] theorem algA10_α₃ (β₁ : R) : (algA10 β₁).α₃ = 1 := (rfl)
@[simp, grind =] theorem algA10_α₄ (β₁ : R) : (algA10 β₁).α₄ = 1 := (rfl)
@[simp, grind =] theorem algA10_β₁ (β₁ : R) : (algA10 β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA10_β₂ (β₁ : R) : (algA10 β₁).β₂ = 0 := (rfl)
@[simp, grind =] theorem algA10_β₃ (β₁ : R) : (algA10 β₁).β₃ = 0 := (rfl)
@[simp, grind =] theorem algA10_β₄ (β₁ : R) : (algA10 β₁).β₄ = -1 := (rfl)
@[simp, grind =] theorem algA10_leftTrace₁ (β₁ : R) :
    (algA10 β₁).leftTrace₁ = 0 := lt1 (by dsimp [algA10]; ring)
@[simp, grind =] theorem algA10_leftTrace₂ (β₁ : R) :
    (algA10 β₁).leftTrace₂ = 0 := lt2 (by dsimp [algA10]; ring)
@[simp, grind =] theorem algA10_rightTrace₁ (β₁ : R) :
    (algA10 β₁).rightTrace₁ = 0 := rt1 (by dsimp [algA10]; ring)
@[simp, grind =] theorem algA10_rightTrace₂ (β₁ : R) :
    (algA10 β₁).rightTrace₂ = 0 := rt2 (by dsimp [algA10]; ring)
@[simp, grind =] theorem algA10_traceDet (β₁ : R) :
    (algA10 β₁).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA11_α₁ (β₁ : R) : (algA11 β₁).α₁ = 0 := (rfl)
@[simp, grind =] theorem algA11_α₂ (β₁ : R) : (algA11 β₁).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA11_α₃ (β₁ : R) : (algA11 β₁).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA11_α₄ (β₁ : R) : (algA11 β₁).α₄ = 1 := (rfl)
@[simp, grind =] theorem algA11_β₁ (β₁ : R) : (algA11 β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA11_β₂ (β₁ : R) : (algA11 β₁).β₂ = 0 := (rfl)
@[simp, grind =] theorem algA11_β₃ (β₁ : R) : (algA11 β₁).β₃ = 0 := (rfl)
@[simp, grind =] theorem algA11_β₄ (β₁ : R) : (algA11 β₁).β₄ = 0 := (rfl)
@[simp, grind =] theorem algA11_leftTrace₁ (β₁ : R) :
    (algA11 β₁).leftTrace₁ = 0 := lt1 (by dsimp [algA11]; ring)
@[simp, grind =] theorem algA11_leftTrace₂ (β₁ : R) :
    (algA11 β₁).leftTrace₂ = 0 := lt2 (by dsimp [algA11]; ring)
@[simp, grind =] theorem algA11_rightTrace₁ (β₁ : R) :
    (algA11 β₁).rightTrace₁ = 0 := rt1 (by dsimp [algA11]; ring)
@[simp, grind =] theorem algA11_rightTrace₂ (β₁ : R) :
    (algA11 β₁).rightTrace₂ = 0 := rt2 (by dsimp [algA11]; ring)
@[simp, grind =] theorem algA11_traceDet (β₁ : R) :
    (algA11 β₁).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA12_α₁ (β₁ : R) : (algA12 β₁).α₁ = 0 := (rfl)
@[simp, grind =] theorem algA12_α₂ (β₁ : R) : (algA12 β₁).α₂ = 1 := (rfl)
@[simp, grind =] theorem algA12_α₃ (β₁ : R) : (algA12 β₁).α₃ = 1 := (rfl)
@[simp, grind =] theorem algA12_α₄ (β₁ : R) : (algA12 β₁).α₄ = 0 := (rfl)
@[simp, grind =] theorem algA12_β₁ (β₁ : R) : (algA12 β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA12_β₂ (β₁ : R) : (algA12 β₁).β₂ = 0 := (rfl)
@[simp, grind =] theorem algA12_β₃ (β₁ : R) : (algA12 β₁).β₃ = 0 := (rfl)
@[simp, grind =] theorem algA12_β₄ (β₁ : R) : (algA12 β₁).β₄ = -1 := (rfl)
@[simp, grind =] theorem algA12_leftTrace₁ (β₁ : R) :
    (algA12 β₁).leftTrace₁ = 0 := lt1 (by dsimp [algA12]; ring)
@[simp, grind =] theorem algA12_leftTrace₂ (β₁ : R) :
    (algA12 β₁).leftTrace₂ = 0 := lt2 (by dsimp [algA12]; ring)
@[simp, grind =] theorem algA12_rightTrace₁ (β₁ : R) :
    (algA12 β₁).rightTrace₁ = 0 := rt1 (by dsimp [algA12]; ring)
@[simp, grind =] theorem algA12_rightTrace₂ (β₁ : R) :
    (algA12 β₁).rightTrace₂ = 0 := rt2 (by dsimp [algA12]; ring)
@[simp, grind =] theorem algA12_traceDet (β₁ : R) :
    (algA12 β₁).traceDet = 0 := tdet (by simp)

-- Characteristic-2 entries, traces, and bridge equalities
@[simp, grind =] theorem algA1Char2_α₁ (α₁ α₂ α₄ β₁ : R) : (algA1Char2 α₁ α₂ α₄ β₁).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA1Char2_α₂ (α₁ α₂ α₄ β₁ : R) : (algA1Char2 α₁ α₂ α₄ β₁).α₂ = α₂ := (rfl)
@[simp, grind =] theorem algA1Char2_α₃ (α₁ α₂ α₄ β₁ : R) :
    (algA1Char2 α₁ α₂ α₄ β₁).α₃ = α₂ + 1 := (rfl)
@[simp, grind =] theorem algA1Char2_α₄ (α₁ α₂ α₄ β₁ : R) : (algA1Char2 α₁ α₂ α₄ β₁).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA1Char2_β₁ (α₁ α₂ α₄ β₁ : R) : (algA1Char2 α₁ α₂ α₄ β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA1Char2_β₂ (α₁ α₂ α₄ β₁ : R) : (algA1Char2 α₁ α₂ α₄ β₁).β₂ = α₁ := (rfl)
@[simp, grind =] theorem algA1Char2_β₃ (α₁ α₂ α₄ β₁ : R) :
    (algA1Char2 α₁ α₂ α₄ β₁).β₃ = 1 + α₁ := (rfl)
@[simp, grind =] theorem algA1Char2_β₄ (α₁ α₂ α₄ β₁ : R) : (algA1Char2 α₁ α₂ α₄ β₁).β₄ = α₂ := (rfl)

theorem algA1Char2_eq_algA1 (h2 : (2 : R) = 0) (α₁ α₂ α₄ β₁ : R) :
    algA1Char2 α₁ α₂ α₄ β₁ = algA1 α₁ α₂ α₄ β₁ := by
  ext <;> simp only [algA1Char2_α₁, algA1Char2_α₂, algA1Char2_α₃, algA1Char2_α₄,
    algA1Char2_β₁, algA1Char2_β₂, algA1Char2_β₃, algA1Char2_β₄,
    algA1_α₁, algA1_α₂, algA1_α₃, algA1_α₄, algA1_β₁, algA1_β₂, algA1_β₃, algA1_β₄]
  · linear_combination α₁ * h2
  · linear_combination α₁ * h2
  · linear_combination α₂ * h2

@[simp, grind =] theorem algA2Char2_α₁ (α₁ α₄ β₂ : R) : (algA2Char2 α₁ α₄ β₂).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA2Char2_α₂ (α₁ α₄ β₂ : R) : (algA2Char2 α₁ α₄ β₂).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA2Char2_α₃ (α₁ α₄ β₂ : R) : (algA2Char2 α₁ α₄ β₂).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA2Char2_α₄ (α₁ α₄ β₂ : R) : (algA2Char2 α₁ α₄ β₂).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA2Char2_β₁ (α₁ α₄ β₂ : R) : (algA2Char2 α₁ α₄ β₂).β₁ = 1 := (rfl)
@[simp, grind =] theorem algA2Char2_β₂ (α₁ α₄ β₂ : R) : (algA2Char2 α₁ α₄ β₂).β₂ = β₂ := (rfl)
@[simp, grind =] theorem algA2Char2_β₃ (α₁ α₄ β₂ : R) : (algA2Char2 α₁ α₄ β₂).β₃ = 1 + α₁ := (rfl)
@[simp, grind =] theorem algA2Char2_β₄ (α₁ α₄ β₂ : R) : (algA2Char2 α₁ α₄ β₂).β₄ = 0 := (rfl)

theorem algA2Char2_eq_algA2 (h2 : (2 : R) = 0) (α₁ α₄ β₂ : R) :
    algA2Char2 α₁ α₄ β₂ = algA2 α₁ α₄ β₂ := by
  ext <;> simp only [algA2Char2_α₁, algA2Char2_α₂, algA2Char2_α₃, algA2Char2_α₄,
    algA2Char2_β₁, algA2Char2_β₂, algA2Char2_β₃, algA2Char2_β₄,
    algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄, algA2_β₁, algA2_β₂, algA2_β₃, algA2_β₄]
  linear_combination α₁ * h2

@[simp, grind =] theorem algA3Char2_α₁ (α₁ α₄ β₂ : R) : (algA3Char2 α₁ α₄ β₂).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA3Char2_α₂ (α₁ α₄ β₂ : R) : (algA3Char2 α₁ α₄ β₂).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA3Char2_α₃ (α₁ α₄ β₂ : R) : (algA3Char2 α₁ α₄ β₂).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA3Char2_α₄ (α₁ α₄ β₂ : R) : (algA3Char2 α₁ α₄ β₂).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA3Char2_β₁ (α₁ α₄ β₂ : R) : (algA3Char2 α₁ α₄ β₂).β₁ = 0 := (rfl)
@[simp, grind =] theorem algA3Char2_β₂ (α₁ α₄ β₂ : R) : (algA3Char2 α₁ α₄ β₂).β₂ = β₂ := (rfl)
@[simp, grind =] theorem algA3Char2_β₃ (α₁ α₄ β₂ : R) : (algA3Char2 α₁ α₄ β₂).β₃ = 1 + α₁ := (rfl)
@[simp, grind =] theorem algA3Char2_β₄ (α₁ α₄ β₂ : R) : (algA3Char2 α₁ α₄ β₂).β₄ = 0 := (rfl)

theorem algA3Char2_eq_algA3 (h2 : (2 : R) = 0) (α₁ α₄ β₂ : R) :
    algA3Char2 α₁ α₄ β₂ = algA3 α₁ α₄ β₂ := by
  ext <;> simp only [algA3Char2_α₁, algA3Char2_α₂, algA3Char2_α₃, algA3Char2_α₄,
    algA3Char2_β₁, algA3Char2_β₂, algA3Char2_β₃, algA3Char2_β₄,
    algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]
  linear_combination α₁ * h2

@[simp, grind =] theorem algA4Char2_α₁ (α₁ β₁ β₂ : R) : (algA4Char2 α₁ β₁ β₂).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA4Char2_α₂ (α₁ β₁ β₂ : R) : (algA4Char2 α₁ β₁ β₂).α₂ = 1 := (rfl)
@[simp, grind =] theorem algA4Char2_α₃ (α₁ β₁ β₂ : R) : (algA4Char2 α₁ β₁ β₂).α₃ = 1 := (rfl)
@[simp, grind =] theorem algA4Char2_α₄ (α₁ β₁ β₂ : R) : (algA4Char2 α₁ β₁ β₂).α₄ = 0 := (rfl)
@[simp, grind =] theorem algA4Char2_β₁ (α₁ β₁ β₂ : R) : (algA4Char2 α₁ β₁ β₂).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA4Char2_β₂ (α₁ β₁ β₂ : R) : (algA4Char2 α₁ β₁ β₂).β₂ = β₂ := (rfl)
@[simp, grind =] theorem algA4Char2_β₃ (α₁ β₁ β₂ : R) : (algA4Char2 α₁ β₁ β₂).β₃ = 1 + α₁ := (rfl)
@[simp, grind =] theorem algA4Char2_β₄ (α₁ β₁ β₂ : R) : (algA4Char2 α₁ β₁ β₂).β₄ = 1 := (rfl)
@[simp, grind =] theorem algA4Char2_leftTrace₁ (α₁ β₁ β₂ : R) :
    (algA4Char2 α₁ β₁ β₂).leftTrace₁ = α₁ + β₂ := lt1 rfl

@[simp, grind =] theorem algA5Char2_α₁ (α₁ α₄ : R) : (algA5Char2 α₁ α₄).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA5Char2_α₂ (α₁ α₄ : R) : (algA5Char2 α₁ α₄).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA5Char2_α₃ (α₁ α₄ : R) : (algA5Char2 α₁ α₄).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA5Char2_α₄ (α₁ α₄ : R) : (algA5Char2 α₁ α₄).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA5Char2_β₁ (α₁ α₄ : R) : (algA5Char2 α₁ α₄).β₁ = 1 := (rfl)
@[simp, grind =] theorem algA5Char2_β₂ (α₁ α₄ : R) : (algA5Char2 α₁ α₄).β₂ = 1 + α₁ := (rfl)
@[simp, grind =] theorem algA5Char2_β₃ (α₁ α₄ : R) : (algA5Char2 α₁ α₄).β₃ = α₁ := (rfl)
@[simp, grind =] theorem algA5Char2_β₄ (α₁ α₄ : R) : (algA5Char2 α₁ α₄).β₄ = 0 := (rfl)

theorem algA5Char2_eq_algA6 (h2 : (2 : R) = 0) (α₁ α₄ : R) :
    algA5Char2 α₁ α₄ = algA6 α₁ α₄ := by
  ext <;> simp only [algA5Char2_α₁, algA5Char2_α₂, algA5Char2_α₃, algA5Char2_α₄,
    algA5Char2_β₁, algA5Char2_β₂, algA5Char2_β₃, algA5Char2_β₄,
    algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄, algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄]
  · linear_combination α₁ * h2
  · linear_combination α₁ * h2

@[simp, grind =] theorem algA6Char2_α₁ (α₁ α₄ : R) : (algA6Char2 α₁ α₄).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA6Char2_α₂ (α₁ α₄ : R) : (algA6Char2 α₁ α₄).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA6Char2_α₃ (α₁ α₄ : R) : (algA6Char2 α₁ α₄).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA6Char2_α₄ (α₁ α₄ : R) : (algA6Char2 α₁ α₄).α₄ = α₄ := (rfl)
@[simp, grind =] theorem algA6Char2_β₁ (α₁ α₄ : R) : (algA6Char2 α₁ α₄).β₁ = 0 := (rfl)
@[simp, grind =] theorem algA6Char2_β₂ (α₁ α₄ : R) : (algA6Char2 α₁ α₄).β₂ = 1 + α₁ := (rfl)
@[simp, grind =] theorem algA6Char2_β₃ (α₁ α₄ : R) : (algA6Char2 α₁ α₄).β₃ = α₁ := (rfl)
@[simp, grind =] theorem algA6Char2_β₄ (α₁ α₄ : R) : (algA6Char2 α₁ α₄).β₄ = 0 := (rfl)

theorem algA6Char2_eq_algA7 (h2 : (2 : R) = 0) (α₁ α₄ : R) :
    algA6Char2 α₁ α₄ = algA7 α₁ α₄ := by
  ext <;> simp only [algA6Char2_α₁, algA6Char2_α₂, algA6Char2_α₃, algA6Char2_α₄,
    algA6Char2_β₁, algA6Char2_β₂, algA6Char2_β₃, algA6Char2_β₄,
    algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]
  · linear_combination α₁ * h2
  · linear_combination α₁ * h2

@[simp, grind =] theorem algA7Char2_α₁ (α₁ β₁ : R) : (algA7Char2 α₁ β₁).α₁ = α₁ := (rfl)
@[simp, grind =] theorem algA7Char2_α₂ (α₁ β₁ : R) : (algA7Char2 α₁ β₁).α₂ = 1 := (rfl)
@[simp, grind =] theorem algA7Char2_α₃ (α₁ β₁ : R) : (algA7Char2 α₁ β₁).α₃ = 1 := (rfl)
@[simp, grind =] theorem algA7Char2_α₄ (α₁ β₁ : R) : (algA7Char2 α₁ β₁).α₄ = 0 := (rfl)
@[simp, grind =] theorem algA7Char2_β₁ (α₁ β₁ : R) : (algA7Char2 α₁ β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA7Char2_β₂ (α₁ β₁ : R) : (algA7Char2 α₁ β₁).β₂ = 1 + α₁ := (rfl)
@[simp, grind =] theorem algA7Char2_β₃ (α₁ β₁ : R) : (algA7Char2 α₁ β₁).β₃ = α₁ := (rfl)
@[simp, grind =] theorem algA7Char2_β₄ (α₁ β₁ : R) : (algA7Char2 α₁ β₁).β₄ = 1 := (rfl)

@[simp, grind =] theorem algA8Char2_α₁ (β₁ : R) : (algA8Char2 β₁).α₁ = 0 := (rfl)
@[simp, grind =] theorem algA8Char2_α₂ (β₁ : R) : (algA8Char2 β₁).α₂ = 1 := (rfl)
@[simp, grind =] theorem algA8Char2_α₃ (β₁ : R) : (algA8Char2 β₁).α₃ = 1 := (rfl)
@[simp, grind =] theorem algA8Char2_α₄ (β₁ : R) : (algA8Char2 β₁).α₄ = 1 := (rfl)
@[simp, grind =] theorem algA8Char2_β₁ (β₁ : R) : (algA8Char2 β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA8Char2_β₂ (β₁ : R) : (algA8Char2 β₁).β₂ = 0 := (rfl)
@[simp, grind =] theorem algA8Char2_β₃ (β₁ : R) : (algA8Char2 β₁).β₃ = 0 := (rfl)
@[simp, grind =] theorem algA8Char2_β₄ (β₁ : R) : (algA8Char2 β₁).β₄ = -1 := (rfl)
@[simp, grind =] theorem algA8Char2_leftTrace₁ (β₁ : R) :
    (algA8Char2 β₁).leftTrace₁ = 0 := lt1 (by dsimp [algA8Char2]; ring)
@[simp, grind =] theorem algA8Char2_leftTrace₂ (β₁ : R) :
    (algA8Char2 β₁).leftTrace₂ = 0 := lt2 (by dsimp [algA8Char2]; ring)
@[simp, grind =] theorem algA8Char2_rightTrace₁ (β₁ : R) :
    (algA8Char2 β₁).rightTrace₁ = 0 := rt1 (by dsimp [algA8Char2]; ring)
@[simp, grind =] theorem algA8Char2_rightTrace₂ (β₁ : R) :
    (algA8Char2 β₁).rightTrace₂ = 0 := rt2 (by dsimp [algA8Char2]; ring)
@[simp, grind =] theorem algA8Char2_traceDet (β₁ : R) :
    (algA8Char2 β₁).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA9Char2_α₁ (β₁ : R) : (algA9Char2 β₁).α₁ = 0 := (rfl)
@[simp, grind =] theorem algA9Char2_α₂ (β₁ : R) : (algA9Char2 β₁).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA9Char2_α₃ (β₁ : R) : (algA9Char2 β₁).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA9Char2_α₄ (β₁ : R) : (algA9Char2 β₁).α₄ = 1 := (rfl)
@[simp, grind =] theorem algA9Char2_β₁ (β₁ : R) : (algA9Char2 β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA9Char2_β₂ (β₁ : R) : (algA9Char2 β₁).β₂ = 0 := (rfl)
@[simp, grind =] theorem algA9Char2_β₃ (β₁ : R) : (algA9Char2 β₁).β₃ = 0 := (rfl)
@[simp, grind =] theorem algA9Char2_β₄ (β₁ : R) : (algA9Char2 β₁).β₄ = 0 := (rfl)
@[simp, grind =] theorem algA9Char2_leftTrace₁ (β₁ : R) :
    (algA9Char2 β₁).leftTrace₁ = 0 := lt1 (by dsimp [algA9Char2]; ring)
@[simp, grind =] theorem algA9Char2_leftTrace₂ (β₁ : R) :
    (algA9Char2 β₁).leftTrace₂ = 0 := lt2 (by dsimp [algA9Char2]; ring)
@[simp, grind =] theorem algA9Char2_rightTrace₁ (β₁ : R) :
    (algA9Char2 β₁).rightTrace₁ = 0 := rt1 (by dsimp [algA9Char2]; ring)
@[simp, grind =] theorem algA9Char2_rightTrace₂ (β₁ : R) :
    (algA9Char2 β₁).rightTrace₂ = 0 := rt2 (by dsimp [algA9Char2]; ring)
@[simp, grind =] theorem algA9Char2_traceDet (β₁ : R) :
    (algA9Char2 β₁).traceDet = 0 := tdet (by simp)

@[simp, grind =] theorem algA10Char2_α₁ (β₁ : R) : (algA10Char2 β₁).α₁ = 1 := (rfl)
@[simp, grind =] theorem algA10Char2_α₂ (β₁ : R) : (algA10Char2 β₁).α₂ = 1 := (rfl)
@[simp, grind =] theorem algA10Char2_α₃ (β₁ : R) : (algA10Char2 β₁).α₃ = 1 := (rfl)
@[simp, grind =] theorem algA10Char2_α₄ (β₁ : R) : (algA10Char2 β₁).α₄ = 0 := (rfl)
@[simp, grind =] theorem algA10Char2_β₁ (β₁ : R) : (algA10Char2 β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA10Char2_β₂ (β₁ : R) : (algA10Char2 β₁).β₂ = 1 := (rfl)
@[simp, grind =] theorem algA10Char2_β₃ (β₁ : R) : (algA10Char2 β₁).β₃ = 1 := (rfl)
@[simp, grind =] theorem algA10Char2_β₄ (β₁ : R) : (algA10Char2 β₁).β₄ = 1 := (rfl)

@[simp, grind =] theorem algA11Char2_α₁ (β₁ : R) : (algA11Char2 β₁).α₁ = 0 := (rfl)
@[simp, grind =] theorem algA11Char2_α₂ (β₁ : R) : (algA11Char2 β₁).α₂ = 1 := (rfl)
@[simp, grind =] theorem algA11Char2_α₃ (β₁ : R) : (algA11Char2 β₁).α₃ = 1 := (rfl)
@[simp, grind =] theorem algA11Char2_α₄ (β₁ : R) : (algA11Char2 β₁).α₄ = 0 := (rfl)
@[simp, grind =] theorem algA11Char2_β₁ (β₁ : R) : (algA11Char2 β₁).β₁ = β₁ := (rfl)
@[simp, grind =] theorem algA11Char2_β₂ (β₁ : R) : (algA11Char2 β₁).β₂ = 0 := (rfl)
@[simp, grind =] theorem algA11Char2_β₃ (β₁ : R) : (algA11Char2 β₁).β₃ = 0 := (rfl)
@[simp, grind =] theorem algA11Char2_β₄ (β₁ : R) : (algA11Char2 β₁).β₄ = 1 := (rfl)

end CanonicalAPI

section AlgA9API

variable {F : Type*} [Field F]

@[simp, grind =] theorem algA9_α₁ : (algA9 F).α₁ = (3 : F)⁻¹ := (rfl)
@[simp, grind =] theorem algA9_α₂ : (algA9 F).α₂ = 0 := (rfl)
@[simp, grind =] theorem algA9_α₃ : (algA9 F).α₃ = 0 := (rfl)
@[simp, grind =] theorem algA9_α₄ : (algA9 F).α₄ = 0 := (rfl)
@[simp, grind =] theorem algA9_β₁ : (algA9 F).β₁ = 1 := (rfl)
@[simp, grind =] theorem algA9_β₂ : (algA9 F).β₂ = 2 * (3 : F)⁻¹ := (rfl)
@[simp, grind =] theorem algA9_β₃ : (algA9 F).β₃ = -(3 : F)⁻¹ := (rfl)
@[simp, grind =] theorem algA9_β₄ : (algA9 F).β₄ = 0 := (rfl)

theorem algA9_leftTrace₁ (h3 : (3 : F) ≠ 0) : (algA9 F).leftTrace₁ = 1 := by
  rw [algA9_eq_mscA9]; exact StructMatrix.mscA9_leftTrace₁ F h3
@[simp, grind =] theorem algA9_leftTrace₂ : (algA9 F).leftTrace₂ = 0 := by
  rw [algA9_eq_mscA9]; exact StructMatrix.mscA9_leftTrace₂ F
@[simp, grind =] theorem algA9_rightTrace₁ : (algA9 F).rightTrace₁ = 0 := by
  rw [algA9_eq_mscA9]; exact StructMatrix.mscA9_rightTrace₁ F
@[simp, grind =] theorem algA9_rightTrace₂ : (algA9 F).rightTrace₂ = 0 := by
  rw [algA9_eq_mscA9]; exact StructMatrix.mscA9_rightTrace₂ F
@[simp, grind =] theorem algA9_traceDet : (algA9 F).traceDet = 0 := by
  rw [algA9_eq_mscA9]; exact StructMatrix.mscA9_traceDet F

end AlgA9API

end Papers.arxiv_2409_08814
