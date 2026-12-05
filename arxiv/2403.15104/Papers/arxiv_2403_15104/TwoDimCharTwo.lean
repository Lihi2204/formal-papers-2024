module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Bekbaev, "On finite dimensional algebras
   with only trivial derivations(automorphisms) and simple algebras", arXiv:2403.15104,
   https://arxiv.org/abs/2403.15104. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15104/README.md.
-/

public import Papers.arxiv_2403_15104.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.Algebra.TwoDimAlgebra.Ideals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_15104.Automorphisms
import Papers.arxiv_2403_15104.Derivations
import Papers.arxiv_2403_15104.TwoDimCharNe
import Papers.arxiv_2403_15104.TwoDimStrata

/-!
# Classification of Two-Dimensional Algebras in Characteristic `2` (`arXiv:2403.15104`)

Section 7 (`Char = 2`) of U. Bekbaev, *"On finite dimensional algebras with only trivial
derivations(automorphisms) and simple algebras"* (`arXiv:2403.15104`):

- **Theorem 7.2 (`L313`)**: `InThm7_2List`, `thm_7_2_refuted` (unsoundness over `ZMod 2` via
  `A₅,₂(1,0)`, `A₆,₂(0,0)`, `A₂,₂(1,0,0)` and non-uniqueness over `RatFunc (ZMod 2)` via
  `A₄,₂(0,0,0) ≅ A₄,₂(0, X²+X, 0)`).
- **Theorem 7.5 (`L460`)**: `InThm7_5List`, `thm_7_5_sound` (unconditional soundness),
  `thm_7_5_iff` / `thm_7_5_iff_f2` (completeness over square-closed / `𝔽₂` fields),
  `thm_7_5_uniqueness_refuted` (over `ZMod 2`), and `thm_7_5_completeness_refuted` (over
  imperfect `RatFunc (ZMod 2)` via `A₁₁,₂(X)`).
- **Theorem 7.8 (`L631`)**: `InThm7_8List`, `thm_7_8_refuted` (over `ZMod 2`: non-simple
  `A₂,₂(0,1,1)` included and simple `A₉,₂(1)` omitted).
- **Theorem 7.11 Parts 2 & 3 (`L830–856`)**: `InThm7_11Char2DerDiffAutList`,
  `InThm7_11Char2AutDiffDerList`, `thm_7_11_char2_der_diff_aut_refuted`, and
  `thm_7_11_char2_aut_diff_der_refuted`.
-/

public section

namespace Papers.arxiv_2403_15104

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section Char2Predicates

/-- Non-root condition `(β₁ t³ + t + 1)(β₁ t² + β₁ t + 1) ≠ 0` for `A₈,₂(β₁)`. -/
def a8Char2PolyNoRoot (K : Type*) [CommRing K] (β₁ : K) : Prop :=
  ¬ ∃ t : K, (β₁ * t ^ 3 + t + 1) * (β₁ * t ^ 2 + β₁ * t + 1) = 0

theorem a8Char2PolyNoRoot_def (K : Type*) [CommRing K] (β₁ : K) : a8Char2PolyNoRoot K β₁ =
    (¬ ∃ t : K, (β₁ * t ^ 3 + t + 1) * (β₁ * t ^ 2 + β₁ * t + 1) = 0) := (rfl)

@[simp] theorem a8Char2PolyNoRoot_iff {K : Type*} [CommRing K] {β₁ : K} :
    a8Char2PolyNoRoot K β₁ ↔
      ¬ ∃ t : K, (β₁ * t ^ 3 + t + 1) * (β₁ * t ^ 2 + β₁ * t + 1) = 0 := Iff.rfl

/-- First parameter equation `β₁ = 1 / (d² + d + 1)` governing automorphisms of `A₈,₂(β₁)`. -/
def HasA8Char2Eq1 (K : Type*) [Field K] (β₁ : K) : Prop :=
  ∃ d : K, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = 1 / (d ^ 2 + d + 1)

theorem hasA8Char2Eq1_def (K : Type*) [Field K] (β₁ : K) :
    HasA8Char2Eq1 K β₁ = (∃ d : K, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = 1 / (d ^ 2 + d + 1)) := (rfl)

@[simp] theorem hasA8Char2Eq1_iff {K : Type*} [Field K] {β₁ : K} :
    HasA8Char2Eq1 K β₁ ↔ ∃ d : K, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = 1 / (d ^ 2 + d + 1) := Iff.rfl

/-- Second parameter equation `β₁ = (d + 1) / d³` governing automorphisms of `A₈,₂(β₁)`. -/
def HasA8Char2Eq2 (K : Type*) [Field K] (β₁ : K) : Prop := ∃ d : K, d ≠ 0 ∧ β₁ = (d + 1) / d ^ 3

theorem hasA8Char2Eq2_def (K : Type*) [Field K] (β₁ : K) :
    HasA8Char2Eq2 K β₁ = (∃ d : K, d ≠ 0 ∧ β₁ = (d + 1) / d ^ 3) := (rfl)

@[simp] theorem hasA8Char2Eq2_iff {K : Type*} [Field K] {β₁ : K} :
    HasA8Char2Eq2 K β₁ ↔ ∃ d : K, d ≠ 0 ∧ β₁ = (d + 1) / d ^ 3 := Iff.rfl

/-- Literal membership in the Theorem 7.2 list (`main.tex` L313–369, `Char = 2`). -/
def InThm7_2List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1Char2 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, (α₄ ≠ 0 ∨ β₂ ≠ 1) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2Char2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ β₁ β₂ : K, β₂ ≠ 1 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4Char2 α₁ β₁ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, (α₄ ≠ 0 ∨ (α₁ = 1 ∧ α₄ = 0)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA5Char2 α₁ α₄).Alg)) ∨
  (∃ α₁ α₄ : K, (α₁ ≠ 1 ∨ α₄ ≠ 0) ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6Char2 α₁ α₄).Alg)) ∨
  (∃ α₁ β₁ : K, α₁ ≠ 1 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7Char2 α₁ β₁).Alg)) ∨
  (∃ β₁ : K, a8Char2PolyNoRoot K β₁ ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8Char2 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ + t ^ 3 = 0) ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA9Char2 β₁).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10Char2 β₁).Alg))

/-- Literal membership in the Theorem 7.5 list (`main.tex` L460–519, `Char = 2`). -/
def InThm7_5List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1Char2 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2Char2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, (α₄ ≠ 0 ∨ (α₄ = 0 ∧ β₂ = 0 ∧ ∀ x : K, x = 0 ∨ x = 1)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3Char2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4Char2 α₁ β₁ 1).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA5Char2 α₁ α₄).Alg)) ∨
  (∃ α₁ α₄ : K, (α₄ ≠ 0 ∨ (α₁ = 0 ∧ α₄ = 0 ∧ ∀ x : K, x = 0 ∨ x = 1)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6Char2 α₁ α₄).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7Char2 1 β₁).Alg)) ∨
  (∃ β₁ : K, a8Char2PolyNoRoot K β₁ ∧ ¬ HasA8Char2Eq1 K β₁ ∧ ¬ HasA8Char2Eq2 K β₁ ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8Char2 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ + t ^ 3 = 0) ∧ (∀ d : K, d ^ 3 = 1 → d = 1) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA9Char2 β₁).Alg)) ∨
  ((∀ x : K, x = 0 ∨ x = 1) ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11Char2 (0 : K)).Alg))

/-- Literal membership in the Theorem 7.8 list (`main.tex` L631–686, `Char = 2`). -/
def InThm7_8List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, (α₄ ≠ α₁ ∨ β₁ ≠ α₂) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1Char2 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ (β₂ ≠ 1 + α₁ ∨ (β₂ = 1 + α₁ ∧ 1 + α₁ = α₄)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2Char2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ (β₂ ≠ 1 + α₁ ∨ (β₂ = 0 ∧ α₁ = 1)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3Char2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ β₁ β₂ : K, (β₂ ≠ 1 + α₁ ∨ (β₂ = 0 ∧ α₁ = 1 ∧ ∃ a : K, β₁ = a + a ^ 2)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4Char2 α₁ β₁ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA5Char2 α₁ α₄).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6Char2 α₁ α₄).Alg)) ∨
  (∃ α₁ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7Char2 α₁ β₁).Alg)) ∨
  (∃ β₁ : K, a8Char2PolyNoRoot K β₁ ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8Char2 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ + t ^ 3 = 0) ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA9Char2 β₁).Alg)) ∨
  (∃ β₁ : K, (∃ a : K, β₁ = a ^ 2) ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11Char2 β₁).Alg))

/-- Literal membership in Theorem 7.11 Part 2 (`main.tex` L830–844). -/
def InThm7_11Char2DerDiffAutList (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ β₂ : K, β₂ ≠ 1 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2Char2 α₁ 0 β₂).Alg)) ∨
  (∃ α₁ β₁ β₂ : K, β₂ ≠ 1 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4Char2 α₁ β₁ β₂).Alg)) ∨
  Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA5Char2 (1 : K) 0).Alg) ∨
  (∃ α₁ : K, α₁ ≠ 1 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6Char2 α₁ 0).Alg)) ∨
  (∃ α₁ β₁ : K, α₁ ≠ 1 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7Char2 α₁ β₁).Alg)) ∨
  (∃ β₁ : K, a8Char2PolyNoRoot K β₁ ∧ (HasA8Char2Eq1 K β₁ ∨ HasA8Char2Eq2 K β₁) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8Char2 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ + t ^ 3 = 0) ∧ (∃ d : K, d ≠ 1 ∧ d ^ 3 = 1) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA9Char2 β₁).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10Char2 β₁).Alg))

/-- Literal membership in Theorem 7.11 Part 3 (`main.tex` L846–856). -/
def InThm7_11Char2AutDiffDerList (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₄ β₂ : K, (α₄ ≠ 0 ∨ (α₄ = 0 ∧ β₂ = 0 ∧ ∀ x : K, x = 0 ∨ x = 1)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3Char2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4Char2 α₁ β₁ 1).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7Char2 1 β₁).Alg)) ∨
  ((∀ x : K, x = 0 ∨ x = 1) ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11Char2 (0 : K)).Alg))

end Char2Predicates

/-! ### 3. Characteristic `2` Family Automorphisms, Classifications, and Refutations -/

section CharacteristicTwo

private lemma one_add_one_eq_zero {K : Type*} [CommRing K] (h2 : (2 : K) = 0) :
    (1 + 1 : K) = 0 := by linear_combination h2

private lemma add_sq_char2 {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (x y : K) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by linear_combination x * y * h2

private lemma hasTrivDer_mscPaperA4Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (α₁ β₁ β₂ : K) : HasTrivDer K (mscPaperA4Char2 α₁ β₁ β₂).Alg ↔ β₂ ≠ 1 := by
  rw [hasTrivDer_structMatrix_iff]; simp only [mscPaperA4Char2_entries]
  refine ⟨fun h h1 ↦ one_ne_zero (h 0 0 1 0 (by linear_combination h2)
      (by rw [h1]; linear_combination h2) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring)).2.2.1, fun hne a b c d h1 h2' _ _ h5 h6 h7 _ ↦ ?_⟩
  have hb : b = 0 := by linear_combination h7
  have hd : d = 0 := by linear_combination h5 + hb
  rw [hb] at h1 h6; rw [hd] at h2'
  have ha : a = 0 := by linear_combination h6 - h1 + c * h2
  rw [ha] at h2'
  exact ⟨ha, hb, (mul_eq_zero.mp (by linear_combination h2' - c * h2 : c * (β₂ - 1) = 0)
    ).resolve_right (sub_ne_zero.mpr hne), hd⟩

private lemma not_hasTrivDer_mscPaperA5Char2_zero {K : Type*} [Field K] (α₁ : K) :
    ¬ HasTrivDer K (mscPaperA5Char2 α₁ 0).Alg := by
  rw [hasTrivDer_structMatrix_iff]; simp only [mscPaperA5Char2_entries]; intro h
  exact one_ne_zero (by refine (h 0 0 1 (α₁ + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.2.1 <;> ring)

private lemma not_hasTrivDer_mscPaperA6Char2 {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (α₁ α₄ : K) : ¬ HasTrivDer K (mscPaperA6Char2 α₁ α₄).Alg := by
  rw [hasTrivDer_structMatrix_iff]; simp only [mscPaperA6Char2_entries]; intro h
  exact one_ne_zero (by refine (h 0 0 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.2.2 <;>
    (first | ring1 | linear_combination α₄ * h2))

private lemma not_hasTrivDer_mscPaperA2Char2_zero {K : Type*} [Field K] (α₁ β₂ : K) :
    ¬ HasTrivDer K (mscPaperA2Char2 α₁ 0 β₂).Alg := by
  rw [hasTrivDer_structMatrix_iff]; simp only [mscPaperA2Char2_entries]; intro h
  exact one_ne_zero (by refine (h 0 0 1 (β₂ + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.2.1 <;> ring)

private lemma mscPaperA1_eq_char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) (α₁ α₂ α₄ β₁ : K) :
    mscPaperA1 α₁ α₂ α₄ β₁ = mscPaperA1Char2 α₁ α₂ α₄ β₁ := by
  ext <;> simp only [mscPaperA1_entries, mscPaperA1Char2_entries] <;>
    (first | ring1 | linear_combination -α₁ * h2 | linear_combination -α₂ * h2)

private lemma mscPaperA2_eq_char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) (α₁ α₄ β₂ : K) :
    mscPaperA2 α₁ α₄ β₂ = mscPaperA2Char2 α₁ α₄ β₂ := by
  ext <;> simp only [mscPaperA2_entries, mscPaperA2Char2_entries]; linear_combination -α₁ * h2

private lemma mscPaperA3_eq_char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) (α₁ α₄ β₂ : K) :
    mscPaperA3 α₁ α₄ β₂ = mscPaperA3Char2 α₁ α₄ β₂ := by
  ext <;> simp only [mscPaperA3_entries, mscPaperA3Char2_entries]; linear_combination -α₁ * h2

private lemma mscPaperA6_eq_char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) (α₁ α₄ : K) :
    mscPaperA6 α₁ α₄ = mscPaperA5Char2 α₁ α₄ := by
  ext <;> simp only [mscPaperA6_entries, mscPaperA5Char2_entries] <;> linear_combination -α₁ * h2

private lemma mscPaperA7_eq_char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) (α₁ α₄ : K) :
    mscPaperA7 α₁ α₄ = mscPaperA6Char2 α₁ α₄ := by
  ext <;> simp only [mscPaperA7_entries, mscPaperA6Char2_entries] <;> linear_combination -α₁ * h2

private lemma mscPaperA10_eq_char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) (β₁ : K) :
    mscPaperA10 β₁ = mscPaperA8Char2 β₁ := by
  ext <;> simp only [mscPaperA10_entries, mscPaperA8Char2_entries]; linear_combination -h2

private lemma mscPaperA11_eq_char2 {K : Type*} [Field K] (β₁ : K) :
    mscPaperA11 β₁ = mscPaperA9Char2 β₁ := by
  ext <;> simp only [mscPaperA11_entries, mscPaperA9Char2_entries]

private lemma hasTrivAut_mscPaperA1Char2 {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (α₁ α₂ α₄ β₁ : K) : HasTrivAut K (mscPaperA1Char2 α₁ α₂ α₄ β₁).Alg :=
  mscPaperA1_eq_char2 h2 α₁ α₂ α₄ β₁ ▸ mscPaperA1_hasTrivAut' α₁ α₂ α₄ β₁

private lemma hasTrivAut_char2_alpha4_ne_zero {K : Type*} [Field K] (h2 : (2 : K) = 0)
    {M : StructMatrix K}
    (hup : ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0)
    (hα₂ : M.α₂ = 0) (hα₃ : M.α₃ = 0) (hα₄ : M.α₄ ≠ 0) (hβ₄ : M.β₄ = 0) :
    HasTrivAut K M.Alg := by
  rw [hasTrivAut_iff_forall_changeBasis_eq_one]; intro g hg; obtain ⟨ha, hb, hd⟩ := hup g hg
  have hdet : 1 * g 1 1 - 0 * g 1 0 ≠ 0 := by simpa using hd
  have hcb := (changeBasis_gl2Mk_eq_iff M M 1 0 (g 1 0) (g 1 1) hdet).mp
    (gl2_ext_eq ha hb rfl rfl hdet ▸ hg)
  have hf := congrArg Alg.fst hcb.2.2.2
  simp only [add_fst, mul_fst, smul_fst, mkVec_fst, mkVec_snd, hα₂, hα₃, hβ₄, zero_mul,
    mul_zero, add_zero, zero_add] at hf
  have hd_sq : (g 1 1) ^ 2 * M.α₄ = M.α₄ := by rw [sq]; linear_combination hf
  have hd1 : g 1 1 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) ((mul_eq_zero.mp
    (by linear_combination hd_sq + (1 - g 1 1) * M.α₄ * h2 :
      (g 1 1 - 1) ^ 2 * M.α₄ = 0)).resolve_right hα₄))
  have hc0 : g 1 0 = 0 := (mul_eq_zero.mp (by
    simpa [mul_fst, mkVec_fst, hα₂, hα₃, hd1] using congrArg Alg.fst hcb.2.1 :
      M.α₄ * g 1 0 = 0)).resolve_left hα₄
  exact gl2_eq_one ha hb hc0 hd1

private lemma hasTrivAut_char2_stratumII_alpha4_zero_iff {K : Type*} [Field K] (h2 : (2 : K) = 0)
    {M : StructMatrix K} (haut : HasTrivAut K M.Alg) (hα₂ : M.α₂ = 0) (hα₃ : M.α₃ = 0)
    (hα₄ : M.α₄ = 0) (hβ₄ : M.β₄ = 0) (hβ₁ : M.β₁ = 0 ∨ M.β₁ = 1) :
    M.β₂ + M.β₃ - M.α₁ = 1 ∧ ∀ x : K, x = 0 ∨ x = 1 := by
  set k := M.β₂ + M.β₃ - M.α₁
  have hchk (c d : K) (hd : d ≠ 0) (hne : c ≠ 0 ∨ d ≠ 1) (heq : c * k + M.β₁ * (d + 1) = 0) :
      False :=
    not_hasTrivAut_of_gl2Mk 1 0 c d (by simpa using hd)
      (hne.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
      (by
        ext
        · simp [hα₂, hα₃, hα₄]
        · simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd, hβ₄]
          linear_combination heq - M.β₁ * d * h2)
      (by ext <;> simp [hα₂, hα₄, hβ₄]) (by ext <;> simp [hα₃, hα₄, hβ₄])
      (by ext <;> simp [hα₄, hβ₄]) haut
  have hk1 : k = 1 := by
    by_contra hk; rcases hβ₁ with hb | hb <;> by_cases hk0 : k = 0
    · exact hchk 1 1 one_ne_zero (Or.inl one_ne_zero) (by rw [hk0, hb]; ring)
    · exact hchk 0 k hk0 (Or.inr hk) (by rw [hb]; ring)
    · exact hchk 1 1 one_ne_zero (Or.inl one_ne_zero) (by rw [hk0, hb]; linear_combination h2)
    · exact hchk 1 (k + 1) (fun h ↦ hk (by linear_combination h - h2)) (Or.inl one_ne_zero)
        (by rw [hb]; linear_combination (k + 1) * h2)
  refine ⟨hk1, fun x ↦ by_contra fun hx ↦ ?_⟩; push Not at hx
  rcases hβ₁ with hb | hb
  · exact hchk 0 x hx.1 (Or.inr hx.2) (by rw [hb]; ring)
  · exact hchk (x + 1) x hx.1 (Or.inr hx.2) (by rw [hb, hk1]; linear_combination (x + 1) * h2)

private lemma hasTrivAut_char2_diag_iff {K : Type*} [Field K] (h2 : (2 : K) = 0)
    {M : StructMatrix K}
    (hup : ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0)
    (hα₂ : M.α₂ = 0) (hα₃ : M.α₃ = 0) (hβ₄ : M.β₄ = 0) (hβ₁ : M.β₁ = 0 ∨ M.β₁ = 1) :
    HasTrivAut K M.Alg ↔
      M.α₄ ≠ 0 ∨ (M.α₄ = 0 ∧ M.β₂ + M.β₃ - M.α₁ = 1 ∧ ∀ x : K, x = 0 ∨ x = 1) := by
  by_cases hα₄ : M.α₄ = 0
  · refine ⟨fun haut ↦ Or.inr ⟨hα₄,
        hasTrivAut_char2_stratumII_alpha4_zero_iff h2 haut hα₂ hα₃ hα₄ hβ₄ hβ₁⟩, ?_⟩
    rintro (h | ⟨_, hk, hf2⟩); · exact (h hα₄).elim
    · rw [hasTrivAut_iff_forall_changeBasis_eq_one]; intro g hg; obtain ⟨ha, hb, hd⟩ := hup g hg
      have hd1 : g 1 1 = 1 := (hf2 (g 1 1)).resolve_left hd
      have hcb := (changeBasis_gl2Mk_eq_iff M M 1 0 (g 1 0) 1 (by norm_num)).mp
        (gl2_ext_eq ha hb rfl hd1 (by norm_num) ▸ hg)
      have hsnd := congrArg Alg.snd hcb.1
      simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd, hβ₄] at hsnd
      exact gl2_eq_one ha hb (by linear_combination hsnd - g 1 0 * hk) hd1
  · exact iff_of_true (hasTrivAut_char2_alpha4_ne_zero h2 hup hα₂ hα₃ hα₄ hβ₄) (Or.inl hα₄)

private lemma hasTrivAut_mscPaperA2Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (α₁ α₄ β₂ : K) : HasTrivAut K (mscPaperA2Char2 α₁ α₄ β₂).Alg ↔
      α₄ ≠ 0 ∨ (α₄ = 0 ∧ β₂ = 0 ∧ ∀ x : K, x = 0 ∨ x = 1) := by
  have hr1 : (mscPaperA2Char2 α₁ α₄ β₂).rightTrace₁ = 1 := by
    simp only [rightTrace₁_def, mscPaperA2Char2_entries]; linear_combination α₁ * h2
  simpa [show β₂ + (1 + α₁) - α₁ = 1 ↔ β₂ = 0 from
      ⟨fun e ↦ by linear_combination e, fun e ↦ by linear_combination e⟩] using
    hasTrivAut_char2_diag_iff h2 (upper_rt hr1 (by simp [rightTrace₂_def]))
      (by simp) (by simp) (by simp) (Or.inr (by simp))

private lemma hasTrivAut_mscPaperA3Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (α₁ α₄ β₂ : K) : HasTrivAut K (mscPaperA3Char2 α₁ α₄ β₂).Alg ↔
      α₄ ≠ 0 ∨ (α₄ = 0 ∧ β₂ = 0 ∧ ∀ x : K, x = 0 ∨ x = 1) := by
  have hr1 : (mscPaperA3Char2 α₁ α₄ β₂).rightTrace₁ = 1 := by
    simp only [rightTrace₁_def, mscPaperA3Char2_entries]; linear_combination α₁ * h2
  simpa [show β₂ + (1 + α₁) - α₁ = 1 ↔ β₂ = 0 from
      ⟨fun e ↦ by linear_combination e, fun e ↦ by linear_combination e⟩] using
    hasTrivAut_char2_diag_iff h2 (upper_rt hr1 (by simp [rightTrace₂_def]))
      (by simp) (by simp) (by simp) (Or.inl (by simp))

private lemma hasTrivAut_mscPaperA5Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0) (α₁ α₄ : K) :
    HasTrivAut K (mscPaperA5Char2 α₁ α₄).Alg ↔
      α₄ ≠ 0 ∨ (α₁ = 0 ∧ α₄ = 0 ∧ ∀ x : K, x = 0 ∨ x = 1) := by
  have hl1 : (mscPaperA5Char2 α₁ α₄).leftTrace₁ = 1 := by
    simp only [leftTrace₁_def, mscPaperA5Char2_entries]; linear_combination α₁ * h2
  rw [hasTrivAut_char2_diag_iff h2 (upper_lt hl1 (by simp [leftTrace₂_def]))
    (by simp) (by simp) (by simp) (Or.inr (by simp))]; simp only [mscPaperA5Char2_entries]
  exact or_congr_right ⟨fun ⟨h4, hk, hf⟩ ↦ ⟨by linear_combination hk, h4, hf⟩,
    fun ⟨h1, h4, hf⟩ ↦ ⟨h4, by linear_combination h1, hf⟩⟩

private lemma hasTrivAut_mscPaperA6Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0) (α₁ α₄ : K) :
    HasTrivAut K (mscPaperA6Char2 α₁ α₄).Alg ↔
      α₄ ≠ 0 ∨ (α₁ = 0 ∧ α₄ = 0 ∧ ∀ x : K, x = 0 ∨ x = 1) := by
  have hl1 : (mscPaperA6Char2 α₁ α₄).leftTrace₁ = 1 := by
    simp only [leftTrace₁_def, mscPaperA6Char2_entries]; linear_combination α₁ * h2
  rw [hasTrivAut_char2_diag_iff h2 (upper_lt hl1 (by simp [leftTrace₂_def]))
    (by simp) (by simp) (by simp) (Or.inl (by simp))]; simp only [mscPaperA6Char2_entries]
  exact or_congr_right ⟨fun ⟨h4, hk, hf⟩ ↦ ⟨by linear_combination hk, h4, hf⟩,
    fun ⟨h1, h4, hf⟩ ↦ ⟨h4, by linear_combination h1, hf⟩⟩

private lemma hasTrivAut_char2_alpha4_zero_unit_iff {K : Type*} [Field K] (h2 : (2 : K) = 0)
    {M : StructMatrix K}
    (hup : M.β₂ + M.β₃ - M.α₁ = 0 →
      ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0)
    (hα₂ : M.α₂ = 1) (hα₃ : M.α₃ = 1) (hα₄ : M.α₄ = 0) (hβ₄ : M.β₄ = 1) :
    HasTrivAut K M.Alg ↔ M.β₂ + M.β₃ - M.α₁ = 0 := by
  set c := M.β₂ + M.β₃ - M.α₁; refine ⟨fun haut ↦ by_contra fun hne ↦ ?_, fun hk ↦ ?_⟩
  · refine not_hasTrivAut_of_gl2Mk 1 0 c 1 (by norm_num) (Or.inr (Or.inr (Or.inl hne)))
      (by
        ext
        · simp only [add_fst, mul_fst, smul_fst, mkVec_fst, mkVec_snd, hα₂, hα₃, hα₄]
          linear_combination c * h2
        · simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd, hβ₄]
          linear_combination c ^ 2 * h2)
      (by
        ext
        · simp [hα₄]
        · simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd, hα₂, hβ₄]; ring)
      (by
        ext
        · simp [hα₄]
        · simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd, hα₃, hβ₄]; ring)
      (by ext <;> simp [hα₄, hβ₄]) haut
  · rw [hasTrivAut_iff_forall_changeBasis_eq_one]; intro g hg; obtain ⟨ha, hb, hd⟩ := hup hk g hg
    have hdet : 1 * g 1 1 - 0 * g 1 0 ≠ 0 := by simpa using hd
    have hcb := (changeBasis_gl2Mk_eq_iff M M 1 0 (g 1 0) (g 1 1) hdet).mp
      (gl2_ext_eq ha hb rfl rfl hdet ▸ hg)
    have hd1 : g 1 1 = 1 := mul_right_cancel₀ hd (by
      simpa [mul_snd, mkVec_snd, hα₄, hβ₄] using congrArg Alg.snd hcb.2.2.2)
    have hs := congrArg Alg.snd hcb.1
    simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd, hβ₄, hd1, mul_one, one_mul] at hs
    exact gl2_eq_one ha hb (eq_zero_of_pow_eq_zero (n := 2)
      (by linear_combination hs - g 1 0 * hk : g 1 0 ^ 2 = 0)) hd1

private lemma hasTrivAut_mscPaperA4Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (α₁ β₁ β₂ : K) : HasTrivAut K (mscPaperA4Char2 α₁ β₁ β₂).Alg ↔ β₂ = 1 := by
  rw [hasTrivAut_char2_alpha4_zero_unit_iff h2 (fun _ ↦ upper_rt
    (by simp only [rightTrace₁_def, mscPaperA4Char2_entries]; linear_combination α₁ * h2)
    (by simp only [rightTrace₂_def, mscPaperA4Char2_entries]; linear_combination h2))
    (by simp) (by simp) (by simp) (by simp)]
  simp only [mscPaperA4Char2_entries]
  exact ⟨fun h ↦ by linear_combination h - h2, fun h ↦ by linear_combination h + h2⟩

private lemma hasTrivAut_mscPaperA7Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (α₁ β₁ : K) : HasTrivAut K (mscPaperA7Char2 α₁ β₁).Alg ↔ α₁ = 1 := by
  rw [hasTrivAut_char2_alpha4_zero_unit_iff h2 (fun _ ↦ upper_lt
    (by simp only [leftTrace₁_def, mscPaperA7Char2_entries]; linear_combination α₁ * h2)
    (by simp only [leftTrace₂_def, mscPaperA7Char2_entries]; linear_combination h2))
    (by simp) (by simp) (by simp) (by simp)]
  simp only [mscPaperA7Char2_entries]
  exact ⟨fun h ↦ by linear_combination h - h2, fun h ↦ by linear_combination h + h2⟩

private lemma hasTrivAut_mscPaperA9Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0) (β₁ : K) :
    HasTrivAut K (mscPaperA9Char2 β₁).Alg ↔
      (¬ ∃ t : K, β₁ + t ^ 3 = 0) ∧ (∀ d : K, d ^ 3 = 1 → d = 1) := by
  rw [hasTrivAut_structMatrix_iff]; constructor
  · intro h
    have hβ₁ : β₁ ≠ 0 := fun h0 ↦ one_ne_zero (h 1 1 0 1 (by norm_num)
      (by ext <;> simp [h0]) (by ext <;> simp [h0]) (by ext <;> simp [h0])
      (by ext <;> simp [h0])).2.1
    refine ⟨?_, fun d hd3 ↦ ?_⟩
    · rintro ⟨t, ht⟩
      have ht0 : t ≠ 0 := fun h0 ↦ hβ₁ (by rw [h0] at ht; linear_combination ht)
      exact one_ne_zero (h 0 t⁻¹ t 0 (by simp [inv_mul_cancel₀ ht0])
        (by ext <;> [(simp only [add_fst, mul_fst, smul_fst, mkVec_fst, mkVec_snd,
          mscPaperA9Char2_entries]; field_simp [ht0]; linear_combination ht - β₁ * h2); simp])
        (by ext <;> simp) (by ext <;> simp)
        (by ext <;> [simp; (simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd,
          mscPaperA9Char2_entries]; field_simp [ht0]; linear_combination -ht + β₁ * h2)])).1.symm
    · have hd0 : d ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hd3, h0]; ring)
      exact (h d 0 0 (d ^ 2) (by simpa [pow_succ] using pow_ne_zero 3 hd0)
        (by ext <;> [simp; (simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd,
          mscPaperA9Char2_entries]; ring)])
        (by ext <;> simp) (by ext <;> simp)
        (by ext <;> [(simp only [add_fst, mul_fst, smul_fst, mkVec_fst, mkVec_snd,
          mscPaperA9Char2_entries]; linear_combination d * hd3); simp])).1
  · rintro ⟨hno, hcube⟩ a b c d hdet h1 h2' _ h4
    have hβ₁ : β₁ ≠ 0 := fun h0 ↦ hno ⟨0, by rw [h0]; ring⟩
    simp only [Alg.ext_iff, add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
      mkVec_snd, mscPaperA9Char2_entries, zero_mul, one_mul, add_zero, zero_add] at h1 h2' h4
    have ha_eq : a = d ^ 2 := by linear_combination -h4.1
    have hc_eq : c = b ^ 2 * β₁ := by linear_combination -h4.2
    rcases mul_eq_zero.mp (by linear_combination h2'.1 : c * d = 0) with hc0 | hd0
    · have hb0 : b = 0 := eq_zero_of_pow_eq_zero (n := 2) ((mul_eq_zero.mp
        (by linear_combination -hc_eq + hc0 : b ^ 2 * β₁ = 0)).resolve_right hβ₁)
      have hd0' : d ≠ 0 := fun hd0 ↦ hdet (by simp [hd0, hb0])
      rw [ha_eq] at h1
      have hd1 : d = 1 := hcube d (sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination h1.2 : (d * β₁) * (d ^ 3 - 1) = 0)).resolve_left (mul_ne_zero hd0' hβ₁)))
      exact ⟨by rw [ha_eq, hd1]; ring, hb0, hc0, hd1⟩
    · have hb0 : b ≠ 0 := fun h0 ↦ hdet (by simp [h0, hd0])
      rw [hc_eq] at h1
      have hbc : β₁ * b ^ 3 - 1 = 0 := (mul_eq_zero.mp (by
        linear_combination h1.1 : (b * β₁) * (β₁ * b ^ 3 - 1) = 0)).resolve_left
        (mul_ne_zero hb0 hβ₁)
      exact (hno ⟨b⁻¹, by field_simp [hb0]; linear_combination hbc + h2⟩).elim

private lemma not_hasTrivAut_mscPaperA10Char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) (β₁ : K) :
    ¬ HasTrivAut K (mscPaperA10Char2 β₁).Alg :=
  not_hasTrivAut_of_gl2Mk 1 0 1 1 (by norm_num) (Or.inr (Or.inr (Or.inl one_ne_zero)))
    (by ext <;> [(simp only [add_fst, mul_fst, smul_fst, mkVec_fst, mkVec_snd,
        mscPaperA10Char2_entries]; linear_combination h2);
      (simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd,
        mscPaperA10Char2_entries]; linear_combination h2)])
    (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)

private lemma hasTrivAut_mscPaperA11Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0) (β₁ : K) :
    HasTrivAut K (mscPaperA11Char2 β₁).Alg ↔
      (¬ ∃ s : K, s ^ 2 = β₁) ∨ (∀ x : K, x = 0 ∨ x = 1) := by
  rw [hasTrivAut_structMatrix_iff]; constructor
  · intro h; by_contra hcon; push Not at hcon; rcases hcon with ⟨⟨s, hs⟩, ⟨a, ha0, ha1⟩⟩
    exact ha1 (h a 0 (s * (a + 1)) 1 (by simpa using ha0)
      (by ext <;> [(simp only [add_fst, mul_fst, smul_fst, mkVec_fst, mkVec_snd,
          mscPaperA11Char2_entries]; linear_combination a * s * (a + 1) * h2);
        (simp only [add_snd, mul_snd, smul_snd, mkVec_fst, mkVec_snd, mscPaperA11Char2_entries];
          linear_combination (a + 1) ^ 2 * hs + (a ^ 2 + a) * β₁ * h2)])
      (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)).1
  · intro h a b c d hdet h1 _ _ h4
    simp only [Alg.ext_iff, add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
      mkVec_snd, mscPaperA11Char2_entries, zero_mul, one_mul, add_zero, zero_add] at h4 h1
    have hb0 : b = 0 := by linear_combination -h4.1 + b * d * h2
    have hd0 : d ≠ 0 := fun h0 ↦ hdet (by simp [h0, hb0])
    have ha0 : a ≠ 0 := fun h0 ↦ hdet (by simp [h0, hb0])
    have hd1 : d = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      rw [hb0] at h4; linear_combination h4.2 : d * (d - 1) = 0)).resolve_left hd0)
    have hc_sq : c ^ 2 = (a + 1) ^ 2 * β₁ := by
      rw [hd1] at h1; linear_combination h1.2 - (a ^ 2 + a) * β₁ * h2
    have ha1 : a = 1 := by
      rcases h with hns | hf2
      · by_contra hne; have ha1' : a + 1 ≠ 0 := fun h0 ↦ hne (by linear_combination h0 - h2)
        exact hns ⟨c / (a + 1), by field_simp [ha1']; exact hc_sq⟩
      · exact (hf2 a).resolve_left ha0
    rw [ha1, one_add_one_eq_zero h2] at hc_sq
    exact ⟨ha1, hb0, eq_zero_of_pow_eq_zero (n := 2) (by simpa using hc_sq), hd1⟩

private lemma hasTrivAut_mscPaperA8Char2_iff {K : Type*} [Field K] (h2 : (2 : K) = 0) (β₁ : K) :
    HasTrivAut K (mscPaperA8Char2 β₁).Alg ↔
      (β₁ ≠ 0 ∧ ¬ HasA8Char2Eq1 K β₁ ∧ ¬ HasA8Char2Eq2 K β₁) ∨
        (β₁ = 0 ∧ ∀ x : K, x = 0 ∨ x = 1) := by
  rw [hasTrivAut_structMatrix_iff]; constructor
  · intro h; by_cases hβ₁ : β₁ = 0
    · refine Or.inr ⟨hβ₁, fun x ↦ by_contra fun hx ↦ ?_⟩; push Not at hx
      exact hx.1 (by linear_combination (h (1 + x) x 0 1
        (by simpa using fun h0 ↦ hx.2 (by linear_combination h0 - h2))
        (by ext <;> simp [hβ₁]) (by ext <;> simp [hβ₁]) (by ext <;> simp [hβ₁])
        (by ext <;> [(simp only [add_fst, mul_fst, smul_fst, mkVec_fst, mkVec_snd,
          mscPaperA8Char2_entries, hβ₁]; ring); simp [hβ₁]])).1)
    · refine Or.inl ⟨hβ₁, ?_, ?_⟩
      · rintro ⟨d, hd, hβeq⟩
        have hsq : β₁ * (d ^ 2 + d + 1) = 1 := by rw [hβeq, div_mul_cancel₀ _ hd]
        have hdet : (d + 1) * d - (d ^ 2 + d + 1) * 1 ≠ 0 := by
          rw [show (d + 1) * d - (d ^ 2 + d + 1) * 1 = -1 by ring]
          exact neg_ne_zero.mpr one_ne_zero
        refine one_ne_zero (h (d + 1) (d ^ 2 + d + 1) 1 d hdet ?_ ?_ ?_ ?_).2.2.1 <;>
          ext <;> simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
            mkVec_snd, mscPaperA8Char2_entries] <;>
          (first
            | linear_combination (d + 1) * h2 - hsq
            | linear_combination hsq + h2
            | linear_combination (d ^ 2 + d) * h2
            | linear_combination (d + 1) * hsq + d * h2
            | linear_combination (d ^ 3 + d ^ 2 - 1) * h2
            | linear_combination (d ^ 2 + d + 1) * hsq + d ^ 2 * h2)
      · rintro ⟨d, hd0, hβeq⟩
        have hβd : β₁ * d ^ 3 = d + 1 := by rw [hβeq, div_mul_cancel₀ _ (pow_ne_zero 3 hd0)]
        have hd1 : d ≠ 1 := fun h1 ↦
          hβ₁ (by rw [hβeq, h1]; field_simp; exact one_add_one_eq_zero h2)
        have hdet : d * d - (d ^ 2 + d) * ((d + 1) / d) ≠ 0 := by
          rw [show d * d - (d ^ 2 + d) * ((d + 1) / d) = -1 - 2 * d by field_simp [hd0]; ring,
            show (-1 - 2 * d : K) = -1 by linear_combination -d * h2]
          exact neg_ne_zero.mpr one_ne_zero
        refine hd1 (h d (d ^ 2 + d) ((d + 1) / d) d hdet ?_ ?_ ?_ ?_).2.2.2 <;>
          ext <;> simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
            mkVec_snd, mscPaperA8Char2_entries] <;> field_simp [hd0] <;>
          (first
            | linear_combination -(d + 1) * hβd + (d + 1) * d ^ 2 * h2
            | linear_combination (d - 1) * hβd + (d ^ 2 + d) * h2
            | linear_combination (d ^ 2 + d + 1) * h2
            | linear_combination (d + 1) * hβd + (d ^ 2 + d) * h2
            | linear_combination (d ^ 2 + d - 1) * h2
            | linear_combination (d + 1) ^ 2 * hβd + (d ^ 3 + d ^ 2 + d) * h2)
  · rintro (⟨hβ₁, heq1, heq2⟩ | ⟨rfl, hf2⟩) a b c d hdet h1 h2' _ h4
    · simp only [Alg.ext_iff, add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
        mkVec_snd, mscPaperA8Char2_entries, zero_mul, one_mul, add_zero, zero_add] at h1 h2' h4
      have ha_eq : a = b + d ^ 2 := by linear_combination -h4.1 + (b * d - b) * h2
      have hc_eq : c = b ^ 2 * β₁ + d ^ 2 + d := by linear_combination -h4.2 - d * h2
      have hc2 : c ^ 2 = β₁ * b := by linear_combination h1.1 - a * c * h2
      have ha2 : a ^ 2 = b ^ 2 + d ^ 4 := by rw [ha_eq, add_sq_char2 h2]; ring
      have hfac : β₁ * (b + d ^ 2 + d) * (b + d ^ 2 + d + 1) = 0 := by
        have h1' : β₁ * a ^ 2 + c ^ 2 = β₁ * d := by linear_combination h1.2
        rw [ha2, hc2] at h1'
        linear_combination h1' + (b * d ^ 2 + b * d + d ^ 3 + d ^ 2 + d) * β₁ * h2
      have hb_eq2 : b * (b ^ 2 * β₁ + b * β₁ * d + d ^ 2 + 1) = 0 := by
        rw [ha_eq, hc_eq] at h2'
        linear_combination -h2'.1 + (b * d + b * d ^ 2 + d * b ^ 2 * β₁ + d ^ 3 + b ^ 3 * β₁) * h2
      have hd_eq3 : d * (b ^ 2 * β₁ + b * β₁ * d + d ^ 2 + 1) = 0 := by
        rw [ha_eq, hc_eq] at h2'; linear_combination h2'.2 + d * h2
      have hrel : b ^ 2 * β₁ + b * β₁ * d + d ^ 2 + 1 = 0 := by
        by_cases hb0 : b = 0
        · exact (mul_eq_zero.mp hd_eq3).resolve_left fun hd0 ↦ hdet (by simp [hb0, hd0, ha_eq])
        · exact (mul_eq_zero.mp hb_eq2).resolve_left hb0
      rcases mul_eq_zero.mp hfac with h01 | h02
      · have hb_val : b = d ^ 2 + d := by
          linear_combination (mul_eq_zero.mp h01).resolve_left hβ₁ - (d ^ 2 + d) * h2
        by_cases hd1 : d = 1
        · have hb0 : b = 0 := by rw [hb_val, hd1]; linear_combination h2
          exact ⟨by rw [ha_eq, hb0, hd1]; ring, hb0,
            by rw [hc_eq, hb0, hd1]; linear_combination h2, hd1⟩
        · have hcube : (d + 1) * (β₁ * d ^ 3 + d + 1) = 0 := by
            rw [hb_val] at hrel; linear_combination hrel + (-d ^ 3 * β₁ - d ^ 2 * β₁ + d) * h2
          have hcube0 : β₁ * d ^ 3 + d + 1 = 0 :=
            (mul_eq_zero.mp hcube).resolve_left fun h0 ↦ hd1 (by linear_combination h0 - h2)
          have hd0 : d ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0] at hcube0; linear_combination hcube0)
          exact absurd ⟨d, hd0, (eq_div_iff (pow_ne_zero 3 hd0)).mpr
            (by linear_combination hcube0 - (d + 1) * h2)⟩ heq2
      · have hb_val : b = d ^ 2 + d + 1 := by linear_combination h02 - (d ^ 2 + d + 1) * h2
        by_cases hd1 : d = 1
        · have hb1 : b = 1 := by rw [hb_val, hd1]; linear_combination h2
          have ha0 : a = 0 := by rw [ha_eq, hb1, hd1]; linear_combination h2
          have hc_eq' : c = β₁ := by rw [hc_eq, hb1, hd1]; linear_combination h2
          rw [ha0, hb1, hc_eq'] at h1
          exact absurd ⟨0, by norm_num, by
            rw [sub_eq_zero.mp ((mul_eq_zero.mp
              (by linear_combination h1.1 : β₁ * (β₁ - 1) = 0)).resolve_left hβ₁)]; norm_num⟩ heq1
        · have hd_eq : (d + 1) ^ 2 * (β₁ * (d ^ 2 + d + 1) + 1) = 0 := by
            rw [hb_val] at hrel; linear_combination hrel + d * h2
          have hrel1 : β₁ * (d ^ 2 + d + 1) + 1 = 0 :=
            (mul_eq_zero.mp hd_eq).resolve_left
              (pow_ne_zero 2 fun h0 ↦ hd1 (by linear_combination h0 - h2))
          have hden : d ^ 2 + d + 1 ≠ 0 := fun h0 ↦ one_ne_zero (by
            rw [h0, mul_zero, zero_add] at hrel1; exact hrel1)
          exact absurd ⟨d, hden, (eq_div_iff hden).mpr (by linear_combination hrel1 - h2)⟩ heq1
    · simp only [Alg.ext_iff, add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
        mkVec_snd, mscPaperA8Char2_entries, zero_mul, one_mul, add_zero, zero_add] at h4 h2'
      have ha_eq : a = b + d ^ 2 := by linear_combination -h4.1 + (b * d - b) * h2
      have hc_eq : c = d ^ 2 + d := by linear_combination -h4.2 - d * h2
      rcases hf2 d with rfl | rfl
      · have hc0 : c = 0 := by rw [hc_eq]; ring
        rw [hc0] at h2'; have ha0 : a = 0 := by linear_combination -h2'.1
        exact absurd (by simp [ha0, hc0] : a * 0 - b * c = 0) hdet
      · have hc0 : c = 0 := by rw [hc_eq]; linear_combination h2
        rcases hf2 b with rfl | rfl
        · exact ⟨by rw [ha_eq]; ring, rfl, hc0, rfl⟩
        · exact absurd (by simp [show a = 0 by rw [ha_eq]; linear_combination h2, hc0] :
            a * 1 - 1 * c = 0) hdet

private lemma mscPaperA8Char2_to_A9Char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) {β₁ t : K}
    (ht : β₁ * t ^ 2 + β₁ * t + 1 = 0) :
    ∃ γ : K, Nonempty ((mscPaperA8Char2 β₁).Alg ≃ₙₐ[K] (mscPaperA9Char2 γ).Alg) := by
  have ht1 : t + 1 ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h1 : t = 1 := by linear_combination h0 - h2
    rw [h1] at ht; linear_combination ht - β₁ * h2)
  have hdet : (1 : K) * 1 - t * (t * β₁) ≠ 0 := by
    rw [show (1 : K) * 1 - t * (t * β₁) = β₁ * t by linear_combination -ht + h2]
    exact fun h0 ↦ one_ne_zero (by linear_combination ht - (t + 1) * h0)
  refine ⟨β₁ / (t + 1), ⟨((mscPaperA8Char2 β₁).changeBasisAlgEquiv
    (gl2Mk 1 t (t * β₁) 1 hdet)).trans (castAlgEquiv ?_)⟩⟩
  rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd,
      mscPaperA8Char2_entries, mscPaperA9Char2_entries] <;> field_simp [ht1] <;>
    (first
      | linear_combination t * β₁ * ht + t ^ 2 * β₁ * h2
      | linear_combination t * β₁ * ht
      | linear_combination ht
      | linear_combination t * β₁ * h2
      | linear_combination t * h2
      | linear_combination ht - t * β₁ * h2)

private lemma mscPaperA8Char2_to_A10Char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) {β₁ t : K}
    (hβ₁ : β₁ ≠ 0) (ht : β₁ * t ^ 3 + t + 1 = 0) :
    ∃ γ : K, Nonempty ((mscPaperA8Char2 β₁).Alg ≃ₙₐ[K] (mscPaperA10Char2 γ).Alg) := by
  have ht0 : t ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0] at ht; linear_combination ht)
  have ht1 : t + 1 ≠ 0 := fun h0 ↦ hβ₁ (by
    have h1 : t = 1 := by linear_combination h0 - h2
    rw [h1] at ht; linear_combination ht - h2)
  have hdet : t ^ 2 / (t + 1) * t - t ^ 2 * 0 ≠ 0 := by
    simpa using mul_ne_zero (div_ne_zero (pow_ne_zero 2 ht0) ht1) ht0
  refine ⟨1 / (t + 1), ⟨((mscPaperA8Char2 β₁).changeBasisAlgEquiv
    (gl2Mk (t ^ 2 / (t + 1)) (t ^ 2) 0 t hdet)).trans (castAlgEquiv ?_)⟩⟩
  rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd,
      mscPaperA8Char2_entries, mscPaperA10Char2_entries] <;> field_simp [ht0, ht1] <;>
    (first
      | linear_combination -(t ^ 2 * (t + 1)) * h2
      | linear_combination t * ht - (t + t ^ 2) * h2
      | linear_combination -t * h2
      | linear_combination (t + t ^ 2) * h2
      | linear_combination t * ht - t * h2)

private lemma inThm7_5List_of_algEquiv {K : Type*} [Field K] {M N : StructMatrix K}
    (e : M.Alg ≃ₙₐ[K] N.Alg) (hN : InThm7_5List K N) : InThm7_5List K M := by
  have tr {P : StructMatrix K} (h : Nonempty (N.Alg ≃ₙₐ[K] P.Alg)) := h.map e.trans
  rcases hN with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h4, h⟩ | ⟨_, _, _, h4, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, h4, h⟩ | ⟨_, _, h4, h⟩ | ⟨_, h⟩ | ⟨_, hp, h1, h2, h⟩ | ⟨_, hp, hc, h⟩ | ⟨hf2, h⟩ <;>
    [exact Or.inl ⟨_, _, _, _, tr h⟩; exact Or.inr <| Or.inl ⟨_, _, _, h4, tr h⟩;
     exact Or.inr <| Or.inr <| Or.inl ⟨_, _, _, h4, tr h⟩;
     exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, _, tr h⟩;
     exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, _, h4, tr h⟩;
     exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, _, h4, tr h⟩;
     exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, tr h⟩;
     exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
       Or.inl ⟨_, hp, h1, h2, tr h⟩;
     exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
       Or.inl ⟨_, hp, hc, tr h⟩;
     exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
       Or.inr ⟨hf2, tr h⟩]

private lemma stratumII_norm_to_list_char2 {K : Type*} [Field K] (h2 : (2 : K) = 0)
    {P : StructMatrix K} (hl2 : P.leftTrace₂ = 0) (hr2 : P.rightTrace₂ = 0)
    (htr : P.rightTrace₁ = 1 ∨ (P.leftTrace₁ = 1 ∧ P.rightTrace₁ = 0))
    (hP : HasTrivAut K P.Alg) : InThm7_5List K P := by
  have hα₃ : P.α₃ = P.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have hβ₄ : P.β₄ = P.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2 - P.α₂ * h2
  by_cases hα₄ : P.α₄ = 0
  · by_cases hα₂ : P.α₂ = 0
    · by_cases hβ₁ : P.β₁ = 0
      · rcases htr with hr1 | ⟨hl1, hr1⟩
        · have hPeq : P = mscPaperA3Char2 P.α₁ 0 P.β₂ := eq_of_traces_and_entries
            (by simp [leftTrace₁_def]) (by simp [hl2, leftTrace₂_def])
            (by simp [hr1, rightTrace₁_def]; linear_combination -P.α₁ * h2)
            (by simp [hr2, rightTrace₂_def]) (by simp) (by simp [hα₂]) (by simp [hα₄])
            (by simp [hβ₁])
          have h3 := ((hasTrivAut_mscPaperA3Char2_iff h2 P.α₁ 0 P.β₂).mp
            (hPeq ▸ hP)).resolve_left (not_not.mpr rfl)
          exact Or.inr <| Or.inr <| Or.inl ⟨P.α₁, 0, P.β₂, Or.inr h3, ⟨castAlgEquiv hPeq⟩⟩
        · have hPeq : P = mscPaperA6Char2 P.α₁ 0 := eq_of_traces_and_entries
            (by simp [hl1, leftTrace₁_def]; linear_combination -P.α₁ * h2)
            (by simp [hl2, leftTrace₂_def])
            (by simp [hr1, rightTrace₁_def]; linear_combination -P.α₁ * h2)
            (by simp [hr2, rightTrace₂_def]) (by simp) (by simp [hα₂]) (by simp [hα₄])
            (by simp [hβ₁])
          have h6 := ((hasTrivAut_mscPaperA6Char2_iff h2 P.α₁ 0).mp
            (hPeq ▸ hP)).resolve_left (not_not.mpr rfl)
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨P.α₁, 0, Or.inr h6, ⟨castAlgEquiv hPeq⟩⟩
      · let g₁ := gl2Lower 0 P.β₁ hβ₁; let R := P.changeBasis g₁
        have hRα₁ : R.α₁ = P.α₁ := by rw [gl2Lower_α₁, hα₂, hα₃, hα₄]; ring
        have hRα₂ : R.α₂ = 0 := by rw [gl2Lower_α₂, hα₂, hα₄]; ring
        have hRα₄ : R.α₄ = 0 := by rw [gl2Lower_α₄, hα₄, mul_zero]
        have hRβ₁ : R.β₁ = 1 := by rw [gl2Lower_β₁_zero, inv_mul_cancel₀ hβ₁]
        obtain ⟨hRl1, hRl2, hRr1, hRr2⟩ := gl2Lower_traces_zero P 0 P.β₁ hβ₁ hl2 hr2
        rcases htr with hr1 | ⟨hl1, hr1⟩
        · have hR : R = mscPaperA2Char2 P.α₁ 0 P.β₂ := eq_of_traces_zero
            (by rw [hRl1]; simp [leftTrace₁_def]) hRl2
            (by rw [hRr1, hr1]; simp [rightTrace₁_def]; linear_combination -P.α₁ * h2) hRr2
            (by simp [hRα₁]) (by simp [hRα₂]) (by simp [hRα₄]) (by simp [hRβ₁])
          have h2a := ((hasTrivAut_mscPaperA2Char2_iff h2 P.α₁ 0 P.β₂).mp
            ((hasTrivAut_congr_struct g₁ hR).mp hP)).resolve_left (not_not.mpr rfl)
          have hR2 : (mscPaperA2Char2 P.α₁ 0 0).changeBasis (gl2Lower 1 1 one_ne_zero) =
              mscPaperA3Char2 P.α₁ 0 0 := by
            rw [gl2Lower_def, changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
              simp only [mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
                mkVec_snd, zero_fst, zero_snd, mscPaperA2Char2_entries, mscPaperA3Char2_entries,
                zero_mul, one_mul, mul_zero, zero_smul, add_zero, zero_add] ;
              linear_combination h2
          exact Or.inr <| Or.inr <| Or.inl ⟨P.α₁, 0, 0, Or.inr ⟨rfl, rfl, h2a.2.2⟩,
            ⟨(P.changeBasisAlgEquiv g₁).trans ((castAlgEquiv (h2a.2.1 ▸ hR)).trans
              (((mscPaperA2Char2 P.α₁ 0 0).changeBasisAlgEquiv _).trans (castAlgEquiv hR2)))⟩⟩
        · have hR : R = mscPaperA5Char2 P.α₁ 0 := eq_of_traces_zero
            (by rw [hRl1, hl1]; simp [leftTrace₁_def]; linear_combination -P.α₁ * h2) hRl2
            (by rw [hRr1, hr1]; simp [rightTrace₁_def]; linear_combination -P.α₁ * h2) hRr2
            (by simp [hRα₁]) (by simp [hRα₂]) (by simp [hRα₄]) (by simp [hRβ₁])
          have h5 := ((hasTrivAut_mscPaperA5Char2_iff h2 P.α₁ 0).mp
            ((hasTrivAut_congr_struct g₁ hR).mp hP)).resolve_left (not_not.mpr rfl)
          have hR2 : (mscPaperA5Char2 (0 : K) 0).changeBasis (gl2Lower 1 1 one_ne_zero) =
              mscPaperA6Char2 0 0 := by
            rw [gl2Lower_def, changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
              simp only [mul_fst, mul_snd, mkVec_fst, mkVec_snd, zero_fst, zero_snd,
                mscPaperA5Char2_entries, mscPaperA6Char2_entries, zero_mul, one_mul, mul_zero,
                zero_smul, one_smul, add_zero, zero_add] ;
              linear_combination h2
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨0, 0, Or.inr ⟨rfl, rfl, h5.2.2⟩, ⟨(P.changeBasisAlgEquiv g₁).trans
              ((castAlgEquiv (h5.1 ▸ hR)).trans
                (((mscPaperA5Char2 0 0).changeBasisAlgEquiv _).trans (castAlgEquiv hR2)))⟩⟩
    · let g₁ := gl2Lower 0 P.α₂⁻¹ (inv_ne_zero hα₂); let R := P.changeBasis g₁
      have hRα₁ : R.α₁ = P.α₁ := by rw [gl2Lower_α₁, hα₃, hα₄]; ring
      have hRα₂ : R.α₂ = 1 := by rw [gl2Lower_α₂, hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂]
      have hRα₄ : R.α₄ = 0 := by rw [gl2Lower_α₄, hα₄, mul_zero]
      have hRβ₁ : R.β₁ = P.β₁ * P.α₂ := by
        dsimp only [R, g₁]; rw [gl2Lower_def, changeBasis_gl2Mk_β₁]; simp [hα₃, hα₄, hβ₄]
      obtain ⟨hRl1, hRl2, hRr1, hRr2⟩ := gl2Lower_traces_zero P 0 P.α₂⁻¹ (inv_ne_zero hα₂) hl2 hr2
      rcases htr with hr1 | ⟨hl1, hr1⟩
      · have hR : R = mscPaperA4Char2 P.α₁ (P.β₁ * P.α₂) P.β₂ := eq_of_traces_and_entries
          (by rw [hRl1]; simp [leftTrace₁_def])
          (by rw [hRl2]; simp [leftTrace₂_def]; linear_combination -h2)
          (by rw [hRr1, hr1]; simp [rightTrace₁_def]; linear_combination -P.α₁ * h2)
          (by rw [hRr2]; simp [rightTrace₂_def]; linear_combination -h2)
          (by simp [hRα₁]) (by simp [hRα₂]) (by simp [hRα₄]) (by simp [hRβ₁])
        have hb1 := (hasTrivAut_mscPaperA4Char2_iff h2 P.α₁ (P.β₁ * P.α₂) P.β₂).mp
          ((hasTrivAut_congr_struct g₁ hR).mp hP)
        exact Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨P.α₁, P.β₁ * P.α₂, ⟨(P.changeBasisAlgEquiv g₁).trans (castAlgEquiv (hb1 ▸ hR))⟩⟩
      · have hR : R = mscPaperA7Char2 P.α₁ (P.β₁ * P.α₂) := eq_of_traces_and_entries
          (by rw [hRl1, hl1]; simp [leftTrace₁_def]; linear_combination -P.α₁ * h2)
          (by rw [hRl2]; simp [leftTrace₂_def]; linear_combination -h2)
          (by rw [hRr1, hr1]; simp [rightTrace₁_def]; linear_combination -P.α₁ * h2)
          (by rw [hRr2]; simp [rightTrace₂_def]; linear_combination -h2)
          (by simp [hRα₁]) (by simp [hRα₂]) (by simp [hRα₄]) (by simp [hRβ₁])
        have ha1 := (hasTrivAut_mscPaperA7Char2_iff h2 P.α₁ (P.β₁ * P.α₂)).mp
          ((hasTrivAut_congr_struct g₁ hR).mp hP)
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨P.β₁ * P.α₂, ⟨(P.changeBasisAlgEquiv g₁).trans (castAlgEquiv (ha1 ▸ hR))⟩⟩
  · rcases htr with hr1 | ⟨hl1, hr1⟩
    · rcases stratumIIa_alpha4_ne_zero hl2 hr1 hr2 hα₄ with ⟨a, b, c, hne, ⟨e⟩⟩ |
          ⟨a, b, c, hne, ⟨e⟩⟩
      · exact Or.inr <| Or.inl
          ⟨a, b, c, hne, ⟨e.trans (castAlgEquiv (mscPaperA2_eq_char2 h2 a b c))⟩⟩
      · exact Or.inr <| Or.inr <| Or.inl
          ⟨a, b, c, Or.inl hne, ⟨e.trans (castAlgEquiv (mscPaperA3_eq_char2 h2 a b c))⟩⟩
    · rcases stratumIIb_alpha4_ne_zero hl1 hl2 hr1 hr2 hα₄ with ⟨a, b, hne, ⟨e⟩⟩ |
          ⟨a, b, hne, ⟨e⟩⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨a, b, hne, ⟨e.trans (castAlgEquiv (mscPaperA6_eq_char2 h2 a b))⟩⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨a, b, Or.inl hne, ⟨e.trans (castAlgEquiv (mscPaperA7_eq_char2 h2 a b))⟩⟩

private lemma exists_inThm7_5List_of_hasTrivAut {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (hsq : ∀ x : K, ∃ s : K, s ^ 2 = x) (M : StructMatrix K) (hM : HasTrivAut K M.Alg) :
    InThm7_5List K M := by
  by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨α₁, α₂, α₄, β₁, g, hg⟩ := exists_changeBasis_mscPaperA1 M hdet
    exact Or.inl ⟨α₁, α₂, α₄, β₁, ⟨(M.changeBasisAlgEquiv g).trans
      (castAlgEquiv (hg.trans (mscPaperA1_eq_char2 h2 α₁ α₂ α₄ β₁)))⟩⟩
  · push Not at hdet
    by_cases hrt : M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0
    · by_cases hlt : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0
      · rcases stratumIII_trichotomy hlt.1 hlt.2 hrt.1 hrt.2 with ⟨g, hg⟩ | ⟨β₁, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩
        · let N := M.changeBasis g; have hα₄ : N.α₄ = 0 := hg
          have ht := (traces_eq_zero_iff_of_changeBasis M g).mpr ⟨hlt.1, hlt.2, hrt.1, hrt.2⟩
          have hNaut := (hasTrivAut_congr (M.changeBasisAlgEquiv g)).mp hM
          have hα₃ : N.α₃ = N.α₂ := by
            rw [leftTrace₂_def] at ht; rw [rightTrace₂_def] at ht
            linear_combination ht.2.1 - ht.2.2.2
          have hβ₂ : N.β₂ = N.α₁ := by
            rw [leftTrace₁_def] at ht; linear_combination ht.1 - N.α₁ * h2
          have hβ₃ : N.β₃ = N.α₁ := by
            rw [rightTrace₁_def] at ht; linear_combination ht.2.2.1 - N.α₁ * h2
          have hβ₄ : N.β₄ = N.α₂ := by
            rw [rightTrace₂_def] at ht; linear_combination ht.2.2.2 - N.α₂ * h2
          by_cases hα₂ : N.α₂ = 0
          · by_cases hα₁ : N.α₁ = 0
            · exact (not_hasTrivAut_of_gl2Mk (1 : K) 0 1 1 (by norm_num)
                (Or.inr (Or.inr (Or.inl one_ne_zero)))
                (by ext <;> simp [N, hα₁, hα₂, hα₃, hα₄, hβ₂, hβ₃, hβ₄])
                (by ext <;> simp [N, hα₁, hα₂, hα₃, hα₄, hβ₂, hβ₄])
                (by ext <;> simp [N, hα₁, hα₂, hα₃, hα₄, hβ₃, hβ₄])
                (by ext <;> simp [N, hα₄, hα₂, hβ₄]) hNaut).elim
            · let g1 := gl2Mk 0 N.α₁⁻¹ 1 (N.β₁ / N.α₁ ^ 2) (by simp [inv_ne_zero hα₁])
              have hcb : N.changeBasis g1 = mscPaperA11Char2 (0 : K) := by
                rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
                  simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
                    mkVec_snd, mscPaperA11Char2_entries, hα₂, hα₃, hα₄, hβ₂, hβ₃, hβ₄, zero_mul,
                    mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
                  field_simp [hα₁] ;
                  (first | linear_combination N.α₁ * h2 | linear_combination N.β₁ * h2)
              have hf2 := ((hasTrivAut_mscPaperA11Char2_iff h2 0).mp
                ((hasTrivAut_congr_struct g1 hcb).mp hNaut)).resolve_left (not_not.mpr ⟨0, by ring⟩)
              exact inThm7_5List_of_algEquiv ((M.changeBasisAlgEquiv g).trans
                ((N.changeBasisAlgEquiv g1).trans (castAlgEquiv hcb)))
                (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                  Or.inr ⟨hf2, ⟨NonUnitalAlgEquiv.refl K _⟩⟩)
          · by_cases hα₁ : N.α₁ = 0
            · let g1 := gl2Lower 0 N.α₂⁻¹ (inv_ne_zero hα₂)
              have ht1 := (traces_eq_zero_iff_of_changeBasis N g1).mpr ht
              have hN1 : N.changeBasis g1 = mscPaperA11Char2 (N.β₁ * N.α₂) :=
                eq_of_traces_and_entries (by rw [ht1.1]; simp [leftTrace₁_def])
                  (by rw [ht1.2.1]; simp [leftTrace₂_def]; linear_combination -h2)
                  (by rw [ht1.2.2.1]; simp [rightTrace₁_def])
                  (by rw [ht1.2.2.2]; simp [rightTrace₂_def]; linear_combination -h2)
                  (by rw [gl2Lower_α₁, hα₁, hα₃, hα₄]; simp)
                  (by rw [gl2Lower_α₂, hα₄]; simp [inv_mul_cancel₀ hα₂])
                  (by rw [gl2Lower_α₄, hα₄]; simp)
                  (by dsimp only [g1]; rw [gl2Lower_def, changeBasis_gl2Mk_β₁]
                      simp [hα₁, hα₃, hα₄, hβ₂, hβ₃, hβ₄])
              obtain ⟨s, hs⟩ := hsq (N.β₁ * N.α₂); let g2 := gl2Lower s 1 one_ne_zero
              have hN2 : (mscPaperA11Char2 (N.β₁ * N.α₂)).changeBasis g2 = mscPaperA11Char2 0 := by
                dsimp only [g2]; rw [gl2Lower_def, changeBasis_gl2Mk_eq_iff]
                refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
                  simp only [mul_fst, mul_snd, mkVec_fst, mkVec_snd, zero_fst, zero_snd,
                    mscPaperA11Char2_entries, zero_mul, one_mul, mul_zero, zero_smul, one_smul,
                    add_zero, zero_add] <;>
                  (first
                    | linear_combination s * h2
                    | linear_combination hs + N.β₁ * N.α₂ * h2
                    | ring1)
              have he2 : M.Alg ≃ₙₐ[K] (mscPaperA11Char2 (0 : K)).Alg :=
                (M.changeBasisAlgEquiv g).trans ((N.changeBasisAlgEquiv g1).trans
                  ((castAlgEquiv hN1).trans (((mscPaperA11Char2 _).changeBasisAlgEquiv g2).trans
                    (castAlgEquiv hN2))))
              have hf2 := ((hasTrivAut_mscPaperA11Char2_iff h2 0).mp
                ((hasTrivAut_congr he2).mp hM)).resolve_left (not_not.mpr ⟨0, by ring⟩)
              exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                Or.inr ⟨hf2, ⟨he2⟩⟩
            · let g1 := gl2Mk N.α₁⁻¹ 0 0 N.α₂⁻¹ (by simp [inv_ne_zero hα₁, inv_ne_zero hα₂])
              have hcb : N.changeBasis g1 = mscPaperA10Char2 (N.β₁ * N.α₂ / N.α₁ ^ 2) := by
                rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
                  simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
                    mkVec_snd, mscPaperA10Char2_entries, hα₃, hα₄, hβ₂, hβ₃, hβ₄, zero_mul,
                    mul_zero, one_mul, add_zero, zero_add] <;>
                  field_simp [hα₁, hα₂]
              exact absurd ((hasTrivAut_congr_struct g1 hcb).mp hNaut)
                (not_hasTrivAut_mscPaperA10Char2 h2 _)
        · have heq := mscPaperA11_eq_char2 (K := K) β₁
          have h9 := (hasTrivAut_mscPaperA9Char2_iff h2 β₁).mp
            ((hasTrivAut_congr (e.trans (castAlgEquiv heq))).mp hM)
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨β₁, h9.1, h9.2, ⟨e.trans (castAlgEquiv heq)⟩⟩
        · have e8 : M.Alg ≃ₙₐ[K] (mscPaperA8Char2 β₁).Alg :=
            e.trans (castAlgEquiv (mscPaperA10_eq_char2 h2 β₁))
          have haut8 := (hasTrivAut_congr e8).mp hM
          by_cases hβ₁ : β₁ = 0
          · subst hβ₁
            have hf2 := ((hasTrivAut_mscPaperA8Char2_iff h2 0).mp haut8).elim
              (fun ⟨h0, _⟩ ↦ (h0 rfl).elim) (fun ⟨_, h⟩ ↦ h)
            have hcb : (mscPaperA8Char2 (0 : K)).changeBasis (gl2Mk 1 1 0 1 (by norm_num)) =
                mscPaperA11Char2 0 := by
              rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
                simp only [mul_fst, mul_snd, mkVec_fst, mkVec_snd, zero_fst, zero_snd,
                  mscPaperA8Char2_entries, mscPaperA11Char2_entries, zero_mul, one_mul, mul_zero,
                  zero_smul, one_smul, add_zero, zero_add] ;
                linear_combination h2
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr ⟨hf2, ⟨e8.trans (((mscPaperA8Char2 0).changeBasisAlgEquiv _).trans
                (castAlgEquiv hcb))⟩⟩
          · by_cases hno : a8Char2PolyNoRoot K β₁
            · have h8 := ((hasTrivAut_mscPaperA8Char2_iff h2 β₁).mp haut8).resolve_right
                (fun ⟨h0, _⟩ ↦ hβ₁ h0)
              exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                Or.inl ⟨β₁, hno, h8.2.1, h8.2.2, ⟨e8⟩⟩
            · rw [a8Char2PolyNoRoot_iff, not_not] at hno; obtain ⟨t, ht⟩ := hno
              rcases mul_eq_zero.mp ht with ht1 | ht2
              · obtain ⟨γ, ⟨e10⟩⟩ := mscPaperA8Char2_to_A10Char2 h2 hβ₁ ht1
                exact absurd ((hasTrivAut_congr (e8.trans e10)).mp hM)
                  (not_hasTrivAut_mscPaperA10Char2 h2 γ)
              · obtain ⟨γ, ⟨e9⟩⟩ := mscPaperA8Char2_to_A9Char2 h2 ht2
                have h9 := (hasTrivAut_mscPaperA9Char2_iff h2 γ).mp
                  ((hasTrivAut_congr (e8.trans e9)).mp hM)
                exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                  Or.inr <| Or.inl ⟨γ, h9.1, h9.2, ⟨e8.trans e9⟩⟩
      · obtain ⟨g, hl1, hl2, hr1, hr2⟩ := normalize_stratumIIb hrt.1 hrt.2 (not_and_or.mp hlt)
        exact inThm7_5List_of_algEquiv (M.changeBasisAlgEquiv g)
          (stratumII_norm_to_list_char2 h2 hl2 hr2 (Or.inr ⟨hl1, hr1⟩)
            ((hasTrivAut_congr (M.changeBasisAlgEquiv g)).mp hM))
    · obtain ⟨g, hr1, hr2, hl2⟩ := normalize_stratumIIa hdet (not_and_or.mp hrt)
      exact inThm7_5List_of_algEquiv (M.changeBasisAlgEquiv g)
        (stratumII_norm_to_list_char2 h2 hl2 hr2 (Or.inl hr1)
          ((hasTrivAut_congr (M.changeBasisAlgEquiv g)).mp hM))

private lemma traceless_not_equiv_A1_to_A7_char2 {K : Type*} [Field K] (h2 : (2 : K) = 0)
    {M : StructMatrix K}
    (hM : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0 ∧ M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0)
    (h7 : (∃ α₁ α₂ α₄ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1Char2 α₁ α₂ α₄ β₁).Alg)) ∨
      (∃ α₁ α₄ β₂ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2Char2 α₁ α₄ β₂).Alg)) ∨
      (∃ α₁ α₄ β₂ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3Char2 α₁ α₄ β₂).Alg)) ∨
      (∃ α₁ β₁ β₂ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4Char2 α₁ β₁ β₂).Alg)) ∨
      (∃ α₁ α₄ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA5Char2 α₁ α₄).Alg)) ∨
      (∃ α₁ α₄ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6Char2 α₁ α₄).Alg)) ∨
      (∃ α₁ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7Char2 α₁ β₁).Alg))) : False := by
  have htr {N : StructMatrix K} (e : M.Alg ≃ₙₐ[K] N.Alg) := (traces_eq_zero_congr e).mp hM
  rcases h7 with ⟨_, α₂, _, _, ⟨e⟩⟩ | ⟨α₁, _, _, ⟨e⟩⟩ | ⟨α₁, _, _, ⟨e⟩⟩ | ⟨α₁, _, _, ⟨e⟩⟩ |
      ⟨α₁, _, ⟨e⟩⟩ | ⟨α₁, _, ⟨e⟩⟩ | ⟨α₁, _, ⟨e⟩⟩
  · have h := (htr e).2.1; simp only [leftTrace₂_def, mscPaperA1Char2_entries] at h
    exact one_ne_zero (by linear_combination h - α₂ * h2)
  · have h := (htr e).2.2.1; simp only [rightTrace₁_def, mscPaperA2Char2_entries] at h
    exact one_ne_zero (by linear_combination h - α₁ * h2)
  · have h := (htr e).2.2.1; simp only [rightTrace₁_def, mscPaperA3Char2_entries] at h
    exact one_ne_zero (by linear_combination h - α₁ * h2)
  · have h := (htr e).2.2.1; simp only [rightTrace₁_def, mscPaperA4Char2_entries] at h
    exact one_ne_zero (by linear_combination h - α₁ * h2)
  · have h := (htr e).1; simp only [leftTrace₁_def, mscPaperA5Char2_entries] at h
    exact one_ne_zero (by linear_combination h - α₁ * h2)
  · have h := (htr e).1; simp only [leftTrace₁_def, mscPaperA6Char2_entries] at h
    exact one_ne_zero (by linear_combination h - α₁ * h2)
  · have h := (htr e).1; simp only [leftTrace₁_def, mscPaperA7Char2_entries] at h
    exact one_ne_zero (by linear_combination h - α₁ * h2)

/-- Case-2 refutation of Theorem 7.2 (`main.tex` L313–369, `Char = 2`) over `ZMod 2` and
`RatFunc (ZMod 2)`. -/
theorem thm_7_2_refuted :
    CharP (ZMod 2) 2 ∧
      (InThm7_2List (ZMod 2) (mscPaperA5Char2 (1 : ZMod 2) 0) ∧
        ¬ HasTrivDer (ZMod 2) (mscPaperA5Char2 (1 : ZMod 2) 0).Alg) ∧
      (InThm7_2List (ZMod 2) (mscPaperA6Char2 (0 : ZMod 2) 0) ∧
        ¬ HasTrivDer (ZMod 2) (mscPaperA6Char2 (0 : ZMod 2) 0).Alg) ∧
      (InThm7_2List (ZMod 2) (mscPaperA2Char2 (1 : ZMod 2) 0 0) ∧
        ¬ HasTrivDer (ZMod 2) (mscPaperA2Char2 (1 : ZMod 2) 0 0).Alg) ∧
      CharP (RatFunc (ZMod 2)) 2 ∧ ((0 : RatFunc (ZMod 2)) ≠ RatFunc.X ^ 2 + RatFunc.X) ∧
      HasTrivDer (RatFunc (ZMod 2)) (mscPaperA4Char2 (0 : RatFunc (ZMod 2)) 0 0).Alg ∧
      HasTrivDer (RatFunc (ZMod 2))
        (mscPaperA4Char2 (0 : RatFunc (ZMod 2)) (RatFunc.X ^ 2 + RatFunc.X) 0).Alg ∧
      Nonempty ((mscPaperA4Char2 (0 : RatFunc (ZMod 2)) 0 0).Alg ≃ₙₐ[RatFunc (ZMod 2)]
        (mscPaperA4Char2 (0 : RatFunc (ZMod 2)) (RatFunc.X ^ 2 + RatFunc.X) 0).Alg) := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2r : (2 : RatFunc (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) (RatFunc (ZMod 2))) h2z
  have hne : (0 : RatFunc (ZMod 2)) ≠ RatFunc.X ^ 2 + RatFunc.X := fun h0 ↦ by
    have hp : (0 : Polynomial (ZMod 2)) = Polynomial.X ^ 2 + Polynomial.X :=
      RatFunc.algebraMap_injective _ (by simpa [RatFunc.algebraMap_X] using h0)
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 2) hp
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_X] at hc
    revert hc; decide
  have hcb : (mscPaperA4Char2 (0 : RatFunc (ZMod 2)) 0 0).changeBasis
      (gl2Mk 1 0 RatFunc.X 1 (by norm_num)) =
      mscPaperA4Char2 (0 : RatFunc (ZMod 2)) (RatFunc.X ^ 2 + RatFunc.X) 0 := by
    rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
      simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd,
        mscPaperA4Char2_entries, zero_mul, one_mul, mul_zero, zero_smul, one_smul, add_zero,
        zero_add] <;> (first | linear_combination RatFunc.X * h2r | ring1)
  refine ⟨inferInstance,
    ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, Or.inr ⟨rfl, rfl⟩, ⟨NonUnitalAlgEquiv.refl _ _⟩⟩))),
      not_hasTrivDer_mscPaperA5Char2_zero 1⟩,
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 0, Or.inl (by decide),
      ⟨NonUnitalAlgEquiv.refl _ _⟩⟩)))), not_hasTrivDer_mscPaperA6Char2 h2z 0 0⟩,
    ⟨Or.inr (Or.inl ⟨1, 0, 0, Or.inr (by decide), ⟨NonUnitalAlgEquiv.refl _ _⟩⟩),
      not_hasTrivDer_mscPaperA2Char2_zero 1 0⟩,
    inferInstance, hne,
    (hasTrivDer_mscPaperA4Char2_iff h2r 0 0 0).mpr zero_ne_one,
    (hasTrivDer_mscPaperA4Char2_iff h2r 0 (RatFunc.X ^ 2 + RatFunc.X) 0).mpr zero_ne_one,
    ⟨((mscPaperA4Char2 (0 : RatFunc (ZMod 2)) 0 0).changeBasisAlgEquiv _).trans
      (castAlgEquiv hcb)⟩⟩

/-- Unconditional soundness direction of Theorem 7.5 (`main.tex` L460–519, `Char = 2`). -/
theorem thm_7_5_sound {K : Type*} [Field K] (h2 : (2 : K) = 0) (M : StructMatrix K) :
    InThm7_5List K M → HasTrivAut K M.Alg := by
  rintro (⟨α₁, α₂, α₄, β₁, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ |
      ⟨α₁, β₁, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩ |
      ⟨β₁, hno, h1, h2', ⟨e⟩⟩ | ⟨β₁, hno, hcub, ⟨e⟩⟩ | ⟨hf2, ⟨e⟩⟩) <;>
    refine (hasTrivAut_congr e).mpr ?_
  · exact hasTrivAut_mscPaperA1Char2 h2 α₁ α₂ α₄ β₁
  · exact (hasTrivAut_mscPaperA2Char2_iff h2 α₁ α₄ β₂).mpr (Or.inl h4)
  · exact (hasTrivAut_mscPaperA3Char2_iff h2 α₁ α₄ β₂).mpr h4
  · exact (hasTrivAut_mscPaperA4Char2_iff h2 α₁ β₁ 1).mpr rfl
  · exact (hasTrivAut_mscPaperA5Char2_iff h2 α₁ α₄).mpr (Or.inl h4)
  · exact (hasTrivAut_mscPaperA6Char2_iff h2 α₁ α₄).mpr h4
  · exact (hasTrivAut_mscPaperA7Char2_iff h2 1 β₁).mpr rfl
  · exact (hasTrivAut_mscPaperA8Char2_iff h2 β₁).mpr
      (Or.inl ⟨fun h0 ↦ hno ⟨1, by rw [h0]; linear_combination h2⟩, h1, h2'⟩)
  · exact (hasTrivAut_mscPaperA9Char2_iff h2 β₁).mpr ⟨hno, hcub⟩
  · exact (hasTrivAut_mscPaperA11Char2_iff h2 0).mpr (Or.inr hf2)

/-- Full soundness and completeness of Theorem 7.5 over any square-closed field of char `2`. -/
theorem thm_7_5_iff {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (hsq : ∀ x : K, ∃ s : K, s ^ 2 = x) (M : StructMatrix K) :
    HasTrivAut K M.Alg ↔ InThm7_5List K M :=
  ⟨exists_inThm7_5List_of_hasTrivAut h2 hsq M, thm_7_5_sound h2 M⟩

/-- Specialization of Theorem 7.5 over `𝔽₂` (`∀ x : K, x = 0 ∨ x = 1`). -/
theorem thm_7_5_iff_f2 {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (hf2 : ∀ x : K, x = 0 ∨ x = 1) (M : StructMatrix K) :
    HasTrivAut K M.Alg ↔ InThm7_5List K M :=
  thm_7_5_iff h2 (fun x ↦ (hf2 x).elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)) M

/-- Case-2 refutation of `"only one"` in Theorem 7.5 over `ZMod 2`: `A₄,₂(0, 0, 1) ≅ A₄,₂(0, 1, 1)`
and `A₇,₂(1, 0) ≅ A₇,₂(1, 1)`. -/
theorem thm_7_5_uniqueness_refuted :
    CharP (ZMod 2) 2 ∧ (0 : ZMod 2) ≠ 1 ∧
      HasTrivAut (ZMod 2) (mscPaperA4Char2 (0 : ZMod 2) 0 1).Alg ∧
      HasTrivAut (ZMod 2) (mscPaperA4Char2 (0 : ZMod 2) 1 1).Alg ∧
      Nonempty ((mscPaperA4Char2 (0 : ZMod 2) 0 1).Alg ≃ₙₐ[ZMod 2]
        (mscPaperA4Char2 (0 : ZMod 2) 1 1).Alg) ∧
      HasTrivAut (ZMod 2) (mscPaperA7Char2 (1 : ZMod 2) 0).Alg ∧
      HasTrivAut (ZMod 2) (mscPaperA7Char2 (1 : ZMod 2) 1).Alg ∧
      Nonempty ((mscPaperA7Char2 (1 : ZMod 2) 0).Alg ≃ₙₐ[ZMod 2]
        (mscPaperA7Char2 (1 : ZMod 2) 1).Alg) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hcb4 : (mscPaperA4Char2 (0 : ZMod 2) 0 1).changeBasis (gl2Mk 1 0 1 1 (by decide)) =
      mscPaperA4Char2 (0 : ZMod 2) 1 1 := by
    rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
      simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd,
        mscPaperA4Char2_entries] <;> decide
  have hcb7 : (mscPaperA7Char2 (1 : ZMod 2) 0).changeBasis (gl2Mk 1 0 1 1 (by decide)) =
      mscPaperA7Char2 (1 : ZMod 2) 1 := by
    rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
      simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd,
        mscPaperA7Char2_entries] <;> decide
  exact ⟨inferInstance, by decide,
    (hasTrivAut_mscPaperA4Char2_iff h2 0 0 1).mpr rfl,
    (hasTrivAut_mscPaperA4Char2_iff h2 0 1 1).mpr rfl,
    ⟨((mscPaperA4Char2 (0 : ZMod 2) 0 1).changeBasisAlgEquiv _).trans (castAlgEquiv hcb4)⟩,
    (hasTrivAut_mscPaperA7Char2_iff h2 1 0).mpr rfl,
    (hasTrivAut_mscPaperA7Char2_iff h2 1 1).mpr rfl,
    ⟨((mscPaperA7Char2 (1 : ZMod 2) 0).changeBasisAlgEquiv _).trans (castAlgEquiv hcb7)⟩⟩

/-- Case-2 refutation of general-field completeness in Theorem 7.5 (`main.tex` L460–519) over
`RatFunc (ZMod 2)` via `A₁₁,₂(X)`. -/
theorem thm_7_5_completeness_refuted :
    CharP (RatFunc (ZMod 2)) 2 ∧
      HasTrivAut (RatFunc (ZMod 2)) (mscPaperA11Char2 (RatFunc.X : RatFunc (ZMod 2))).Alg ∧
      ¬ InThm7_5List (RatFunc (ZMod 2)) (mscPaperA11Char2 (RatFunc.X : RatFunc (ZMod 2))) := by
  have h2r : (2 : RatFunc (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) (RatFunc (ZMod 2))) (by decide : (2 : ZMod 2) = 0)
  have hns : ¬ ∃ s : RatFunc (ZMod 2), s ^ 2 = RatFunc.X := fun ⟨s, hs⟩ ↦
    ratFunc_X_pow_ne_pow (K := ZMod 2) (by decide : 2 ≠ 0) (by decide : ¬ 2 ∣ 1) s
      (by simpa using hs.symm)
  refine ⟨inferInstance, (hasTrivAut_mscPaperA11Char2_iff h2r _).mpr (Or.inl hns), fun hlist ↦ ?_⟩
  have htr : (mscPaperA11Char2 (RatFunc.X : RatFunc (ZMod 2))).leftTrace₁ = 0 ∧
      (mscPaperA11Char2 (RatFunc.X : RatFunc (ZMod 2))).leftTrace₂ = 0 ∧
      (mscPaperA11Char2 (RatFunc.X : RatFunc (ZMod 2))).rightTrace₁ = 0 ∧
      (mscPaperA11Char2 (RatFunc.X : RatFunc (ZMod 2))).rightTrace₂ = 0 :=
    ⟨by simp [leftTrace₁_def], by simp [leftTrace₂_def]; linear_combination h2r,
     by simp [rightTrace₁_def], by simp [rightTrace₂_def]; linear_combination h2r⟩
  have hrid {N : StructMatrix (RatFunc (ZMod 2))}
      (φ : (mscPaperA11Char2 (RatFunc.X : RatFunc (ZMod 2))).Alg ≃ₙₐ[RatFunc (ZMod 2)] N.Alg) :
      ∃ e : N.Alg, e ≠ 0 ∧ ∀ u : N.Alg, u * e = u := by
    refine ⟨φ (mscPaperA11Char2 (RatFunc.X : RatFunc (ZMod 2))).e₂,
      fun h0 ↦ one_ne_zero (congrArg Alg.snd (φ.injective (by simpa using h0))), fun u ↦ ?_⟩
    simpa [map_mul] using congrArg φ (by ext <;> simp [mscPaperA11Char2_entries] :
      φ.symm u * (mscPaperA11Char2 (RatFunc.X : RatFunc (ZMod 2))).e₂ = φ.symm u)
  rcases hlist with ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, e⟩ |
      ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨β₁, hno, _, _, ⟨e⟩⟩ | ⟨β₁, _, _, ⟨e⟩⟩ | ⟨hf2, _⟩
  · exact traceless_not_equiv_A1_to_A7_char2 h2r htr (Or.inl ⟨_, _, _, _, e⟩)
  · exact traceless_not_equiv_A1_to_A7_char2 h2r htr (Or.inr <| Or.inl ⟨_, _, _, e⟩)
  · exact traceless_not_equiv_A1_to_A7_char2 h2r htr (Or.inr <| Or.inr <| Or.inl ⟨_, _, _, e⟩)
  · exact traceless_not_equiv_A1_to_A7_char2 h2r htr
      (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, _, _, e⟩)
  · exact traceless_not_equiv_A1_to_A7_char2 h2r htr
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, _, e⟩)
  · exact traceless_not_equiv_A1_to_A7_char2 h2r htr
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, _, e⟩)
  · exact traceless_not_equiv_A1_to_A7_char2 h2r htr
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨_, _, e⟩)
  · have hβ₁ : β₁ ≠ 0 := fun h0 ↦ hno ⟨1, by rw [h0]; linear_combination h2r⟩
    obtain ⟨w, hw0, hw⟩ := hrid e
    have hw1 := hw (mscPaperA8Char2 β₁).e₁; have hw2 := hw (mscPaperA8Char2 β₁).e₂
    rw [Alg.ext_iff] at hw1 hw2
    simp only [mul_fst, mul_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd, mscPaperA8Char2_entries,
      zero_mul, one_mul, add_zero, zero_add] at hw1 hw2
    exact hw0 (by
      have hy : w.snd = 1 := by linear_combination hw1.1
      have hx : w.fst = 0 := (mul_eq_zero.mp (by linear_combination hw1.2)).resolve_right hβ₁
      exact absurd (by linear_combination hw2.1 - hx - hy : (1 : RatFunc (ZMod 2)) = 0) one_ne_zero)
  · obtain ⟨w, _, hw⟩ := hrid e; have hw1 := hw (mscPaperA9Char2 β₁).e₁
    rw [Alg.ext_iff] at hw1; simp [mscPaperA9Char2_entries] at hw1
  · rcases hf2 RatFunc.X with h0 | h1
    · have hp : (Polynomial.X : Polynomial (ZMod 2)) = 0 :=
        RatFunc.algebraMap_injective _ (by simpa [RatFunc.algebraMap_X] using h0)
      simpa using congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 1) hp
    · have hp : (Polynomial.X : Polynomial (ZMod 2)) = 1 :=
        RatFunc.algebraMap_injective _ (by simpa [RatFunc.algebraMap_X] using h1)
      have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 1) hp
      simp [Polynomial.coeff_one] at hc

/-- Case-2 refutation of Theorem 7.8 (`main.tex` L631–686, `Char = 2`) over `ZMod 2`. -/
theorem thm_7_8_refuted :
    CharP (ZMod 2) 2 ∧
      (InThm7_8List (ZMod 2) (mscPaperA2Char2 (0 : ZMod 2) 1 1) ∧
        ¬ NonAssocAlgebra.IsSimple (ZMod 2) (mscPaperA2Char2 (0 : ZMod 2) 1 1).Alg) ∧
      (NonAssocAlgebra.IsSimple (ZMod 2) (mscPaperA9Char2 (1 : ZMod 2)).Alg ∧
        ¬ InThm7_8List (ZMod 2) (mscPaperA9Char2 (1 : ZMod 2))) := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hnot_simp : ¬ NonAssocAlgebra.IsSimple (ZMod 2) (mscPaperA2Char2 (0 : ZMod 2) 1 1).Alg :=
    not_isSimple_of_spanVec (1 : ZMod 2) (by
      simp [evalLeftQuad1_def, evalLeftQuad2_def, evalRightQuad1_def, evalRightQuad2_def])
  have h9_simp : NonAssocAlgebra.IsSimple (ZMod 2) (mscPaperA9Char2 (1 : ZMod 2)).Alg := by
    rw [isSimple_alg_iff]; refine Or.inr (Or.inr (Or.inr ⟨by simp, by simp, by simp, ?_⟩))
    exact Set.eq_empty_iff_forall_notMem.mpr fun y ⟨_, hy2⟩ ↦ by simp [evalLeftQuad2_def] at hy2
  have h9_not : ¬ InThm7_8List (ZMod 2) (mscPaperA9Char2 (1 : ZMod 2)) := by
    intro hlist
    have htr : (mscPaperA9Char2 (1 : ZMod 2)).leftTrace₁ = 0 ∧
        (mscPaperA9Char2 (1 : ZMod 2)).leftTrace₂ = 0 ∧
        (mscPaperA9Char2 (1 : ZMod 2)).rightTrace₁ = 0 ∧
        (mscPaperA9Char2 (1 : ZMod 2)).rightTrace₂ = 0 :=
      ⟨by simp [leftTrace₁_def], by simp [leftTrace₂_def],
       by simp [rightTrace₁_def], by simp [rightTrace₂_def]⟩
    have hz2 (x : ZMod 2) : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl
    rcases hlist with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ |
        ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨β₁, hno, ⟨e⟩⟩ |
        ⟨β₁, hno, _⟩ | ⟨β₁, ⟨a, rfl⟩, ⟨e⟩⟩
    · exact traceless_not_equiv_A1_to_A7_char2 h2z htr (Or.inl ⟨_, _, _, _, e⟩)
    · exact traceless_not_equiv_A1_to_A7_char2 h2z htr (Or.inr <| Or.inl ⟨_, _, _, e⟩)
    · exact traceless_not_equiv_A1_to_A7_char2 h2z htr (Or.inr <| Or.inr <| Or.inl ⟨_, _, _, e⟩)
    · exact traceless_not_equiv_A1_to_A7_char2 h2z htr
        (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, _, _, e⟩)
    · exact traceless_not_equiv_A1_to_A7_char2 h2z htr
        (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, _, e⟩)
    · exact traceless_not_equiv_A1_to_A7_char2 h2z htr
        (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, _, e⟩)
    · exact traceless_not_equiv_A1_to_A7_char2 h2z htr
        (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨_, _, e⟩)
    · rcases hz2 β₁ with rfl | rfl
      · exact hno ⟨1, by decide⟩
      · have hid : (mscPaperA9Char2 (1 : ZMod 2)).mkVec 1 1 ≠ 0 ∧
            (mscPaperA9Char2 (1 : ZMod 2)).mkVec 1 1 * (mscPaperA9Char2 (1 : ZMod 2)).mkVec 1 1 =
              (mscPaperA9Char2 (1 : ZMod 2)).mkVec 1 1 :=
          ⟨by simp [Alg.ext_iff], by ext <;> simp [mscPaperA9Char2_entries]⟩
        let u := e ((mscPaperA9Char2 (1 : ZMod 2)).mkVec 1 1)
        have hu0 : u ≠ 0 := fun h0 ↦ hid.1 (e.injective (by simpa [u] using h0))
        have hu2 : u * u = u := by dsimp [u]; rw [← map_mul, hid.2]
        rcases hz2 u.fst with hx0 | hx1 <;> rcases hz2 u.snd with hy0 | hy1
        · exact hu0 (by ext <;> assumption)
        · have hf := congrArg Alg.fst hu2; simp [mscPaperA8Char2_entries, hx0, hy1] at hf
        · have hs := congrArg Alg.snd hu2; simp [mscPaperA8Char2_entries, hx1, hy0] at hs
        · have hs := congrArg Alg.snd hu2; simp [mscPaperA8Char2_entries, hx1, hy1] at hs
    · rcases hz2 β₁ with rfl | rfl <;> [exact hno ⟨0, by decide⟩; exact hno ⟨1, by decide⟩]
    · exact not_isSimple_of_spanVec a (by
          simp [evalLeftQuad1_def, evalLeftQuad2_def, evalRightQuad1_def, evalRightQuad2_def])
        ((NonAssocAlgebra.isSimple_congr e).mp h9_simp)
  refine ⟨inferInstance, ⟨Or.inr (Or.inl ⟨0, 1, 1, one_ne_zero, Or.inr ⟨rfl, rfl⟩,
    ⟨NonUnitalAlgEquiv.refl _ _⟩⟩), hnot_simp⟩, ⟨h9_simp, h9_not⟩⟩

/-- Case-2 refutation of Theorem 7.11 Part 2 (`main.tex` L830–844, `Char = 2`) over `ZMod 2`. -/
theorem thm_7_11_char2_der_diff_aut_refuted :
    CharP (ZMod 2) 2 ∧
      (InThm7_11Char2DerDiffAutList (ZMod 2) (mscPaperA5Char2 (1 : ZMod 2) 0) ∧
        ¬ HasTrivDer (ZMod 2) (mscPaperA5Char2 (1 : ZMod 2) 0).Alg) ∧
      (InThm7_11Char2DerDiffAutList (ZMod 2) (mscPaperA6Char2 (0 : ZMod 2) 0) ∧
        ¬ HasTrivDer (ZMod 2) (mscPaperA6Char2 (0 : ZMod 2) 0).Alg) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  exact ⟨inferInstance,
    ⟨Or.inr (Or.inr (Or.inl ⟨NonUnitalAlgEquiv.refl _ _⟩)), not_hasTrivDer_mscPaperA5Char2_zero 1⟩,
    ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨0, zero_ne_one, ⟨NonUnitalAlgEquiv.refl _ _⟩⟩))),
      not_hasTrivDer_mscPaperA6Char2 h2 0 0⟩⟩

/-- Case-2 refutation of Theorem 7.11 Part 3 (`main.tex` L846–856, `Char = 2`) over `ZMod 2`. -/
theorem thm_7_11_char2_aut_diff_der_refuted :
    CharP (ZMod 2) 2 ∧
      HasTrivAut (ZMod 2) (mscPaperA6Char2 (0 : ZMod 2) 0).Alg ∧
      ¬ HasTrivDer (ZMod 2) (mscPaperA6Char2 (0 : ZMod 2) 0).Alg ∧
      ¬ InThm7_11Char2AutDiffDerList (ZMod 2) (mscPaperA6Char2 (0 : ZMod 2) 0) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine ⟨inferInstance,
    (hasTrivAut_mscPaperA6Char2_iff h2 0 0).mpr
      (Or.inr ⟨rfl, rfl, fun x ↦ by fin_cases x <;> [left; right] <;> rfl⟩),
    not_hasTrivDer_mscPaperA6Char2 h2 0 0, fun hlist ↦ ?_⟩
  have he2 : (mscPaperA6Char2 (0 : ZMod 2) 0).e₂ ≠ 0 ∧
      ∀ v, (mscPaperA6Char2 (0 : ZMod 2) 0).e₂ * v = 0 :=
    ⟨by simp [Alg.ext_iff], fun v ↦ by ext <;> simp [mscPaperA6Char2_entries]⟩
  have not_rightId {N : StructMatrix (ZMod 2)}
      (e : (mscPaperA6Char2 (0 : ZMod 2) 0).Alg ≃ₙₐ[ZMod 2] N.Alg)
      (hid : ∀ u : N.Alg, u * N.e₂ = u) : False := by
    have hmul : e (mscPaperA6Char2 (0 : ZMod 2) 0).e₂ * N.e₂ = 0 := by
      simpa [map_mul] using congrArg e (he2.2 (e.symm N.e₂))
    rw [hid] at hmul; exact he2.1 (e.injective (by simpa using hmul))
  rcases hlist with ⟨α₁, α₄, β₂, _, ⟨e⟩⟩ | ⟨α₁, β₁, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
  · have h1 := ((rightTrace_eq_zero_congr e).mp ⟨by simp [rightTrace₁_def],
      by simp [rightTrace₂_def]⟩).1
    simp only [rightTrace₁_def, mscPaperA3Char2_entries] at h1
    exact one_ne_zero (by linear_combination h1 - α₁ * h2)
  · have h1 := ((rightTrace_eq_zero_congr e).mp ⟨by simp [rightTrace₁_def],
      by simp [rightTrace₂_def]⟩).1
    simp only [rightTrace₁_def, mscPaperA4Char2_entries] at h1
    exact one_ne_zero (by linear_combination h1 - α₁ * h2)
  · exact not_rightId e fun u ↦ by
      ext <;> [simp [mscPaperA7Char2_entries];
        (simp only [mul_snd, e₂_fst, e₂_snd, mscPaperA7Char2_entries, mul_zero, add_zero, mul_one];
         linear_combination u.fst * h2)]
  · exact not_rightId e fun u ↦ by ext <;> simp [mscPaperA11Char2_entries]

end CharacteristicTwo

end Papers.arxiv_2403_15104
