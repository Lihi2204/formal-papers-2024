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
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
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
# Classification of Two-Dimensional Algebras in Characteristic `3` (`arXiv:2403.15104`)

Section 7 (`Char = 3`) of U. Bekbaev, *"On finite dimensional algebras with only trivial
derivations(automorphisms) and simple algebras"* (`arXiv:2403.15104`):

- **Theorem 7.3 (`L377`)**: `InThm7_3List`, `thm_7_3_iff` (full soundness and completeness over any
  field of char `3`), `thm_7_3_uniqueness_refuted` (over `𝔽₉`).
- **Theorem 7.6 (`L527`)**: `InThm7_6List`, `thm_7_6_iff` (full soundness and completeness over any
  field of char `3`), `thm_7_6_uniqueness_refuted` (over `RatFunc (ZMod 3)`).
- **Theorem 7.9 (`L688`)**: `InThm7_9List`, `thm_7_9_refuted` (non-simple `A₁₂,₃`,
  `A₂,₃(0,1,1)`, and `A₇,₃(0,0)` over `ZMod 3`).
- **Theorem 7.11 Parts 4 & 5 (`L858–874`)**: `InThm7_11Char3DerDiffAutList`,
  `InThm7_11Char3AutDiffDerList`, `thm_7_11_char3_der_diff_aut_iff`, and
  `thm_7_11_char3_aut_diff_der_iff`.
-/

public section

namespace Papers.arxiv_2403_15104

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section Char3Predicates

/-- Non-root condition `(β₁ - t³)(β₁ t² + β₁ t + 1)(β₁² t³ + β₁ - 2) ≠ 0` for `A₉,₃(β₁)`. -/
def a9Char3PolyNoRoot (K : Type*) [CommRing K] (β₁ : K) : Prop :=
  ¬ ∃ t : K, (β₁ - t ^ 3) * (β₁ * t ^ 2 + β₁ * t + 1) * (β₁ ^ 2 * t ^ 3 + β₁ - 2) = 0

theorem a9Char3PolyNoRoot_def (K : Type*) [CommRing K] (β₁ : K) : a9Char3PolyNoRoot K β₁ =
    (¬ ∃ t : K, (β₁ - t ^ 3) * (β₁ * t ^ 2 + β₁ * t + 1) * (β₁ ^ 2 * t ^ 3 + β₁ - 2) = 0) :=
  (rfl)

@[simp] theorem a9Char3PolyNoRoot_iff {K : Type*} [CommRing K] {β₁ : K} : a9Char3PolyNoRoot K β₁ ↔
    ¬ ∃ t : K, (β₁ - t ^ 3) * (β₁ * t ^ 2 + β₁ * t + 1) * (β₁ ^ 2 * t ^ 3 + β₁ - 2) = 0 :=
  Iff.rfl

/-- Parameter equation `β₁ = (2d + 1)² / (d² + d + 1)` for `A₉,₃(β₁)`. -/
def HasA9Char3AutEq (K : Type*) [Field K] (β₁ : K) : Prop :=
  ∃ d : K, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = (2 * d + 1) ^ 2 / (d ^ 2 + d + 1)

theorem hasA9Char3AutEq_def (K : Type*) [Field K] (β₁ : K) : HasA9Char3AutEq K β₁ =
    (∃ d : K, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = (2 * d + 1) ^ 2 / (d ^ 2 + d + 1)) := (rfl)

@[simp] theorem hasA9Char3AutEq_iff {K : Type*} [Field K] {β₁ : K} : HasA9Char3AutEq K β₁ ↔
    ∃ d : K, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = (2 * d + 1) ^ 2 / (d ^ 2 + d + 1) := Iff.rfl

/-- Membership in the Theorem 7.3 list (`main.tex` L377–416, `Char = 3`). -/
def InThm7_3List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) ∨
  (∃ β₁ β₂ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg))

/-- Membership in the Theorem 7.6 list (`main.tex` L527–569, `Char = 3`). -/
def InThm7_6List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
  (∃ β₁ β₂ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
  (∃ β₁ : K, a9Char3PolyNoRoot K β₁ ∧ ¬ HasA9Char3AutEq K β₁ ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∀ d : K, d ^ 3 = 1 → d = 1) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg))

/-- Literal membership in the Theorem 7.9 list (`main.tex` L688–748, `Char = 3`). -/
def InThm7_9List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, (β₁ ≠ 2 * α₁ + α₂ ∨ α₄ ≠ -α₁ - 2 * α₂) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, ((β₂ ≠ 1 - α₁ ∧ α₄ ≠ 0) ∨
      (β₂ = 1 - α₁ ∧ α₄ ≠ 0 ∧ α₁ ≠ 1 ∧ α₁ ≠ (1 : K) / 2)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) ∨
  (∃ β₁ β₂ : K, (β₂ ≠ 1 ∨ (β₁ ≠ -1 ∧ β₂ = 1)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
  (∃ α₁ α₄ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
  (∃ β₁ : K, a9Char3PolyNoRoot K β₁ ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg)) ∨
  (∃ β₁ : K, β₁ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA12 β₁).Alg)) ∨
  Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA12Char3 K).Alg)

/-- Membership in Theorem 7.11 Part 4 (`main.tex` L858–863). -/
def InThm7_11Char3DerDiffAutList (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg))

/-- Membership in Theorem 7.11 Part 5 (`main.tex` L864–874). -/
def InThm7_11Char3AutDiffDerList (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ β₁ : K, a9Char3PolyNoRoot K β₁ ∧ ¬ HasA9Char3AutEq K β₁ ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∀ d : K, d ^ 3 = 1 → d = 1) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg))

end Char3Predicates

/-! ### 4. Characteristic `3` Family Characterizations, Classifications, and Refutations -/

section CharacteristicThree

private lemma two_ne_zero_of_char3 {K : Type*} [Field K] (h3 : (3 : K) = 0) : (2 : K) ≠ 0 :=
  fun h0 ↦ one_ne_zero (by linear_combination h3 - h0)

private lemma hasTrivDer_mscPaperA2_char3_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (α₁ α₄ β₂ : K) : HasTrivDer K (mscPaperA2 α₁ α₄ β₂).Alg ↔ α₄ ≠ 0 :=
  (hasTrivDer_stratumII_iff h2 (M := mscPaperA2 α₁ α₄ β₂)
    (by simp) (by simp) (by simp) (Or.inl (by simp [rightTrace₁_def]))).trans (by simp)

private lemma hasTrivDer_mscPaperA3_char3_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (α₁ α₄ β₂ : K) : HasTrivDer K (mscPaperA3 α₁ α₄ β₂).Alg ↔ α₄ ≠ 0 :=
  (hasTrivDer_stratumII_iff h2 (M := mscPaperA3 α₁ α₄ β₂)
    (by simp) (by simp) (by simp) (Or.inl (by simp [rightTrace₁_def]))).trans (by simp)

private lemma hasTrivDer_mscPaperA6_char3_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (α₁ α₄ : K) :
    HasTrivDer K (mscPaperA6 α₁ α₄).Alg ↔ α₄ ≠ 0 :=
  (hasTrivDer_stratumII_iff h2 (M := mscPaperA6 α₁ α₄)
    (by simp) (by simp) (by simp) (Or.inr (by simp [leftTrace₁_def]))).trans (by simp)

private lemma hasTrivDer_mscPaperA7_char3_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (α₁ α₄ : K) :
    HasTrivDer K (mscPaperA7 α₁ α₄).Alg ↔ α₄ ≠ 0 :=
  (hasTrivDer_stratumII_iff h2 (M := mscPaperA7 α₁ α₄)
    (by simp) (by simp) (by simp) (Or.inr (by simp [leftTrace₁_def]))).trans (by simp)

private lemma hasTrivDer_mscPaperA4_char3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (β₁ β₂ : K) :
    HasTrivDer K (mscPaperA4 β₁ β₂).Alg := by
  rw [hasTrivDer_structMatrix_iff]; simp only [mscPaperA4_entries]
  intro a b c d h1 _ h3' _ h5 h6 _ h8
  have hb : b = 0 := by linear_combination h3' + h8
  have hd : d = 0 := by linear_combination h5 + hb
  have hc : c = 0 := (mul_eq_zero.mp (by
    linear_combination h1 + β₁ * hb : 2 * c = 0)).resolve_left h2
  exact ⟨by linear_combination h6 - β₁ * hb + 2 * hc, hb, hc, hd⟩

private lemma hasTrivDer_mscPaperA8_char3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (β₁ : K) :
    HasTrivDer K (mscPaperA8 β₁).Alg := by
  rw [hasTrivDer_structMatrix_iff]; simp only [mscPaperA8_entries]
  intro a b c d h1 _ _ h4 h5 _ _ h8
  have hd : d = 0 := by linear_combination h5
  have hb : b = 0 := by linear_combination h8 + hd
  have hc : c = 0 := (mul_eq_zero.mp (by
    linear_combination h1 + β₁ * hb : 2 * c = 0)).resolve_left h2
  exact ⟨by linear_combination h4 - β₁ * hb + 2 * hc, hb, hc, hd⟩

private lemma not_hasTrivDer_stratumIII_char3 {K : Type*} [Field K] (h3 : (3 : K) = 0)
    {M : StructMatrix K} (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) : ¬ HasTrivDer K M.Alg := by
  have hα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have hβ₂ : M.β₂ = -M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
  have hβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
  have hβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  rw [hasTrivDer_structMatrix_iff]; intro h
  set u := M.β₁ * M.α₄ + M.α₁ * M.α₂; set v := M.α₁ * M.α₄ - M.α₂ ^ 2
  set w := M.α₁ ^ 2 + M.β₁ * M.α₂
  by_cases huvw : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0
  · have hid := h u v w (-u)
      (by rw [hα₃]; linear_combination (M.α₁ ^ 2 * M.α₂ + M.β₁ * M.α₂ ^ 2) * h3)
      (by rw [hβ₂, hβ₃]; linear_combination (M.β₁ * u - M.α₁ * w) * h3)
      (by rw [hβ₂]; linear_combination (M.α₁ ^ 2 * M.α₄ - M.α₁ * M.α₂ ^ 2) * h3)
      (by rw [hβ₂, hβ₄]; linear_combination -(M.α₁ ^ 2 * M.α₂ + M.β₁ * M.α₂ ^ 2) * h3)
      (by rw [hα₃, hβ₃]; linear_combination (M.α₁ ^ 2 * M.α₄ - M.α₁ * M.α₂ ^ 2) * h3)
      (by rw [hα₃, hβ₃, hβ₄]; linear_combination -(M.α₁ ^ 2 * M.α₂ + M.β₁ * M.α₂ ^ 2) * h3)
      (by rw [hα₃, hβ₄]; linear_combination (M.α₂ * v - M.α₄ * u) * h3)
      (by rw [hβ₂, hβ₃, hβ₄]; linear_combination -(M.α₁ ^ 2 * M.α₄ - M.α₁ * M.α₂ ^ 2) * h3)
    rcases huvw with hu | hv | hw; exacts [hu hid.1, hv hid.2.1, hw hid.2.2.1]
  · push Not at huvw
    by_cases hα₁ : M.α₁ = 0
    · have hα₂ : M.α₂ = 0 := eq_zero_of_pow_eq_zero (n := 2)
        (by linear_combination -huvw.2.1 + M.α₄ * hα₁ : M.α₂ ^ 2 = 0)
      exact one_ne_zero (h 1 0 0 (-1) (by rw [hα₁]; ring) (by linear_combination M.β₁ * h3)
        (by rw [hα₂]; ring) (by rw [hβ₂, hα₁]; ring) (by rw [hα₃, hα₂]; ring)
        (by rw [hβ₃, hα₁]; ring) (by linear_combination -M.α₄ * h3) (by rw [hβ₄, hα₂]; ring)).1
    · exact hα₁ (eq_zero_of_pow_eq_zero (n := 2) (h 0 (M.α₂ ^ 2) (M.α₁ ^ 2) 0
        (by rw [hα₃]; linear_combination (M.α₁ ^ 2 * M.α₂) * h3 - M.α₂ * huvw.2.2)
        (by rw [hβ₂, hβ₃]; linear_combination -(M.α₁ ^ 3) * h3)
        (by rw [hβ₂]; linear_combination (M.α₁ * M.α₂ ^ 2) * h3 + M.α₁ * huvw.2.1)
        (by rw [hβ₂, hβ₄]; linear_combination -(M.α₁ ^ 2 * M.α₂) * h3 + M.α₂ * huvw.2.2)
        (by rw [hα₃, hβ₃]; linear_combination (M.α₁ * M.α₂ ^ 2) * h3 + M.α₁ * huvw.2.1)
        (by rw [hα₃, hβ₃, hβ₄]; linear_combination -(M.α₁ ^ 2 * M.α₂) * h3 + M.α₂ * huvw.2.2)
        (by rw [hα₃, hβ₄]; linear_combination (M.α₂ ^ 3) * h3)
        (by
          rw [hβ₂, hβ₃, hβ₄]
          linear_combination -(M.α₁ * M.α₂ ^ 2) * h3 - M.α₁ * huvw.2.1)).2.2.1)

private lemma hasTrivAut_mscPaperA2_char3_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (α₁ α₄ β₂ : K) : HasTrivAut K (mscPaperA2 α₁ α₄ β₂).Alg ↔ α₄ ≠ 0 :=
  ⟨fun h h0 ↦ not_hasTrivAut_stratumII_alpha4_zero h2 (M := mscPaperA2 α₁ α₄ β₂)
      (by simp) (by simp) (by simp [h0]) (by simp) h,
    fun hα₄ ↦ hasTrivAut_upper_of_alpha2_zero (upper_rt) (by simp) (by simp) (by simpa using hα₄)⟩

private lemma hasTrivAut_mscPaperA6_char3_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (α₁ α₄ : K) :
    HasTrivAut K (mscPaperA6 α₁ α₄).Alg ↔ α₄ ≠ 0 :=
  ⟨fun h h0 ↦ not_hasTrivAut_stratumII_alpha4_zero h2 (M := mscPaperA6 α₁ α₄)
      (by simp) (by simp) (by simp [h0]) (by simp) h,
    fun hα₄ ↦ hasTrivAut_upper_of_alpha2_zero (upper_lt) (by simp) (by simp) (by simpa using hα₄)⟩

private lemma hasTrivAut_mscPaperA11_char3_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (β₁ : K) :
    HasTrivAut K (mscPaperA11 β₁).Alg ↔
      (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∀ d : K, d ^ 3 = 1 → d = 1) := by
  rw [hasTrivAut_structMatrix_iff]; constructor
  · intro h
    have hβ₁ : β₁ ≠ 0 := by
      rintro rfl; exact h2 (by linear_combination -(h 1 0 0 (-1) (by norm_num)
        (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)).2.2.2)
    refine ⟨?_, hβ₁, fun d hd3 ↦ ?_⟩
    · rintro ⟨t, ht⟩; have ht0 : t ≠ 0 := fun h0 ↦ hβ₁ (by rw [h0] at ht; linear_combination ht)
      have hβ : β₁ = t ^ 3 := sub_eq_zero.mp ht
      refine one_ne_zero (h 0 t⁻¹ t 0 (by simp [inv_mul_cancel₀ ht0]) ?_ ?_ ?_ ?_).1.symm <;>
        ext <;> simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
          mkVec_fst, mkVec_snd, mscPaperA11_entries, hβ] <;> field_simp [ht0] <;> ring1
    · have hd0 : d ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hd3, h0]; ring)
      refine (h d 0 0 (d ^ 2) (by simpa [pow_succ] using pow_ne_zero 3 hd0) ?_ ?_ ?_ ?_).1 <;>
        ext <;> simp only [mul_fst, mul_snd, smul_fst, smul_snd, add_fst, add_snd,
          mkVec_fst, mkVec_snd, mscPaperA11_entries] <;> first | ring1 | linear_combination d * hd3
  · rintro ⟨hno, hβ₁, hcube⟩ a b c d hdet h1 h2' _ h4
    simp only [Alg.ext_iff, add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
      mkVec_fst, mkVec_snd, mscPaperA11_entries, zero_mul, one_mul, add_zero, zero_add] at h1 h2' h4
    have hd_eq : d = a ^ 2 := (mul_left_cancel₀ hβ₁ (by linear_combination h1.2)).symm
    rcases mul_eq_zero.mp (by linear_combination h4.1 - (d + a ^ 2) * hd_eq :
        a * (a ^ 3 - 1) = 0) with rfl | ha3
    · have hb0 : b ≠ 0 := fun h0 ↦ hdet (by simp [h0])
      have hbc := eq_zero_of_mul_right hβ₁ ((mul_eq_zero.mp (by linear_combination h1.1 -
        (c + β₁ * b ^ 2) * (by linear_combination -h4.2 : c = β₁ * b ^ 2) :
          b * ((β₁ * b ^ 3 - 1) * β₁) = 0)).resolve_left hb0)
      exact (hno ⟨b⁻¹, by field_simp [hb0]; linear_combination hbc⟩).elim
    · have ha1 : a = 1 := hcube a (sub_eq_zero.mp ha3); have hd1 : d = 1 := by rw [hd_eq, ha1]; ring
      exact ⟨ha1, (mul_eq_zero.mp (by simpa [ha1] using h2'.2)).resolve_left hβ₁,
        by simpa [hd1] using h2'.1, hd1⟩

private lemma hasA9Char3AutEq_char3_iff {K : Type*} [Field K] (h3 : (3 : K) = 0) (β₁ : K) :
    HasA9Char3AutEq K β₁ ↔ β₁ = 1 := by
  refine ⟨fun ⟨d, hd, hβ⟩ ↦ ?_, fun h1 ↦ ⟨0, (by norm_num), by rw [h1]; norm_num⟩⟩
  rw [hβ, div_eq_one_iff_eq hd]; linear_combination (d ^ 2 + d) * h3

private lemma hasTrivAut_mscPaperA10_char3_iff {K : Type*} [Field K] (h3 : (3 : K) = 0) (β₁ : K) :
    HasTrivAut K (mscPaperA10 β₁).Alg ↔ ¬ ∃ t : K, β₁ - t ^ 3 = 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3 h3
  constructor
  · intro haut ⟨t, ht⟩; have hβ : β₁ = t ^ 3 := sub_eq_zero.mp ht
    by_cases ht0 : t = 0
    · exact not_hasTrivAut_of_gl2Mk 1 1 0 1 (by norm_num) (Or.inr (Or.inl one_ne_zero))
        (by ext <;> simp [hβ, ht0]) (by ext <;> simp [hβ, ht0]) (by ext <;> simp [hβ, ht0])
        (by ext <;> [(simp only [add_fst, mul_fst, smul_fst, mkVec_fst, mkVec_snd,
          mscPaperA10_entries]; linear_combination h3); simp [hβ, ht0]]) haut
    · by_cases ht1 : t = 1
      · refine not_hasTrivAut_of_gl2Mk (-1) (-1) 1 0 (by norm_num)
          (Or.inr (Or.inr (Or.inl one_ne_zero))) ?_ ?_ ?_ ?_ haut <;>
          ext <;> simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
            mkVec_fst, mkVec_snd, mscPaperA10_entries, hβ, ht1] <;> ring
      · set u := 1 - t
        have hu : u ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
        have hdet : (-1 / u) * (1 / u) - (-(t + 1) / (t * u)) * (-t ^ 2 / u) ≠ 0 := by
          rw [show (-1 / u) * (1 / u) - (-(t + 1) / (t * u)) * (-t ^ 2 / u) = -1 by
            dsimp [u]; field_simp [ht0, hu]; linear_combination -t * h3]
          exact neg_ne_zero.mpr one_ne_zero
        refine not_hasTrivAut_of_gl2Mk (-1 / u) (-(t + 1) / (t * u)) (-t ^ 2 / u) (1 / u) hdet
          (Or.inr (Or.inr (Or.inl (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ht0)) hu))))
          ?_ ?_ ?_ ?_ haut <;>
          ext <;> simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
            mkVec_fst, mkVec_snd, mscPaperA10_entries, hβ] <;> field_simp [ht0, hu] <;> dsimp [u]
        · linear_combination t ^ 2 * h3
        · ring1
        · ring1
        · linear_combination t ^ 2 * h3
        · ring1
        · linear_combination t ^ 2 * h3
        · linear_combination -t * h3
        · linear_combination t ^ 3 * h3
  · intro hno
    have hβ0 : β₁ ≠ 0 := fun h0 ↦ hno ⟨0, by rw [h0]; ring⟩
    have hβ1 : β₁ ≠ 1 := fun h1 ↦ hno ⟨1, by rw [h1]; ring⟩
    have hβ4 : β₁ ≠ 4 := fun h4 ↦ hβ1 (by linear_combination h4 + h3)
    have hβ2 : β₁ ≠ 2 := fun h2' ↦ hno ⟨-1, by linear_combination h2' + h3⟩
    rw [hasTrivAut_structMatrix_iff]; intro a b c d hdet h1 h2' _ h4
    simp only [Alg.ext_iff, add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
      mkVec_fst, mkVec_snd, mscPaperA10_entries] at h1 h2' h4
    by_cases hb0 : b = 0
    · rw [hb0] at hdet h1 h2' h4
      have ha_eq : a = d ^ 2 := by linear_combination -h4.1
      have hc_eq : c = d * (1 - d) := by linear_combination -h4.2
      by_cases hc0 : c = 0
      · have hd1 : d = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hc_eq + hc0 :
            d * (1 - d) = 0)).resolve_left fun h0 ↦ hdet (by simp [h0]))).symm
        exact ⟨by rw [ha_eq, hd1]; ring, hb0, hc0, hd1⟩
      · have hd1 : d = -1 := eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp (by linear_combination -h2'.2 : c * (d + 1) = 0)).resolve_left hc0)
        rw [ha_eq, hc_eq, hd1] at h1
        exact (hβ2 (sub_eq_zero.mp (eq_zero_of_mul_right h2
          (by linear_combination h1.2 : (β₁ - 2) * 2 = 0)))).elim
    · have ha_eq : a = d ^ 2 + (2 * d + 1) * b := by linear_combination -h4.1
      have heqA : β₁ * b ^ 2 + β₁ * d * b + d ^ 2 - 1 = 0 := (mul_eq_zero.mp (by
        linear_combination h2'.1 + (d - 1) * h4.1 + (b + d) * h4.2 :
          b * (β₁ * b ^ 2 + β₁ * d * b + d ^ 2 - 1) = 0)).resolve_left hb0
      have hc_eq : c = 1 + d - 2 * d ^ 2 - β₁ * d * b := by linear_combination heqA - h4.2
      let c1 := -β₁ * (β₁ ^ 2 * d ^ 3 - 6 * β₁ * d ^ 3 + 2 * β₁ * d + β₁ + 8 * d ^ 3 - 6 * d - 2)
      let c2 := β₁ ^ 2 * d * (β₁ * d ^ 2 - 4 * d ^ 2 + 1)
      have h1' := h1; rw [ha_eq, hc_eq] at h1'
      have hprod : -β₁ ^ 2 * d * (β₁ - 4) * (d - 1) * (β₁ * d ^ 3 - (2 * d + 1) ^ 2 * (d - 1)) *
          (β₁ * (d ^ 2 + d + 1) - (2 * d + 1) ^ 2) = 0 := by
        linear_combination c1 * β₁ * h1'.2 - c2 * β₁ * h1'.1 +
          (c1 * β₁ * (β₁ * d ^ 2 - (2 * d + 1) ^ 2) + c2 * β₁ * d * (β₁ * d - 4 * d - 2)) * heqA
      simp only [mul_eq_zero, neg_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
        sub_eq_zero] at hprod
      have hd1_contra (hd1 : d = 1) : False := by
        rw [hd1] at heqA ha_eq hc_eq
        have hb1 : b = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by
          linear_combination heqA : β₁ * b * (b + 1) = 0)).resolve_left (mul_ne_zero hβ0 hb0))
        rw [hd1, ha_eq, hc_eq, hb1] at h1
        exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1.1 :
          β₁ * (β₁ - 3) = 0)).resolve_left hβ0)) (fun hβ3 ↦ hβ0 (by linear_combination hβ3 + h3))
      rcases hprod with ((((h1'' | hd0) | hβ_eq4) | hd_eq1) | h5) | h6
      · exact (hβ0 h1'').elim
      · rw [hd0] at h1' heqA
        exact (((mul_eq_zero.mp (by
          linear_combination -(β₁ - 2) ^ 2 * heqA - β₁ * ((β₁ - 2) * b + 1) * h1'.1 :
            (β₁ - 1) * (β₁ - 4) = 0)).imp sub_eq_zero.mp sub_eq_zero.mp).elim hβ1 hβ4).elim
      · exact (hβ4 hβ_eq4).elim
      · exact (hd1_contra hd_eq1).elim
      · have hd0 : d ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0] at h5; linear_combination h5)
        refine (hno ⟨(d - 1) / d, ?_⟩).elim
        rw [sub_eq_zero, div_pow, eq_div_iff (pow_ne_zero 3 hd0)]
        linear_combination h5 + d * (d + 2) * (d - 1) * h3
      · exact (hd1_contra (sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
          ((mul_eq_zero.mp (by linear_combination h6 - (β₁ * d - d ^ 2 - 2 * d) * h3 :
            (β₁ - 1) * (d - 1) ^ 2 = 0)).resolve_left (sub_ne_zero.mpr hβ1))))).elim

private lemma inThm7_3List_of_algEquiv {K : Type*} [Field K] {M N : StructMatrix K}
    (e : M.Alg ≃ₙₐ[K] N.Alg) (hN : InThm7_3List K N) : InThm7_3List K M := by
  have tr {P : StructMatrix K} (h : Nonempty (N.Alg ≃ₙₐ[K] P.Alg)) := h.map e.trans
  rcases hN with ⟨a, b, c, d, h⟩ | ⟨a, b, c, h4, h⟩ | ⟨a, b, c, h4, h⟩ | ⟨a, b, h⟩ |
      ⟨a, b, h4, h⟩ | ⟨a, b, h4, h⟩ | ⟨a, h⟩ <;>
    [exact Or.inl ⟨a, b, c, d, tr h⟩; exact Or.inr (Or.inl ⟨a, b, c, h4, tr h⟩);
     exact Or.inr (Or.inr (Or.inl ⟨a, b, c, h4, tr h⟩));
     exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, tr h⟩)));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, h4, tr h⟩))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, h4, tr h⟩)))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, tr h⟩)))))]

private lemma inThm7_6List_of_algEquiv {K : Type*} [Field K] {M N : StructMatrix K}
    (e : M.Alg ≃ₙₐ[K] N.Alg) (hN : InThm7_6List K N) : InThm7_6List K M := by
  have tr {P : StructMatrix K} (h : Nonempty (N.Alg ≃ₙₐ[K] P.Alg)) := h.map e.trans
  rcases hN with ⟨a, b, c, d, h⟩ | ⟨a, b, c, h4, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h4, h⟩ |
      ⟨a, h⟩ | ⟨a, hp, hq, h⟩ | ⟨a, hp, h0, hc, h⟩ <;>
    [exact Or.inl ⟨a, b, c, d, tr h⟩; exact Or.inr (Or.inl ⟨a, b, c, h4, tr h⟩);
     exact Or.inr (Or.inr (Or.inl ⟨a, b, tr h⟩));
     exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, h4, tr h⟩)));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, tr h⟩))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hp, hq, tr h⟩)))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, hp, h0, hc, tr h⟩)))))]

private lemma stratumII_norm_to_list_char3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {P : StructMatrix K} (hl2 : P.leftTrace₂ = 0) (hr2 : P.rightTrace₂ = 0)
    (htr : P.rightTrace₁ = 1 ∨ (P.leftTrace₁ = 1 ∧ P.rightTrace₁ = 0))
    (hP : HasTrivDer K P.Alg ∨ HasTrivAut K P.Alg) : InThm7_3List K P := by
  have hα₃ : P.α₃ = P.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have hβ₄ : P.β₄ = -P.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  by_cases hα₄ : P.α₄ = 0
  · by_cases hα₂ : P.α₂ = 0
    · exfalso; rw [hα₂] at hα₃ hβ₄; rw [neg_zero] at hβ₄
      exact hP.elim (not_hasTrivDer_stratumII_alpha2_alpha4_zero hα₂ hα₃ hα₄ hβ₄)
        (not_hasTrivAut_stratumII_alpha4_zero h2 hα₂ hα₃ hα₄ hβ₄)
    · let g := gl2Lower (-P.α₁ * (2 * P.α₂)⁻¹) P.α₂⁻¹ (inv_ne_zero hα₂)
      set Q := P.changeBasis g; let e := P.changeBasisAlgEquiv g
      have hQα₁ : Q.α₁ = 0 := by rw [gl2Lower_α₁, hα₃, hα₄]; field_simp [h2, hα₂]; ring
      have hQα₂ : Q.α₂ = 1 := by rw [gl2Lower_α₂, hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂]
      have hQα₄ : Q.α₄ = 0 := by rw [gl2Lower_α₄, hα₄, mul_zero]
      obtain ⟨hQl1, hQl2, hQr1, hQr2⟩ := gl2Lower_traces_zero P _ _ (inv_ne_zero hα₂) hl2 hr2
      rcases htr with hr1 | ⟨hl1, hr1⟩
      · have hQ : Q = mscPaperA4 Q.β₁ Q.β₂ := eq_of_traces_zero
          (by simp [leftTrace₁_def, hQα₁]) hQl2 (by rw [hQr1, hr1]; simp [rightTrace₁_def]) hQr2
          (by simp [hQα₁]) (by simp [hQα₂]) (by simp [hQα₄]) (by simp)
        exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨Q.β₁, Q.β₂, ⟨e.trans (castAlgEquiv hQ)⟩⟩
      · have hQ : Q = mscPaperA8 Q.β₁ := eq_of_traces_zero
          (by rw [hQl1, hl1]; simp [leftTrace₁_def]) hQl2
          (by rw [hQr1, hr1]; simp [rightTrace₁_def]) hQr2
          (by simp [hQα₁]) (by simp [hQα₂]) (by simp [hQα₄]) (by simp)
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨Q.β₁, ⟨e.trans (castAlgEquiv hQ)⟩⟩
  · rcases htr with hr1 | ⟨hl1, hr1⟩
    · rcases stratumIIa_alpha4_ne_zero hl2 hr1 hr2 hα₄ with h2' | h3'
      · exact Or.inr (Or.inl h2')
      · exact Or.inr (Or.inr (Or.inl h3'))
    · rcases stratumIIb_alpha4_ne_zero hl1 hl2 hr1 hr2 hα₄ with h6' | h7'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7')))))

private lemma exists_inThm7_3List_of_hasTrivDer {K : Type*} [Field K] (h3 : (3 : K) = 0)
    (M : StructMatrix K) (hM : HasTrivDer K M.Alg) : InThm7_3List K M := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3 h3
  by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨α₁, α₂, α₄, β₁, g, hg⟩ := exists_changeBasis_mscPaperA1 M hdet
    exact Or.inl ⟨α₁, α₂, α₄, β₁, ⟨(M.changeBasisAlgEquiv g).trans (castAlgEquiv hg)⟩⟩
  · push Not at hdet
    by_cases hrt : M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0
    · by_cases hlt : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0
      · exact (not_hasTrivDer_stratumIII_char3 h3 hlt.1 hlt.2 hrt.1 hrt.2 hM).elim
      · obtain ⟨g, hl1, hl2, hr1, hr2⟩ := normalize_stratumIIb hrt.1 hrt.2 (not_and_or.mp hlt)
        exact inThm7_3List_of_algEquiv (M.changeBasisAlgEquiv g)
          (stratumII_norm_to_list_char3 h2 hl2 hr2 (Or.inr ⟨hl1, hr1⟩)
            (Or.inl ((hasTrivDer_congr (M.changeBasisAlgEquiv g)).mp hM)))
    · obtain ⟨g, hr1, hr2, hl2⟩ := normalize_stratumIIa hdet (not_and_or.mp hrt)
      exact inThm7_3List_of_algEquiv (M.changeBasisAlgEquiv g)
        (stratumII_norm_to_list_char3 h2 hl2 hr2 (Or.inl hr1)
          (Or.inl ((hasTrivDer_congr (M.changeBasisAlgEquiv g)).mp hM)))

private lemma a10_char3_to_list {K : Type*} [Field K] (h3 : (3 : K) = 0) (β₁ : K)
    (haut : HasTrivAut K (mscPaperA10 β₁).Alg) : InThm7_6List K (mscPaperA10 β₁) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3 h3
  have hno3 : ¬ ∃ t : K, β₁ - t ^ 3 = 0 := (hasTrivAut_mscPaperA10_char3_iff h3 β₁).mp haut
  have hβ0 : β₁ ≠ 0 := fun h0 ↦ hno3 ⟨0, by rw [h0]; ring⟩
  have hβ1 : β₁ ≠ 1 := fun h1 ↦ hno3 ⟨1, by rw [h1]; ring⟩
  have hne9 : ¬ HasA9Char3AutEq K β₁ := fun h ↦ hβ1 ((hasA9Char3AutEq_char3_iff h3 β₁).mp h)
  by_cases hno : a9Char3PolyNoRoot K β₁
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨β₁, hno, hne9, ⟨NonUnitalAlgEquiv.refl K _⟩⟩
  · rw [a9Char3PolyNoRoot_iff, not_not] at hno; obtain ⟨t, ht⟩ := hno
    rcases mul_eq_zero.mp ht with h12 | hF3
    · rcases mul_eq_zero.mp h12 with hF1 | hF2
      · exact (hno3 ⟨t, hF1⟩).elim
      · have ht0 : t ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0] at hF2; linear_combination hF2)
        have ht1 : t + 1 ≠ 0 := fun h0 ↦ one_ne_zero
          (by rw [eq_neg_of_add_eq_zero_left h0] at hF2; linear_combination hF2)
        set w := 2 * t + 1; set t1 := t + 1
        have hw : w ≠ 0 := fun h0 ↦ by
          have ht1' : t = 1 := sub_eq_zero.mp (eq_zero_of_mul_right h2
            (by dsimp [w] at h0; linear_combination h0 - h3 : (t - 1) * 2 = 0))
          rw [ht1'] at hF2
          exact hβ1 (sub_eq_zero.mp (eq_zero_of_mul_right h2
            (by linear_combination hF2 - h3 : (β₁ - 1) * 2 = 0)))
        have hdet : w * 1 - t * (β₁ * t ^ 2 - 1) ≠ 0 := fun h0 ↦ pow_ne_zero 2 hw (by
          dsimp only [w, t1] at *; linear_combination t1 * h0 + t ^ 2 * hF2)
        let g := gl2Mk w t (β₁ * t ^ 2 - 1) 1 hdet; set β' := -(w ^ 3) / (t * t1 ^ 2)
        have hden : t * t1 ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 ht1)
        have hmul_den : t * (t + 1) ^ 2 * β' = -((2 * t + 1) ^ 3) := mul_div_cancel₀ _ hden
        have hcb : (mscPaperA10 β₁).changeBasis g = mscPaperA11 β' := by
          rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
            simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
              mkVec_fst, mkVec_snd, mscPaperA10_entries, mscPaperA11_entries, w] <;>
            [exact mul_left_cancel₀ hden (by linear_combination -(congrArg (· * t) hmul_den) +
               (t ^ 3 * (β₁ * t ^ 2 + β₁ * t + 4 * t + 3)) * hF2);
             exact mul_left_cancel₀ hden (by linear_combination -hmul_den +
               (-β₁ * t ^ 5 - β₁ * t ^ 4 + 7 * t ^ 3 + 10 * t ^ 2 + 5 * t + 1) * hF2);
             linear_combination t * hF2; linear_combination hF2;
             linear_combination t * hF2; linear_combination hF2; ring1; ring1]
        have he := ((mscPaperA10 β₁).changeBasisAlgEquiv g).trans (castAlgEquiv hcb)
        have h11 := (hasTrivAut_mscPaperA11_char3_iff h2 β').mp ((hasTrivAut_congr he).mp haut)
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr ⟨β', h11.1, h11.2.1, h11.2.2, ⟨he⟩⟩
    · set w := 2 * t + 1
      have hw : w ≠ 0 := fun hw0 ↦ by
        have ht1 : t = 1 := sub_eq_zero.mp (eq_zero_of_mul_right h2
          (by dsimp [w] at hw0; linear_combination hw0 - h3 : (t - 1) * 2 = 0))
        rw [ht1] at hF3
        exact hβ1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
          (by linear_combination hF3 - (β₁ - 1) * h3 : (β₁ - 1) ^ 2 = 0)))
      have heq : β₁ * (-(β₁ * t + 2)) ^ 3 = (β₁ * w) ^ 3 := by
        dsimp [w]; linear_combination -β₁ * (β₁ - 1) * hF3 -
          (3 * β₁ ^ 3 * t ^ 3 + 6 * β₁ ^ 3 * t ^ 2 + 2 * β₁ ^ 3 * t +
            4 * β₁ ^ 2 * t + β₁ ^ 2 + 2 * β₁) * h3
      have hden : -(β₁ * t + 2) ≠ 0 := fun hd0 ↦ by
        have heq0 := heq; rw [hd0, zero_pow (by norm_num), mul_zero] at heq0
        exact mul_ne_zero hβ0 hw (eq_zero_of_pow_eq_zero (n := 3) heq0.symm)
      refine (hno3 ⟨(β₁ * w) / (-(β₁ * t + 2)), ?_⟩).elim
      rw [sub_eq_zero, div_pow, eq_div_iff (pow_ne_zero 3 hden)]; exact heq

private lemma inThm7_6List_of_inThm7_3List_of_hasTrivAut {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {M : StructMatrix K} (hM : HasTrivAut K M.Alg) (h3 : InThm7_3List K M) :
    InThm7_6List K M := by
  rcases h3 with h1 | h2' | ⟨_, _, _, _, ⟨e⟩⟩ | h4 | h6 | ⟨_, _, _, ⟨e⟩⟩ | h8 <;>
    [exact Or.inl h1; exact Or.inr (Or.inl h2');
     exact absurd ((hasTrivAut_congr e).mp hM)
       (not_hasTrivAut_of_diag_flip h2 (by simp) (by simp) (by simp) (by simp));
     exact Or.inr (Or.inr (Or.inl h4)); exact Or.inr (Or.inr (Or.inr (Or.inl h6)));
     exact absurd ((hasTrivAut_congr e).mp hM)
       (not_hasTrivAut_of_diag_flip h2 (by simp) (by simp) (by simp) (by simp));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))]

private lemma exists_inThm7_6List_of_hasTrivAut {K : Type*} [Field K] (h3 : (3 : K) = 0)
    (M : StructMatrix K) (hM : HasTrivAut K M.Alg) : InThm7_6List K M := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3 h3
  by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨α₁, α₂, α₄, β₁, g, hg⟩ := exists_changeBasis_mscPaperA1 M hdet
    exact Or.inl ⟨α₁, α₂, α₄, β₁, ⟨(M.changeBasisAlgEquiv g).trans (castAlgEquiv hg)⟩⟩
  · push Not at hdet
    by_cases hrt : M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0
    · by_cases hlt : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0
      · rcases stratumIII_trichotomy hlt.1 hlt.2 hrt.1 hrt.2 with ⟨g, hg⟩ | ⟨β₁, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩
        · exfalso; let N := M.changeBasis g; have hα₄ : N.α₄ = 0 := hg
          have ht := (traces_eq_zero_iff_of_changeBasis M g).mpr ⟨hlt.1, hlt.2, hrt.1, hrt.2⟩
          have hNaut := (hasTrivAut_congr (M.changeBasisAlgEquiv g)).mp hM
          have hα₃ : N.α₃ = N.α₂ := by
            rw [leftTrace₂_def] at ht; rw [rightTrace₂_def] at ht
            linear_combination ht.2.1 - ht.2.2.2
          have hβ₄ : N.β₄ = -N.α₂ := by rw [rightTrace₂_def] at ht; linear_combination ht.2.2.2
          by_cases hα₂ : N.α₂ = 0
          · rw [hα₂] at hα₃ hβ₄; rw [neg_zero] at hβ₄
            exact not_hasTrivAut_stratumII_alpha4_zero h2 hα₂ hα₃ hα₄ hβ₄ hNaut
          · let g1 := gl2Lower (-N.α₁ * (2 * N.α₂)⁻¹) N.α₂⁻¹ (inv_ne_zero hα₂)
            have ht1 := (traces_eq_zero_iff_of_changeBasis N g1).mpr ht
            have hN1 : N.changeBasis g1 = mscPaperA12 (N.changeBasis g1).β₁ :=
              eq_of_traces_zero (by rw [ht1.1, leftTrace₁_def]; simp) ht1.2.1
                (by rw [ht1.2.2.1, rightTrace₁_def]; simp) ht1.2.2.2
                (by rw [gl2Lower_α₁, hα₃, hα₄]
                    simp only [add_zero, mul_zero, mscPaperA12_entries]
                    field_simp [h2, hα₂]; ring)
                (by rw [gl2Lower_α₂, hα₄]; simp [inv_mul_cancel₀ hα₂])
                (by rw [gl2Lower_α₄, hα₄]; simp) (by simp)
            exact not_hasTrivAut_of_upper_flip h2 (M := mscPaperA12 _) (by simp) (by simp)
              (by simp) (by simp) ((hasTrivAut_congr_struct g1 hN1).mp hNaut)
        · have h11 := (hasTrivAut_mscPaperA11_char3_iff h2 β₁).mp ((hasTrivAut_congr e).mp hM)
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr ⟨β₁, h11.1, h11.2.1, h11.2.2, ⟨e⟩⟩
        · exact inThm7_6List_of_algEquiv e (a10_char3_to_list h3 β₁ ((hasTrivAut_congr e).mp hM))
      · obtain ⟨g, hl1, hl2, hr1, hr2⟩ := normalize_stratumIIb hrt.1 hrt.2 (not_and_or.mp hlt)
        exact inThm7_6List_of_algEquiv (M.changeBasisAlgEquiv g)
          (inThm7_6List_of_inThm7_3List_of_hasTrivAut h2
            ((hasTrivAut_congr (M.changeBasisAlgEquiv g)).mp hM)
            (stratumII_norm_to_list_char3 h2 hl2 hr2 (Or.inr ⟨hl1, hr1⟩)
              (Or.inr ((hasTrivAut_congr (M.changeBasisAlgEquiv g)).mp hM))))
    · obtain ⟨g, hr1, hr2, hl2⟩ := normalize_stratumIIa hdet (not_and_or.mp hrt)
      exact inThm7_6List_of_algEquiv (M.changeBasisAlgEquiv g)
        (inThm7_6List_of_inThm7_3List_of_hasTrivAut h2
          ((hasTrivAut_congr (M.changeBasisAlgEquiv g)).mp hM)
          (stratumII_norm_to_list_char3 h2 hl2 hr2 (Or.inl hr1)
            (Or.inr ((hasTrivAut_congr (M.changeBasisAlgEquiv g)).mp hM))))

/-- **Theorem 7.3 (`Char = 3`)**: over any field `K` with `(3 : K) = 0`, `M.Alg` has only trivial
derivations iff `InThm7_3List K M`. -/
theorem thm_7_3_iff {K : Type*} [Field K] (h3 : (3 : K) = 0) (M : StructMatrix K) :
    HasTrivDer K M.Alg ↔ InThm7_3List K M := by
  have h2 := two_ne_zero_of_char3 h3
  refine ⟨exists_inThm7_3List_of_hasTrivDer h3 M, ?_⟩
  rintro (⟨α₁, α₂, α₄, β₁, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ |
      ⟨β₁, β₂, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩) <;>
    refine (hasTrivDer_congr e).mpr ?_
  · exact mscPaperA1_hasTrivDer' α₁ α₂ α₄ β₁
  · exact (hasTrivDer_mscPaperA2_char3_iff h2 α₁ α₄ β₂).mpr h4
  · exact (hasTrivDer_mscPaperA3_char3_iff h2 α₁ α₄ β₂).mpr h4
  · exact hasTrivDer_mscPaperA4_char3 h2 β₁ β₂
  · exact (hasTrivDer_mscPaperA6_char3_iff h2 α₁ α₄).mpr h4
  · exact (hasTrivDer_mscPaperA7_char3_iff h2 α₁ α₄).mpr h4
  · exact hasTrivDer_mscPaperA8_char3 h2 β₁

/-- Case-2 refutation of `"only one"` in Theorem 7.3 (`main.tex` L377–416) over
`𝔽₉ := AdjoinRoot (X² + 1 : (ZMod 3)[X])`: `A₃,₃(0, 1, 0) ≅ A₃,₃(0, 2, 0)`. -/
theorem thm_7_3_uniqueness_refuted :
    ∃ (K : Type) (_ : Field K), CharP K 3 ∧
      ∃ (α₁ α₄₁ α₄₂ β₂ : K), α₄₁ ≠ 0 ∧ α₄₂ ≠ 0 ∧ α₄₁ ≠ α₄₂ ∧
        HasTrivDer K (mscPaperA3 α₁ α₄₁ β₂).Alg ∧ HasTrivDer K (mscPaperA3 α₁ α₄₂ β₂).Alg ∧
        Nonempty ((mscPaperA3 α₁ α₄₁ β₂).Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄₂ β₂).Alg) := by
  let p : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 1
  have hirr : Irreducible p := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by
      have hd : p.natDegree = 2 := by
        dsimp [p]; rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_pow_add_C
      rw [hd]; decide)
    (fun x hx ↦ by
      simp only [p, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hx
      fin_cases x <;> revert hx <;> decide)
  have : Fact (Irreducible p) := ⟨hirr⟩
  let K := AdjoinRoot p
  have hchar : CharP K 3 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 3) K) 3 (by decide)
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3 h3
  let i : K := AdjoinRoot.root p
  have hi2 : i ^ 2 = 2 := by
    have h0 := AdjoinRoot.eval₂_root p
    simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h0
    linear_combination h0 - h3
  have hi0 : i ≠ 0 := fun h0 ↦ h2 (by rw [h0] at hi2; linear_combination -hi2)
  have hcb : (mscPaperA3 (0 : K) 1 0).changeBasis (gl2Mk 1 0 0 i (by simpa using hi0)) =
      mscPaperA3 (0 : K) 2 0 := by
    rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
      simp [mscPaperA3_entries, ← sq, hi2]
  exact ⟨K, inferInstance, hchar, 0, 1, 2, 0, one_ne_zero, h2,
    fun h ↦ one_ne_zero (by linear_combination -h),
    (hasTrivDer_mscPaperA3_char3_iff h2 0 1 0).mpr one_ne_zero,
    (hasTrivDer_mscPaperA3_char3_iff h2 0 2 0).mpr h2,
    ⟨((mscPaperA3 (0 : K) 1 0).changeBasisAlgEquiv _).trans (castAlgEquiv hcb)⟩⟩

/-- **Theorem 7.6 (`Char = 3`)**: over any field `K` with `(3 : K) = 0`, `M.Alg` has only trivial
automorphisms iff `InThm7_6List K M`. -/
theorem thm_7_6_iff {K : Type*} [Field K] (h3 : (3 : K) = 0) (M : StructMatrix K) :
    HasTrivAut K M.Alg ↔ InThm7_6List K M := by
  have h2 := two_ne_zero_of_char3 h3
  refine ⟨exists_inThm7_6List_of_hasTrivAut h3 M, ?_⟩
  rintro (⟨α₁, α₂, α₄, β₁, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨β₁, β₂, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ |
      ⟨β₁, ⟨e⟩⟩ | ⟨β₁, hno, _, ⟨e⟩⟩ | ⟨β₁, hno, h0, hc, ⟨e⟩⟩) <;>
    refine (hasTrivAut_congr e).mpr ?_
  · exact mscPaperA1_hasTrivAut' α₁ α₂ α₄ β₁
  · exact (hasTrivAut_mscPaperA2_char3_iff h2 α₁ α₄ β₂).mpr h4
  · exact hasTrivAut_upper_of_alpha1_zero h2 upper_rt (by simp) (by simp) (by simp) (by simp)
  · exact (hasTrivAut_mscPaperA6_char3_iff h2 α₁ α₄).mpr h4
  · exact hasTrivAut_upper_of_alpha1_zero h2 upper_lt (by simp) (by simp) (by simp) (by simp)
  · exact (hasTrivAut_mscPaperA10_char3_iff h3 β₁).mpr fun ⟨t, ht⟩ ↦ hno ⟨t, by simp [ht]⟩
  · exact (hasTrivAut_mscPaperA11_char3_iff h2 β₁).mpr ⟨hno, h0, hc⟩

/-- Case-2 refutation of `"only one"` in Theorem 7.6 (`main.tex` L527–569) over
`RatFunc (ZMod 3)`: `A₁₀,₃(X) ≅ A₁₀,₃(X²)`. -/
theorem thm_7_6_uniqueness_refuted :
    CharP (RatFunc (ZMod 3)) 3 ∧
      ∃ (β₁₁ β₁₂ : RatFunc (ZMod 3)),
        (¬ ∃ t : RatFunc (ZMod 3), β₁₁ - t ^ 3 = 0) ∧ β₁₁ ≠ 0 ∧
        (¬ ∃ t : RatFunc (ZMod 3), β₁₂ - t ^ 3 = 0) ∧ β₁₂ ≠ 0 ∧
        (∀ d : RatFunc (ZMod 3), d ^ 3 = 1 → d = 1) ∧ β₁₁ ≠ β₁₂ ∧
        HasTrivAut (RatFunc (ZMod 3)) (mscPaperA11 β₁₁).Alg ∧
        HasTrivAut (RatFunc (ZMod 3)) (mscPaperA11 β₁₂).Alg ∧
        Nonempty ((mscPaperA11 β₁₁).Alg ≃ₙₐ[RatFunc (ZMod 3)] (mscPaperA11 β₁₂).Alg) := by
  have h3r : (3 : RatFunc (ZMod 3)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 3) (RatFunc (ZMod 3))) (by decide : (3 : ZMod 3) = 0)
  have h2r : (2 : RatFunc (ZMod 3)) = 0 → False := two_ne_zero_of_char3 h3r
  have hX0 : (RatFunc.X : RatFunc (ZMod 3)) ≠ 0 := fun h0 ↦ by
    have hp : (Polynomial.X : Polynomial (ZMod 3)) = 0 :=
      RatFunc.algebraMap_injective _ (by simpa [RatFunc.algebraMap_X] using h0)
    simpa using congrArg (fun p : Polynomial (ZMod 3) ↦ p.coeff 1) hp
  have hX1 : ¬ ∃ t : RatFunc (ZMod 3), RatFunc.X - t ^ 3 = 0 := fun ⟨t, ht⟩ ↦
    ratFunc_X_pow_ne_pow (K := ZMod 3) (by decide : 3 ≠ 0) (by decide : ¬ 3 ∣ 1) t
      (by simpa using (sub_eq_zero.mp ht))
  have hX2 : ¬ ∃ t : RatFunc (ZMod 3), RatFunc.X ^ 2 - t ^ 3 = 0 := fun ⟨t, ht⟩ ↦
    ratFunc_X_pow_ne_pow (K := ZMod 3) (by decide : 3 ≠ 0) (by decide : ¬ 3 ∣ 2) t
      (sub_eq_zero.mp ht)
  have hXX2 : (RatFunc.X : RatFunc (ZMod 3)) ≠ RatFunc.X ^ 2 := fun h0 ↦ by
    have hp : (Polynomial.X : Polynomial (ZMod 3)) = Polynomial.X ^ 2 :=
      RatFunc.algebraMap_injective _ (by simpa [RatFunc.algebraMap_X] using h0)
    have hc := congrArg (fun p : Polynomial (ZMod 3) ↦ p.coeff 2) hp
    simp [Polynomial.coeff_X] at hc
  have hcube : ∀ d : RatFunc (ZMod 3), d ^ 3 = 1 → d = 1 := fun d hd ↦ sub_eq_zero.mp
    (eq_zero_of_pow_eq_zero (n := 3)
      (by linear_combination hd - (d ^ 2 - d) * h3r : (d - 1) ^ 3 = 0))
  have hcb : (mscPaperA11 (RatFunc.X : RatFunc (ZMod 3))).changeBasis
      (gl2Mk 0 1 RatFunc.X 0 (by simpa using neg_ne_zero.mpr hX0)) =
      mscPaperA11 (RatFunc.X ^ 2 : RatFunc (ZMod 3)) := by
    rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
      simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd,
        mscPaperA11_entries] <;> ring
  exact ⟨inferInstance, RatFunc.X, RatFunc.X ^ 2, hX1, hX0, hX2, pow_ne_zero 2 hX0, hcube, hXX2,
    (hasTrivAut_mscPaperA11_char3_iff h2r _).mpr ⟨hX1, hX0, hcube⟩,
    (hasTrivAut_mscPaperA11_char3_iff h2r _).mpr ⟨hX2, pow_ne_zero 2 hX0, hcube⟩,
    ⟨((mscPaperA11 (RatFunc.X : RatFunc (ZMod 3))).changeBasisAlgEquiv _).trans
      (castAlgEquiv hcb)⟩⟩

/-- Case-2 refutation of Theorem 7.9 (`main.tex` L688–748, `Char = 3`) over `ZMod 3`. -/
theorem thm_7_9_refuted :
    CharP (ZMod 3) 3 ∧
      (InThm7_9List (ZMod 3) (mscPaperA12Char3 (ZMod 3)) ∧
        ¬ NonAssocAlgebra.IsSimple (ZMod 3) (mscPaperA12Char3 (ZMod 3)).Alg) ∧
      (InThm7_9List (ZMod 3) (mscPaperA2 (0 : ZMod 3) 1 1) ∧
        ¬ NonAssocAlgebra.IsSimple (ZMod 3) (mscPaperA2 (0 : ZMod 3) 1 1).Alg) ∧
      (InThm7_9List (ZMod 3) (mscPaperA7 (0 : ZMod 3) 0) ∧
        ¬ NonAssocAlgebra.IsSimple (ZMod 3) (mscPaperA7 (0 : ZMod 3) 0).Alg) :=
  ⟨inferInstance,
    ⟨Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr ⟨NonUnitalAlgEquiv.refl _ _⟩,
      not_isSimple_of_spanE2 (by simp) (by simp) (by simp)⟩,
    ⟨Or.inr <| Or.inl ⟨0, 1, 1, one_ne_zero, ⟨NonUnitalAlgEquiv.refl _ _⟩⟩,
      not_isSimple_of_spanVec (-1 : ZMod 3) (by
        simp [evalLeftQuad1_def, evalLeftQuad2_def, evalRightQuad1_def, evalRightQuad2_def])⟩,
    ⟨Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨0, 0, ⟨NonUnitalAlgEquiv.refl _ _⟩⟩,
      not_isSimple_of_spanE2 (by simp) (by simp) (by simp)⟩⟩

/-- **Theorem 7.11, Part 4 (`Char = 3`)**: over any field `K` with `(3 : K) = 0`, `M.Alg` has
only trivial derivations and at least one nontrivial automorphism iff
`InThm7_11Char3DerDiffAutList K M`. -/
theorem thm_7_11_char3_der_diff_aut_iff {K : Type*} [Field K] (h3 : (3 : K) = 0)
    (M : StructMatrix K) :
    HasTrivDer K M.Alg ∧ ¬ HasTrivAut K M.Alg ↔ InThm7_11Char3DerDiffAutList K M := by
  have h2 := two_ne_zero_of_char3 h3
  constructor
  · rintro ⟨hd, ha⟩; rw [thm_7_3_iff h3] at hd
    rcases hd with ⟨α₁, α₂, α₄, β₁, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ |
        ⟨β₁, β₂, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩
    · exact absurd ((hasTrivAut_congr e).mpr (mscPaperA1_hasTrivAut' α₁ α₂ α₄ β₁)) ha
    · exact absurd ((hasTrivAut_congr e).mpr
        ((hasTrivAut_mscPaperA2_char3_iff h2 α₁ α₄ β₂).mpr h4)) ha
    · exact Or.inl ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩
    · exact absurd ((hasTrivAut_congr e).mpr (hasTrivAut_upper_of_alpha1_zero h2 upper_rt
        (by simp) (by simp) (by simp) (by simp))) ha
    · exact absurd ((hasTrivAut_congr e).mpr
        ((hasTrivAut_mscPaperA6_char3_iff h2 α₁ α₄).mpr h4)) ha
    · exact Or.inr ⟨α₁, α₄, h4, ⟨e⟩⟩
    · exact absurd ((hasTrivAut_congr e).mpr (hasTrivAut_upper_of_alpha1_zero h2 upper_lt
        (by simp) (by simp) (by simp) (by simp))) ha
  · rintro (⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩)
    · exact ⟨(hasTrivDer_congr e).mpr ((hasTrivDer_mscPaperA3_char3_iff h2 α₁ α₄ β₂).mpr h4),
        fun ha ↦ not_hasTrivAut_of_diag_flip h2 (M := mscPaperA3 α₁ α₄ β₂)
          (by simp) (by simp) (by simp) (by simp) ((hasTrivAut_congr e).mp ha)⟩
    · exact ⟨(hasTrivDer_congr e).mpr ((hasTrivDer_mscPaperA7_char3_iff h2 α₁ α₄).mpr h4),
        fun ha ↦ not_hasTrivAut_of_diag_flip h2 (M := mscPaperA7 α₁ α₄)
          (by simp) (by simp) (by simp) (by simp) ((hasTrivAut_congr e).mp ha)⟩

/-- **Theorem 7.11, Part 5 (`Char = 3`)**: over any field `K` with `(3 : K) = 0`, `M.Alg` has
only trivial automorphisms and at least one nontrivial derivation iff
`InThm7_11Char3AutDiffDerList K M`. -/
theorem thm_7_11_char3_aut_diff_der_iff {K : Type*} [Field K] (h3 : (3 : K) = 0)
    (M : StructMatrix K) :
    HasTrivAut K M.Alg ∧ ¬ HasTrivDer K M.Alg ↔ InThm7_11Char3AutDiffDerList K M := by
  have h2 := two_ne_zero_of_char3 h3
  constructor
  · rintro ⟨ha, hd⟩; rw [thm_7_6_iff h3] at ha
    rcases ha with ⟨α₁, α₂, α₄, β₁, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨β₁, β₂, ⟨e⟩⟩ |
        ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩ | h9 | h10
    · exact absurd ((hasTrivDer_congr e).mpr (mscPaperA1_hasTrivDer' α₁ α₂ α₄ β₁)) hd
    · exact absurd ((hasTrivDer_congr e).mpr
        ((hasTrivDer_mscPaperA2_char3_iff h2 α₁ α₄ β₂).mpr h4)) hd
    · exact absurd ((hasTrivDer_congr e).mpr (hasTrivDer_mscPaperA4_char3 h2 β₁ β₂)) hd
    · exact absurd ((hasTrivDer_congr e).mpr
        ((hasTrivDer_mscPaperA6_char3_iff h2 α₁ α₄).mpr h4)) hd
    · exact absurd ((hasTrivDer_congr e).mpr (hasTrivDer_mscPaperA8_char3 h2 β₁)) hd
    · exact Or.inl h9
    · exact Or.inr h10
  · rintro (⟨β₁, hno, _, ⟨e⟩⟩ | ⟨β₁, hno, h0, hc, ⟨e⟩⟩)
    · refine ⟨(hasTrivAut_congr e).mpr ((hasTrivAut_mscPaperA10_char3_iff h3 β₁).mpr fun ⟨t, ht⟩ ↦
          hno ⟨t, by simp [ht]⟩), fun hd ↦ ?_⟩
      exact not_hasTrivDer_stratumIII_char3 h3 (by simp [leftTrace₁_def]) (by simp [leftTrace₂_def])
        (by simp [rightTrace₁_def]) (by simp [rightTrace₂_def]) ((hasTrivDer_congr e).mp hd)
    · refine ⟨(hasTrivAut_congr e).mpr ((hasTrivAut_mscPaperA11_char3_iff h2 β₁).mpr ⟨hno, h0, hc⟩),
        fun hd ↦ ?_⟩
      exact not_hasTrivDer_stratumIII_char3 h3 (by simp [leftTrace₁_def]) (by simp [leftTrace₂_def])
        (by simp [rightTrace₁_def]) (by simp [rightTrace₂_def]) ((hasTrivDer_congr e).mp hd)

end CharacteristicThree

end Papers.arxiv_2403_15104
