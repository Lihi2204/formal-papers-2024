module

public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Nth
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2410_02032.ComplexityTech

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Triangle Partition (TRIP) Maps, $S$-adic Words, and Abelianizations

Foundational definitions and propositions for $\mathbb{R}^3$ and $\mathbb{R}^2$ Triangle Partition
(TRIP) maps and their $S$-adic sequences (Garrity–Osterman, `arXiv:2410.02032`, Sections 2–4),
formalized in Lean under standard Lean axioms.

## Main declarations
- **Alphabet & $S_3$**: `letter1`–`letter3`, `Word3`, `InfWord3`, `permE`–`perm132`, `permMatrix`.
- **TRIP & Gauss maps**: `fareyMatrix0`–`tripMap`, `IsFareySeq`–`tripGaussMap`,
  `fareyMatrixR2_0`–`tripMapR2`.
- **Substitutions & primitivity**: `Substitution`–`IsSinglyGenerated`,
  `abelianizationWord`–`tripGaussSubst`, `IsPrimitiveCodingSeq`–`wordFactorsSet`,
  `codingLanguage`, `tendsto_freq_of_iInter_tripCylinderTriangle_eq_singleton`,
  `wordFactorsSet_subset_codingLanguageSet`, `wordFactorsSet_eq_codingLanguageSet_of_primitive`.

## Formalization notes
- Sections 2.1–2.2 print `F_1(\sigma, \tau_0, \tau_1) = \sigma F_1 \tau_0` with `\tau_0` for
  `\tau_1`; `tripMatrix1` and `tripMatrixR2` use `\tau_1`. -/

@[expose] public section

namespace Papers.arxiv_2410_02032

open scoped Matrix

/-! ### 1. Alphabet and Symmetric Group `S_3` -/

/-- First letter of `{1, 2, 3}` (0-indexed as `0 : Fin 3`). -/
def letter1 : Fin 3 := 0
@[simp, grind =] theorem letter1_def : letter1 = 0 := rfl
/-- Second letter of `{1, 2, 3}` (0-indexed as `1 : Fin 3`). -/
def letter2 : Fin 3 := 1
@[simp, grind =] theorem letter2_def : letter2 = 1 := rfl
/-- Third letter of `{1, 2, 3}` (0-indexed as `2 : Fin 3`). -/
def letter3 : Fin 3 := 2
@[simp, grind =] theorem letter3_def : letter3 = 2 := rfl
/-- Finite words over `Fin 3`. -/
abbrev Word3 := List (Fin 3)
theorem word3_def : Word3 = List (Fin 3) := rfl
/-- Infinite words over `Fin 3`. -/
abbrev InfWord3 := ℕ → Fin 3
theorem infWord3_def : InfWord3 = (ℕ → Fin 3) := rfl
/-- Identity permutation `e` in `S_3`. -/
def permE : Equiv.Perm (Fin 3) := 1
@[simp, grind =] theorem permE_def : permE = 1 := rfl
/-- Transposition `(12)` swapping `0` and `1` in `Fin 3`. -/
def perm12 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
@[simp, grind =] theorem perm12_def : perm12 = Equiv.swap 0 1 := rfl
/-- Transposition `(13)` swapping `0` and `2` in `Fin 3`. -/
def perm13 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
@[simp, grind =] theorem perm13_def : perm13 = Equiv.swap 0 2 := rfl
/-- Transposition `(23)` swapping `1` and `2` in `Fin 3`. -/
def perm23 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
@[simp, grind =] theorem perm23_def : perm23 = Equiv.swap 1 2 := rfl
/-- 3-cycle `(123)` sending `0 ↦ 1 ↦ 2 ↦ 0` in `Fin 3`. -/
def perm123 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
@[simp, grind =] theorem perm123_def : perm123 = Equiv.swap 0 1 * Equiv.swap 1 2 := rfl
/-- 3-cycle `(132)` sending `0 ↦ 2 ↦ 1 ↦ 0` in `Fin 3`. -/
def perm132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
@[simp, grind =] theorem perm132_def : perm132 = Equiv.swap 1 2 * Equiv.swap 0 1 := rfl
/-- Permutation matrix of `σ : Equiv.Perm (Fin 3)`, sending `e_j` to `e_{σ j}`. -/
def permMatrix (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0
theorem permMatrix_def (σ : Equiv.Perm (Fin 3)) :
    permMatrix σ = Matrix.of fun i j ↦ if σ j = i then 1 else 0 := rfl
@[simp, grind =] theorem permMatrix_apply (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    permMatrix σ i j = if σ j = i then 1 else 0 := rfl
/-- The permutation matrix of the identity permutation is `1`. -/
theorem permMatrix_one : permMatrix 1 = 1 := by
  ext i j; simp [permMatrix_apply, Matrix.one_apply, eq_comm]
/-- Permutation matrices multiply compatibly with permutation composition. -/
theorem permMatrix_mul (σ τ : Equiv.Perm (Fin 3)) :
    permMatrix (σ * τ) = permMatrix σ * permMatrix τ := by
  ext i k; rw [Matrix.mul_apply, permMatrix_apply]
  have hsum : ∑ j, permMatrix σ i j * permMatrix τ j k =
      ∑ j, if τ k = j then (if σ j = i then 1 else 0) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases h1 : τ k = j <;> by_cases h2 : σ j = i <;> simp [h1, h2]
  rw [hsum, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte, Equiv.Perm.mul_apply]
  rfl
/-- The permutation matrix of `σ⁻¹` is `(permMatrix σ)⁻¹`. -/
theorem permMatrix_inv (σ : Equiv.Perm (Fin 3)) : permMatrix σ⁻¹ = (permMatrix σ)⁻¹ := by
  symm; exact Matrix.inv_eq_right_inv (by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one])
private lemma permMatrix_nonneg (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    0 ≤ permMatrix σ i j := by rw [permMatrix_apply]; split_ifs <;> norm_num
@[simp] theorem permMatrix_mulVec (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (i : Fin 3) :
    (permMatrix σ *ᵥ x) i = x (σ⁻¹ i) := by
  rw [Matrix.mulVec_apply, dotProduct]; simp only [Matrix.row_apply]
  have hsum : ∑ j, permMatrix σ i j * x j = ∑ j, if σ⁻¹ i = j then x j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : σ⁻¹ i = j
      · subst h; simp
      · have hne : σ j ≠ i := fun hσ ↦ h (σ.symm_apply_eq.mpr hσ.symm)
        have hne' : Equiv.symm σ i ≠ j := h
        simp [hne, hne']
  rw [hsum, Finset.sum_ite_eq]; simp

/-! ### 2. Farey Matrices, Cones, and `ℝ³` TRIP Maps -/

/-- First fundamental Farey matrix `F₀` for `ℝ³` TRIP maps. -/
def fareyMatrix0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i, j with | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0
theorem fareyMatrix0_def : fareyMatrix0 = Matrix.of fun i j ↦
    match i, j with | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0 := rfl
@[simp, grind =] theorem fareyMatrix0_apply (i j : Fin 3) : fareyMatrix0 i j =
    match i, j with | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0 := rfl
/-- Second fundamental Farey matrix `F₁` for `ℝ³` TRIP maps. -/
def fareyMatrix1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i, j with | 0, 0 => 1 | 0, 2 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0
theorem fareyMatrix1_def : fareyMatrix1 = Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 2 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := rfl
@[simp, grind =] theorem fareyMatrix1_apply (i j : Fin 3) : fareyMatrix1 i j =
    match i, j with | 0, 0 => 1 | 0, 2 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := rfl
private abbrev fareyMatrix0Inv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i, j with | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => 1 | 2, 0 => 1 | _, _ => 0
private abbrev fareyMatrix1Inv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i, j with | 0, 0 => 1 | 0, 2 => -1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0
private lemma fareyMatrix0_mul_inv : fareyMatrix0 * fareyMatrix0Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
private lemma fareyMatrix0_inv_mul : fareyMatrix0Inv * fareyMatrix0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
private lemma fareyMatrix1_mul_inv : fareyMatrix1 * fareyMatrix1Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
private lemma fareyMatrix1_inv_mul : fareyMatrix1Inv * fareyMatrix1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
/-- First TRIP matrix `F₀(σ, τ₀, τ₁) = σ F₀ τ₀`. -/
def tripMatrix0 (σ τ₀ _τ₁ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  permMatrix σ * fareyMatrix0 * permMatrix τ₀
theorem tripMatrix0_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripMatrix0 σ τ₀ τ₁ = permMatrix σ * fareyMatrix0 * permMatrix τ₀ := rfl
@[simp, grind =] theorem tripMatrix0_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    tripMatrix0 σ τ₀ τ₁ i j = (permMatrix σ * fareyMatrix0 * permMatrix τ₀) i j := rfl
/-- Second TRIP matrix `F₁(σ, τ₀, τ₁) = σ F₁ τ₁`. -/
def tripMatrix1 (σ _τ₀ τ₁ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  permMatrix σ * fareyMatrix1 * permMatrix τ₁
theorem tripMatrix1_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripMatrix1 σ τ₀ τ₁ = permMatrix σ * fareyMatrix1 * permMatrix τ₁ := rfl
@[simp, grind =] theorem tripMatrix1_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    tripMatrix1 σ τ₀ τ₁ i j = (permMatrix σ * fareyMatrix1 * permMatrix τ₁) i j := rfl
/-- Indexed family `F_i(σ, τ₀, τ₁)` for `i : Fin 2`. -/
def tripMatrix (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 0 then tripMatrix0 σ τ₀ τ₁ else tripMatrix1 σ τ₀ τ₁
theorem tripMatrix_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    tripMatrix σ τ₀ τ₁ i = if i = 0 then tripMatrix0 σ τ₀ τ₁ else tripMatrix1 σ τ₀ τ₁ := rfl
@[simp, grind =] theorem tripMatrix_zero (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripMatrix σ τ₀ τ₁ 0 = tripMatrix0 σ τ₀ τ₁ := rfl
@[simp, grind =] theorem tripMatrix_one (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripMatrix σ τ₀ τ₁ 1 = tripMatrix1 σ τ₀ τ₁ := rfl
private lemma matrix_mul_nonneg {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin k) ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (i : Fin m) (j : Fin k) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA i r) (hB r j)
private lemma tripMatrix_nonneg (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (b : Fin 2) (i j : Fin 3) :
    0 ≤ tripMatrix σ τ₀ τ₁ b i j := by
  fin_cases b <;> exact matrix_mul_nonneg (matrix_mul_nonneg (permMatrix_nonneg σ)
    fun r s ↦ by fin_cases r <;> fin_cases s <;> simp) (permMatrix_nonneg _) i j
private lemma perm_mul_has_inv (σ τ : Equiv.Perm (Fin 3)) {F F_inv : Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : F * F_inv = 1) (h2 : F_inv * F = 1) : ∃ M_inv, (permMatrix σ * F * permMatrix τ) *
    M_inv = 1 ∧ M_inv * (permMatrix σ * F * permMatrix τ) = 1 := by
  refine ⟨permMatrix τ⁻¹ * F_inv * permMatrix σ⁻¹, ?_, ?_⟩ <;> simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc (permMatrix τ), ← permMatrix_mul, mul_inv_cancel, permMatrix_one,
      Matrix.one_mul, ← Matrix.mul_assoc F, h1, Matrix.one_mul, ← permMatrix_mul, mul_inv_cancel,
      permMatrix_one]
  · rw [← Matrix.mul_assoc (permMatrix σ⁻¹), ← permMatrix_mul, inv_mul_cancel, permMatrix_one,
      Matrix.one_mul, ← Matrix.mul_assoc F_inv, h2, Matrix.one_mul, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]
/-- Positive cone spanned by the columns of a `3 × 3` matrix `M`. -/
def coneOfMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ a : Fin 3 → ℝ, (∀ j, 0 ≤ a j) ∧ x = M *ᵥ a}
theorem coneOfMatrix_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    coneOfMatrix M = {x | ∃ a : Fin 3 → ℝ, (∀ j, 0 ≤ a j) ∧ x = M *ᵥ a} := rfl
@[simp, grind =] theorem mem_coneOfMatrix_iff (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    x ∈ coneOfMatrix M ↔ ∃ a : Fin 3 → ℝ, (∀ j, 0 ≤ a j) ∧ x = M *ᵥ a := Iff.rfl
/-- Standard projective triangle `△ = {(x, y, z) ∈ ℝ³ : x, y, z ≥ 0, x + y + z = 1}`. -/
def projectiveTriangle : Set (Fin 3 → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}
theorem projectiveTriangle_def : projectiveTriangle = {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} := rfl
@[simp, grind =] theorem mem_projectiveTriangle_iff (x : Fin 3 → ℝ) :
    x ∈ projectiveTriangle ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 := Iff.rfl
/-- First TRIP subcone `C₀(σ, τ₀, τ₁)`. -/
def tripCone0 (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) : Set (Fin 3 → ℝ) := coneOfMatrix (tripMatrix0 σ τ₀ τ₁)
theorem tripCone0_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripCone0 σ τ₀ τ₁ = coneOfMatrix (tripMatrix0 σ τ₀ τ₁) := rfl
@[simp, grind =] theorem mem_tripCone0_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ tripCone0 σ τ₀ τ₁ ↔ x ∈ coneOfMatrix (tripMatrix0 σ τ₀ τ₁) := Iff.rfl
/-- Second TRIP subcone `C₁(σ, τ₀, τ₁)`. -/
def tripCone1 (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) : Set (Fin 3 → ℝ) := coneOfMatrix (tripMatrix1 σ τ₀ τ₁)
theorem tripCone1_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripCone1 σ τ₀ τ₁ = coneOfMatrix (tripMatrix1 σ τ₀ τ₁) := rfl
@[simp, grind =] theorem mem_tripCone1_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ tripCone1 σ τ₀ τ₁ ↔ x ∈ coneOfMatrix (tripMatrix1 σ τ₀ τ₁) := Iff.rfl
/-- Cylinder matrix `F_{i₀}(σ, τ₀, τ₁) ⋯ F_{i_{m-1}}(σ, τ₀, τ₁)` associated to `w`. -/
def tripCylinderMatrix (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (w : List (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ := (w.map (tripMatrix σ τ₀ τ₁)).prod
theorem tripCylinderMatrix_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (w : List (Fin 2)) :
    tripCylinderMatrix σ τ₀ τ₁ w = (w.map (tripMatrix σ τ₀ τ₁)).prod := rfl
@[simp, grind =] theorem tripCylinderMatrix_nil (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripCylinderMatrix σ τ₀ τ₁ [] = 1 := rfl
@[simp, grind =] theorem tripCylinderMatrix_append (σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    (v w : List (Fin 2)) : tripCylinderMatrix σ τ₀ τ₁ (v ++ w) =
      tripCylinderMatrix σ τ₀ τ₁ v * tripCylinderMatrix σ τ₀ τ₁ w := by
  rw [tripCylinderMatrix_def, List.map_append, List.prod_append, ← tripCylinderMatrix_def,
    ← tripCylinderMatrix_def]
/-- Cylinder cone `C_{i₀ ⋯ i_{m-1}}(σ, τ₀, τ₁)` associated to `w : List (Fin 2)`. -/
def tripCylinderCone (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (w : List (Fin 2)) : Set (Fin 3 → ℝ) :=
  coneOfMatrix (tripCylinderMatrix σ τ₀ τ₁ w)
theorem tripCylinderCone_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (w : List (Fin 2)) :
    tripCylinderCone σ τ₀ τ₁ w = coneOfMatrix (tripCylinderMatrix σ τ₀ τ₁ w) := rfl
@[simp, grind =] theorem mem_tripCylinderCone_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    (w : List (Fin 2)) (x : Fin 3 → ℝ) :
    x ∈ tripCylinderCone σ τ₀ τ₁ w ↔ x ∈ coneOfMatrix (tripCylinderMatrix σ τ₀ τ₁ w) := Iff.rfl
/-- First TRIP subtriangle `△₀(σ, τ₀, τ₁) = C₀(σ, τ₀, τ₁) ∩ △`. -/
def tripSubtriangle0 (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) : Set (Fin 3 → ℝ) :=
  tripCone0 σ τ₀ τ₁ ∩ projectiveTriangle
theorem tripSubtriangle0_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubtriangle0 σ τ₀ τ₁ = tripCone0 σ τ₀ τ₁ ∩ projectiveTriangle := rfl
@[simp, grind =] theorem mem_tripSubtriangle0_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ tripSubtriangle0 σ τ₀ τ₁ ↔ x ∈ tripCone0 σ τ₀ τ₁ ∧ x ∈ projectiveTriangle := Iff.rfl
/-- Second TRIP subtriangle `△₁(σ, τ₀, τ₁) = C₁(σ, τ₀, τ₁) ∩ △`. -/
def tripSubtriangle1 (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) : Set (Fin 3 → ℝ) :=
  tripCone1 σ τ₀ τ₁ ∩ projectiveTriangle
theorem tripSubtriangle1_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubtriangle1 σ τ₀ τ₁ = tripCone1 σ τ₀ τ₁ ∩ projectiveTriangle := rfl
@[simp, grind =] theorem mem_tripSubtriangle1_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ tripSubtriangle1 σ τ₀ τ₁ ↔ x ∈ tripCone1 σ τ₀ τ₁ ∧ x ∈ projectiveTriangle := Iff.rfl
/-- Cylinder triangle `△_{i₀ ⋯ i_{m-1}}(σ, τ₀, τ₁) = C_{i₀ ⋯ i_{m-1}}(σ, τ₀, τ₁) ∩ △`. -/
def tripCylinderTriangle (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (w : List (Fin 2)) : Set (Fin 3 → ℝ) :=
  tripCylinderCone σ τ₀ τ₁ w ∩ projectiveTriangle
theorem tripCylinderTriangle_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (w : List (Fin 2)) :
    tripCylinderTriangle σ τ₀ τ₁ w = tripCylinderCone σ τ₀ τ₁ w ∩ projectiveTriangle := rfl
@[simp, grind =] theorem mem_tripCylinderTriangle_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    (w : List (Fin 2)) (x : Fin 3 → ℝ) : x ∈ tripCylinderTriangle σ τ₀ τ₁ w ↔
      x ∈ tripCylinderCone σ τ₀ τ₁ w ∧ x ∈ projectiveTriangle := Iff.rfl
private lemma mem_coneOfMatrix_of_inv {M M_inv : Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : M * M_inv = 1) (h2 : M_inv * M = 1) {x : Fin 3 → ℝ} :
    x ∈ coneOfMatrix M ↔ ∀ j, 0 ≤ (M_inv *ᵥ x) j :=
  ⟨fun ⟨a, ha, hx⟩ j ↦ by rw [hx, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]; exact ha j,
   fun hx ↦ ⟨M_inv *ᵥ x, hx, by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]⟩⟩
/-- For `(e, e, e)`, `x ∈ △₀(e, e, e)` if and only if `x ∈ △` and `x₀ ≤ x₂`. -/
theorem mem_tripSubtriangle0_eee (x : Fin 3 → ℝ) :
    x ∈ tripSubtriangle0 1 1 1 ↔ x ∈ projectiveTriangle ∧ x 0 ≤ x 2 := by
  rw [mem_tripSubtriangle0_iff, mem_tripCone0_iff, show tripMatrix0 1 1 1 = fareyMatrix0 by
    simp [tripMatrix0, permMatrix_one], mem_coneOfMatrix_of_inv fareyMatrix0_mul_inv
    fareyMatrix0_inv_mul]
  refine ⟨fun ⟨hinv, htri⟩ ↦ ⟨htri, ?_⟩, fun ⟨htri, hle⟩ ↦ ⟨fun j ↦ ?_, htri⟩⟩
  · have h1 := hinv 1
    simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three] at h1
    change 0 ≤ (-1 : ℝ) * x 0 + 0 * x 1 + 1 * x 2 at h1
    linarith
  · fin_cases j <;> simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
    · change 0 ≤ (0 : ℝ) * x 0 + 1 * x 1 + 0 * x 2; linarith [htri.1 1]
    · change 0 ≤ (-1 : ℝ) * x 0 + 0 * x 1 + 1 * x 2; linarith
    · change 0 ≤ (1 : ℝ) * x 0 + 0 * x 1 + 0 * x 2; linarith [htri.1 0]
/-- For `(e, e, e)`, `x ∈ △₁(e, e, e)` if and only if `x ∈ △` and `x₂ ≤ x₀`. -/
theorem mem_tripSubtriangle1_eee (x : Fin 3 → ℝ) :
    x ∈ tripSubtriangle1 1 1 1 ↔ x ∈ projectiveTriangle ∧ x 2 ≤ x 0 := by
  rw [mem_tripSubtriangle1_iff, mem_tripCone1_iff, show tripMatrix1 1 1 1 = fareyMatrix1 by
    simp [tripMatrix1, permMatrix_one], mem_coneOfMatrix_of_inv fareyMatrix1_mul_inv
    fareyMatrix1_inv_mul]
  refine ⟨fun ⟨hinv, htri⟩ ↦ ⟨htri, ?_⟩, fun ⟨htri, hle⟩ ↦ ⟨fun j ↦ ?_, htri⟩⟩
  · have h0 := hinv 0
    simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three] at h0
    change 0 ≤ (1 : ℝ) * x 0 + 0 * x 1 + (-1 : ℝ) * x 2 at h0
    linarith
  · fin_cases j <;> simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
    · change 0 ≤ (1 : ℝ) * x 0 + 0 * x 1 + (-1 : ℝ) * x 2; linarith
    · change 0 ≤ (0 : ℝ) * x 0 + 1 * x 1 + 0 * x 2; linarith [htri.1 1]
    · change 0 ≤ (0 : ℝ) * x 0 + 0 * x 1 + 1 * x 2; linarith [htri.1 2]
/-- Unnormalized cone map `x ↦ F_i(σ, τ₀, τ₁)⁻¹ x` on `C_i(σ, τ₀, τ₁)`. -/
noncomputable def tripConeMap (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  @ite _ (x ∈ tripCone0 σ τ₀ τ₁) (Classical.propDecidable _)
    ((tripMatrix0 σ τ₀ τ₁)⁻¹ *ᵥ x) ((tripMatrix1 σ τ₀ τ₁)⁻¹ *ᵥ x)
theorem tripConeMap_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) : tripConeMap σ τ₀ τ₁ x =
    @ite _ (x ∈ tripCone0 σ τ₀ τ₁) (Classical.propDecidable _)
      ((tripMatrix0 σ τ₀ τ₁)⁻¹ *ᵥ x) ((tripMatrix1 σ τ₀ τ₁)⁻¹ *ᵥ x) := rfl
@[simp, grind =] theorem tripConeMap_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    tripConeMap σ τ₀ τ₁ x = @ite _ (x ∈ tripCone0 σ τ₀ τ₁) (Classical.propDecidable _)
      ((tripMatrix0 σ τ₀ τ₁)⁻¹ *ᵥ x) ((tripMatrix1 σ τ₀ τ₁)⁻¹ *ᵥ x) := rfl
/-- Projective `ℝ³` TRIP map `T(σ, τ₀, τ₁)` normalizing `tripConeMap` onto `△`. -/
noncomputable def tripMap (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let y := tripConeMap σ τ₀ τ₁ x; (∑ j, y j)⁻¹ • y
theorem tripMap_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    tripMap σ τ₀ τ₁ x = let y := tripConeMap σ τ₀ τ₁ x; (∑ j, y j)⁻¹ • y := rfl
@[simp, grind =] theorem tripMap_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    tripMap σ τ₀ τ₁ x = let y := tripConeMap σ τ₀ τ₁ x; (∑ j, y j)⁻¹ • y := rfl
/-- Explicit formula for `T(e, e, e)` on `△₀(e, e, e)`. -/
theorem tripMap_eee_of_mem0 {x : Fin 3 → ℝ} (hx : x ∈ tripSubtriangle0 1 1 1) :
    tripMap 1 1 1 x = ![x 1 / (x 1 + x 2), (x 2 - x 0) / (x 1 + x 2), x 0 / (x 1 + x 2)] := by
  have hy : tripConeMap 1 1 1 x = ![x 1, x 2 - x 0, x 0] := by
    rw [tripConeMap_apply]
    split_ifs with hc0
    · rw [show (tripMatrix0 1 1 1)⁻¹ = fareyMatrix0Inv from by
          rw [show tripMatrix0 1 1 1 = fareyMatrix0 by simp [tripMatrix0, permMatrix_one]]
          exact Matrix.inv_eq_right_inv fareyMatrix0_mul_inv]
      ext i; fin_cases i <;> simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three,
        sub_eq_add_neg, add_comm]
    · exact absurd ((mem_tripSubtriangle0_iff 1 1 1 x).1 hx).1 hc0
  rw [tripMap_apply]; dsimp only
  rw [hy, show (∑ j : Fin 3, ![x 1, x 2 - x 0, x 0] j) = x 1 + x 2 from by
    rw [Fin.sum_univ_three]; change x 1 + (x 2 - x 0) + x 0 = x 1 + x 2; ring]
  ext i; fin_cases i <;> simp [div_eq_inv_mul]
/-- Explicit formula for `T(e, e, e)` on `△₁(e, e, e) \ △₀(e, e, e)`. -/
theorem tripMap_eee_of_mem1 {x : Fin 3 → ℝ} (hx1 : x ∈ tripSubtriangle1 1 1 1)
    (hx0 : x ∉ tripSubtriangle0 1 1 1) :
    tripMap 1 1 1 x = ![((x 0 - x 2) / (x 0 + x 1)), x 1 / (x 0 + x 1), x 2 / (x 0 + x 1)] := by
  have hy : tripConeMap 1 1 1 x = ![x 0 - x 2, x 1, x 2] := by
    have hnot : x ∉ tripCone0 1 1 1 := fun hc0 ↦
      hx0 ⟨hc0, ((mem_tripSubtriangle1_iff 1 1 1 x).1 hx1).2⟩
    rw [tripConeMap_apply]; simp only [hnot, ↓reduceIte,
      show (tripMatrix1 1 1 1)⁻¹ = fareyMatrix1Inv from by
        rw [show tripMatrix1 1 1 1 = fareyMatrix1 by simp [tripMatrix1, permMatrix_one]]
        exact Matrix.inv_eq_right_inv fareyMatrix1_mul_inv]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
  rw [tripMap_apply]; dsimp only
  rw [hy, show (∑ j : Fin 3, ![x 0 - x 2, x 1, x 2] j) = x 0 + x 1 from by
    rw [Fin.sum_univ_three]; change (x 0 - x 2) + x 1 + x 2 = x 0 + x 1; ring]
  ext i; fin_cases i <;> simp [div_eq_inv_mul]

/-! ### 3. Farey Sequences, Gauss Sequences, and Gauss Map -/

/-- `seq : ℕ → Fin 2` is the Farey sequence of `x` under `T(σ, τ₀, τ₁)`. -/
def IsFareySeq (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (seq : ℕ → Fin 2) : Prop :=
  ∀ n i, (tripMap σ τ₀ τ₁)^[n] x ∈ tripCylinderCone σ τ₀ τ₁ [i] ↔ seq n = i
theorem isFareySeq_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (seq : ℕ → Fin 2) :
    IsFareySeq σ τ₀ τ₁ x seq = ∀ n i,
      (tripMap σ τ₀ τ₁)^[n] x ∈ tripCylinderCone σ τ₀ τ₁ [i] ↔ seq n = i := rfl
@[simp, grind =] theorem isFareySeq_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ)
    (seq : ℕ → Fin 2) : IsFareySeq σ τ₀ τ₁ x seq ↔ ∀ n i,
      (tripMap σ τ₀ τ₁)^[n] x ∈ tripCylinderCone σ τ₀ τ₁ [i] ↔ seq n = i := Iff.rfl
/-- Canonical Farey sequence associated to `x` under `T(σ, τ₀, τ₁)`. -/
noncomputable def fareySeq (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (n : ℕ) : Fin 2 :=
  @ite _ ((tripMap σ τ₀ τ₁)^[n] x ∈ tripCone0 σ τ₀ τ₁) (Classical.propDecidable _) 0 1
theorem fareySeq_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (n : ℕ) : fareySeq σ τ₀ τ₁ x n =
    @ite _ ((tripMap σ τ₀ τ₁)^[n] x ∈ tripCone0 σ τ₀ τ₁) (Classical.propDecidable _) 0 1 := rfl
@[simp, grind =] theorem fareySeq_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (n : ℕ) :
    fareySeq σ τ₀ τ₁ x n = @ite _ ((tripMap σ τ₀ τ₁)^[n] x ∈ tripCone0 σ τ₀ τ₁)
      (Classical.propDecidable _) 0 1 := rfl
/-- Uniqueness of the Farey sequence of `x`. -/
theorem IsFareySeq.unique {σ τ₀ τ₁ : Equiv.Perm (Fin 3)} {x : Fin 3 → ℝ}
    {s₁ s₂ : ℕ → Fin 2} (h₁ : IsFareySeq σ τ₀ τ₁ x s₁) (h₂ : IsFareySeq σ τ₀ τ₁ x s₂) :
    s₁ = s₂ := by funext n; exact ((h₂ n (s₁ n)).1 ((h₁ n (s₁ n)).2 rfl)).symm
/-- Predicate asserting that `seq : ℕ → Fin 2` takes value `0` infinitely often. -/
def HasInfinitelyManyZeros (seq : ℕ → Fin 2) : Prop := ∀ N : ℕ, ∃ n ≥ N, seq n = 0
theorem hasInfinitelyManyZeros_def (seq : ℕ → Fin 2) :
    HasInfinitelyManyZeros seq = ∀ N : ℕ, ∃ n ≥ N, seq n = 0 := rfl
@[simp, grind =] theorem hasInfinitelyManyZeros_iff (seq : ℕ → Fin 2) :
    HasInfinitelyManyZeros seq ↔ ∀ N : ℕ, ∃ n ≥ N, seq n = 0 := Iff.rfl
/-- Gauss sequence `{k_n}` associated to `{i_n} = 1^{k₀} 0 1^{k₁} 0 1^{k₂} 0 ⋯`. -/
noncomputable def gaussSeq (seq : ℕ → Fin 2) (n : ℕ) : ℕ := match n with
  | 0 => Nat.nth (fun m ↦ seq m = 0) 0
  | k + 1 => Nat.nth (fun m ↦ seq m = 0) (k + 1) - Nat.nth (fun m ↦ seq m = 0) k - 1
theorem gaussSeq_def (seq : ℕ → Fin 2) (n : ℕ) : gaussSeq seq n = match n with
    | 0 => Nat.nth (fun m ↦ seq m = 0) 0
    | k + 1 => Nat.nth (fun m ↦ seq m = 0) (k + 1) - Nat.nth (fun m ↦ seq m = 0) k - 1 := by
  cases n <;> rfl
@[simp, grind =] theorem gaussSeq_zero (seq : ℕ → Fin 2) :
    gaussSeq seq 0 = Nat.nth (fun m ↦ seq m = 0) 0 := rfl
@[simp, grind =] theorem gaussSeq_succ (seq : ℕ → Fin 2) (k : ℕ) : gaussSeq seq (k + 1) =
    Nat.nth (fun m ↦ seq m = 0) (k + 1) - Nat.nth (fun m ↦ seq m = 0) k - 1 := rfl
/-- Gauss subtriangle `△_k^G(σ, τ₀, τ₁) = C(F₁^k F₀) ∩ △`. -/
def tripGaussSubtriangle (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (k : ℕ) : Set (Fin 3 → ℝ) :=
  coneOfMatrix ((tripMatrix1 σ τ₀ τ₁) ^ k * tripMatrix0 σ τ₀ τ₁) ∩ projectiveTriangle
theorem tripGaussSubtriangle_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (k : ℕ) :
    tripGaussSubtriangle σ τ₀ τ₁ k =
      coneOfMatrix ((tripMatrix1 σ τ₀ τ₁) ^ k * tripMatrix0 σ τ₀ τ₁) ∩ projectiveTriangle := rfl
@[simp, grind =] theorem mem_tripGaussSubtriangle_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (k : ℕ)
    (x : Fin 3 → ℝ) : x ∈ tripGaussSubtriangle σ τ₀ τ₁ k ↔ x ∈ coneOfMatrix
      ((tripMatrix1 σ τ₀ τ₁) ^ k * tripMatrix0 σ τ₀ τ₁) ∧ x ∈ projectiveTriangle := Iff.rfl
/-- Fast-multiplicative Gauss map `T^G(σ, τ₀, τ₁)` on `△`. -/
noncomputable def tripGaussMap (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  @dite _ (∃ k, x ∈ coneOfMatrix ((tripMatrix1 σ τ₀ τ₁) ^ k * tripMatrix0 σ τ₀ τ₁))
    (Classical.propDecidable _) (fun h ↦ let y := ((tripMatrix1 σ τ₀ τ₁) ^
      (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) * tripMatrix0 σ τ₀ τ₁)⁻¹ *ᵥ x
      (∑ j, y j)⁻¹ • y) (fun _ ↦ 0)
theorem tripGaussMap_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) : tripGaussMap σ τ₀ τ₁ x =
    @dite _ (∃ k, x ∈ coneOfMatrix ((tripMatrix1 σ τ₀ τ₁) ^ k * tripMatrix0 σ τ₀ τ₁))
      (Classical.propDecidable _) (fun h ↦ let y := ((tripMatrix1 σ τ₀ τ₁) ^
        (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) * tripMatrix0 σ τ₀ τ₁)⁻¹ *ᵥ x
        (∑ j, y j)⁻¹ • y) (fun _ ↦ 0) := rfl
@[simp, grind =] theorem tripGaussMap_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    tripGaussMap σ τ₀ τ₁ x = @dite _ (∃ k, x ∈ coneOfMatrix ((tripMatrix1 σ τ₀ τ₁) ^ k *
      tripMatrix0 σ τ₀ τ₁)) (Classical.propDecidable _) (fun h ↦ let y := ((tripMatrix1 σ τ₀ τ₁) ^
        (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) * tripMatrix0 σ τ₀ τ₁)⁻¹ *ᵥ x
        (∑ j, y j)⁻¹ • y) (fun _ ↦ 0) := rfl
private abbrev gaussMatEEE (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i, j with
  | 0, 1 => (k : ℝ) | 0, 2 => (k + 1 : ℝ) | 1, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0
private abbrev gaussMatEEEInv (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i, j with
  | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => (k + 1 : ℝ) | 2, 0 => 1 | 2, 2 => -(k : ℝ) | _, _ => 0
private lemma gaussMatEEE_eq (k : ℕ) :
    (tripMatrix1 1 1 1) ^ k * tripMatrix0 1 1 1 = gaussMatEEE k := by
  rw [show tripMatrix0 1 1 1 = fareyMatrix0 by simp [tripMatrix0, permMatrix_one],
    show tripMatrix1 1 1 1 = fareyMatrix1 by simp [tripMatrix1, permMatrix_one]]
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
/-- Explicit formula for `T^G(e, e, e)` on the `k`-th Gauss subtriangle `△_k^G(e, e, e)`. -/
theorem tripGaussMap_eee_eq {k : ℕ} {x : Fin 3 → ℝ} (hx : x ∈ tripGaussSubtriangle 1 1 1 k)
    (hmin : ∀ j < k, x ∉ tripGaussSubtriangle 1 1 1 j) :
    tripGaussMap 1 1 1 x = ![x 1 / (x 1 + x 2), ((k + 1 : ℝ) * x 2 - x 0) / (x 1 + x 2),
      (x 0 - (k : ℝ) * x 2) / (x 1 + x 2)] := by
  have hmem := (mem_tripGaussSubtriangle_iff 1 1 1 k x).1 hx
  have hex : ∃ m, x ∈ coneOfMatrix ((tripMatrix1 1 1 1) ^ m * tripMatrix0 1 1 1) := ⟨k, hmem.1⟩
  have hfind : @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex = k :=
    le_antisymm (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex k hmem.1)
      (by by_contra! hlt
          exact hmin _ hlt ⟨@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex, hmem.2⟩)
  have hmul : gaussMatEEE k * gaussMatEEEInv k = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hy : ((tripMatrix1 1 1 1) ^ k * tripMatrix0 1 1 1)⁻¹ *ᵥ x =
      ![x 1, (k + 1 : ℝ) * x 2 - x 0, x 0 - (k : ℝ) * x 2] := by
    rw [show ((tripMatrix1 1 1 1) ^ k * tripMatrix0 1 1 1)⁻¹ = gaussMatEEEInv k from by
      rw [gaussMatEEE_eq k]; exact Matrix.inv_eq_right_inv hmul]
    ext i; fin_cases i
    all_goals simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
    all_goals ring
  rw [tripGaussMap_apply, dite_eq_left_of_eq_true (eq_true hex)]; dsimp only; rw [hfind]
  rw [hy, show (∑ j : Fin 3, ![x 1, (k + 1 : ℝ) * x 2 - x 0, x 0 - (k : ℝ) * x 2] j) = x 1 + x 2
    from by rw [Fin.sum_univ_three]; change x 1 + ((k + 1 : ℝ) * x 2 - x 0) +
      (x 0 - (k : ℝ) * x 2) = x 1 + x 2; ring]
  ext i; fin_cases i <;> simp [div_eq_inv_mul]

/-! ### 4. `ℝ²` TRIP Maps -/

/-- First fundamental Farey matrix for `ℝ²` TRIP maps. -/
def fareyMatrixR2_0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  match i, j with | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1 | _, _ => 0
theorem fareyMatrixR2_0_def : fareyMatrixR2_0 = Matrix.of fun i j ↦
    match i, j with | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1 | _, _ => 0 := rfl
@[simp, grind =] theorem fareyMatrixR2_0_apply (i j : Fin 2) : fareyMatrixR2_0 i j =
    match i, j with | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1 | _, _ => 0 := rfl
/-- Second fundamental Farey matrix for `ℝ²` TRIP maps. -/
def fareyMatrixR2_1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0
theorem fareyMatrixR2_1_def : fareyMatrixR2_1 = Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0 := rfl
@[simp, grind =] theorem fareyMatrixR2_1_apply (i j : Fin 2) : fareyMatrixR2_1 i j =
    match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0 := rfl
/-- Permutation matrix of `σ : Equiv.Perm (Fin 2)`. -/
def permMatrixR2 (σ : Equiv.Perm (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0
theorem permMatrixR2_def (σ : Equiv.Perm (Fin 2)) :
    permMatrixR2 σ = Matrix.of fun i j ↦ if σ j = i then 1 else 0 := rfl
@[simp, grind =] theorem permMatrixR2_apply (σ : Equiv.Perm (Fin 2)) (i j : Fin 2) :
    permMatrixR2 σ i j = if σ j = i then 1 else 0 := rfl
/-- Base cone matrix `V = [[0, 1], [1, 1]]` for `ℝ²` TRIP maps. -/
def baseMatrixR2 : Matrix (Fin 2) (Fin 2) ℝ := fareyMatrixR2_0
theorem baseMatrixR2_def : baseMatrixR2 = fareyMatrixR2_0 := rfl
@[simp, grind =] theorem baseMatrixR2_apply (i j : Fin 2) :
    baseMatrixR2 i j = fareyMatrixR2_0 i j := rfl
/-- Indexed family `F_i(σ, τ₀, τ₁)` of `2 × 2` TRIP matrices for `σ, τ₀, τ₁ ∈ S₂`. -/
def tripMatrixR2 (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 0 then permMatrixR2 σ * fareyMatrixR2_0 * permMatrixR2 τ₀
  else permMatrixR2 σ * fareyMatrixR2_1 * permMatrixR2 τ₁
theorem tripMatrixR2_def (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (i : Fin 2) : tripMatrixR2 σ τ₀ τ₁ i =
    if i = 0 then permMatrixR2 σ * fareyMatrixR2_0 * permMatrixR2 τ₀
    else permMatrixR2 σ * fareyMatrixR2_1 * permMatrixR2 τ₁ := rfl
@[simp, grind =] theorem tripMatrixR2_zero (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) :
    tripMatrixR2 σ τ₀ τ₁ 0 = permMatrixR2 σ * fareyMatrixR2_0 * permMatrixR2 τ₀ := rfl
@[simp, grind =] theorem tripMatrixR2_one (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) :
    tripMatrixR2 σ τ₀ τ₁ 1 = permMatrixR2 σ * fareyMatrixR2_1 * permMatrixR2 τ₁ := rfl
/-- Subtriangle `△_i(σ, τ₀, τ₁) = V F_i(σ, τ₀, τ₁) ∩ {x + y = 1}` for `ℝ²` TRIP maps. -/
def tripSubtriangleR2 (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (i : Fin 2) : Set (Fin 2 → ℝ) :=
  {x | (∃ a, (∀ j, 0 ≤ a j) ∧ x = (baseMatrixR2 * tripMatrixR2 σ τ₀ τ₁ i) *ᵥ a) ∧
    (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}
theorem tripSubtriangleR2_def (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (i : Fin 2) :
    tripSubtriangleR2 σ τ₀ τ₁ i = {x | (∃ a, (∀ j, 0 ≤ a j) ∧
      x = (baseMatrixR2 * tripMatrixR2 σ τ₀ τ₁ i) *ᵥ a) ∧ (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} := rfl
@[simp, grind =] theorem mem_tripSubtriangleR2_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 2))
    (i : Fin 2) (x : Fin 2 → ℝ) : x ∈ tripSubtriangleR2 σ τ₀ τ₁ i ↔
      (∃ a, (∀ j, 0 ≤ a j) ∧ x = (baseMatrixR2 * tripMatrixR2 σ τ₀ τ₁ i) *ᵥ a) ∧
      (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 := Iff.rfl
/-- Projective `ℝ²` TRIP map `T(σ, τ₀, τ₁)` on `{x ≥ 0, y ≥ 0, x + y = 1}`. -/
noncomputable def tripMapR2 (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let i : Fin 2 := @ite _ (∃ a, (∀ j, 0 ≤ a j) ∧
    x = (baseMatrixR2 * tripMatrixR2 σ τ₀ τ₁ 0) *ᵥ a) (Classical.propDecidable _) 0 1
  let y := (baseMatrixR2 * (tripMatrixR2 σ τ₀ τ₁ i)⁻¹ * baseMatrixR2⁻¹) *ᵥ x; (∑ j, y j)⁻¹ • y
theorem tripMapR2_def (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℝ) : tripMapR2 σ τ₀ τ₁ x =
    let i : Fin 2 := @ite _ (∃ a, (∀ j, 0 ≤ a j) ∧
      x = (baseMatrixR2 * tripMatrixR2 σ τ₀ τ₁ 0) *ᵥ a) (Classical.propDecidable _) 0 1
    let y := (baseMatrixR2 * (tripMatrixR2 σ τ₀ τ₁ i)⁻¹ * baseMatrixR2⁻¹) *ᵥ x; (∑ j, y j)⁻¹ • y :=
  rfl
@[simp, grind =] theorem tripMapR2_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℝ) :
    tripMapR2 σ τ₀ τ₁ x = let i : Fin 2 := @ite _ (∃ a, (∀ j, 0 ≤ a j) ∧
      x = (baseMatrixR2 * tripMatrixR2 σ τ₀ τ₁ 0) *ᵥ a) (Classical.propDecidable _) 0 1
    let y := (baseMatrixR2 * (tripMatrixR2 σ τ₀ τ₁ i)⁻¹ * baseMatrixR2⁻¹) *ᵥ x; (∑ j, y j)⁻¹ • y :=
  rfl

/-! ### 5. Substitutions and `S`-adic Words -/

/-- A word substitution `σ : A → List A`. -/
abbrev Substitution (A : Type*) := A → List A
theorem substitution_def (A : Type*) : Substitution A = (A → List A) := rfl
/-- A substitution is non-erasing if every letter maps to a nonempty word. -/
def NonErasing {A : Type*} (σ : Substitution A) : Prop := ∀ a : A, σ a ≠ []
theorem nonErasing_def {A : Type*} (σ : Substitution A) :
    NonErasing σ = ∀ a : A, σ a ≠ [] := rfl
@[simp, grind =] theorem nonErasing_iff {A : Type*} (σ : Substitution A) :
    NonErasing σ ↔ ∀ a : A, σ a ≠ [] := Iff.rfl
theorem NonErasing.length_pos {A : Type*} {σ : Substitution A} (hσ : NonErasing σ) (a : A) :
    0 < (σ a).length := List.length_pos_iff.mpr (hσ a)
@[grind =] theorem substWord_cons {A : Type*} (σ : Substitution A) (a : A) (w : List A) :
    substWord σ (a :: w) = σ a ++ substWord σ w := by simp
private lemma substWord_prefix {A : Type*} (σ : Substitution A) {v w : List A} (h : v <+: w) :
    substWord σ v <+: substWord σ w := by rcases h with ⟨t, rfl⟩; simp
private lemma length_le_length_substWord {A : Type*} {σ : Substitution A}
    (hσ : NonErasing σ) (w : List A) : w.length ≤ (substWord σ w).length := by
  induction w with
  | nil => simp
  | cons a _ ih => have := hσ.length_pos a; simp only [List.length_cons, substWord_cons,
      List.length_append]; omega
/-- Extension of a non-erasing substitution `σ` to infinite words via prefix block lengths. -/
def substInfWord {A : Type*} (σ : Substitution A) (u : ℕ → A) (n : ℕ) : A :=
  if h : n < (substWord σ (List.infSlice u 0 (n + 1))).length then
    (substWord σ (List.infSlice u 0 (n + 1)))[n] else u 0
theorem substInfWord_def' {A : Type*} (σ : Substitution A) (u : ℕ → A) (n : ℕ) :
    substInfWord σ u n = if h : n < (substWord σ (List.infSlice u 0 (n + 1))).length then
      (substWord σ (List.infSlice u 0 (n + 1)))[n] else u 0 := rfl
@[simp, grind =] theorem substInfWord_apply {A : Type*} (σ : Substitution A) (u : ℕ → A) (n : ℕ) :
    substInfWord σ u n = if h : n < (substWord σ (List.infSlice u 0 (n + 1))).length then
      (substWord σ (List.infSlice u 0 (n + 1)))[n] else u 0 := rfl
/-- The first letter of `σ(u)` for a non-erasing substitution `σ` is `(σ (u 0))[0]`. -/
theorem substInfWord_zero {A : Type*} {σ : Substitution A} (hσ : NonErasing σ) (u : ℕ → A) :
    substInfWord σ u 0 = (σ (u 0))[0]'(hσ.length_pos (u 0)) := by
  have h0 : 0 < (substWord σ (List.infSlice u 0 (0 + 1))).length := by
    simpa only [Nat.zero_add, List.infSlice_one, substWord_singleton] using hσ.length_pos (u 0)
  rw [substInfWord_apply, dite_eq_left_of_eq_true (eq_true h0)]
  simp only [Nat.zero_add, List.infSlice_one, substWord_singleton]
/-- Prefix agreement of `substInfWord σ u` with `substWord σ (List.infSlice u 0 k)`. -/
theorem infSlice_substInfWord_prefix {A : Type*} {σ : Substitution A} (hσ : NonErasing σ)
    (u : ℕ → A) (k : ℕ) :
    List.infSlice (substInfWord σ u) 0 (substWord σ (List.infSlice u 0 k)).length =
      substWord σ (List.infSlice u 0 k) := by
  refine List.ext_getElem (by rw [List.length_infSlice]) fun j hj1 hj2 ↦ ?_
  rw [List.length_infSlice] at hj1; rw [List.getElem_infSlice, Nat.zero_add, substInfWord_apply]
  have hj_succ : j < (substWord σ (List.infSlice u 0 (j + 1))).length := by
    have hle := length_le_length_substWord hσ (List.infSlice u 0 (j + 1))
    rw [List.length_infSlice] at hle; omega
  rw [dite_eq_left_of_eq_true (eq_true hj_succ)]
  have hp : ∀ {a b : ℕ}, a ≤ b →
      substWord σ (List.infSlice u 0 a) <+: substWord σ (List.infSlice u 0 b) := fun hab ↦
    substWord_prefix σ (by simp only [List.infSlice_zero_left]
                           exact List.infPrefix_prefix_of_le hab)
  have h1 := hp (le_max_left (j + 1) k)
  have h2 := hp (le_max_right (j + 1) k)
  exact (List.IsPrefix.getElem h1 hj_succ).trans (List.IsPrefix.getElem h2 hj2).symm
/-- Composition of substitutions `σ ∘ τ`. -/
def compSubst {A : Type*} (σ τ : Substitution A) : Substitution A := fun a ↦ substWord σ (τ a)
theorem compSubst_def {A : Type*} (σ τ : Substitution A) :
    compSubst σ τ = fun a ↦ substWord σ (τ a) := rfl
@[simp, grind =] theorem compSubst_apply {A : Type*} (σ τ : Substitution A) (a : A) :
    compSubst σ τ a = substWord σ (τ a) := rfl
theorem substWord_compSubst {A : Type*} (σ τ : Substitution A) (w : List A) :
    substWord (compSubst σ τ) w = substWord σ (substWord τ w) := by
  induction w with
  | nil => simp
  | cons a w ih => rw [substWord_cons, substWord_cons, substWord_append, ih, compSubst_apply]
private lemma comp_nonErasing {A : Type*} {σ τ : Substitution A}
    (hσ : NonErasing σ) (hτ : NonErasing τ) : NonErasing (compSubst σ τ) := fun a ↦
  List.length_pos_iff.mp (lt_of_lt_of_le (hτ.length_pos a) (length_le_length_substWord hσ (τ a)))
/-- Associativity of `substInfWord` under composition of non-erasing substitutions. -/
theorem substInfWord_comp {A : Type*} {σ τ : Substitution A}
    (hσ : NonErasing σ) (hτ : NonErasing τ) (u : ℕ → A) :
    substInfWord (compSubst σ τ) u = substInfWord σ (substInfWord τ u) := by
  ext n; rw [substInfWord_apply, substInfWord_apply]
  have hlen1 : n < (substWord (compSubst σ τ) (List.infSlice u 0 (n + 1))).length := by
    have h := length_le_length_substWord (comp_nonErasing hσ hτ) (List.infSlice u 0 (n + 1))
    rw [List.length_infSlice] at h; omega
  have hlen2 : n < (substWord σ (List.infSlice (substInfWord τ u) 0 (n + 1))).length := by
    have h := length_le_length_substWord hσ (List.infSlice (substInfWord τ u) 0 (n + 1))
    rw [List.length_infSlice] at h; omega
  rw [dite_eq_left_of_eq_true (eq_true hlen1), dite_eq_left_of_eq_true (eq_true hlen2)]
  have hpref : substWord σ (List.infSlice (substInfWord τ u) 0 (n + 1)) <+:
      substWord (compSubst σ τ) (List.infSlice u 0 (n + 1)) := by
    rw [substWord_compSubst]; apply substWord_prefix
    rw [← infSlice_substInfWord_prefix hτ u (n + 1), List.infSlice_zero_left,
      List.infSlice_zero_left]
    exact List.infPrefix_prefix_of_le (by
      have h := length_le_length_substWord hτ (List.infSlice u 0 (n + 1))
      rw [List.length_infSlice] at h; exact h)
  exact (List.IsPrefix.getElem hpref hlen2).symm
/-- `n`-fold iterate `σ^n` of a single substitution `σ`. -/
def iterSubst {A : Type*} (σ : Substitution A) (n : ℕ) : Substitution A :=
  (compSubst σ)^[n] List.singleton
theorem iterSubst_def {A : Type*} (σ : Substitution A) (n : ℕ) :
    iterSubst σ n = (compSubst σ)^[n] List.singleton := rfl
@[simp, grind =] theorem iterSubst_zero {A : Type*} (σ : Substitution A) :
    iterSubst σ 0 = List.singleton := rfl
@[simp, grind =] theorem iterSubst_succ {A : Type*} (σ : Substitution A) (n : ℕ) :
    iterSubst σ (n + 1) = compSubst σ (iterSubst σ n) :=
  Function.iterate_succ_apply' (compSubst σ) n List.singleton
/-- Finite prefix composition `σ₀ ∘ σ₁ ∘ ⋯ ∘ σ_{n-1}` of a sequence of substitutions. -/
def codingSubst {A : Type*} (σ : ℕ → Substitution A) (n : ℕ) : Substitution A := match n with
  | 0 => List.singleton
  | k + 1 => compSubst (codingSubst σ k) (σ k)
theorem codingSubst_def {A : Type*} (σ : ℕ → Substitution A) (n : ℕ) : codingSubst σ n =
    match n with | 0 => List.singleton | k + 1 => compSubst (codingSubst σ k) (σ k) := by
  cases n <;> rfl
@[simp, grind =] theorem codingSubst_zero {A : Type*} (σ : ℕ → Substitution A) :
    codingSubst σ 0 = List.singleton := rfl
@[simp, grind =] theorem codingSubst_succ {A : Type*} (σ : ℕ → Substitution A) (n : ℕ) :
    codingSubst σ (n + 1) = compSubst (codingSubst σ n) (σ n) := rfl
private lemma codingSubst_nonErasing {A : Type*} {σ : ℕ → Substitution A}
    (hσ : ∀ m, NonErasing (σ m)) (n : ℕ) : NonErasing (codingSubst σ n) := by
  induction n with
  | zero => intro a; exact List.cons_ne_nil a []
  | succ n ih => rw [codingSubst_succ]; exact comp_nonErasing ih (hσ n)
/-- `u` has coding sequence `σ : ℕ → Substitution A` via non-erasing de-substitutions
`u^{(m)} = σ_m(u^{(m+1)})`. -/
def HasCodingSeq {A : Type*} (u : ℕ → A) (σ : ℕ → Substitution A) : Prop :=
  (∀ m, NonErasing (σ m)) ∧ ∃ w : ℕ → ℕ → A, w 0 = u ∧ ∀ m, w m = substInfWord (σ m) (w (m + 1))
theorem hasCodingSeq_def {A : Type*} (u : ℕ → A) (σ : ℕ → Substitution A) : HasCodingSeq u σ =
    ((∀ m, NonErasing (σ m)) ∧
      ∃ w : ℕ → ℕ → A, w 0 = u ∧ ∀ m, w m = substInfWord (σ m) (w (m + 1))) := rfl
@[simp, grind =] theorem hasCodingSeq_iff {A : Type*} (u : ℕ → A) (σ : ℕ → Substitution A) :
    HasCodingSeq u σ ↔ (∀ m, NonErasing (σ m)) ∧
      ∃ w : ℕ → ℕ → A, w 0 = u ∧ ∀ m, w m = substInfWord (σ m) (w (m + 1)) := Iff.rfl
/-- An infinite word `u : ℕ → A` is `S`-adic if it admits a coding sequence taking values in `S`. -/
def IsSAdicWord {A : Type*} (S : Set (Substitution A)) (u : ℕ → A) : Prop :=
  ∃ σ : ℕ → Substitution A, (∀ m : ℕ, σ m ∈ S) ∧ HasCodingSeq u σ
theorem isSAdicWord_def {A : Type*} (S : Set (Substitution A)) (u : ℕ → A) :
    IsSAdicWord S u = ∃ σ : ℕ → Substitution A, (∀ m : ℕ, σ m ∈ S) ∧ HasCodingSeq u σ := rfl
@[simp, grind =] theorem isSAdicWord_iff {A : Type*} (S : Set (Substitution A)) (u : ℕ → A) :
    IsSAdicWord S u ↔ ∃ σ : ℕ → Substitution A, (∀ m : ℕ, σ m ∈ S) ∧ HasCodingSeq u σ := Iff.rfl
/-- `u` is singly-generated with respect to `σ` if every finite prefix of `u` is a prefix of
`(σ₀ ∘ ⋯ ∘ σ_{m-1})(c)` for some `m` and single letter `c`. -/
def IsSinglyGenerated {A : Type*} (σ : ℕ → Substitution A) (u : ℕ → A) : Prop :=
  ∀ n, ∃ c m, List.infSlice u 0 n <+: codingSubst σ m c
theorem isSinglyGenerated_def {A : Type*} (σ : ℕ → Substitution A) (u : ℕ → A) :
    IsSinglyGenerated σ u = ∀ n, ∃ c m, List.infSlice u 0 n <+: codingSubst σ m c := rfl
@[simp, grind =] theorem isSinglyGenerated_iff {A : Type*} (σ : ℕ → Substitution A) (u : ℕ → A) :
    IsSinglyGenerated σ u ↔ ∀ n, ∃ c m, List.infSlice u 0 n <+: codingSubst σ m c := Iff.rfl

/-! ### 6. Abelianizations and TRIP Substitutions -/

/-- Integer abelianization vector `l(w) ∈ ℕ³` counting occurrences of each letter in `w`. -/
def abelianizationWord (w : List (Fin 3)) : Fin 3 → ℕ := fun i ↦ w.count i
theorem abelianizationWord_def (w : List (Fin 3)) : abelianizationWord w = fun i ↦ w.count i := rfl
@[simp, grind =] theorem abelianizationWord_apply (w : List (Fin 3)) (i : Fin 3) :
    abelianizationWord w i = w.count i := rfl
/-- Real abelianization vector `l(w) ∈ ℝ³` of a finite word `w : List (Fin 3)`. -/
def abelianizationVec (w : List (Fin 3)) : Fin 3 → ℝ := fun i ↦ (w.count i : ℝ)
theorem abelianizationVec_def (w : List (Fin 3)) :
    abelianizationVec w = fun i ↦ (w.count i : ℝ) := rfl
@[simp, grind =] theorem abelianizationVec_apply (w : List (Fin 3)) (i : Fin 3) :
    abelianizationVec w i = (w.count i : ℝ) := rfl
/-- `f : Fin 3 → ℝ` is the letter frequency vector of `u : InfWord3`. -/
def HasFreqVector (u : InfWord3) (f : Fin 3 → ℝ) : Prop := ∀ i,
  Filter.Tendsto (fun n : ℕ ↦ ((List.infSlice u 0 n).count i : ℝ) / n) Filter.atTop (nhds (f i))
theorem hasFreqVector_def (u : InfWord3) (f : Fin 3 → ℝ) : HasFreqVector u f = ∀ i,
    Filter.Tendsto (fun n : ℕ ↦ ((List.infSlice u 0 n).count i : ℝ) / n) Filter.atTop
      (nhds (f i)) := rfl
@[simp, grind =] theorem hasFreqVector_iff (u : InfWord3) (f : Fin 3 → ℝ) : HasFreqVector u f ↔
    ∀ i, Filter.Tendsto (fun n : ℕ ↦ ((List.infSlice u 0 n).count i : ℝ) / n)
      Filter.atTop (nhds (f i)) := Iff.rfl
/-- Abelianization matrix `ℓ(σ)` with `(i, j)`-entry `|σ(j)|_i`. -/
def abelianizationSubst (σ : Substitution (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ((σ j).count i : ℝ)
theorem abelianizationSubst_def (σ : Substitution (Fin 3)) :
    abelianizationSubst σ = Matrix.of fun i j ↦ ((σ j).count i : ℝ) := rfl
@[simp, grind =] theorem abelianizationSubst_apply (σ : Substitution (Fin 3)) (i j : Fin 3) :
    abelianizationSubst σ i j = ((σ j).count i : ℝ) := rfl
private lemma sum_count_mul_nat (a : Fin 3) (v : List (Fin 3)) (f : Fin 3 → ℕ) :
    ∑ c : Fin 3, (a :: v).count c * f c = f a + ∑ c : Fin 3, v.count c * f c := by
  simp only [List.count_cons, beq_iff_eq, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Nat.add_comm]
/-- Abelianization intertwines substitution action with matrix-vector multiplication. -/
theorem abel_substWord (σ : Substitution (Fin 3)) (w : List (Fin 3)) :
    abelianizationVec (substWord σ w) = abelianizationSubst σ *ᵥ abelianizationVec w := by
  ext i; rw [abelianizationVec_apply, Matrix.mulVec_apply, dotProduct]
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [substWord_cons, List.count_append, Nat.cast_add, ih]
    have hn := congrArg (Nat.cast (R := ℝ)) (sum_count_mul_nat a w (fun j ↦ (σ j).count i))
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] at hn
    simpa [abelianizationSubst_apply, abelianizationVec_apply, mul_comm] using hn.symm
/-- Abelianization intertwines substitution composition with matrix multiplication. -/
theorem abel_compSubst (σ τ : Substitution (Fin 3)) :
    abelianizationSubst (compSubst σ τ) = abelianizationSubst σ * abelianizationSubst τ := by
  ext i j; rw [abelianizationSubst_apply, compSubst_apply, Matrix.mul_apply]
  simpa [abelianizationVec_apply, Matrix.mulVec_apply, dotProduct,
    abelianizationSubst_apply] using congrFun (abel_substWord σ (τ j)) i
/-- Canonical substitution `σ_M` realizing a nonnegative integer `3 × 3` matrix `M`. -/
noncomputable def matrixToSubst (M : Matrix (Fin 3) (Fin 3) ℝ) : Substitution (Fin 3) := fun j ↦
  List.replicate ⌊M 0 j⌋₊ 0 ++ List.replicate ⌊M 1 j⌋₊ 1 ++ List.replicate ⌊M 2 j⌋₊ 2
theorem matrixToSubst_def (M : Matrix (Fin 3) (Fin 3) ℝ) : matrixToSubst M = fun j ↦
    List.replicate ⌊M 0 j⌋₊ 0 ++ List.replicate ⌊M 1 j⌋₊ 1 ++ List.replicate ⌊M 2 j⌋₊ 2 := rfl
@[simp, grind =] theorem matrixToSubst_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    matrixToSubst M j =
      List.replicate ⌊M 0 j⌋₊ 0 ++ List.replicate ⌊M 1 j⌋₊ 1 ++ List.replicate ⌊M 2 j⌋₊ 2 := rfl
/-- `matrixToSubst M` has abelianization matrix `M` for nonnegative integer matrices `M`. -/
theorem abelianizationSubst_matrixToSubst {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j : Fin 3, ∃ n : ℕ, M i j = n) : abelianizationSubst (matrixToSubst M) = M := by
  ext i j; rw [abelianizationSubst_apply, matrixToSubst_apply]
  obtain ⟨n0, hn0⟩ := hM 0 j; obtain ⟨n1, hn1⟩ := hM 1 j; obtain ⟨n2, hn2⟩ := hM 2 j
  rw [hn0, hn1, hn2, Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast]
  fin_cases i <;> simp [List.count_append, List.count_replicate, hn0, hn1, hn2]
/-- Permutation `σ ∈ S₃` viewed as a length-1 substitution `a ↦ [σ a]`. -/
def permSubst (σ : Equiv.Perm (Fin 3)) : Substitution (Fin 3) := fun a ↦ [σ a]
theorem permSubst_def (σ : Equiv.Perm (Fin 3)) : permSubst σ = fun a ↦ [σ a] := rfl
@[simp, grind =] theorem permSubst_apply (σ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    permSubst σ a = [σ a] := rfl
/-- Base substitution `S₀(e, e, e) : 1 ↦ 2, 2 ↦ 3, 3 ↦ 13` (0-indexed). -/
def tripSubst0EEE (a : Fin 3) : List (Fin 3) :=
  if a = 0 then [1] else if a = 1 then [2] else [0, 2]
theorem tripSubst0EEE_def (a : Fin 3) :
    tripSubst0EEE a = if a = 0 then [1] else if a = 1 then [2] else [0, 2] := rfl
@[simp, grind =] theorem tripSubst0EEE_apply (a : Fin 3) :
    tripSubst0EEE a = if a = 0 then [1] else if a = 1 then [2] else [0, 2] := rfl
/-- Base substitution `S₁(e, e, e) : 1 ↦ 1, 2 ↦ 2, 3 ↦ 13` (0-indexed). -/
def tripSubst1EEE (a : Fin 3) : List (Fin 3) := if a = 2 then [0, 2] else [a]
theorem tripSubst1EEE_def (a : Fin 3) :
    tripSubst1EEE a = if a = 2 then [0, 2] else [a] := rfl
@[simp, grind =] theorem tripSubst1EEE_apply (a : Fin 3) :
    tripSubst1EEE a = if a = 2 then [0, 2] else [a] := rfl
/-- First TRIP substitution `S₀(σ, τ₀, τ₁) = σ ∘ S₀(e, e, e) ∘ τ₀`. -/
def tripSubst0 (σ τ₀ _τ₁ : Equiv.Perm (Fin 3)) : Substitution (Fin 3) :=
  compSubst (permSubst σ) (compSubst tripSubst0EEE (permSubst τ₀))
theorem tripSubst0_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubst0 σ τ₀ τ₁ = compSubst (permSubst σ) (compSubst tripSubst0EEE (permSubst τ₀)) := rfl
@[simp, grind =] theorem tripSubst0_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    tripSubst0 σ τ₀ τ₁ a =
      compSubst (permSubst σ) (compSubst tripSubst0EEE (permSubst τ₀)) a := rfl
/-- Second TRIP substitution `S₁(σ, τ₀, τ₁) = σ ∘ S₁(e, e, e) ∘ τ₁`. -/
def tripSubst1 (σ _τ₀ τ₁ : Equiv.Perm (Fin 3)) : Substitution (Fin 3) :=
  compSubst (permSubst σ) (compSubst tripSubst1EEE (permSubst τ₁))
theorem tripSubst1_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubst1 σ τ₀ τ₁ = compSubst (permSubst σ) (compSubst tripSubst1EEE (permSubst τ₁)) := rfl
@[simp, grind =] theorem tripSubst1_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    tripSubst1 σ τ₀ τ₁ a =
      compSubst (permSubst σ) (compSubst tripSubst1EEE (permSubst τ₁)) a := rfl
/-- Indexed family `S_i(σ, τ₀, τ₁)` of TRIP substitutions for `i : Fin 2`. -/
def tripSubst (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) : Substitution (Fin 3) :=
  if i = 0 then tripSubst0 σ τ₀ τ₁ else tripSubst1 σ τ₀ τ₁
theorem tripSubst_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    tripSubst σ τ₀ τ₁ i = if i = 0 then tripSubst0 σ τ₀ τ₁ else tripSubst1 σ τ₀ τ₁ := rfl
@[simp, grind =] theorem tripSubst_zero (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubst σ τ₀ τ₁ 0 = tripSubst0 σ τ₀ τ₁ := rfl
@[simp, grind =] theorem tripSubst_one (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubst σ τ₀ τ₁ 1 = tripSubst1 σ τ₀ τ₁ := rfl
/-- Gauss substitution `S_k^G(σ, τ₀, τ₁) = S₁(σ, τ₀, τ₁)^k ∘ S₀(σ, τ₀, τ₁)`. -/
def tripGaussSubst (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (k : ℕ) : Substitution (Fin 3) :=
  compSubst (iterSubst (tripSubst1 σ τ₀ τ₁) k) (tripSubst0 σ τ₀ τ₁)
theorem tripGaussSubst_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (k : ℕ) : tripGaussSubst σ τ₀ τ₁ k =
    compSubst (iterSubst (tripSubst1 σ τ₀ τ₁) k) (tripSubst0 σ τ₀ τ₁) := rfl
@[simp, grind =] theorem tripGaussSubst_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (k : ℕ) (a : Fin 3) :
    tripGaussSubst σ τ₀ τ₁ k a =
      compSubst (iterSubst (tripSubst1 σ τ₀ τ₁) k) (tripSubst0 σ τ₀ τ₁) a := rfl
private lemma abelianizationSubst_permSubst (σ : Equiv.Perm (Fin 3)) :
    abelianizationSubst (permSubst σ) = permMatrix σ := by
  ext i j; rw [abelianizationSubst_apply, permSubst_apply, permMatrix_apply]
  by_cases h : σ j = i <;> simp [h]
/-- The abelianization of `S₀(σ, τ₀, τ₁)` equals `F₀(σ, τ₀, τ₁)`. -/
theorem abelianizationSubst_tripSubst0 (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    abelianizationSubst (tripSubst0 σ τ₀ τ₁) = tripMatrix0 σ τ₀ τ₁ := by
  have h0 : abelianizationSubst tripSubst0EEE = fareyMatrix0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [abelianizationSubst_apply]
  rw [tripSubst0, abel_compSubst, abel_compSubst, abelianizationSubst_permSubst, h0,
    abelianizationSubst_permSubst, tripMatrix0, Matrix.mul_assoc]
/-- The abelianization of `S₁(σ, τ₀, τ₁)` equals `F₁(σ, τ₀, τ₁)`. -/
theorem abelianizationSubst_tripSubst1 (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    abelianizationSubst (tripSubst1 σ τ₀ τ₁) = tripMatrix1 σ τ₀ τ₁ := by
  have h1 : abelianizationSubst tripSubst1EEE = fareyMatrix1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [abelianizationSubst_apply]
  rw [tripSubst1, abel_compSubst, abel_compSubst, abelianizationSubst_permSubst, h1,
    abelianizationSubst_permSubst, tripMatrix1, Matrix.mul_assoc]
theorem abelianizationSubst_tripSubst (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    abelianizationSubst (tripSubst σ τ₀ τ₁ i) = tripMatrix σ τ₀ τ₁ i := by
  fin_cases i <;> first
    | exact abelianizationSubst_tripSubst0 σ τ₀ τ₁ | exact abelianizationSubst_tripSubst1 σ τ₀ τ₁
theorem tripSubst_nonErasing (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (b : Fin 2) :
    NonErasing (tripSubst σ τ₀ τ₁ b) := fun a ↦ by
  simp only [tripSubst_def, tripSubst0, tripSubst1]; repeat' split_ifs <;> simp

/-! ### 7. Primitivity, Coding-Sequence Languages, and Main Propositions -/

/-- A coding sequence `σ` is primitive if every block product `M_m ⋯ M_{n-1}` is eventually
strictly positive entrywise. -/
def IsPrimitiveCodingSeq (σ : ℕ → Substitution (Fin 3)) : Prop := ∀ m, ∃ n, m < n ∧
  ∀ i j, 0 < ((List.range (n - m)).map (fun k ↦ abelianizationSubst (σ (m + k)))).prod i j
theorem isPrimitiveCodingSeq_def (σ : ℕ → Substitution (Fin 3)) : IsPrimitiveCodingSeq σ = ∀ m,
    ∃ n, m < n ∧ ∀ i j,
      0 < ((List.range (n - m)).map (fun k ↦ abelianizationSubst (σ (m + k)))).prod i j := rfl
@[simp, grind =] theorem isPrimitiveCodingSeq_iff (σ : ℕ → Substitution (Fin 3)) :
    IsPrimitiveCodingSeq σ ↔ ∀ m, ∃ n, m < n ∧ ∀ i j,
      0 < ((List.range (n - m)).map (fun k ↦ abelianizationSubst (σ (m + k)))).prod i j := Iff.rfl
/-- Language `L(σ)` associated directly to a coding sequence `σ` as a `Set (List (Fin 3))`. -/
def codingLanguageSet (σ : ℕ → Substitution (Fin 3)) : Set (List (Fin 3)) :=
  {w | ∃ n c, w <:+: codingSubst σ n c}
theorem codingLanguageSet_def (σ : ℕ → Substitution (Fin 3)) :
    codingLanguageSet σ = {w | ∃ n c, w <:+: codingSubst σ n c} := rfl
@[simp, grind =] theorem mem_codingLanguageSet_iff (σ : ℕ → Substitution (Fin 3))
    (w : List (Fin 3)) : w ∈ codingLanguageSet σ ↔ ∃ n c, w <:+: codingSubst σ n c := Iff.rfl
/-- Factorial `Language (Fin 3)` associated directly to a coding sequence `σ`. -/
def codingLanguage (σ : ℕ → Substitution (Fin 3)) : Language (Fin 3) where
  carrier := codingLanguageSet σ
  factor_closed x v y := by
    rintro ⟨n, c, hinf⟩
    have hv : v <:+: x ++ v ++ y := ⟨x, y, by simp⟩
    exact ⟨n, c, hv.trans hinf⟩
theorem codingLanguage_def (σ : ℕ → Substitution (Fin 3)) :
    (codingLanguage σ : Set (List (Fin 3))) = codingLanguageSet σ := rfl
@[simp, grind =] theorem mem_codingLanguage_iff (σ : ℕ → Substitution (Fin 3))
    (w : List (Fin 3)) : w ∈ codingLanguage σ ↔ ∃ n c, w <:+: codingSubst σ n c := Iff.rfl
theorem nil_mem_codingLanguage (σ : ℕ → Substitution (Fin 3)) : [] ∈ codingLanguage σ :=
  ⟨0, 0, List.nil_infix⟩
/-- Factor language `L(u)` of an infinite word `u : InfWord3` as a `Set (List (Fin 3))`. -/
def wordFactorsSet (u : InfWord3) : Set (List (Fin 3)) := {w | List.IsFactorOfInf w u}
theorem wordFactorsSet_def (u : InfWord3) : wordFactorsSet u = {w | List.IsFactorOfInf w u} := rfl
@[simp, grind =] theorem mem_wordFactorsSet_iff (u : InfWord3) (w : List (Fin 3)) :
    w ∈ wordFactorsSet u ↔ List.IsFactorOfInf w u := Iff.rfl
private lemma desubst_codingSubst {u : InfWord3} {σ : ℕ → Substitution (Fin 3)}
    (hu : HasCodingSeq u σ) :
    ∃ w : ℕ → InfWord3, ∀ m : ℕ, u = substInfWord (codingSubst σ m) (w m) := by
  rcases hu with ⟨hnoner, w, hw0, hwm⟩; refine ⟨w, fun m ↦ ?_⟩
  induction m with
  | zero =>
    ext n; rw [codingSubst_zero, substInfWord_apply, hw0]
    have h : substWord List.singleton (List.infSlice u 0 (n + 1)) = List.infSlice u 0 (n + 1) := by
      induction (List.infSlice u 0 (n + 1)) with
      | nil => rfl
      | cons a l ih => rw [substWord_cons, ih]; rfl
    have hlen : n < (substWord List.singleton (List.infSlice u 0 (n + 1))).length := by
      rw [h, List.length_infSlice]; omega
    rw [dite_eq_left_of_eq_true (eq_true hlen)]
    simp only [h, List.getElem_infSlice, Nat.zero_add]
  | succ m ih => rw [codingSubst_succ, substInfWord_comp (codingSubst_nonErasing hnoner m)
      (hnoner m), ← hwm m, ← ih]
theorem abel_codingSubst (σ : ℕ → Substitution (Fin 3)) (n : ℕ) :
    abelianizationSubst (codingSubst σ n) =
      ((List.range n).map (fun k ↦ abelianizationSubst (σ k))).prod := by
  induction n with
  | zero =>
    ext i j
    rw [codingSubst_zero, abelianizationSubst_apply, List.range_zero, List.map_nil,
      List.prod_nil, Matrix.one_apply]
    change (([j] : List (Fin 3)).count i : ℝ) = _
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [codingSubst_succ, abel_compSubst, ih, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
private lemma length_substWord_eq (σ : Substitution (Fin 3)) (v : List (Fin 3)) :
    (substWord σ v).length = ∑ c : Fin 3, v.count c * (σ c).length := by
  induction v with
  | nil => simp
  | cons a v ih => rw [substWord_cons, List.length_append, ih, sum_count_mul_nat]
/-- Any `S(σ, τ₀, τ₁)`-adic sequence whose coding sequence defines nested cylinder triangles
intersecting in a single point `x` has frequency vector `x`. -/
theorem tendsto_freq_of_iInter_tripCylinderTriangle_eq_singleton
    {σ τ₀ τ₁ : Equiv.Perm (Fin 3)} {seq : ℕ → Fin 2} {x : Fin 3 → ℝ} {u : InfWord3}
    (hinter : (⋂ m : ℕ, tripCylinderTriangle σ τ₀ τ₁ (List.infSlice seq 0 m)) = {x})
    (hu : HasCodingSeq u (fun m ↦ tripSubst σ τ₀ τ₁ (seq m))) : HasFreqVector u x := by
  let T := tripCylinderTriangle σ τ₀ τ₁; let M := tripCylinderMatrix σ τ₀ τ₁
  have hx_tri : x ∈ projectiveTriangle := by
    have h0 := Set.mem_iInter.mp (hinter ▸ Set.mem_singleton x) 0
    rw [List.infSlice_zero_right, tripCylinderTriangle_def] at h0; exact h0.2
  have hx_le_one : ∀ i : Fin 3, x i ≤ 1 := fun i ↦
    hx_tri.2 ▸ Finset.single_le_sum (fun j _ ↦ hx_tri.1 j) (Finset.mem_univ i)
  obtain ⟨w, hw⟩ := desubst_codingSubst hu
  have hinv_cyl : ∀ u2 : List (Fin 2), ∃ M_inv, M u2 * M_inv = 1 ∧ M_inv * M u2 = 1 := by
    intro u2; induction u2 with
    | nil => exact ⟨1, by simp [M], by simp [M]⟩
    | cons b u2 ih =>
      rcases ih with ⟨W_inv, hW1, hW2⟩
      obtain ⟨B_inv, hB1, hB2⟩ : ∃ B_inv, tripMatrix σ τ₀ τ₁ b * B_inv = 1 ∧
          B_inv * tripMatrix σ τ₀ τ₁ b = 1 := by
        fin_cases b <;> first
          | exact perm_mul_has_inv σ τ₀ fareyMatrix0_mul_inv fareyMatrix0_inv_mul
          | exact perm_mul_has_inv σ τ₁ fareyMatrix1_mul_inv fareyMatrix1_inv_mul
      have hc : M (b :: u2) = tripMatrix σ τ₀ τ₁ b * M u2 := by simp [M, tripCylinderMatrix]
      exact ⟨W_inv * B_inv,
        by rw [hc, Matrix.mul_assoc, ← Matrix.mul_assoc _ W_inv, hW1, Matrix.one_mul, hB1],
        by rw [hc, Matrix.mul_assoc, ← Matrix.mul_assoc B_inv, hB2, Matrix.one_mul, hW2]⟩
  have hnonneg_cyl : ∀ u2 i j, 0 ≤ M u2 i j := fun u2 ↦ by
    induction u2 with
    | nil =>
      intro i j; simp only [M, tripCylinderMatrix_nil, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]
    | cons b u2 ih =>
      intro i j; rw [show M (b :: u2) = tripMatrix σ τ₀ τ₁ b * M u2 by simp [M, tripCylinderMatrix]]
      exact matrix_mul_nonneg (tripMatrix_nonneg σ τ₀ τ₁ b) ih i j
  have hcompact_tri : IsCompact projectiveTriangle := by
    have hclosed : IsClosed projectiveTriangle := by
      have h1 : IsClosed {y : Fin 3 → ℝ | ∀ j, 0 ≤ y j} := by
        rw [Set.ofPred_forall]; exact isClosed_iInter fun j ↦
          isClosed_le continuous_const (continuous_apply j)
      rw [projectiveTriangle_def]; refine h1.and ?_
      rw [show {y : Fin 3 → ℝ | ∑ j, y j = 1} = (fun y : Fin 3 → ℝ ↦
          y 0 + (y 1 + y 2)) ⁻¹' {1} from by ext y; simp [Fin.sum_univ_three, add_assoc]]
      exact isClosed_singleton.preimage
        ((continuous_apply 0).add ((continuous_apply 1).add (continuous_apply 2)))
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed fun y hy j _ ↦
      ⟨hy.1 j, hy.2 ▸ Finset.single_le_sum (fun k _ ↦ hy.1 k) (Finset.mem_univ j)⟩
  have hclosed_cyl : ∀ u2, IsClosed (T u2) := fun u2 ↦ by
    change IsClosed (tripCylinderTriangle σ τ₀ τ₁ u2)
    rw [tripCylinderTriangle_def, tripCylinderCone_def]; obtain ⟨M_inv, h1, h2⟩ := hinv_cyl u2
    have heq : coneOfMatrix (M u2) = ⋂ j : Fin 3, {y | 0 ≤ (M_inv *ᵥ y) j} := by
      ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact mem_coneOfMatrix_of_inv h1 h2
    refine (heq ▸ isClosed_iInter fun j ↦ ?_).inter hcompact_tri.isClosed
    rw [show {y : Fin 3 → ℝ | 0 ≤ (M_inv *ᵥ y) j} = (fun y : Fin 3 → ℝ ↦ M_inv j 0 * y 0 +
        (M_inv j 1 * y 1 + M_inv j 2 * y 2)) ⁻¹' Set.Ici 0 from by
      ext y; simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three, add_assoc]]
    exact isClosed_Ici.preimage ((continuous_const.mul (continuous_apply 0)).add
      ((continuous_const.mul (continuous_apply 1)).add (continuous_const.mul (continuous_apply 2))))
  have hanti_cyl : ∀ {m n}, m ≤ n →
      T (List.infSlice seq 0 n) ⊆ T (List.infSlice seq 0 m) := by
    rintro m n hmn y ⟨⟨a, ha, rfl⟩, htri⟩
    refine ⟨⟨M (List.infSlice seq m (n - m)) *ᵥ a, fun j ↦ ?_, ?_⟩, htri⟩
    · rw [Matrix.mulVec_apply, dotProduct]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hnonneg_cyl _ j k) (ha k)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [Nat.add_sub_cancel_left, List.infSlice_add, Nat.zero_add]; simp [M, Matrix.mulVec_mulVec]
  rw [hasFreqVector_iff]; intro i; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨R, hKR⟩ : ∃ R : ℕ, T (List.infSlice seq 0 R) ⊆ Metric.ball x (ε / 2) := by
    let Z : ℕ → Set (Fin 3 → ℝ) := fun m ↦ T (List.infSlice seq 0 m) \ Metric.ball x (ε / 2)
    have hZ_disj : Disjoint projectiveTriangle (⋂ m : ℕ, Z m) := by
      rw [Set.disjoint_left]; intro y _ hyZ
      have hy_in : y ∈ ⋂ m : ℕ, T (List.infSlice seq 0 m) :=
        Set.mem_iInter.mpr fun m ↦ (Set.mem_iInter.mp hyZ m).1
      rw [hinter] at hy_in; obtain rfl := Set.mem_singleton_iff.mp hy_in
      exact (Set.mem_iInter.mp hyZ 0).2 (Metric.mem_ball_self (half_pos hε))
    obtain ⟨fin, hfin⟩ := hcompact_tri.elim_finite_subfamily_closed Z
      (fun m ↦ (hclosed_cyl _).sdiff Metric.isOpen_ball) hZ_disj
    refine ⟨fin.sup id, fun y hyR ↦ ?_⟩; by_contra hy_not
    exact Set.disjoint_left.mp hfin hyR.2 (Set.mem_iInter₂.mpr fun m hm ↦
      ⟨hanti_cyl (Finset.le_sup (f := id) hm) hyR, hy_not⟩)
  let subR := codingSubst (fun k ↦ tripSubst σ τ₀ τ₁ (seq k)) R
  have hsubR_ne : NonErasing subR := codingSubst_nonErasing hu.1 R
  let L : Fin 3 → ℝ := fun c ↦ ((subR c).length : ℝ)
  let C : Fin 3 → ℝ := fun c ↦ ((subR c).count i : ℝ)
  have hcol : ∀ c : Fin 3, |C c - L c * x i| ≤ (ε / 2) * L c := fun c ↦ by
    have hmem : (L c)⁻¹ • abelianizationVec (subR c) ∈ T (List.infSlice seq 0 R) := by
      have hmat : abelianizationSubst subR = M (List.infSlice seq 0 R) := by
        rw [abel_codingSubst]
        simp [M, tripCylinderMatrix_def, List.infSlice_def, Function.comp_def,
          abelianizationSubst_tripSubst]
      refine ⟨⟨(L c)⁻¹ • abelianizationVec [c], fun j ↦ mul_nonneg
        (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _), ?_⟩,
        fun j ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _), ?_⟩
      · change (L c)⁻¹ • abelianizationVec (subR c) =
            M (List.infSlice seq 0 R) *ᵥ ((L c)⁻¹ • abelianizationVec [c])
        rw [Matrix.mulVec_smul, ← hmat, ← abel_substWord, substWord_singleton]
      · have hsum : ∀ u3 : List (Fin 3), ∑ j : Fin 3, u3.count j = u3.length := fun u3 ↦ by
          induction u3 with
          | nil => simp
          | cons a u3 ih => simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih,
              List.length_cons, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, abelianizationVec_apply,
          ← Nat.cast_sum, hsum]
        exact inv_mul_cancel₀ (Nat.cast_pos.mpr (hsubR_ne.length_pos c)).ne'
    have hball := hKR hmem; rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hε)] at hball
    have hi := (hball i).le
    rw [Real.dist_eq, Pi.smul_apply, smul_eq_mul, abelianizationVec_apply] at hi
    have hp : 0 < L c := Nat.cast_pos.mpr (hsubR_ne.length_pos c)
    have hmul : |L c * ((L c)⁻¹ * C c - x i)| ≤ L c * (ε / 2) := by
      rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left hi hp.le
    rw [mul_sub, mul_inv_cancel_left₀ hp.ne'] at hmul; rwa [mul_comm (L c) (ε / 2)] at hmul
  set Mmax : ℕ := max ((subR 0).length) (max ((subR 1).length) ((subR 2).length))
  have hMmax : ∀ c : Fin 3, (subR c).length ≤ Mmax := fun c ↦ by
    fin_cases c <;> simp [Mmax, le_max_iff]
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * (Mmax : ℝ) / ε); refine ⟨max N0 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨t, hLt, hdecomp⟩ : ∃ t : ℕ, (substWord subR (List.infSlice (w R) 0 t)).length ≤ n ∧
      List.infSlice u 0 n = substWord subR (List.infSlice (w R) 0 t) ++
        (subR (w R t)).take (n - (substWord subR (List.infSlice (w R) 0 t)).length) := by
    let K : ℕ → ℕ := fun k ↦ (substWord subR (List.infSlice (w R) 0 k)).length
    have hLn : n < K (n + 1) := lt_of_lt_of_le (by rw [List.length_infSlice]; omega)
      (length_le_length_substWord hsubR_ne (List.infSlice (w R) 0 (n + 1)))
    let S := (Finset.range (n + 1)).filter (fun k ↦ K k ≤ n)
    have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), by simp [K]⟩
    set t := S.max' ⟨0, h0⟩; have ht_mem := Finset.mem_filter.mp (S.max'_mem ⟨0, h0⟩)
    have ht_lt : t < n + 1 := Finset.mem_range.mp ht_mem.1
    have hLt1 : n < K (t + 1) := by
      by_cases htn : t = n
      · rwa [htn]
      · by_contra! hle; exact absurd (S.le_max' (t + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hle⟩)) (by omega)
    have hpref : List.infSlice u 0 (K (t + 1)) =
        substWord subR (List.infSlice (w R) 0 t) ++ subR (w R t) := by
      rw [hw R, infSlice_substInfWord_prefix hsubR_ne (w R) (t + 1), List.infSlice_succ,
        Nat.zero_add, substWord_append, substWord_singleton]
    have htake := congrArg (fun l ↦ l.take n) hpref
    rw [List.infSlice_take, Nat.min_eq_left hLt1.le, List.take_append,
      List.take_of_length_le ht_mem.2] at htake
    exact ⟨t, ht_mem.2, htake⟩
  set v := List.infSlice (w R) 0 t; set q := (subR (w R t)).take (n - (substWord subR v).length)
  have hlen_n : n = (substWord subR v).length + q.length := by
    have := congrArg List.length hdecomp; rwa [List.length_infSlice, List.length_append] at this
  have hq_le : q.length ≤ Mmax :=
    (List.length_take).symm ▸ le_trans (min_le_right _ _) (hMmax (w R t))
  have hcnt : ∀ u3 : List (Fin 3),
      (substWord subR u3).count i = ∑ c : Fin 3, u3.count c * (subR c).count i := fun u3 ↦ by
    induction u3 with
    | nil => simp
    | cons a u3 ih => rw [substWord_cons, List.count_append, ih, sum_count_mul_nat]
  have hdiff : ((List.infSlice u 0 n).count i : ℝ) - (n : ℝ) * x i = (∑ c : Fin 3,
      (v.count c : ℝ) * (C c - L c * x i)) + ((q.count i : ℝ) - (q.length : ℝ) * x i) := by
    rw [hdecomp, List.count_append, hlen_n]; simp only [Nat.cast_add, hcnt,
      length_substWord_eq, Nat.cast_sum, Nat.cast_mul, add_mul, Finset.sum_mul, L, C]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_; ring
  have ht1 : |∑ c : Fin 3, (v.count c : ℝ) * (C c - L c * x i)| ≤ (ε / 2) * (n : ℝ) := by
    calc |∑ c : Fin 3, (v.count c : ℝ) * (C c - L c * x i)|
        ≤ ∑ c : Fin 3, (v.count c : ℝ) * |C c - L c * x i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun c _ ↦ by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)])
      _ ≤ ∑ c : Fin 3, (v.count c : ℝ) * ((ε / 2) * L c) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hcol c) (Nat.cast_nonneg _)
      _ = (ε / 2) * ((substWord subR v).length : ℝ) := by
          rw [length_substWord_eq, Nat.cast_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [Nat.cast_mul]; ring
      _ ≤ (ε / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hLt) (by positivity)
  have ht2 : |(q.count i : ℝ) - (q.length : ℝ) * x i| < (ε / 2) * (n : ℝ) := by
    have hq_cnt : (q.count i : ℝ) ≤ q.length := Nat.cast_le.mpr List.count_le_length
    have hq_abs : |(q.count i : ℝ) - (q.length : ℝ) * x i| ≤ (q.length : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith [hx_le_one i, hx_tri.1 i,
        Nat.cast_nonneg (α := ℝ) (q.count i), Nat.cast_nonneg (α := ℝ) q.length]
    have hM_lt : (Mmax : ℝ) < (ε / 2) * (n : ℝ) := by
      have hlt : 2 * (Mmax : ℝ) / ε < n := lt_of_lt_of_le hN0 (Nat.cast_le.mpr (by omega))
      rw [div_lt_iff₀ hε] at hlt; linarith
    exact lt_of_le_of_lt (hq_abs.trans (Nat.cast_le.mpr hq_le)) hM_lt
  rw [Real.dist_eq, show ((List.infSlice u 0 n).count i : ℝ) / (n : ℝ) - x i =
      (((List.infSlice u 0 n).count i : ℝ) - (n : ℝ) * x i) / (n : ℝ) by field_simp,
    abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos, hdiff]
  linarith [abs_add_le (∑ c : Fin 3, (v.count c : ℝ) * (C c - L c * x i))
    ((q.count i : ℝ) - (q.length : ℝ) * x i)]
/-- For any singly-generated infinite word `u` with coding sequence `σ`, `L(u) ⊆ L(σ)`. -/
theorem wordFactorsSet_subset_codingLanguageSet
    {σ : ℕ → Substitution (Fin 3)} {u : InfWord3} (hsg : IsSinglyGenerated σ u) :
    wordFactorsSet u ⊆ codingLanguageSet σ := by
  intro w hw; rw [mem_wordFactorsSet_iff, List.isFactorOfInf_iff] at hw; rcases hw with ⟨i, hi⟩
  obtain ⟨c, m, hpref⟩ := hsg (i + w.length); refine ⟨m, c, ?_⟩
  have hinf : w <:+: List.infSlice u 0 (i + w.length) := by
    have hadd := List.infSlice_add u 0 i w.length; rw [Nat.zero_add, hi] at hadd
    exact ⟨List.infSlice u 0 i, [], by simp [hadd]⟩
  exact hinf.trans hpref.isInfix
/-- For a singly-generated `S`-adic word `u` with primitive coding sequence `σ`, `L(u) = L(σ)`. -/
theorem wordFactorsSet_eq_codingLanguageSet_of_primitive
    {σ : ℕ → Substitution (Fin 3)} {u : InfWord3}
    (hu : HasCodingSeq u σ) (hsg : IsSinglyGenerated σ u) (hprim : IsPrimitiveCodingSeq σ) :
    wordFactorsSet u = codingLanguageSet σ := by
  refine Set.Subset.antisymm (wordFactorsSet_subset_codingLanguageSet hsg) ?_
  intro w hw; rw [mem_codingLanguageSet_iff] at hw; rcases hw with ⟨m, c, hw_inf⟩
  obtain ⟨n, hmn, hpos⟩ := hprim m; obtain ⟨seqW, hseqW⟩ := desubst_codingSubst hu
  have hnoner_n : NonErasing (codingSubst σ n) := codingSubst_nonErasing hu.1 n
  let j : Fin 3 := seqW n 0
  have hj_pref : codingSubst σ n j <+: List.infSlice u 0 (codingSubst σ n j).length := by
    have hpref := infSlice_substInfWord_prefix hnoner_n (seqW n) 1
    rw [← hseqW n, List.infSlice_one, substWord_singleton] at hpref; rw [hpref]
  have hadd_subst : ∀ r, codingSubst σ (m + r) =
      compSubst (codingSubst σ m) (codingSubst (fun k ↦ σ (m + k)) r) := fun r ↦ by
    induction r with
    | zero => funext a; rw [Nat.add_zero, compSubst_apply, codingSubst_zero]
              exact (substWord_singleton (codingSubst σ m) a).symm
    | succ r ih => rw [← add_assoc, codingSubst_succ, ih, codingSubst_succ]
                   funext a; simp only [compSubst_apply, substWord_compSubst]
  have hdecomp : codingSubst σ n j =
      substWord (codingSubst σ m) (codingSubst (fun k ↦ σ (m + k)) (n - m) j) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hmn.le, hadd_subst, compSubst_apply]
  have hc_mem : c ∈ codingSubst (fun k ↦ σ (m + k)) (n - m) j := by
    rw [← List.count_pos_iff]; have hc_real : (0 : ℝ) <
        ((codingSubst (fun k ↦ σ (m + k)) (n - m) j).count c : ℝ) := by
      have hpos_cj := hpos c j; rwa [← abel_codingSubst, abelianizationSubst_apply] at hpos_cj
    exact Nat.cast_pos.mp hc_real
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hc_mem
  have hc_inf : codingSubst σ m c <:+: codingSubst σ n j := by
    rw [hdecomp, hpq, substWord_append, substWord_cons]
    exact ⟨substWord (codingSubst σ m) p, substWord (codingSubst σ m) q,
      by simp [List.append_assoc]⟩
  rw [mem_wordFactorsSet_iff]
  exact List.isFactorOfInf_of_infix_infSlice ((hw_inf.trans hc_inf).trans hj_pref.isInfix)
/-- `wordLanguage u` equals `codingLanguage σ` for a singly-generated `S`-adic word `u` with
primitive coding sequence `σ`. -/
theorem wordLanguage_eq_codingLanguage_of_primitive
    {σ : ℕ → Substitution (Fin 3)} {u : InfWord3}
    (hu : HasCodingSeq u σ) (hsg : IsSinglyGenerated σ u) (hprim : IsPrimitiveCodingSeq σ) :
    wordLanguage u = codingLanguage σ := by
  ext w; simp only [mem_wordLanguage_iff, mem_codingLanguage_iff]
  have heq := Set.ext_iff.mp (wordFactorsSet_eq_codingLanguageSet_of_primitive hu hsg hprim) w
  rw [mem_wordFactorsSet_iff, List.isFactorOfInf_iff, mem_codingLanguageSet_iff] at heq
  simpa [InfiniteWord.infSlice_def, List.infSlice_eq_ofFn] using heq

end Papers.arxiv_2410_02032

