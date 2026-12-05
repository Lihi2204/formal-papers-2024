module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14677.SpinorRepEngine

/-!
# Shared Row-Monomial Representation and Table Verification Helpers

This module provides reusable helper theorems specialized to row-monomial generator matrices,
signature-blade index sets, scalar traces of 1-, 2-, and 3-factor idempotents, division-ring
column-span bases, and block-diagonal matrix expansions used across all 27 real and 25 complex
spinor data tables of A. Acus and A. Dargys, `arXiv:2412.14677v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14677.posIndexFinset_zero` .. `posIndexFinset_three` and
  `Papers.arxiv_2412_14677.negIndexFinset_zero` .. `negIndexFinset_three`: explicit finset
  identifications for the positive- and negative-signature blade sandwiches in Row 7.
* `Papers.arxiv_2412_14677.scalarTrace_involutionFactor_real`,
  `Papers.arxiv_2412_14677.scalarTrace_involutionFactor_mul2_real`,
  `Papers.arxiv_2412_14677.scalarTrace_involutionFactor_mul3_real` (and complex counterparts):
  scalar part evaluations $2^{-k}$ for 1-, 2-, and 3-factor blade idempotents.
* `Papers.arxiv_2412_14677.monoGenLiftReal`, `Papers.arxiv_2412_14677.monoGenEquivReal`,
  `Papers.arxiv_2412_14677.monoGenLiftRealProd`, `Papers.arxiv_2412_14677.monoGenEquivRealProd`,
  `Papers.arxiv_2412_14677.monoGenLiftComplex`, `Papers.arxiv_2412_14677.monoGenEquivComplex`,
  `Papers.arxiv_2412_14677.monoGenLiftComplexProd`, and
  `Papers.arxiv_2412_14677.monoGenEquivComplexProd`: pointwise row-monomial Clifford lift and
  isomorphism constructors.
* `Papers.arxiv_2412_14677.colSpan_of_basis_real`,
  `Papers.arxiv_2412_14677.colSpan_of_basis_quat`, and
  `Papers.arxiv_2412_14677.colSpan_of_basis_complex`: division-ring column-span builders.

## Source correspondence

* `AlgebraicSpinors.tex` Section III (`\label{realGAspinors}`, lines 376–415): common structure
  of items 1–7 across all real and complex spinor tables.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff

/-- Scoped `StarModule ℝ ℍ[ℝ]` instance for real Clifford quaternion matrix representations. -/
scoped instance instStarModuleRealQuat : StarModule ℝ ℍ[ℝ] where
  star_smul r q := by ext <;> simp

/-! ### Explicit positive/negative signature index finsets -/

theorem posIndexFinset_zero (q : ℕ) : posIndexFinset 0 q = ∅ :=
  Finset.card_eq_zero.mp (card_posIndexFinset 0 q)

theorem negIndexFinset_zero (p : ℕ) : negIndexFinset p 0 = ∅ :=
  Finset.card_eq_zero.mp (card_negIndexFinset p 0)

theorem posIndexFinset_one (q : ℕ) : posIndexFinset 1 q = {0} := by
  ext i
  simp only [mem_posIndexFinset, Finset.mem_singleton]
  exact ⟨fun hi ↦ Fin.ext (by change (i : ℕ) = 0; omega), fun h ↦ by subst h; simp⟩

theorem posIndexFinset_two (q : ℕ) : posIndexFinset 2 q = {0, 1} := by
  ext i
  simp only [mem_posIndexFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hi ↦ ?_, ?_⟩
  · by_cases h0 : (i : ℕ) = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + q)]; omega))
  · rintro (rfl | rfl)
    · simp
    · simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + q)]

theorem posIndexFinset_three (q : ℕ) : posIndexFinset 3 q = {0, 1, 2} := by
  ext i
  simp only [mem_posIndexFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hi ↦ ?_, ?_⟩
  · by_cases h0 : (i : ℕ) = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : (i : ℕ) = 1
      · exact Or.inr (Or.inl (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 3 + q)]; omega)))
      · exact Or.inr (Or.inr
          (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < 3 + q)]; omega)))
  · rintro (rfl | rfl | rfl)
    · simp
    · simp [Nat.mod_eq_of_lt (by omega : 1 < 3 + q)]
    · simp [Nat.mod_eq_of_lt (by omega : 2 < 3 + q)]

theorem negIndexFinset_one (p : ℕ) : negIndexFinset p 1 = {⟨p, by omega⟩} := by
  ext i
  simp only [mem_negIndexFinset, Finset.mem_singleton]
  exact ⟨fun hi ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; simp⟩

theorem negIndexFinset_two (p : ℕ) :
    negIndexFinset p 2 = {⟨p, by omega⟩, ⟨p + 1, by omega⟩} := by
  ext i
  simp only [mem_negIndexFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hi ↦ ?_, ?_⟩
  · by_cases h0 : (i : ℕ) = p
    · exact Or.inl (Fin.ext (by dsimp; omega))
    · exact Or.inr (Fin.ext (by dsimp; omega))
  · rintro (rfl | rfl) <;> simp

theorem negIndexFinset_three (p : ℕ) :
    negIndexFinset p 3 = {⟨p, by omega⟩, ⟨p + 1, by omega⟩, ⟨p + 2, by omega⟩} := by
  ext i
  simp only [mem_negIndexFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hi ↦ ?_, ?_⟩
  · by_cases h0 : (i : ℕ) = p
    · exact Or.inl (Fin.ext (by dsimp; omega))
    · by_cases h1 : (i : ℕ) = p + 1
      · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
  · rintro (rfl | rfl | rfl) <;> simp

/-! ### Scalar trace evaluations for 1-, 2-, and 3-factor blade idempotents -/

private lemma scalarTrace_one_real (p q : ℕ) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) (1 : RealCl p q) = 1 := by
  rw [← realBlade_empty p q, scalarTrace_realBlade]
  simp

private lemma scalarTrace_one_complex (p q : ℕ) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (1 : ComplexCl p q) = 1 := by
  rw [← complexBlade_empty p q, scalarTrace_complexBlade]
  simp

theorem scalarTrace_involutionFactor_real {p q : ℕ} {s : Finset (Fin (p + q))} (hs : s ≠ ∅)
    (b : Bool) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
      (involutionFactor (realBlade p q s) b) = (2 : ℝ)⁻¹ := by
  rw [involutionFactor_def, invOf_two_realCl, ← Algebra.smul_def, map_smul, map_add,
    scalarTrace_one_real]
  cases b <;> simp [hs]

theorem scalarTrace_involutionFactor_mul2_real {p q : ℕ}
    {s₁ s₂ : Finset (Fin (p + q))} (h₁ : s₁ ≠ ∅) (h₂ : s₂ ≠ ∅) (h₁₂ : s₁ ∆ s₂ ≠ ∅) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
      (involutionFactor (realBlade p q s₁) true *
        involutionFactor (realBlade p q s₂) true) = (2 : ℝ)⁻¹ ^ 2 := by
  rw [involutionFactor_true, involutionFactor_true, invOf_two_realCl, ← Algebra.smul_def,
    ← Algebra.smul_def, smul_mul_smul_comm]
  have hexp :
      ((1 : RealCl p q) + realBlade p q s₁) * (1 + realBlade p q s₂) =
        1 + realBlade p q s₁ + realBlade p q s₂ +
          bladeMulSign p q s₁ s₂ • realBlade p q (s₁ ∆ s₂) := by
    calc ((1 : RealCl p q) + realBlade p q s₁) * (1 + realBlade p q s₂)
        = 1 + realBlade p q s₁ + realBlade p q s₂ + realBlade p q s₁ * realBlade p q s₂ := by
          noncomm_ring
      _ = _ := by rw [realBlade_mul_realBlade]
  rw [hexp, map_smul, map_add, map_add, map_add, map_smul, scalarTrace_one_real,
    scalarTrace_realBlade, scalarTrace_realBlade, scalarTrace_realBlade]
  simp only [h₁, h₂, h₁₂, ↓reduceIte, add_zero, smul_zero]
  norm_num

theorem scalarTrace_involutionFactor_mul3_real {p q : ℕ}
    {s₁ s₂ s₃ : Finset (Fin (p + q))}
    (h₁ : s₁ ≠ ∅) (h₂ : s₂ ≠ ∅) (h₃ : s₃ ≠ ∅)
    (h₁₂ : s₁ ∆ s₂ ≠ ∅) (h₁₃ : s₁ ∆ s₃ ≠ ∅) (h₂₃ : s₂ ∆ s₃ ≠ ∅)
    (h₁₂₃ : (s₁ ∆ s₂) ∆ s₃ ≠ ∅) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
      (involutionFactor (realBlade p q s₁) true *
        involutionFactor (realBlade p q s₂) true *
        involutionFactor (realBlade p q s₃) true) = (2 : ℝ)⁻¹ ^ 3 := by
  rw [involutionFactor_true, involutionFactor_true, involutionFactor_true, invOf_two_realCl,
    ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_smul_comm,
    smul_mul_smul_comm]
  have hexp :
      ((1 : RealCl p q) + realBlade p q s₁) * (1 + realBlade p q s₂) * (1 + realBlade p q s₃) =
        1 + realBlade p q s₁ + realBlade p q s₂ +
          bladeMulSign p q s₁ s₂ • realBlade p q (s₁ ∆ s₂) +
          realBlade p q s₃ + bladeMulSign p q s₁ s₃ • realBlade p q (s₁ ∆ s₃) +
          bladeMulSign p q s₂ s₃ • realBlade p q (s₂ ∆ s₃) +
          (bladeMulSign p q s₁ s₂ * bladeMulSign p q (s₁ ∆ s₂) s₃) •
            realBlade p q ((s₁ ∆ s₂) ∆ s₃) := by
    calc ((1 : RealCl p q) + realBlade p q s₁) * (1 + realBlade p q s₂) * (1 + realBlade p q s₃)
        = 1 + realBlade p q s₁ + realBlade p q s₂ + realBlade p q s₁ * realBlade p q s₂ +
            realBlade p q s₃ + realBlade p q s₁ * realBlade p q s₃ +
            realBlade p q s₂ * realBlade p q s₃ +
            (realBlade p q s₁ * realBlade p q s₂) * realBlade p q s₃ := by noncomm_ring
      _ = _ := by
          rw [realBlade_mul_realBlade, realBlade_mul_realBlade, realBlade_mul_realBlade,
            smul_mul_assoc, realBlade_mul_realBlade, smul_smul]
  rw [hexp, map_smul, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, scalarTrace_one_real]
  simp only [scalarTrace_realBlade, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, h₁₂₃, ↓reduceIte,
    add_zero, smul_zero]
  norm_num

theorem scalarTrace_involutionFactor_complex {p q : ℕ} (z : ℂ)
    {s : Finset (Fin (p + q))} (hs : s ≠ ∅) (b : Bool) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (involutionFactor (z • complexBlade p q s) b) = (2 : ℂ)⁻¹ := by
  rw [involutionFactor_def, invOf_two_complexCl, ← Algebra.smul_def, map_smul, map_add,
    scalarTrace_one_complex]
  cases b <;> simp [hs]

theorem scalarTrace_involutionFactor_mul2_complex {p q : ℕ} (z₁ z₂ : ℂ)
    {s₁ s₂ : Finset (Fin (p + q))} (h₁ : s₁ ≠ ∅) (h₂ : s₂ ≠ ∅) (h₁₂ : s₁ ∆ s₂ ≠ ∅) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (involutionFactor (z₁ • complexBlade p q s₁) true *
        involutionFactor (z₂ • complexBlade p q s₂) true) = (2 : ℂ)⁻¹ ^ 2 := by
  rw [involutionFactor_true, involutionFactor_true, invOf_two_complexCl, ← Algebra.smul_def,
    ← Algebra.smul_def, smul_mul_smul_comm]
  have hexp :
      ((1 : ComplexCl p q) + z₁ • complexBlade p q s₁) * (1 + z₂ • complexBlade p q s₂) =
        1 + z₁ • complexBlade p q s₁ + z₂ • complexBlade p q s₂ +
          (z₁ * z₂ * (bladeMulSign p q s₁ s₂ : ℂ)) • complexBlade p q (s₁ ∆ s₂) := by
    calc ((1 : ComplexCl p q) + z₁ • complexBlade p q s₁) * (1 + z₂ • complexBlade p q s₂)
        = (1 + z₁ • complexBlade p q s₁) +
            (z₂ • complexBlade p q s₂ +
              (z₁ • complexBlade p q s₁) * (z₂ • complexBlade p q s₂)) := by
          rw [mul_add, mul_one, add_mul, one_mul]
      _ = _ := by
          rw [smul_mul_smul_comm, complexBlade_mul_complexBlade, smul_smul, mul_assoc,
            ← add_assoc]
  rw [hexp, map_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    scalarTrace_one_complex]
  simp only [scalarTrace_complexBlade, h₁, h₂, h₁₂, ↓reduceIte, add_zero, smul_zero]
  norm_num

theorem scalarTrace_involutionFactor_mul3_complex {p q : ℕ} (z₁ z₂ z₃ : ℂ)
    {s₁ s₂ s₃ : Finset (Fin (p + q))}
    (h₁ : s₁ ≠ ∅) (h₂ : s₂ ≠ ∅) (h₃ : s₃ ≠ ∅)
    (h₁₂ : s₁ ∆ s₂ ≠ ∅) (h₁₃ : s₁ ∆ s₃ ≠ ∅) (h₂₃ : s₂ ∆ s₃ ≠ ∅)
    (h₁₂₃ : (s₁ ∆ s₂) ∆ s₃ ≠ ∅) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (involutionFactor (z₁ • complexBlade p q s₁) true *
        involutionFactor (z₂ • complexBlade p q s₂) true *
        involutionFactor (z₃ • complexBlade p q s₃) true) = (2 : ℂ)⁻¹ ^ 3 := by
  rw [involutionFactor_true, involutionFactor_true, involutionFactor_true, invOf_two_complexCl,
    ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_smul_comm,
    smul_mul_smul_comm]
  have hexp :
      ((1 : ComplexCl p q) + z₁ • complexBlade p q s₁) * (1 + z₂ • complexBlade p q s₂) *
          (1 + z₃ • complexBlade p q s₃) =
        1 + z₁ • complexBlade p q s₁ + z₂ • complexBlade p q s₂ +
          (z₁ * z₂ * (bladeMulSign p q s₁ s₂ : ℂ)) • complexBlade p q (s₁ ∆ s₂) +
          z₃ • complexBlade p q s₃ +
          (z₁ * z₃ * (bladeMulSign p q s₁ s₃ : ℂ)) • complexBlade p q (s₁ ∆ s₃) +
          (z₂ * z₃ * (bladeMulSign p q s₂ s₃ : ℂ)) • complexBlade p q (s₂ ∆ s₃) +
          (z₁ * z₂ * (bladeMulSign p q s₁ s₂ : ℂ) * z₃ *
            (bladeMulSign p q (s₁ ∆ s₂) s₃ : ℂ)) • complexBlade p q ((s₁ ∆ s₂) ∆ s₃) := by
    have h12 : ((1 : ComplexCl p q) + z₁ • complexBlade p q s₁) * (1 + z₂ • complexBlade p q s₂) =
        1 + z₁ • complexBlade p q s₁ + z₂ • complexBlade p q s₂ +
          (z₁ • complexBlade p q s₁) * (z₂ • complexBlade p q s₂) := by
      rw [mul_add, mul_one, add_mul, one_mul, ← add_assoc]
    calc ((1 : ComplexCl p q) + z₁ • complexBlade p q s₁) * (1 + z₂ • complexBlade p q s₂) *
            (1 + z₃ • complexBlade p q s₃)
        = 1 + z₁ • complexBlade p q s₁ + z₂ • complexBlade p q s₂ +
            (z₁ • complexBlade p q s₁) * (z₂ • complexBlade p q s₂) +
            z₃ • complexBlade p q s₃ +
            (z₁ • complexBlade p q s₁) * (z₃ • complexBlade p q s₃) +
            (z₂ • complexBlade p q s₂) * (z₃ • complexBlade p q s₃) +
            ((z₁ • complexBlade p q s₁) * (z₂ • complexBlade p q s₂)) *
              (z₃ • complexBlade p q s₃) := by
          rw [h12, mul_add, mul_one]
          simp only [add_mul, one_mul, ← add_assoc]
      _ = _ := by
          rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
            complexBlade_mul_complexBlade, complexBlade_mul_complexBlade,
            complexBlade_mul_complexBlade, smul_smul, smul_smul, smul_smul,
            smul_mul_smul_comm, complexBlade_mul_complexBlade, smul_smul]
  rw [hexp, map_smul, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    scalarTrace_one_complex]
  simp only [scalarTrace_complexBlade, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, h₁₂₃, ↓reduceIte,
    add_zero, smul_zero]
  norm_num

/-! ### Row-monomial Clifford lift and isomorphism constructors -/

/-- Universal $\mathbb{R}$-algebra lift of row-monomial generator matrices `monoMat (σ i) (c i)`
from `RealCl p q` into `Matrix (Fin d) (Fin d) D`. -/
noncomputable def monoGenLiftReal {p q d : ℕ} {D : Type*} [Ring D] [Algebra ℝ D]
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → D)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0) :
    RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D :=
  realClLiftAlgHom (fun i ↦ monoMat (σ i) (c i))
    (fun i ↦ by
      rw [monoMat_sq_eq_smul_one (hinv i) (hsq i)]
      ext r s
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply])
    (fun i j hij ↦ monoMat_anticomm (hcomm i j (ne_of_lt hij)) (hanti i j (ne_of_lt hij)))

@[simp]
theorem monoGenLiftReal_gen {p q d : ℕ} {D : Type*} [Ring D] [Algebra ℝ D]
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → D)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (i : Fin (p + q)) :
    monoGenLiftReal σ c hinv hsq hcomm hanti (realGen p q i) = monoMat (σ i) (c i) :=
  realClLiftAlgHom_gen _ _ _ i

theorem monoGenLiftReal_adj {p q d : ℕ} {D : Type*} [Ring D] [StarRing D] [Algebra ℝ D]
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → D)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj : ∀ i r, star (c i (σ i r)) = TauCeti.realCliffordWeight p q i • c i r)
    (i : Fin (p + q)) :
    (monoGenLiftReal σ c hinv hsq hcomm hanti (realGen p q i))ᴴ =
      TauCeti.realCliffordWeight p q i •
        monoGenLiftReal σ c hinv hsq hcomm hanti (realGen p q i) := by
  rw [monoGenLiftReal_gen]
  exact monoMat_conjTranspose_eq (hinv i) (hadj i)

/-- Upgrade `monoGenLiftReal` to an $\mathbb{R}$-algebra isomorphism `RealCl p q ≃ₐ[ℝ] Matrix
(Fin d) (Fin d) D` once column `j` is spanned and dimensions match. -/
noncomputable def monoGenEquivReal {p q d : ℕ} {D : Type*} [DivisionRing D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → D)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj : ∀ i r, star (c i (σ i r)) = TauCeti.realCliffordWeight p q i • c i r)
    (hdim : 2 ^ (p + q) = d * d * Module.finrank ℝ D)
    (hcol : ∀ v : Fin d → D,
      ∃ x : RealCl p q, monoGenLiftReal σ c hinv hsq hcomm hanti x = colMat j v) :
    RealCl p q ≃ₐ[ℝ] Matrix (Fin d) (Fin d) D :=
  realClAlgEquivOfColSpan j (monoGenLiftReal σ c hinv hsq hcomm hanti) hdim
    (monoGenLiftReal_adj σ c hinv hsq hcomm hanti hadj) hcol

/-- Universal $\mathbb{C}$-algebra lift of row-monomial generator matrices `monoMat (σ i) (c i)`
from `ComplexCl p q` into `Matrix (Fin d) (Fin d) ℂ`. -/
noncomputable def monoGenLiftComplex {p q d : ℕ}
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → ℂ)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0) :
    ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  complexClLiftAlgHom (fun i ↦ monoMat (σ i) (c i))
    (fun i ↦ by
      rw [monoMat_sq_eq_smul_one (hinv i) (hsq i)]
      ext r s
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply])
    (fun i j hij ↦ monoMat_anticomm (hcomm i j (ne_of_lt hij)) (hanti i j (ne_of_lt hij)))

@[simp]
theorem monoGenLiftComplex_gen {p q d : ℕ}
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → ℂ)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (i : Fin (p + q)) :
    monoGenLiftComplex σ c hinv hsq hcomm hanti (complexGen p q i) = monoMat (σ i) (c i) :=
  complexClLiftAlgHom_gen _ _ _ i

theorem monoGenLiftComplex_adj {p q d : ℕ}
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → ℂ)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj : ∀ i r, star (c i (σ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c i r)
    (i : Fin (p + q)) :
    (monoGenLiftComplex σ c hinv hsq hcomm hanti (complexGen p q i))ᴴ =
      (TauCeti.realCliffordWeight p q i : ℂ) •
        monoGenLiftComplex σ c hinv hsq hcomm hanti (complexGen p q i) := by
  rw [monoGenLiftComplex_gen]
  exact monoMat_conjTranspose_eq (hinv i) (hadj i)

/-- Upgrade `monoGenLiftComplex` to a $\mathbb{C}$-algebra isomorphism
`ComplexCl p q ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ`. -/
noncomputable def monoGenEquivComplex {p q d : ℕ} (j : Fin d)
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → ℂ)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj : ∀ i r, star (c i (σ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c i r)
    (hdim : 2 ^ (p + q) = d * d)
    (hcol : ∀ v : Fin d → ℂ,
      ∃ x : ComplexCl p q, monoGenLiftComplex σ c hinv hsq hcomm hanti x = colMat j v) :
    ComplexCl p q ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  complexClAlgEquivOfColSpan j (monoGenLiftComplex σ c hinv hsq hcomm hanti) hdim
    (monoGenLiftComplex_adj σ c hinv hsq hcomm hanti hadj) hcol

/-! ### Division-ring column-span builders -/

theorem colSpan_of_basis_real {p q d : ℕ} (j : Fin d)
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (B : Fin d → RealCl p q) (hB : ∀ i : Fin d, ρ (B i) = colMat j (Pi.single i 1))
    (v : Fin d → ℝ) :
    ∃ x : RealCl p q, ρ x = colMat j v := by
  refine ⟨∑ i : Fin d, v i • B i, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, hB, smul_colMat]
  ext r s
  simp only [Matrix.sum_apply, colMat_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hs : s = j
  · subst hs; simp
  · simp [hs]

theorem colSpan_of_basis_quat {p q d : ℕ} (j : Fin d)
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) ℍ[ℝ])
    (B₀ B₁ B₂ B₃ : Fin d → RealCl p q)
    (h₀ : ∀ i : Fin d, ρ (B₀ i) = colMat j (Pi.single i 1))
    (h₁ : ∀ i : Fin d, ρ (B₁ i) = colMat j (Pi.single i quatQ1))
    (h₂ : ∀ i : Fin d, ρ (B₂ i) = colMat j (Pi.single i quatQ2))
    (h₃ : ∀ i : Fin d, ρ (B₃ i) = colMat j (Pi.single i quatQ3))
    (v : Fin d → ℍ[ℝ]) :
    ∃ x : RealCl p q, ρ x = colMat j v := by
  refine ⟨∑ i : Fin d, ((v i).re • B₀ i + (v i).imI • B₁ i +
      (v i).imJ • B₂ i + (v i).imK • B₃ i), ?_⟩
  rw [map_sum]
  simp_rw [map_add, map_smul, h₀, h₁, h₂, h₃]
  refine Matrix.ext fun r s ↦ ?_
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, colMat_apply,
    Pi.single_apply]
  by_cases hs : s = j
  · subst hs
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (quat_eq_basis (v r)).symm
    · intro b _ hbr
      simp [Ne.symm hbr]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  · simp [hs]

theorem colSpan_of_basis_real_complex {p q d : ℕ} (j : Fin d)
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) ℂ)
    (B₀ B₁ : Fin d → RealCl p q)
    (h₀ : ∀ i : Fin d, ρ (B₀ i) = colMat j (Pi.single i 1))
    (h₁ : ∀ i : Fin d, ρ (B₁ i) = colMat j (Pi.single i Complex.I))
    (v : Fin d → ℂ) :
    ∃ x : RealCl p q, ρ x = colMat j v := by
  refine ⟨∑ i : Fin d, ((v i).re • B₀ i + (v i).im • B₁ i), ?_⟩
  rw [map_sum]
  simp_rw [map_add, map_smul, h₀, h₁]
  refine Matrix.ext fun r s ↦ ?_
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, colMat_apply, Pi.single_apply,
    Complex.real_smul]
  by_cases hs : s = j
  · subst hs
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, mul_one]
      exact Complex.re_add_im (v r)
    · intro b _ hbr
      simp [Ne.symm hbr]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  · simp [hs]

theorem colSpan_of_basis_complex {p q d : ℕ} (j : Fin d)
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (B : Fin d → ComplexCl p q) (hB : ∀ i : Fin d, ρ (B i) = colMat j (Pi.single i 1))
    (v : Fin d → ℂ) :
    ∃ x : ComplexCl p q, ρ x = colMat j v := by
  refine ⟨∑ i : Fin d, v i • B i, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, hB, smul_colMat]
  ext r s
  simp only [Matrix.sum_apply, colMat_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hs : s = j
  · subst hs; simp
  · simp [hs]

theorem colSpan_prod_of_basis_real {p q d : ℕ} (j : Fin d)
    (ρ₁ ρ₂ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (B₁ B₂ : Fin d → RealCl p q)
    (hB₁ : ∀ i : Fin d, ρ₁ (B₁ i) = colMat j (Pi.single i 1) ∧ ρ₂ (B₁ i) = 0)
    (hB₂ : ∀ i : Fin d, ρ₁ (B₂ i) = 0 ∧ ρ₂ (B₂ i) = colMat j (Pi.single i 1))
    (v₁ v₂ : Fin d → ℝ) :
    ∃ x : RealCl p q, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂ := by
  refine ⟨(∑ i : Fin d, v₁ i • B₁ i) + (∑ i : Fin d, v₂ i • B₂ i), ?_, ?_⟩
  · rw [map_add, map_sum, map_sum]
    simp_rw [map_smul, (hB₁ _).1, (hB₂ _).1, smul_zero, Finset.sum_const_zero, add_zero,
      smul_colMat]
    ext r s
    simp only [Matrix.sum_apply, colMat_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hs : s = j
    · subst hs; simp
    · simp [hs]
  · rw [map_add, map_sum, map_sum]
    simp_rw [map_smul, (hB₁ _).2, (hB₂ _).2, smul_zero, Finset.sum_const_zero, zero_add,
      smul_colMat]
    ext r s
    simp only [Matrix.sum_apply, colMat_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hs : s = j
    · subst hs; simp
    · simp [hs]

theorem colSpan_prod_of_basis_quat {p q d : ℕ} (j : Fin d)
    (ρ₁ ρ₂ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) ℍ[ℝ])
    (A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : Fin d → RealCl p q)
    (hA₀ : ∀ i, ρ₁ (A₀ i) = colMat j (Pi.single i 1) ∧ ρ₂ (A₀ i) = 0)
    (hA₁ : ∀ i, ρ₁ (A₁ i) = colMat j (Pi.single i quatQ1) ∧ ρ₂ (A₁ i) = 0)
    (hA₂ : ∀ i, ρ₁ (A₂ i) = colMat j (Pi.single i quatQ2) ∧ ρ₂ (A₂ i) = 0)
    (hA₃ : ∀ i, ρ₁ (A₃ i) = colMat j (Pi.single i quatQ3) ∧ ρ₂ (A₃ i) = 0)
    (hB₀ : ∀ i, ρ₁ (B₀ i) = 0 ∧ ρ₂ (B₀ i) = colMat j (Pi.single i 1))
    (hB₁ : ∀ i, ρ₁ (B₁ i) = 0 ∧ ρ₂ (B₁ i) = colMat j (Pi.single i quatQ1))
    (hB₂ : ∀ i, ρ₁ (B₂ i) = 0 ∧ ρ₂ (B₂ i) = colMat j (Pi.single i quatQ2))
    (hB₃ : ∀ i, ρ₁ (B₃ i) = 0 ∧ ρ₂ (B₃ i) = colMat j (Pi.single i quatQ3))
    (v₁ v₂ : Fin d → ℍ[ℝ]) :
    ∃ x : RealCl p q, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂ := by
  refine ⟨(∑ i : Fin d, ((v₁ i).re • A₀ i + (v₁ i).imI • A₁ i +
        (v₁ i).imJ • A₂ i + (v₁ i).imK • A₃ i)) +
      (∑ i : Fin d, ((v₂ i).re • B₀ i + (v₂ i).imI • B₁ i +
        (v₂ i).imJ • B₂ i + (v₂ i).imK • B₃ i)), ?_, ?_⟩
  · rw [map_add, map_sum, map_sum]
    have hzero : (∑ i : Fin d, ρ₁ ((v₂ i).re • B₀ i + (v₂ i).imI • B₁ i +
        (v₂ i).imJ • B₂ i + (v₂ i).imK • B₃ i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [map_add, map_smul, (hB₀ i).1, (hB₁ i).1, (hB₂ i).1, (hB₃ i).1]
    rw [hzero, add_zero]
    simp_rw [map_add, map_smul, (hA₀ _).1, (hA₁ _).1, (hA₂ _).1, (hA₃ _).1]
    refine Matrix.ext fun r s ↦ ?_
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, colMat_apply,
      Pi.single_apply]
    by_cases hs : s = j
    · subst hs
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]
        rw [← Algebra.algebraMap_eq_smul_one]
        exact (quat_eq_basis (v₁ r)).symm
      · intro b _ hbr
        simp [Ne.symm hbr]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    · simp [hs]
  · rw [map_add, map_sum, map_sum]
    have hzero : (∑ i : Fin d, ρ₂ ((v₁ i).re • A₀ i + (v₁ i).imI • A₁ i +
        (v₁ i).imJ • A₂ i + (v₁ i).imK • A₃ i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [map_add, map_smul, (hA₀ i).2, (hA₁ i).2, (hA₂ i).2, (hA₃ i).2]
    rw [hzero, zero_add]
    simp_rw [map_add, map_smul, (hB₀ _).2, (hB₁ _).2, (hB₂ _).2, (hB₃ _).2]
    refine Matrix.ext fun r s ↦ ?_
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, colMat_apply,
      Pi.single_apply]
    by_cases hs : s = j
    · subst hs
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]
        rw [← Algebra.algebraMap_eq_smul_one]
        exact (quat_eq_basis (v₂ r)).symm
      · intro b _ hbr
        simp [Ne.symm hbr]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    · simp [hs]

theorem colSpan_prod_of_basis_complex {p q d : ℕ} (j : Fin d)
    (ρ₁ ρ₂ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (B₁ B₂ : Fin d → ComplexCl p q)
    (hB₁ : ∀ i : Fin d, ρ₁ (B₁ i) = colMat j (Pi.single i 1) ∧ ρ₂ (B₁ i) = 0)
    (hB₂ : ∀ i : Fin d, ρ₁ (B₂ i) = 0 ∧ ρ₂ (B₂ i) = colMat j (Pi.single i 1))
    (v₁ v₂ : Fin d → ℂ) :
    ∃ x : ComplexCl p q, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂ := by
  refine ⟨(∑ i : Fin d, v₁ i • B₁ i) + (∑ i : Fin d, v₂ i • B₂ i), ?_, ?_⟩
  · rw [map_add, map_sum, map_sum]
    simp_rw [map_smul, (hB₁ _).1, (hB₂ _).1, smul_zero, Finset.sum_const_zero, add_zero,
      smul_colMat]
    ext r s
    simp only [Matrix.sum_apply, colMat_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hs : s = j
    · subst hs; simp
    · simp [hs]
  · rw [map_add, map_sum, map_sum]
    simp_rw [map_smul, (hB₁ _).2, (hB₂ _).2, smul_zero, Finset.sum_const_zero, zero_add,
      smul_colMat]
    ext r s
    simp only [Matrix.sum_apply, colMat_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hs : s = j
    · subst hs; simp
    · simp [hs]

/-- Two-block semisimple row-monomial isomorphism `RealCl p q ≃ₐ[ℝ] Matrix (Fin d) (Fin d) D ×
Matrix (Fin d) (Fin d) D`. -/
noncomputable def monoGenEquivRealProd {p q d : ℕ} {D : Type*} [DivisionRing D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (σ₁ : Fin (p + q) → Fin d → Fin d) (c₁ : Fin (p + q) → Fin d → D)
    (hinv₁ : ∀ i r, σ₁ i (σ₁ i r) = r)
    (hsq₁ : ∀ i r, c₁ i r * c₁ i (σ₁ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm₁ : ∀ i j, i ≠ j → ∀ r, σ₁ j (σ₁ i r) = σ₁ i (σ₁ j r))
    (hanti₁ : ∀ i j, i ≠ j → ∀ r, c₁ i r * c₁ j (σ₁ i r) + c₁ j r * c₁ i (σ₁ j r) = 0)
    (hadj₁ : ∀ i r, star (c₁ i (σ₁ i r)) = TauCeti.realCliffordWeight p q i • c₁ i r)
    (σ₂ : Fin (p + q) → Fin d → Fin d) (c₂ : Fin (p + q) → Fin d → D)
    (hinv₂ : ∀ i r, σ₂ i (σ₂ i r) = r)
    (hsq₂ : ∀ i r, c₂ i r * c₂ i (σ₂ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm₂ : ∀ i j, i ≠ j → ∀ r, σ₂ j (σ₂ i r) = σ₂ i (σ₂ j r))
    (hanti₂ : ∀ i j, i ≠ j → ∀ r, c₂ i r * c₂ j (σ₂ i r) + c₂ j r * c₂ i (σ₂ j r) = 0)
    (hadj₂ : ∀ i r, star (c₂ i (σ₂ i r)) = TauCeti.realCliffordWeight p q i • c₂ i r)
    (hdim : 2 ^ (p + q) = 2 * (d * d * Module.finrank ℝ D))
    (hcol : ∀ v₁ v₂ : Fin d → D, ∃ x : RealCl p q,
      monoGenLiftReal σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ x = colMat j v₁ ∧
      monoGenLiftReal σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ x = colMat j v₂) :
    RealCl p q ≃ₐ[ℝ] Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D :=
  realClProdAlgEquivOfColSpan j
    (monoGenLiftReal σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁)
    (monoGenLiftReal σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂) hdim
    (monoGenLiftReal_adj σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ hadj₁)
    (monoGenLiftReal_adj σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ hadj₂) hcol

/-- Two-block odd complex row-monomial isomorphism
`ComplexCl p q ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ`. -/
noncomputable def monoGenEquivComplexProd {p q d : ℕ} (j : Fin d)
    (σ₁ : Fin (p + q) → Fin d → Fin d) (c₁ : Fin (p + q) → Fin d → ℂ)
    (hinv₁ : ∀ i r, σ₁ i (σ₁ i r) = r)
    (hsq₁ : ∀ i r, c₁ i r * c₁ i (σ₁ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm₁ : ∀ i j, i ≠ j → ∀ r, σ₁ j (σ₁ i r) = σ₁ i (σ₁ j r))
    (hanti₁ : ∀ i j, i ≠ j → ∀ r, c₁ i r * c₁ j (σ₁ i r) + c₁ j r * c₁ i (σ₁ j r) = 0)
    (hadj₁ : ∀ i r, star (c₁ i (σ₁ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c₁ i r)
    (σ₂ : Fin (p + q) → Fin d → Fin d) (c₂ : Fin (p + q) → Fin d → ℂ)
    (hinv₂ : ∀ i r, σ₂ i (σ₂ i r) = r)
    (hsq₂ : ∀ i r, c₂ i r * c₂ i (σ₂ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm₂ : ∀ i j, i ≠ j → ∀ r, σ₂ j (σ₂ i r) = σ₂ i (σ₂ j r))
    (hanti₂ : ∀ i j, i ≠ j → ∀ r, c₂ i r * c₂ j (σ₂ i r) + c₂ j r * c₂ i (σ₂ j r) = 0)
    (hadj₂ : ∀ i r, star (c₂ i (σ₂ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c₂ i r)
    (hdim : 2 ^ (p + q) = 2 * (d * d))
    (hcol : ∀ v₁ v₂ : Fin d → ℂ, ∃ x : ComplexCl p q,
      monoGenLiftComplex σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ x = colMat j v₁ ∧
      monoGenLiftComplex σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ x = colMat j v₂) :
    ComplexCl p q ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ :=
  complexClProdAlgEquivOfColSpan j
    (monoGenLiftComplex σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁)
    (monoGenLiftComplex σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂) hdim
    (monoGenLiftComplex_adj σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ hadj₁)
    (monoGenLiftComplex_adj σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ hadj₂) hcol

@[simp]
theorem monoGenEquivReal_apply {p q d : ℕ} {D : Type*} [DivisionRing D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → D)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj : ∀ i r, star (c i (σ i r)) = TauCeti.realCliffordWeight p q i • c i r)
    (hdim : 2 ^ (p + q) = d * d * Module.finrank ℝ D)
    (hcol : ∀ v : Fin d → D,
      ∃ x : RealCl p q, monoGenLiftReal σ c hinv hsq hcomm hanti x = colMat j v)
    (x : RealCl p q) :
    monoGenEquivReal j σ c hinv hsq hcomm hanti hadj hdim hcol x =
      monoGenLiftReal σ c hinv hsq hcomm hanti x :=
  realClAlgEquivOfColSpan_apply j _ hdim _ hcol x

@[simp]
theorem monoGenEquivComplex_apply {p q d : ℕ} (j : Fin d)
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → ℂ)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj : ∀ i r, star (c i (σ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c i r)
    (hdim : 2 ^ (p + q) = d * d)
    (hcol : ∀ v : Fin d → ℂ,
      ∃ x : ComplexCl p q, monoGenLiftComplex σ c hinv hsq hcomm hanti x = colMat j v)
    (x : ComplexCl p q) :
    monoGenEquivComplex j σ c hinv hsq hcomm hanti hadj hdim hcol x =
      monoGenLiftComplex σ c hinv hsq hcomm hanti x :=
  complexClAlgEquivOfColSpan_apply j _ hdim _ hcol x

@[simp]
theorem monoGenEquivRealProd_apply {p q d : ℕ} {D : Type*} [DivisionRing D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (σ₁ : Fin (p + q) → Fin d → Fin d) (c₁ : Fin (p + q) → Fin d → D)
    (hinv₁ : ∀ i r, σ₁ i (σ₁ i r) = r)
    (hsq₁ : ∀ i r, c₁ i r * c₁ i (σ₁ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm₁ : ∀ i j, i ≠ j → ∀ r, σ₁ j (σ₁ i r) = σ₁ i (σ₁ j r))
    (hanti₁ : ∀ i j, i ≠ j → ∀ r, c₁ i r * c₁ j (σ₁ i r) + c₁ j r * c₁ i (σ₁ j r) = 0)
    (hadj₁ : ∀ i r, star (c₁ i (σ₁ i r)) = TauCeti.realCliffordWeight p q i • c₁ i r)
    (σ₂ : Fin (p + q) → Fin d → Fin d) (c₂ : Fin (p + q) → Fin d → D)
    (hinv₂ : ∀ i r, σ₂ i (σ₂ i r) = r)
    (hsq₂ : ∀ i r, c₂ i r * c₂ i (σ₂ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm₂ : ∀ i j, i ≠ j → ∀ r, σ₂ j (σ₂ i r) = σ₂ i (σ₂ j r))
    (hanti₂ : ∀ i j, i ≠ j → ∀ r, c₂ i r * c₂ j (σ₂ i r) + c₂ j r * c₂ i (σ₂ j r) = 0)
    (hadj₂ : ∀ i r, star (c₂ i (σ₂ i r)) = TauCeti.realCliffordWeight p q i • c₂ i r)
    (hdim : 2 ^ (p + q) = 2 * (d * d * Module.finrank ℝ D))
    (hcol : ∀ v₁ v₂ : Fin d → D, ∃ x : RealCl p q,
      monoGenLiftReal σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ x = colMat j v₁ ∧
      monoGenLiftReal σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ x = colMat j v₂)
    (x : RealCl p q) :
    monoGenEquivRealProd j σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ hadj₁
        σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ hadj₂ hdim hcol x =
      (monoGenLiftReal σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ x,
       monoGenLiftReal σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ x) :=
  realClProdAlgEquivOfColSpan_apply j _ _ hdim _ _ hcol x

@[simp]
theorem monoGenEquivComplexProd_apply {p q d : ℕ} (j : Fin d)
    (σ₁ : Fin (p + q) → Fin d → Fin d) (c₁ : Fin (p + q) → Fin d → ℂ)
    (hinv₁ : ∀ i r, σ₁ i (σ₁ i r) = r)
    (hsq₁ : ∀ i r, c₁ i r * c₁ i (σ₁ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm₁ : ∀ i j, i ≠ j → ∀ r, σ₁ j (σ₁ i r) = σ₁ i (σ₁ j r))
    (hanti₁ : ∀ i j, i ≠ j → ∀ r, c₁ i r * c₁ j (σ₁ i r) + c₁ j r * c₁ i (σ₁ j r) = 0)
    (hadj₁ : ∀ i r, star (c₁ i (σ₁ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c₁ i r)
    (σ₂ : Fin (p + q) → Fin d → Fin d) (c₂ : Fin (p + q) → Fin d → ℂ)
    (hinv₂ : ∀ i r, σ₂ i (σ₂ i r) = r)
    (hsq₂ : ∀ i r, c₂ i r * c₂ i (σ₂ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm₂ : ∀ i j, i ≠ j → ∀ r, σ₂ j (σ₂ i r) = σ₂ i (σ₂ j r))
    (hanti₂ : ∀ i j, i ≠ j → ∀ r, c₂ i r * c₂ j (σ₂ i r) + c₂ j r * c₂ i (σ₂ j r) = 0)
    (hadj₂ : ∀ i r, star (c₂ i (σ₂ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c₂ i r)
    (hdim : 2 ^ (p + q) = 2 * (d * d))
    (hcol : ∀ v₁ v₂ : Fin d → ℂ, ∃ x : ComplexCl p q,
      monoGenLiftComplex σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ x = colMat j v₁ ∧
      monoGenLiftComplex σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ x = colMat j v₂)
    (x : ComplexCl p q) :
    monoGenEquivComplexProd j σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ hadj₁
        σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ hadj₂ hdim hcol x =
      (monoGenLiftComplex σ₁ c₁ hinv₁ hsq₁ hcomm₁ hanti₁ x,
       monoGenLiftComplex σ₂ c₂ hinv₂ hsq₂ hcomm₂ hanti₂ x) :=
  complexClProdAlgEquivOfColSpan_apply j _ _ hdim _ _ hcol x

/-! ### Matrix unit expansions (`matE`) and block-diagonal reductions -/

theorem monoMat_eq_sum_matE {d : ℕ} {K : Type*} [Ring K] (σ : Fin d → Fin d) (c : Fin d → K) :
    monoMat σ c = ∑ r : Fin d, c r • (matE r (σ r) : Matrix (Fin d) (Fin d) K) := by
  rw [← sum_single_eq_monoMat]
  simp_rw [smul_matE]

theorem colMat_eq_sum_matE {d : ℕ} {K : Type*} [Ring K] (j : Fin d) (v : Fin d → K) :
    colMat j v = ∑ r : Fin d, v r • (matE r j : Matrix (Fin d) (Fin d) K) := by
  ext r s
  simp only [colMat_apply, Matrix.sum_apply, Matrix.smul_apply, matE_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · by_cases hs : s = j
    · subst hs; simp
    · simp [hs, Ne.symm hs]
  · intro b _ hbr
    simp [hbr]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

theorem blockDiagAlgHom_colMat_one {R K : Type*} [CommSemiring R] [Ring K] [Algebra R K]
    (v₁ v₂ : Fin 1 → K) :
    blockDiagAlgHom R 1 (colMat 0 v₁, colMat 0 v₂) =
      v₁ 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) K) + v₂ 0 • matE 1 1 := by
  have hs0 : finSumFinEquiv.symm (0 : Fin 2) = Sum.inl 0 :=
    (@finSumFinEquiv 1 1).symm_apply_eq.mpr rfl
  have hs1 : finSumFinEquiv.symm (1 : Fin 2) = Sum.inr 0 :=
    (@finSumFinEquiv 1 1).symm_apply_eq.mpr rfl
  ext r c
  rw [blockDiagAlgHom_apply]
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.reindex_apply, hs0, hs1, Matrix.fromBlocks, colMat_apply, matE_apply]

theorem blockDiagAlgHom_colMat_two {R K : Type*} [CommSemiring R] [Ring K] [Algebra R K]
    (v₁ v₂ : Fin 2 → K) :
    blockDiagAlgHom R 2 (colMat 0 v₁, colMat 0 v₂) =
      v₁ 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) K) + v₁ 1 • matE 1 0 +
        v₂ 0 • matE 2 2 + v₂ 1 • matE 3 2 := by
  have hs0 : finSumFinEquiv.symm (0 : Fin 4) = Sum.inl 0 :=
    (@finSumFinEquiv 2 2).symm_apply_eq.mpr rfl
  have hs1 : finSumFinEquiv.symm (1 : Fin 4) = Sum.inl 1 :=
    (@finSumFinEquiv 2 2).symm_apply_eq.mpr rfl
  have hs2 : finSumFinEquiv.symm (2 : Fin 4) = Sum.inr 0 :=
    (@finSumFinEquiv 2 2).symm_apply_eq.mpr rfl
  have hs3 : finSumFinEquiv.symm (3 : Fin 4) = Sum.inr 1 :=
    (@finSumFinEquiv 2 2).symm_apply_eq.mpr rfl
  ext r c
  rw [blockDiagAlgHom_apply]
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.reindex_apply, hs0, hs1, hs2, hs3, Matrix.fromBlocks, colMat_apply, matE_apply]

theorem blockDiagAlgHom_colMat_four {R K : Type*} [CommSemiring R] [Ring K] [Algebra R K]
    (v₁ v₂ : Fin 4 → K) :
    blockDiagAlgHom R 4 (colMat 0 v₁, colMat 0 v₂) =
      v₁ 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) K) + v₁ 1 • matE 1 0 +
        v₁ 2 • matE 2 0 + v₁ 3 • matE 3 0 +
        v₂ 0 • matE 4 4 + v₂ 1 • matE 5 4 +
        v₂ 2 • matE 6 4 + v₂ 3 • matE 7 4 := by
  have hs0 : finSumFinEquiv.symm (0 : Fin 8) = Sum.inl 0 :=
    (@finSumFinEquiv 4 4).symm_apply_eq.mpr rfl
  have hs1 : finSumFinEquiv.symm (1 : Fin 8) = Sum.inl 1 :=
    (@finSumFinEquiv 4 4).symm_apply_eq.mpr rfl
  have hs2 : finSumFinEquiv.symm (2 : Fin 8) = Sum.inl 2 :=
    (@finSumFinEquiv 4 4).symm_apply_eq.mpr rfl
  have hs3 : finSumFinEquiv.symm (3 : Fin 8) = Sum.inl 3 :=
    (@finSumFinEquiv 4 4).symm_apply_eq.mpr rfl
  have hs4 : finSumFinEquiv.symm (4 : Fin 8) = Sum.inr 0 :=
    (@finSumFinEquiv 4 4).symm_apply_eq.mpr rfl
  have hs5 : finSumFinEquiv.symm (5 : Fin 8) = Sum.inr 1 :=
    (@finSumFinEquiv 4 4).symm_apply_eq.mpr rfl
  have hs6 : finSumFinEquiv.symm (6 : Fin 8) = Sum.inr 2 :=
    (@finSumFinEquiv 4 4).symm_apply_eq.mpr rfl
  have hs7 : finSumFinEquiv.symm (7 : Fin 8) = Sum.inr 3 :=
    (@finSumFinEquiv 4 4).symm_apply_eq.mpr rfl
  ext r c
  rw [blockDiagAlgHom_apply]
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.reindex_apply, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, Matrix.fromBlocks,
      colMat_apply, matE_apply]

/-! ### Diagonal corner collapse, primitivity, and ideal-span helpers -/

theorem matE_diag_mul_mul_matE_diag {d : ℕ} {D : Type*} [Ring D] (j : Fin d)
    (M : Matrix (Fin d) (Fin d) D) :
    (matE j j : Matrix (Fin d) (Fin d) D) * M * matE j j = Matrix.single j j (M j j) := by
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [matE_apply, Matrix.single_apply]
      by_cases hjr : j = r <;> by_cases hjc : j = c <;> simp [hjr, hjc]
    · intro k _ hkj; simp [matE_apply, hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hkj; simp [matE_apply, hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem isPrimitiveIdempotent_of_algEquiv_matE {R A D : Type*} {d : ℕ} [CommSemiring R]
    [Ring A] [Algebra R A] [DivisionRing D] [Algebra R D] (j : Fin d)
    (ρ : A ≃ₐ[R] Matrix (Fin d) (Fin d) D) {P₁ : A} (hP₁ : ρ P₁ = matE j j) :
    TauCeti.IsPrimitiveIdempotent P₁ := by
  have hmat := isPrimitiveIdempotent_matE j (D := D)
  have he : IsIdempotentElem P₁ := by
    rw [IsIdempotentElem]; apply ρ.injective
    rw [map_mul, hP₁, (isIdempotentElem_matE j).eq]
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq he
    (fun h0 ↦ hmat.ne_zero (by rw [← hP₁, h0, map_zero])) (fun f hf hef hfe ↦ ?_)
  have hf' : IsIdempotentElem (ρ f) := by rw [IsIdempotentElem, ← map_mul, hf.eq]
  have hef' : matE j j * ρ f = ρ f := by rw [← hP₁, ← map_mul, hef]
  have hfe' : ρ f * matE j j = ρ f := by rw [← hP₁, ← map_mul, hfe]
  rcases hmat.eq_zero_or_eq hf' hef' hfe' with h0 | heq
  · exact Or.inl (ρ.injective (h0.trans (map_zero _).symm))
  · exact Or.inr (ρ.injective (heq.trans hP₁.symm))

theorem isPrimitiveIdempotent_of_algEquiv_prod_matE {R A D : Type*} {d : ℕ} [CommSemiring R]
    [Ring A] [Algebra R A] [DivisionRing D] [Algebra R D] (j : Fin d)
    (ρ : A ≃ₐ[R] Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) {P₁ : A}
    (hP₁ : ρ P₁ = (matE j j, 0)) :
    TauCeti.IsPrimitiveIdempotent P₁ := by
  have hmat := isPrimitiveIdempotent_prod_fst (A := Matrix (Fin d) (Fin d) D)
    (B := Matrix (Fin d) (Fin d) D) (isPrimitiveIdempotent_matE j (D := D))
  have he : IsIdempotentElem P₁ := by
    rw [IsIdempotentElem]; apply ρ.injective
    rw [map_mul, hP₁, hmat.isIdempotentElem.eq]
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq he
    (fun h0 ↦ hmat.ne_zero (by rw [← hP₁, h0, map_zero])) (fun f hf hef hfe ↦ ?_)
  have hf' : IsIdempotentElem (ρ f) := by rw [IsIdempotentElem, ← map_mul, hf.eq]
  have hef' : (matE j j, (0 : Matrix (Fin d) (Fin d) D)) * ρ f = ρ f := by
    rw [← hP₁, ← map_mul, hef]
  have hfe' : ρ f * (matE j j, (0 : Matrix (Fin d) (Fin d) D)) = ρ f := by
    rw [← hP₁, ← map_mul, hfe]
  rcases hmat.eq_zero_or_eq hf' hef' hfe' with h0 | heq
  · exact Or.inl (ρ.injective (h0.trans (map_zero _).symm))
  · exact Or.inr (ρ.injective (heq.trans hP₁.symm))

theorem isPrimitiveIdempotent_of_algEquiv_prod_matE_snd {R A D : Type*} {d : ℕ} [CommSemiring R]
    [Ring A] [Algebra R A] [DivisionRing D] [Algebra R D] (j : Fin d)
    (ρ : A ≃ₐ[R] Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) {P₂ : A}
    (hP₂ : ρ P₂ = (0, matE j j)) :
    TauCeti.IsPrimitiveIdempotent P₂ := by
  let swapEquiv : (Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) ≃ₐ[R]
      (Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) :=
    { toFun x := (x.2, x.1)
      invFun x := (x.2, x.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  refine isPrimitiveIdempotent_of_algEquiv_prod_matE j (ρ.trans swapEquiv) ?_
  change swapEquiv (ρ P₂) = (matE j j, 0)
  rw [hP₂]
  rfl

/-- Pulling back a product ring isomorphism $\rho : A \xrightarrow{\sim} M_d(D) \times M_d(D)$
that sends $P_1 \mapsto (E_{jj}, 0)$ identifies the corner ring $P_1 A P_1$ with $D$. -/
def cornerRingEquivOfMapProdMatE {A D : Type*} [Ring A] [Ring D] {d : ℕ} (j : Fin d)
    (ρ : A ≃+* Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) {P₁ : A}
    (he : IsIdempotentElem P₁) (hP₁ : ρ P₁ = (matE j j, 0)) :
    he.Corner ≃+* D where
  toFun x := (ρ x.1).1 j j
  invFun a := ⟨ρ.symm (Matrix.single j j a, 0), by
    rw [Subsemigroup.mem_corner_iff he]
    constructor
    · apply ρ.injective
      rw [map_mul, ρ.apply_symm_apply, hP₁]
      ext <;> simp [matE_def, Matrix.single_mul_single_same]
    · apply ρ.injective
      rw [map_mul, ρ.apply_symm_apply, hP₁]
      ext <;> simp [matE_def, Matrix.single_mul_single_same]⟩
  left_inv x := Subtype.ext <| by
    apply ρ.injective
    rw [ρ.apply_symm_apply]
    obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.2
    have hl' := congrArg ρ hl
    have hr' := congrArg ρ hr
    rw [map_mul, hP₁] at hl' hr'
    have hmem1 : (ρ x.1).1 ∈ Subsemigroup.corner (Matrix.single j j (1 : D)) := by
      rw [Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one j), ← matE_def]
      exact ⟨congrArg Prod.fst hl', congrArg Prod.fst hr'⟩
    have h2 : (ρ x.1).2 = 0 := by simpa using (congrArg Prod.snd hl').symm
    exact Prod.ext (Matrix.single_apply_eq_of_mem_corner hmem1) h2.symm
  right_inv a := by simp
  map_mul' x y := by
    obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.2
    have hl' := congrArg ρ hl
    have hr' := congrArg ρ hr
    rw [map_mul, hP₁] at hl' hr'
    have hmem1 : (ρ x.1).1 ∈ Subsemigroup.corner (Matrix.single j j (1 : D)) := by
      rw [Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one j), ← matE_def]
      exact ⟨congrArg Prod.fst hl', congrArg Prod.fst hr'⟩
    have hx : Matrix.single j j ((ρ x.1).1 j j) = (ρ x.1).1 :=
      Matrix.single_apply_eq_of_mem_corner hmem1
    change (ρ (x.1 * y.1)).1 j j = (ρ x.1).1 j j * (ρ y.1).1 j j
    rw [map_mul, Prod.fst_mul, ← hx, Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_add' x y := by
    change (ρ (x.1 + y.1)).1 j j = (ρ x.1).1 j j + (ρ y.1).1 j j
    rw [map_add, Prod.fst_add, Matrix.add_apply]

@[simp]
theorem cornerRingEquivOfMapProdMatE_apply {A D : Type*} [Ring A] [Ring D] {d : ℕ} (j : Fin d)
    (ρ : A ≃+* Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) {P₁ : A}
    (he : IsIdempotentElem P₁) (hP₁ : ρ P₁ = (matE j j, 0)) (x : he.Corner) :
    cornerRingEquivOfMapProdMatE j ρ he hP₁ x = (ρ x.1).1 j j := by
  rfl

theorem ideal_span_eq_of_linearIndependent {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {m : ℕ} (P : A) (B : Fin m → A)
    (hmem : ∀ i : Fin m, B i ∈ (Ideal.span {P} : Ideal A))
    (hli : LinearIndependent K B)
    (hdim : Module.finrank K (Ideal.span {P} : Ideal A) = m) :
    Submodule.span K (Set.range B) = (Ideal.span {P} : Ideal A).restrictScalars K := by
  have hle : Submodule.span K (Set.range B) ≤ (Ideal.span {P} : Ideal A).restrictScalars K := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hdim_span : Module.finrank K (Submodule.span K (Set.range B)) = m := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim_span.trans hdim.symm)

theorem blockDiagAlgHom_monoMat {R K : Type*} [CommSemiring R] [Ring K] [Algebra R K] {d : ℕ}
    (σ₁ σ₂ : Fin d → Fin d) (c₁ c₂ : Fin d → K) :
    blockDiagAlgHom R d (monoMat σ₁ c₁, monoMat σ₂ c₂) =
      monoMat
        (fun i : Fin (2 * d) ↦
          if h : (i : ℕ) < d then
            Fin.cast (Nat.two_mul d).symm (Fin.castAdd d (σ₁ ⟨i, h⟩))
          else
            Fin.cast (Nat.two_mul d).symm (Fin.natAdd d (σ₂ ⟨i - d, by omega⟩)))
        (fun i : Fin (2 * d) ↦
          if h : (i : ℕ) < d then c₁ ⟨i, h⟩ else c₂ ⟨i - d, by omega⟩) := by
  ext r c
  rw [blockDiagAlgHom_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  simp only [finCongr_symm, finCongr_apply, monoMat_apply]
  have hsymm : ∀ x : Fin (2 * d),
      finSumFinEquiv.symm (Fin.cast (Nat.two_mul d) x) =
        if h : (x : ℕ) < d then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x - d, by omega⟩ := fun x ↦ by
    apply finSumFinEquiv.symm_apply_eq.mpr
    by_cases hx : (x : ℕ) < d
    · simp only [hx, ↓reduceDIte, finSumFinEquiv_apply_left]; ext; rfl
    · simp only [hx, ↓reduceDIte, finSumFinEquiv_apply_right]; ext; simp; omega
  rw [hsymm r, hsymm c]
  by_cases hr : (r : ℕ) < d <;> by_cases hc : (c : ℕ) < d <;>
    simp only [hr, hc, ↓reduceDIte, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, monoMat_apply]
  · have heq : (⟨c, hc⟩ = σ₁ ⟨r, hr⟩) ↔
        (c = Fin.cast (Nat.two_mul d).symm (Fin.castAdd d (σ₁ ⟨r, hr⟩))) := by
      simp [Fin.ext_iff]
    simp [heq]
  · have hne : c ≠ Fin.cast (Nat.two_mul d).symm (Fin.castAdd d (σ₁ ⟨r, hr⟩)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · have hne : c ≠ Fin.cast (Nat.two_mul d).symm (Fin.natAdd d (σ₂ ⟨r - d, by omega⟩)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · have heq : (⟨c - d, by omega⟩ = σ₂ ⟨r - d, by omega⟩) ↔
        (c = Fin.cast (Nat.two_mul d).symm (Fin.natAdd d (σ₂ ⟨r - d, by omega⟩))) := by
      simp only [Fin.ext_iff, Fin.val_cast, Fin.val_natAdd]; omega
    simp [heq]

end Papers.arxiv_2412_14677
