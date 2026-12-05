module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut Munteanu, "A simple pole-shifting
   gain matrix $K$ which avoids solving Lyapunov equations", arXiv:2402.10489,
   https://arxiv.org/abs/2402.10489. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10489.ResolventGramian

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Explicit Dimension-Three Elementary-Operation Rank Chain

This module formalizes the resolvent difference identity and explicit `N = 3` elementary-operation
rank chain from the proof of Lemma `\label{l}` in Section 2 of Ionut Munteanu, *A simple
pole-shifting gain matrix $K$ which avoids solving Lyapunov equations* (`arXiv:2402.10489`):

1. **Resolvent difference identity**: `resolvent_sub_resolvent_mul`.
2. **Block `3 × 3` elementary multipliers**: `blockHoriz3`, `block3x3`, `elemOpE1`, `elemOpE2`,
   `elemOpE3`, `elemOpE4Repaired`, and the printed variant `elemOpE4Printed`.
3. **Rank-preservation chain and `N = 3` theorem**: `rankEq_f1`, `rankEq_f2`, `mul_elemOpE3_eq`,
   `rankEq_f3_repaired`, `rankEq_f4_repaired`, and
   `resolventColumnBlock_rank_fin_three_via_elementary`.

## Main declarations

- `Papers.arxiv_2402_10489.resolvent_sub_resolvent_mul`.
- `Papers.arxiv_2402_10489.blockHoriz3`, `Papers.arxiv_2402_10489.block3x3`,
  `Papers.arxiv_2402_10489.elemOpE1`, `Papers.arxiv_2402_10489.elemOpE2`,
  `Papers.arxiv_2402_10489.elemOpE3`, `Papers.arxiv_2402_10489.elemOpE4Repaired`,
  `Papers.arxiv_2402_10489.elemOpE4Printed`.
- `Papers.arxiv_2402_10489.rankEq_f1`, `Papers.arxiv_2402_10489.rankEq_f2`,
  `Papers.arxiv_2402_10489.mul_elemOpE3_eq`,
  `Papers.arxiv_2402_10489.rankEq_f3_repaired`,
  `Papers.arxiv_2402_10489.rankEq_f4_repaired`,
  `Papers.arxiv_2402_10489.resolventColumnBlock_rank_fin_three_via_elementary`.

## Source correspondence

Corresponds to `main.tex`, Section 2, proof of Lemma `\label{l}`
for `N = 3` (lines 224–251), including the resolvent identity on line 228 and equations
`\eqref{f1}`–`\eqref{f4}`.

## Formalization Notes

In `main.tex` line 243 (`\eqref{f3}`), multiplying $M_2$ on the right by $E_3$ yields
$[(A^2 + (\gamma_2 + \gamma_3) A) B \mid A B \mid B]$, not
$[(A^2 + (\gamma_2 + \gamma_3) A) B \mid (\gamma_1 - \gamma_2) A B \mid B]$; correspondingly,
`elemOpE4Repaired` uses $-(\gamma_2 + \gamma_3) I$ and $I$ in its second block row in place of
`elemOpE4Printed` (lines 245–247).
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2402_10489

section DimensionThreeProof

/-- Resolvent difference identity:
`(A + γ₁ • 1)⁻¹ * B - (A + γ₂ • 1)⁻¹ * B = (γ₂ - γ₁) • ((A + γ₁ • 1)⁻¹ * (A + γ₂ • 1)⁻¹ * B)`. -/
theorem resolvent_sub_resolvent_mul {n m : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) {γ₁ γ₂ : ℂ} (h₁ : IsUnit (A + γ₁ • (1 : Matrix n n ℂ)))
    (h₂ : IsUnit (A + γ₂ • (1 : Matrix n n ℂ))) :
    (A + γ₁ • (1 : Matrix n n ℂ))⁻¹ * B - (A + γ₂ • (1 : Matrix n n ℂ))⁻¹ * B =
      (γ₂ - γ₁) • ((A + γ₁ • (1 : Matrix n n ℂ))⁻¹ *
        (A + γ₂ • (1 : Matrix n n ℂ))⁻¹ * B) := by
  let _ : Invertible (A + γ₁ • (1 : Matrix n n ℂ)) := h₁.invertible
  let _ : Invertible (A + γ₂ • (1 : Matrix n n ℂ)) := h₂.invertible
  have hdiff : (A + γ₂ • (1 : Matrix n n ℂ)) - (A + γ₁ • (1 : Matrix n n ℂ)) =
      (γ₂ - γ₁) • (1 : Matrix n n ℂ) := by
    rw [sub_smul]
    abel
  calc (A + γ₁ • (1 : Matrix n n ℂ))⁻¹ * B - (A + γ₂ • (1 : Matrix n n ℂ))⁻¹ * B
      = ((A + γ₁ • (1 : Matrix n n ℂ))⁻¹ - (A + γ₂ • (1 : Matrix n n ℂ))⁻¹) * B := by
          rw [Matrix.sub_mul]
    _ = ((A + γ₁ • (1 : Matrix n n ℂ))⁻¹ *
          ((A + γ₂ • (1 : Matrix n n ℂ)) - (A + γ₁ • (1 : Matrix n n ℂ))) *
          (A + γ₂ • (1 : Matrix n n ℂ))⁻¹) * B := by
          congr 1
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
            Matrix.mul_one, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    _ = (γ₂ - γ₁) • ((A + γ₁ • (1 : Matrix n n ℂ))⁻¹ *
          (A + γ₂ • (1 : Matrix n n ℂ))⁻¹ * B) := by
          rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul]

/-- Horizontal concatenation `[X | Y | Z]` of three `n × m` matrices into `n × (Fin 3 × m)`. -/
def blockHoriz3 {n m : Type*} (X Y Z : Matrix n m ℂ) : Matrix n (Fin 3 × m) ℂ :=
  Matrix.of fun i p ↦ match p.1 with | 0 => X i p.2 | 1 => Y i p.2 | 2 => Z i p.2

/-- Definitional expansion of `blockHoriz3`. -/
theorem blockHoriz3_def {n m : Type*} (X Y Z : Matrix n m ℂ) :
    blockHoriz3 X Y Z =
      Matrix.of fun i p ↦ match p.1 with | 0 => X i p.2 | 1 => Y i p.2 | 2 => Z i p.2 := by
  rfl

@[simp, grind =]
theorem blockHoriz3_apply {n m : Type*} (X Y Z : Matrix n m ℂ) (i : n) (p : Fin 3 × m) :
    blockHoriz3 X Y Z i p = match p.1 with | 0 => X i p.2 | 1 => Y i p.2 | 2 => Z i p.2 := by
  rfl

/-- Block `3 × 3` scalar operator `c ⊗ I_m` on `Fin 3 × m`. -/
def block3x3 {m : Type*} [DecidableEq m] (c : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3 × m) (Fin 3 × m) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then c p.1 q.1 else 0

/-- Definitional expansion of `block3x3`. -/
theorem block3x3_def {m : Type*} [DecidableEq m] (c : Matrix (Fin 3) (Fin 3) ℂ) :
    block3x3 (m := m) c = Matrix.of fun p q ↦ if p.2 = q.2 then c p.1 q.1 else 0 := by rfl

@[simp, grind =]
theorem block3x3_apply {m : Type*} [DecidableEq m] (c : Matrix (Fin 3) (Fin 3) ℂ)
    (p q : Fin 3 × m) :
    block3x3 (m := m) c p q = if p.2 = q.2 then c p.1 q.1 else 0 := by rfl

/-- First elementary right-multiplier matrix `E₁`. -/
def elemOpE1 (m : Type*) [DecidableEq m] :
    Matrix (Fin 3 × m) (Fin 3 × m) ℂ :=
  block3x3 <| Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1
    | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 1

/-- Definitional expansion of `elemOpE1`. -/
theorem elemOpE1_def (m : Type*) [DecidableEq m] :
    elemOpE1 m = block3x3 (Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1
      | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 1) := by rfl

/-- Second elementary right-multiplier matrix `E₂`. -/
noncomputable def elemOpE2 (m : Type*) [DecidableEq m] (γ : Fin 3 → ℂ) :
    Matrix (Fin 3 × m) (Fin 3 × m) ℂ :=
  block3x3 <| Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -(γ 0 - γ 2) / (γ 0 - γ 1)
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

/-- Definitional expansion of `elemOpE2`. -/
theorem elemOpE2_def (m : Type*) [DecidableEq m] (γ : Fin 3 → ℂ) :
    elemOpE2 m γ = block3x3 (Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -(γ 0 - γ 2) / (γ 0 - γ 1)
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1) := by rfl

/-- Third elementary right-multiplier matrix `E₃`. -/
noncomputable def elemOpE3 (m : Type*) [DecidableEq m] (γ : Fin 3 → ℂ) :
    Matrix (Fin 3 × m) (Fin 3 × m) ℂ :=
  block3x3 <| Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 1 / (γ 0 - γ 1)
    | 1, 2 => 0
    | 2, 0 => -(γ 2 * γ 1) / ((γ 0 - γ 2) * (γ 1 - γ 2))
    | 2, 1 => -γ 2 / ((γ 0 - γ 2) * (γ 1 - γ 2))
    | 2, 2 => 1 / ((γ 0 - γ 2) * (γ 1 - γ 2))

/-- Definitional expansion of `elemOpE3`. -/
theorem elemOpE3_def (m : Type*) [DecidableEq m] (γ : Fin 3 → ℂ) :
    elemOpE3 m γ = block3x3 (Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => 1 / (γ 0 - γ 1)
      | 1, 2 => 0
      | 2, 0 => -(γ 2 * γ 1) / ((γ 0 - γ 2) * (γ 1 - γ 2))
      | 2, 1 => -γ 2 / ((γ 0 - γ 2) * (γ 1 - γ 2))
      | 2, 2 => 1 / ((γ 0 - γ 2) * (γ 1 - γ 2))) := by rfl

/-- Repaired fourth elementary right-multiplier matrix matching the true product `M₂ * E₃`. -/
def elemOpE4Repaired (m : Type*) [DecidableEq m] (γ : Fin 3 → ℂ) :
    Matrix (Fin 3 × m) (Fin 3 × m) ℂ :=
  block3x3 <| Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1            | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => -(γ 1 + γ 2) | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 0            | 2, 1 => 0 | 2, 2 => 1

/-- Definitional expansion of `elemOpE4Repaired`. -/
theorem elemOpE4Repaired_def (m : Type*) [DecidableEq m] (γ : Fin 3 → ℂ) :
    elemOpE4Repaired m γ = block3x3 (Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1            | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => -(γ 1 + γ 2) | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 0            | 2, 1 => 0 | 2, 2 => 1) := by rfl

/-- Fourth elementary right-multiplier matrix as printed in the source preprint. -/
noncomputable def elemOpE4Printed (m : Type*) [DecidableEq m] (γ : Fin 3 → ℂ) :
    Matrix (Fin 3 × m) (Fin 3 × m) ℂ :=
  block3x3 <| Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1                                 | 0, 1 => 0               | 0, 2 => 0
    | 1, 0 => -(γ 1 + γ 2) / (γ 0 - γ 1)        | 1, 1 => 1 / (γ 0 - γ 1) | 1, 2 => 0
    | 2, 0 => 0                                 | 2, 1 => 0               | 2, 2 => 1

/-- Definitional expansion of `elemOpE4Printed`. -/
theorem elemOpE4Printed_def (m : Type*) [DecidableEq m] (γ : Fin 3 → ℂ) :
    elemOpE4Printed m γ = block3x3 (Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1                                 | 0, 1 => 0               | 0, 2 => 0
      | 1, 0 => -(γ 1 + γ 2) / (γ 0 - γ 1)        | 1, 1 => 1 / (γ 0 - γ 1) | 1, 2 => 0
      | 2, 0 => 0                                 | 2, 1 => 0               | 2, 2 => 1) := by rfl

/-- Right-multiplying `blockHoriz3 X Y Z` by `block3x3 c` combines columns via `c`. -/
theorem blockHoriz3_mul_block3x3 {n m : Type*} [Fintype m] [DecidableEq m]
    (X Y Z : Matrix n m ℂ) (c : Matrix (Fin 3) (Fin 3) ℂ) :
    blockHoriz3 X Y Z * block3x3 c =
      blockHoriz3
        (c 0 0 • X + c 1 0 • Y + c 2 0 • Z)
        (c 0 1 • X + c 1 1 • Y + c 2 1 • Z)
        (c 0 2 • X + c 1 2 • Y + c 2 2 • Z) := by
  ext i ⟨j, a⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockHoriz3, block3x3, Matrix.of_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three]
  fin_cases j <;> simp [mul_comm]

/-- Left-multiplying `blockHoriz3 X Y Z` by `L` distributes over the three blocks. -/
theorem mul_blockHoriz3 {n m : Type*} [Fintype n] (L : Matrix n n ℂ) (X Y Z : Matrix n m ℂ) :
    L * blockHoriz3 X Y Z = blockHoriz3 (L * X) (L * Y) (L * Z) := by
  ext i ⟨j, a⟩
  fin_cases j <;> simp [blockHoriz3, Matrix.mul_apply]

/-- Multiplication compatibility for `block3x3`. -/
theorem block3x3_mul {m : Type*} [Fintype m] [DecidableEq m] (c₁ c₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    block3x3 (m := m) c₁ * block3x3 (m := m) c₂ = block3x3 (m := m) (c₁ * c₂) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, block3x3, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three]
  · simp [hab, Finset.sum_eq_zero]

/-- Identity law for `block3x3`. -/
theorem block3x3_one {m : Type*} [DecidableEq m] :
    block3x3 (m := m) (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [block3x3, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij]

/-- `block3x3 c` is invertible whenever `c` is invertible. -/
theorem isUnit_block3x3 {m : Type*} [Fintype m] [DecidableEq m] {c : Matrix (Fin 3) (Fin 3) ℂ}
    (hc : IsUnit c) :
    IsUnit (block3x3 (m := m) c) := by
  obtain ⟨u, rfl⟩ := hc
  refine ⟨⟨block3x3 (u : Matrix (Fin 3) (Fin 3) ℂ),
    block3x3 ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ), ?_, ?_⟩, rfl⟩
  · rw [block3x3_mul, Units.mul_inv, block3x3_one]
  · rw [block3x3_mul, Units.inv_mul, block3x3_one]

/-- `elemOpE1 m` is invertible. -/
theorem isUnit_elemOpE1 {m : Type*} [Fintype m] [DecidableEq m] : IsUnit (elemOpE1 m) := by
  refine isUnit_block3x3 ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
  rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
  norm_num

/-- `elemOpE2 m γ` is invertible for every `γ`. -/
theorem isUnit_elemOpE2 {m : Type*} [Fintype m] [DecidableEq m] (γ : Fin 3 → ℂ) :
    IsUnit (elemOpE2 m γ) := by
  refine isUnit_block3x3 ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
  rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
  norm_num

/-- `elemOpE3 m γ` is invertible whenever the entries of `γ` are pairwise distinct. -/
theorem isUnit_elemOpE3 {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 3 → ℂ} (h01 : γ 0 ≠ γ 1)
    (h02 : γ 0 ≠ γ 2) (h12 : γ 1 ≠ γ 2) :
    IsUnit (elemOpE3 m γ) := by
  refine isUnit_block3x3 ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
  rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
  have h1 : γ 0 - γ 1 ≠ 0 := sub_ne_zero.mpr h01
  have h2 : γ 0 - γ 2 ≠ 0 := sub_ne_zero.mpr h02
  have h3 : γ 1 - γ 2 ≠ 0 := sub_ne_zero.mpr h12
  simp only [Matrix.of_apply, mul_zero, zero_mul, add_zero, sub_zero, one_mul]
  exact mul_ne_zero (one_div_ne_zero h1) (one_div_ne_zero (mul_ne_zero h2 h3))

/-- `elemOpE4Repaired m γ` is invertible for every `γ`. -/
theorem isUnit_elemOpE4Repaired {m : Type*} [Fintype m] [DecidableEq m] (γ : Fin 3 → ℂ) :
    IsUnit (elemOpE4Repaired m γ) := by
  refine isUnit_block3x3 ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
  rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
  norm_num

private lemma rank_mul_left_of_isUnit {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    {L : Matrix p p ℂ} (hL : IsUnit L) (M : Matrix p q ℂ) :
    (L * M).rank = M.rank := by
  obtain ⟨u, rfl⟩ := hL
  refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  have h := Matrix.rank_mul_le_right
    ((u⁻¹ : (Matrix p p ℂ)ˣ) : Matrix p p ℂ) ((u : Matrix p p ℂ) * M)
  rwa [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h

private lemma rank_mul_right_of_isUnit {p q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix p q ℂ) {R : Matrix q q ℂ} (hR : IsUnit R) :
    (M * R).rank = M.rank := by
  obtain ⟨u, rfl⟩ := hR
  refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
  have h := Matrix.rank_mul_le_left
    (M * (u : Matrix q q ℂ)) ((u⁻¹ : (Matrix q q ℂ)ˣ) : Matrix q q ℂ)
  rwa [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h

section DimThreeChains

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- First rank-preservation step after multiplying `resolventColumnBlock A B γ` on the left by
`A + γ 0 • 1` and on the right by `elemOpE1 m`. -/
theorem rankEq_f1 (A : Matrix n n ℂ) (B : Matrix n m ℂ) (γ : Fin 3 → ℂ)
    (hunit : ∀ k : Fin 3, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    (resolventColumnBlock A B γ).rank =
      (blockHoriz3 B
        ((γ 0 - γ 1) • ((A + γ 1 • (1 : Matrix n n ℂ))⁻¹ * B))
        ((γ 0 - γ 2) • ((A + γ 2 • (1 : Matrix n n ℂ))⁻¹ * B))).rank := by
  classical
  let M₀ := resolventColumnBlock A B γ
  have hM₀ : M₀ = blockHoriz3
      ((A + γ 0 • (1 : Matrix n n ℂ))⁻¹ * B)
      ((A + γ 1 • (1 : Matrix n n ℂ))⁻¹ * B)
      ((A + γ 2 • (1 : Matrix n n ℂ))⁻¹ * B) := by
    ext i ⟨j, a⟩
    fin_cases j <;> simp [M₀, blockHoriz3, resolventColumnBlock_apply]
  let _ : Invertible (A + γ 0 • (1 : Matrix n n ℂ)) := (hunit 0).invertible
  have hcancel_col : ∀ k : Fin 3,
      (A + γ 0 • (1 : Matrix n n ℂ)) *
        (-((A + γ 0 • (1 : Matrix n n ℂ))⁻¹ * B) + (A + γ k • (1 : Matrix n n ℂ))⁻¹ * B) =
      (γ 0 - γ k) • ((A + γ k • (1 : Matrix n n ℂ))⁻¹ * B) := by
    intro k
    have hid := resolvent_sub_resolvent_mul A B (hunit 0) (hunit k)
    have hid' := congrArg (fun X ↦ (A + γ 0 • (1 : Matrix n n ℂ)) * X) hid
    rw [Matrix.mul_sub, Matrix.mul_inv_cancel_left_of_invertible, Matrix.mul_smul,
      Matrix.mul_assoc _ _ B, Matrix.mul_inv_cancel_left_of_invertible] at hid'
    calc (A + γ 0 • (1 : Matrix n n ℂ)) *
          (-((A + γ 0 • (1 : Matrix n n ℂ))⁻¹ * B) + (A + γ k • (1 : Matrix n n ℂ))⁻¹ * B)
        = (A + γ 0 • (1 : Matrix n n ℂ)) * ((A + γ k • (1 : Matrix n n ℂ))⁻¹ * B) - B := by
            rw [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_inv_cancel_left_of_invertible, add_comm,
              ← sub_eq_add_neg]
      _ = -(B - (A + γ 0 • (1 : Matrix n n ℂ)) * ((A + γ k • (1 : Matrix n n ℂ))⁻¹ * B)) := by
            abel
      _ = -((γ k - γ 0) • ((A + γ k • (1 : Matrix n n ℂ))⁻¹ * B)) := by rw [hid']
      _ = (γ 0 - γ k) • ((A + γ k • (1 : Matrix n n ℂ))⁻¹ * B) := by
            rw [← neg_smul, neg_sub]
  have hmul : (A + γ 0 • (1 : Matrix n n ℂ)) * (M₀ * elemOpE1 m) =
      blockHoriz3 B
        ((γ 0 - γ 1) • ((A + γ 1 • (1 : Matrix n n ℂ))⁻¹ * B))
        ((γ 0 - γ 2) • ((A + γ 2 • (1 : Matrix n n ℂ))⁻¹ * B)) := by
    rw [hM₀, elemOpE1, blockHoriz3_mul_block3x3, mul_blockHoriz3]
    simp only [Matrix.of_apply, one_smul, neg_smul, zero_smul, add_zero]
    congr 1
    · rw [Matrix.mul_inv_cancel_left_of_invertible]
    · exact hcancel_col 1
    · exact hcancel_col 2
  rw [← hmul, rank_mul_left_of_isUnit (hunit 0), rank_mul_right_of_isUnit _ isUnit_elemOpE1]

/-- Second rank-preservation step after clearing the remaining resolvents. -/
theorem rankEq_f2 (A : Matrix n n ℂ) (B : Matrix n m ℂ) {γ : Fin 3 → ℂ} (h01 : γ 0 ≠ γ 1)
    (hunit : ∀ k : Fin 3, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    (blockHoriz3 B
      ((γ 0 - γ 1) • ((A + γ 1 • (1 : Matrix n n ℂ))⁻¹ * B))
      ((γ 0 - γ 2) • ((A + γ 2 • (1 : Matrix n n ℂ))⁻¹ * B))).rank =
      (blockHoriz3
        ((A + γ 1 • (1 : Matrix n n ℂ)) * (A + γ 2 • (1 : Matrix n n ℂ)) * B)
        ((γ 0 - γ 1) • ((A + γ 2 • (1 : Matrix n n ℂ)) * B))
        (((γ 0 - γ 2) * (γ 1 - γ 2)) • B)).rank := by
  classical
  let _ : Invertible (A + γ 1 • (1 : Matrix n n ℂ)) := (hunit 1).invertible
  let _ : Invertible (A + γ 2 • (1 : Matrix n n ℂ)) := (hunit 2).invertible
  have hcomm : Commute (A + γ 1 • (1 : Matrix n n ℂ)) (A + γ 2 • (1 : Matrix n n ℂ)) :=
    ((Commute.refl A).add_right ((Commute.one_right A).smul_right (γ 2))).add_left
      ((Commute.one_left _).smul_left (γ 1))
  have h10 : γ 0 - γ 1 ≠ 0 := sub_ne_zero.mpr h01
  have hmul :
      ((A + γ 1 • (1 : Matrix n n ℂ)) * (A + γ 2 • (1 : Matrix n n ℂ))) *
        (blockHoriz3 B
          ((γ 0 - γ 1) • ((A + γ 1 • (1 : Matrix n n ℂ))⁻¹ * B))
          ((γ 0 - γ 2) • ((A + γ 2 • (1 : Matrix n n ℂ))⁻¹ * B)) * elemOpE2 m γ) =
        blockHoriz3
          ((A + γ 1 • (1 : Matrix n n ℂ)) * (A + γ 2 • (1 : Matrix n n ℂ)) * B)
          ((γ 0 - γ 1) • ((A + γ 2 • (1 : Matrix n n ℂ)) * B))
          (((γ 0 - γ 2) * (γ 1 - γ 2)) • B) := by
    rw [elemOpE2, blockHoriz3_mul_block3x3, mul_blockHoriz3]
    simp only [Matrix.of_apply, one_smul, zero_smul, add_zero, zero_add]
    congr 1
    · rw [Matrix.mul_smul, hcomm.eq, Matrix.mul_assoc (A + γ 2 • 1),
        Matrix.mul_inv_cancel_left_of_invertible]
    · have hcoef : (-(γ 0 - γ 2) / (γ 0 - γ 1)) * (γ 0 - γ 1) = -(γ 0 - γ 2) :=
        div_mul_cancel₀ _ h10
      have hleft :
          ((A + γ 1 • (1 : Matrix n n ℂ)) * (A + γ 2 • (1 : Matrix n n ℂ))) *
            ((-(γ 0 - γ 2) / (γ 0 - γ 1)) •
              ((γ 0 - γ 1) • ((A + γ 1 • (1 : Matrix n n ℂ))⁻¹ * B)) +
              (γ 0 - γ 2) • ((A + γ 2 • (1 : Matrix n n ℂ))⁻¹ * B)) =
            (γ 0 - γ 2) • ((A + γ 1 • (1 : Matrix n n ℂ)) * B -
              (A + γ 2 • (1 : Matrix n n ℂ)) * B) := by
        rw [smul_smul, hcoef, neg_smul, Matrix.mul_add, Matrix.mul_neg,
          Matrix.mul_smul, Matrix.mul_smul, hcomm.eq, Matrix.mul_assoc (A + γ 2 • 1),
          Matrix.mul_inv_cancel_left_of_invertible, ← hcomm.eq, Matrix.mul_assoc (A + γ 1 • 1),
          Matrix.mul_inv_cancel_left_of_invertible, ← smul_neg, ← smul_add, add_comm,
          ← sub_eq_add_neg]
      rw [hleft]
      have hdiff : (A + γ 1 • (1 : Matrix n n ℂ)) * B - (A + γ 2 • (1 : Matrix n n ℂ)) * B =
          (γ 1 - γ 2) • B := by
        rw [← Matrix.sub_mul, add_sub_add_left_eq_sub, ← sub_smul, Matrix.smul_mul, Matrix.one_mul]
      rw [hdiff, smul_smul]
  have hL : IsUnit ((A + γ 1 • (1 : Matrix n n ℂ)) * (A + γ 2 • (1 : Matrix n n ℂ))) :=
    (hunit 1).mul (hunit 2)
  rw [← hmul, rank_mul_left_of_isUnit hL, rank_mul_right_of_isUnit _ (isUnit_elemOpE2 γ)]

/-- Exact product identity for multiplying the second reduced block matrix on the right by
`elemOpE3 m γ`: the middle block is `A * B`. -/
theorem mul_elemOpE3_eq [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix n m ℂ) {γ : Fin 3 → ℂ}
    (h01 : γ 0 ≠ γ 1) (h02 : γ 0 ≠ γ 2) (h12 : γ 1 ≠ γ 2) :
    blockHoriz3
        ((A + γ 1 • (1 : Matrix n n ℂ)) * (A + γ 2 • (1 : Matrix n n ℂ)) * B)
        ((γ 0 - γ 1) • ((A + γ 2 • (1 : Matrix n n ℂ)) * B))
        (((γ 0 - γ 2) * (γ 1 - γ 2)) • B) *
      elemOpE3 m γ =
      blockHoriz3 ((A ^ 2 + (γ 1 + γ 2) • A) * B) (A * B) B := by
  have h1 : γ 0 - γ 1 ≠ 0 := sub_ne_zero.mpr h01
  have h2 : γ 0 - γ 2 ≠ 0 := sub_ne_zero.mpr h02
  have h3 : γ 1 - γ 2 ≠ 0 := sub_ne_zero.mpr h12
  have h23 : (γ 0 - γ 2) * (γ 1 - γ 2) ≠ 0 := mul_ne_zero h2 h3
  rw [elemOpE3, blockHoriz3_mul_block3x3]
  simp only [Matrix.of_apply, one_smul, zero_smul, add_zero, zero_add]
  congr 1
  · have hexp : (A + γ 1 • (1 : Matrix n n ℂ)) * (A + γ 2 • (1 : Matrix n n ℂ)) * B =
        (A ^ 2 + (γ 1 + γ 2) • A) * B + (γ 2 * γ 1) • B := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, ← pow_two, add_smul, smul_add, smul_smul]
      abel
    rw [hexp, smul_smul, div_mul_cancel₀ _ h23, neg_smul, add_neg_cancel_right]
  · rw [smul_smul, one_div_mul_cancel h1, one_smul, smul_smul, div_mul_cancel₀ _ h23, neg_smul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, add_neg_cancel_right]
  · rw [smul_smul, one_div_mul_cancel h23, one_smul]

/-- Repaired third rank-preservation step reducing to
`[(A^2 + (γ 1 + γ 2) • A) * B | A * B | B]`. -/
theorem rankEq_f3_repaired (A : Matrix n n ℂ) (B : Matrix n m ℂ) {γ : Fin 3 → ℂ} (h01 : γ 0 ≠ γ 1)
    (h02 : γ 0 ≠ γ 2) (h12 : γ 1 ≠ γ 2) :
    (blockHoriz3
        ((A + γ 1 • (1 : Matrix n n ℂ)) * (A + γ 2 • (1 : Matrix n n ℂ)) * B)
        ((γ 0 - γ 1) • ((A + γ 2 • (1 : Matrix n n ℂ)) * B))
        (((γ 0 - γ 2) * (γ 1 - γ 2)) • B)).rank =
      (blockHoriz3 ((A ^ 2 + (γ 1 + γ 2) • A) * B) (A * B) B).rank := by
  classical
  rw [← mul_elemOpE3_eq A B h01 h02 h12,
    rank_mul_right_of_isUnit _ (isUnit_elemOpE3 h01 h02 h12)]

/-- Repaired fourth rank-preservation step eliminating the `(γ 1 + γ 2) • A * B` term via
`elemOpE4Repaired m γ`. -/
theorem rankEq_f4_repaired (A : Matrix n n ℂ) (B : Matrix n m ℂ) (γ : Fin 3 → ℂ) :
    (blockHoriz3 ((A ^ 2 + (γ 1 + γ 2) • A) * B) (A * B) B).rank =
      (blockHoriz3 (A ^ 2 * B) (A * B) B).rank := by
  classical
  have hmul : blockHoriz3 ((A ^ 2 + (γ 1 + γ 2) • A) * B) (A * B) B * elemOpE4Repaired m γ =
      blockHoriz3 (A ^ 2 * B) (A * B) B := by
    rw [elemOpE4Repaired, blockHoriz3_mul_block3x3]
    simp only [Matrix.of_apply, one_smul, zero_smul, add_zero, zero_add]
    congr 1
    rw [Matrix.add_mul, Matrix.smul_mul, neg_smul]
    abel
  rw [← hmul, rank_mul_right_of_isUnit _ (isUnit_elemOpE4Repaired γ)]

/-- Full `N = 3` rank equality `(resolventColumnBlock A B γ).rank = A.controllabilityRank B` proved
via the explicit four-step elementary-operation chain. -/
theorem resolventColumnBlock_rank_fin_three_via_elementary
    (hn : Fintype.card n = 3) (A : Matrix n n ℂ) (B : Matrix n m ℂ) {γ : Fin 3 → ℂ}
    (h01 : γ 0 ≠ γ 1) (h02 : γ 0 ≠ γ 2) (h12 : γ 1 ≠ γ 2)
    (hunit : ∀ k : Fin 3, IsUnit (A + γ k • (1 : Matrix n n ℂ))) :
    (resolventColumnBlock A B γ).rank = A.controllabilityRank B := by
  classical
  rw [rankEq_f1 A B γ hunit, rankEq_f2 A B h01 hunit, rankEq_f3_repaired A B h01 h02 h12,
    rankEq_f4_repaired A B γ]
  let swap02 : Matrix (Fin 3 × m) (Fin 3 × m) ℂ :=
    block3x3 <| Matrix.of fun i j ↦
      match i, j with
      | 0, 2 => 1 | 1, 1 => 1 | 2, 0 => 1
      | _, _ => 0
  have hswap_unit : IsUnit swap02 := by
    refine isUnit_block3x3 ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
    rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    norm_num
  have hswap : blockHoriz3 (A ^ 2 * B) (A * B) B * swap02 =
      blockHoriz3 B (A * B) (A ^ 2 * B) := by
    rw [blockHoriz3_mul_block3x3]
    simp only [Matrix.of_apply, one_smul, zero_smul, add_zero, zero_add]
  rw [← rank_mul_right_of_isUnit _ hswap_unit, hswap, Matrix.controllabilityRank_eq_rank]
  let e : (Fin (Fintype.card n) × m) ≃ (Fin 3 × m) :=
    Equiv.prodCongr (Fin.castOrderIso hn).toEquiv (Equiv.refl m)
  have hreindex : blockHoriz3 B (A * B) (A ^ 2 * B) =
      (Matrix.controllabilityMatrix A B).reindex (Equiv.refl n) e := by
    ext i ⟨j, a⟩
    fin_cases j <;> simp [blockHoriz3, e, Matrix.controllabilityMatrix_apply]
  rw [hreindex, Matrix.rank_reindex]

end DimThreeChains

end DimensionThreeProof

end Papers.arxiv_2402_10489
