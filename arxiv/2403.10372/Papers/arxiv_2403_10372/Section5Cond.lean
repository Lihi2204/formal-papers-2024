module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Kishan Chand Gupta, Atul Gaur, "Construction of all MDS and involutory MDS
   matrices", arXiv:2403.10372, https://arxiv.org/abs/2403.10372, DOI:
   https://doi.org/10.3934/amc.2024033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10372.Examples

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 5 Parameterized `4 × 4` Conditions, Appendix A, and $\mathbb{F}_{2^2}$ Counts

This module formalizes:
- the parameterized `4 × 4` representative MDS matrix characterization of Section 5
  (`Sec:Counting_4_MDS`, `main.tex:776-816`) together with all 15 polynomial inequations of
  **Appendix A** (`ap:A`, `main.tex:1055-1077`) (`isMDSMatrix_repMatrix_paramR4_iff`);
- Table 1 and Table 2 counts for $\mathbb{F}_{2^2}$ (`card_repMDS_four_card_four`,
  `card_mds_four_card_four`, `card_repInvolutoryMDS_four_card_four`,
  `card_involutoryMDS_four_card_four`); and
- shared characteristic-`2` helpers (`det_fin_three_char_two`, `frobEquiv`).
-/

namespace Papers.arxiv_2403_10372

public section

/-! ### Shared Characteristic-`2` Helpers -/

section Helpers

/-- Expansion of a `3 × 3` determinant in characteristic `2` with all signs positive. -/
theorem det_fin_three_char_two {F : Type*} [CommRing F] [CharP F 2]
    (M : Matrix (Fin 3) (Fin 3) F) :
    M.det =
      M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 +
      M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 +
      M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0 := by
  rw [Matrix.det_fin_three]
  simp only [CharTwo.sub_eq_add]

/-- Frobenius automorphism `x ↦ x^2` on a finite field of characteristic `2`. -/
noncomputable def frobEquiv {F : Type*} [Field F] [Finite F] [CharP F 2] : F ≃+* F :=
  let hbij : Function.Bijective (fun x : F ↦ x ^ 2) := by
    refine Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_
    have h0 : (x + y) ^ 2 = 0 := by rw [CharTwo.add_sq, hxy, CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)
  { Equiv.ofBijective (fun x : F ↦ x ^ 2) hbij with
    map_mul' := fun x y ↦ mul_pow x y 2
    map_add' := fun x y ↦ CharTwo.add_sq x y }

/-- Evaluation of `frobEquiv`. -/
theorem frobEquiv_apply {F : Type*} [Field F] [Finite F] [CharP F 2] (x : F) :
    frobEquiv x = x ^ 2 := by rfl

private lemma forall_fin_three_iff {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

end Helpers

/-! ### Section 5 Parameterized `4 × 4` Conditions and Appendix A (`main.tex:776-816, 1058-1075`) -/

section ParameterizedSection5

/-- The parameterized `3 × 3` core matrix `R = Diag(λ₁, λ₂, λ₃) · M₁' · Diag(1, θ₂, θ₃)` from
Section 5 (`main.tex:782-787`), where `M₁' = repMatrix (mat2 a b c d)`. -/
def paramR4 {F : Type*} [Ring F] (a b c d l1 l2 l3 t2 t3 : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.diagonal ![l1, l2, l3] * repMatrix (mat2 a b c d) * Matrix.diagonal ![1, t2, t3]

/-- Entrywise explicit formula for `paramR4`. -/
theorem paramR4_eq_of {F : Type*} [CommRing F] (a b c d l1 l2 l3 t2 t3 : F) :
    paramR4 a b c d l1 l2 l3 t2 t3 = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => l1      | 0, 1 => l1 * t2     | 0, 2 => l1 * t3
      | 1, 0 => l2      | 1, 1 => a * l2 * t2 | 1, 2 => b * l2 * t3
      | _, 0 => l3      | _, 1 => c * l3 * t2 | _, _ => d * l3 * t3 := by
  ext i j
  rw [paramR4, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, repMatrix_zero_left, repMatrix_zero_right,
      repMatrix_mat2_11, repMatrix_mat2_12, repMatrix_mat2_21, repMatrix_mat2_22] <;>
    ring

/-- The 15 polynomial inequations of **Appendix A** (`ap:A`, `main.tex:1058-1075`), arising from
Condition 2 (`cond:Counting_4_MDS`) in Section 5. -/
def AppendixACond {F : Type*} [CommRing F] (a b c d l1 l2 l3 t2 t3 : F) : Prop :=
  a * l1 * l2 * t2 + a * l2 * t2 + l1 * l2 * t2 + l1 * t2 + l1 + l2 ≠ 0 ∧
  b * l1 * l2 * t3 + b * l2 * t3 + l1 * l2 * t3 + l1 * t3 + l1 + l2 ≠ 0 ∧
  a * l1 * l2 * t2 * t3 + b * l1 * l2 * t2 * t3 + a * l2 * t2 + b * l2 * t3 +
    l1 * t2 + l1 * t3 ≠ 0 ∧
  a * l1 * l2 * t2 * t3 + b * l1 * l2 * t2 * t3 + a * l1 * l2 * t2 + b * l1 * l2 * t3 +
    l1 * l2 * t2 + l1 * l2 * t3 ≠ 0 ∧
  c * l1 * l3 * t2 + c * l3 * t2 + l1 * l3 * t2 + l1 * t2 + l1 + l3 ≠ 0 ∧
  d * l1 * l3 * t3 + d * l3 * t3 + l1 * l3 * t3 + l1 * t3 + l1 + l3 ≠ 0 ∧
  c * l1 * l3 * t2 * t3 + d * l1 * l3 * t2 * t3 + c * l3 * t2 + d * l3 * t3 +
    l1 * t2 + l1 * t3 ≠ 0 ∧
  c * l1 * l3 * t2 * t3 + d * l1 * l3 * t2 * t3 + c * l1 * l3 * t2 + d * l1 * l3 * t3 +
    l1 * l3 * t2 + l1 * l3 * t3 ≠ 0 ∧
  a * l2 * l3 * t2 + c * l2 * l3 * t2 + a * l2 * t2 + c * l3 * t2 + l2 + l3 ≠ 0 ∧
  b * l2 * l3 * t3 + d * l2 * l3 * t3 + b * l2 * t3 + d * l3 * t3 + l2 + l3 ≠ 0 ∧
  b * c * l2 * l3 * t2 * t3 + a * d * l2 * l3 * t2 * t3 + a * l2 * t2 + c * l3 * t2 +
    b * l2 * t3 + d * l3 * t3 ≠ 0 ∧
  b * c * l2 * l3 * t2 * t3 + a * d * l2 * l3 * t2 * t3 + a * l2 * l3 * t2 + c * l2 * l3 * t2 +
    b * l2 * l3 * t3 + d * l2 * l3 * t3 ≠ 0 ∧
  a * l1 * l2 * t2 + c * l1 * l3 * t2 + a * l2 * l3 * t2 + c * l2 * l3 * t2 +
    l1 * l2 * t2 + l1 * l3 * t2 ≠ 0 ∧
  b * l1 * l2 * t3 + d * l1 * l3 * t3 + b * l2 * l3 * t3 + d * l2 * l3 * t3 +
    l1 * l2 * t3 + l1 * l3 * t3 ≠ 0 ∧
  b * c * l2 * l3 * t2 * t3 + a * d * l2 * l3 * t2 * t3 + a * l1 * l2 * t2 * t3 +
    b * l1 * l2 * t2 * t3 + c * l1 * l3 * t2 * t3 + d * l1 * l3 * t2 * t3 ≠ 0

/-- The 9 inequations of **Condition 3** in Section 5 (`main.tex:799-803`): no entry of `R`
equals `1`. -/
def Sec5Cond3 {F : Type*} [CommRing F] (a b c d l1 l2 l3 t2 t3 : F) : Prop :=
  l1 ≠ 1 ∧ l2 ≠ 1 ∧ l3 ≠ 1 ∧
  l1 * t2 + 1 ≠ 0 ∧ l1 * t3 + 1 ≠ 0 ∧ a * l2 * t2 + 1 ≠ 0 ∧
  b * l2 * t3 + 1 ≠ 0 ∧ c * l3 * t2 + 1 ≠ 0 ∧ d * l3 * t3 + 1 ≠ 0

/-- The 18 inequations of **Condition 4** in Section 5 (`main.tex:805-813`): elements within every
row and every column of `R` are pairwise distinct. -/
def Sec5Cond4 {F : Type*} [CommRing F] (a b c d l1 l2 l3 t2 t3 : F) : Prop :=
  t2 ≠ 1 ∧ t3 ≠ 1 ∧ t2 ≠ t3 ∧ l1 ≠ l2 ∧ l2 ≠ l3 ∧ l3 ≠ l1 ∧
  b * t3 + 1 ≠ 0 ∧ a * t2 + b * t3 ≠ 0 ∧ c * t2 + 1 ≠ 0 ∧
  d * t3 + 1 ≠ 0 ∧ c * t2 + d * t3 ≠ 0 ∧ a * t2 + 1 ≠ 0 ∧
  a * l2 + l1 ≠ 0 ∧ c * l3 + l1 ≠ 0 ∧ a * l2 + c * l3 ≠ 0 ∧
  b * l2 + l1 ≠ 0 ∧ d * l3 + l1 ≠ 0 ∧ b * l2 + d * l3 ≠ 0

private lemma paramR4_appendixA_iff {F : Type*} [Field F] [CharP F 2]
    (a b c d l1 l2 l3 t2 t3 : F) :
    let R := paramR4 a b c d l1 l2 l3 t2 t3
    ((∀ i, (replaceRowOnes R i).det ≠ 0) ∧ (∀ j, (replaceColOnes R j).det ≠ 0) ∧
      (∀ i j, (replaceRowColOnes R i j).det ≠ 0)) ↔
      AppendixACond a b c d l1 l2 l3 t2 t3 := by
  intro R
  have hR : R = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => l1      | 0, 1 => l1 * t2     | 0, 2 => l1 * t3
      | 1, 0 => l2      | 1, 1 => a * l2 * t2 | 1, 2 => b * l2 * t3
      | _, 0 => l3      | _, 1 => c * l3 * t2 | _, _ => d * l3 * t3 :=
    paramR4_eq_of a b c d l1 l2 l3 t2 t3
  have hrow0 : (replaceRowOnes R 0).det =
      b * c * l2 * l3 * t2 * t3 + a * d * l2 * l3 * t2 * t3 + a * l2 * l3 * t2 +
        c * l2 * l3 * t2 + b * l2 * l3 * t3 + d * l2 * l3 * t3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, one_ne_zero, Fin.reduceEq]
    ring
  have hrow1 : (replaceRowOnes R 1).det =
      c * l1 * l3 * t2 * t3 + d * l1 * l3 * t2 * t3 + c * l1 * l3 * t2 + d * l1 * l3 * t3 +
        l1 * l3 * t2 + l1 * l3 * t3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, zero_ne_one, Fin.reduceEq]
    ring
  have hrow2 : (replaceRowOnes R 2).det =
      a * l1 * l2 * t2 * t3 + b * l1 * l2 * t2 * t3 + a * l1 * l2 * t2 + b * l1 * l2 * t3 +
        l1 * l2 * t2 + l1 * l2 * t3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, Fin.reduceEq]
    ring
  have hcol0 : (replaceColOnes R 0).det =
      b * c * l2 * l3 * t2 * t3 + a * d * l2 * l3 * t2 * t3 + a * l1 * l2 * t2 * t3 +
        b * l1 * l2 * t2 * t3 + c * l1 * l3 * t2 * t3 + d * l1 * l3 * t2 * t3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, one_ne_zero, Fin.reduceEq]
    ring
  have hcol1 : (replaceColOnes R 1).det =
      b * l1 * l2 * t3 + d * l1 * l3 * t3 + b * l2 * l3 * t3 + d * l2 * l3 * t3 +
        l1 * l2 * t3 + l1 * l3 * t3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, zero_ne_one, Fin.reduceEq]
    ring
  have hcol2 : (replaceColOnes R 2).det =
      a * l1 * l2 * t2 + c * l1 * l3 * t2 + a * l2 * l3 * t2 + c * l2 * l3 * t2 +
        l1 * l2 * t2 + l1 * l3 * t2 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, Fin.reduceEq]
    ring
  have hrc00 : (replaceRowColOnes R 0 0).det =
      b * c * l2 * l3 * t2 * t3 + a * d * l2 * l3 * t2 * t3 + a * l2 * t2 + c * l3 * t2 +
        b * l2 * t3 + d * l3 * t3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowColOnes_apply, Matrix.of_apply, Fin.val_one, Fin.val_two,
      ↓reduceIte, one_ne_zero, Fin.reduceEq, or_self, or_true, true_or]
    ring
  have hrc01 : (replaceRowColOnes R 0 1).det =
      b * l2 * l3 * t3 + d * l2 * l3 * t3 + b * l2 * t3 + d * l3 * t3 + l2 + l3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, or_self, or_true, true_or]
    ring
  have hrc02 : (replaceRowColOnes R 0 2).det =
      a * l2 * l3 * t2 + c * l2 * l3 * t2 + a * l2 * t2 + c * l3 * t2 + l2 + l3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, one_ne_zero, Fin.reduceEq, or_self, or_true, true_or]
    ring
  have hrc10 : (replaceRowColOnes R 1 0).det =
      c * l1 * l3 * t2 * t3 + d * l1 * l3 * t2 * t3 + c * l3 * t2 + d * l3 * t3 +
        l1 * t2 + l1 * t3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, or_self, or_true, true_or]
    ring
  have hrc11 : (replaceRowColOnes R 1 1).det =
      d * l1 * l3 * t3 + d * l3 * t3 + l1 * l3 * t3 + l1 * t3 + l1 + l3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_two,
      ↓reduceIte, zero_ne_one, Fin.reduceEq, or_self, or_true, true_or]
    ring
  have hrc12 : (replaceRowColOnes R 1 2).det =
      c * l1 * l3 * t2 + c * l3 * t2 + l1 * l3 * t2 + l1 * t2 + l1 + l3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, zero_ne_one, Fin.reduceEq, or_self, or_true, true_or]
    ring
  have hrc20 : (replaceRowColOnes R 2 0).det =
      a * l1 * l2 * t2 * t3 + b * l1 * l2 * t2 * t3 + a * l2 * t2 + b * l2 * t3 +
        l1 * t2 + l1 * t3 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, one_ne_zero, Fin.reduceEq, or_self, or_true, true_or]
    ring
  have hrc21 : (replaceRowColOnes R 2 1).det =
      b * l1 * l2 * t3 + b * l2 * t3 + l1 * l2 * t3 + l1 * t3 + l1 + l2 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, zero_ne_one, Fin.reduceEq, or_self, or_true, true_or]
    ring
  have hrc22 : (replaceRowColOnes R 2 2).det =
      a * l1 * l2 * t2 + a * l2 * t2 + l1 * l2 * t2 + l1 * t2 + l1 + l2 := by
    rw [det_fin_three_char_two, hR]
    simp only [replaceRowColOnes_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      ↓reduceIte, Fin.reduceEq, or_self, or_true, true_or]
    ring
  simp only [forall_fin_three_iff, AppendixACond, hrow0, hrow1, hrow2, hcol0, hcol1, hcol2,
    hrc00, hrc01, hrc02, hrc10, hrc11, hrc12, hrc20, hrc21, hrc22]
  constructor
  · rintro ⟨⟨r0, r1, r2⟩, ⟨c0, c1, c2⟩,
      ⟨rc00, rc01, rc02⟩, ⟨rc10, rc11, rc12⟩, ⟨rc20, rc21, rc22⟩⟩
    exact ⟨rc22, rc21, rc20, r2, rc12, rc11, rc10, r1, rc02, rc01, rc00, r0, c2, c1, c0⟩
  · rintro ⟨rc22, rc21, rc20, r2, rc12, rc11, rc10, r1, rc02, rc01, rc00, r0, c2, c1, c0⟩
    exact ⟨⟨r0, r1, r2⟩, ⟨c0, c1, c2⟩,
      ⟨rc00, rc01, rc02⟩, ⟨rc10, rc11, rc12⟩, ⟨rc20, rc21, rc22⟩⟩

/-- **Section 5 Parameterized `4 × 4` Characterization** (`main.tex:788-816`, Appendix A):
over any field `F` of characteristic `2`, for `λ₁, λ₂, λ₃, θ₂, θ₃ ∈ Fˣ`, the bordered `4 × 4`
representative matrix `repMatrix (paramR4 a b c d λ₁ λ₂ λ₃ θ₂ θ₃)` is MDS if and only if
Conditions 1–5 (Lemma 2's `RepMDS3Cond`, the 15 Appendix A inequations, the 9 Condition 3
inequations, the 18 Condition 4 inequations, and `det (R - U) ≠ 0`) all hold. -/
theorem isMDSMatrix_repMatrix_paramR4_iff {F : Type*} [Field F] [CharP F 2]
    {a b c d l1 l2 l3 t2 t3 : F}
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0) :
    let R := paramR4 a b c d l1 l2 l3 t2 t3
    IsMDSMatrix (repMatrix R) ↔
      RepMDS3Cond a b c d ∧
      AppendixACond a b c d l1 l2 l3 t2 t3 ∧
      Sec5Cond3 a b c d l1 l2 l3 t2 t3 ∧
      Sec5Cond4 a b c d l1 l2 l3 t2 t3 ∧
      (R - allOnesMatrix 3 F).det ≠ 0 := by
  intro R
  rw [isMDSMatrix_repMatrix_iff_four]
  have hR : R = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => l1      | 0, 1 => l1 * t2     | 0, 2 => l1 * t3
      | 1, 0 => l2      | 1, 1 => a * l2 * t2 | 1, 2 => b * l2 * t3
      | _, 0 => l3      | _, 1 => c * l3 * t2 | _, _ => d * l3 * t3 :=
    paramR4_eq_of a b c d l1 l2 l3 t2 t3
  have h1 : IsMDSMatrix R ↔ RepMDS3Cond a b c d := by
    have hd1 : ∀ i : Fin 3, (![l1, l2, l3] : Fin 3 → F) i ≠ 0 := by
      intro i; fin_cases i <;> simp [hl1, hl2, hl3]
    have hd2 : ∀ j : Fin 3, (![1, t2, t3] : Fin 3 → F) j ≠ 0 := by
      intro j; fin_cases j <;> simp [ht2, ht3]
    rw [show R = Matrix.diagonal ![l1, l2, l3] * repMatrix (mat2 a b c d) *
      Matrix.diagonal ![1, t2, t3] from rfl,
      isMDSMatrix_diagonal_mul_mul_diagonal_iff _ hd1 hd2, isMDSMatrix_repMatrix_mat2_iff]
  have h2 := paramR4_appendixA_iff a b c d l1 l2 l3 t2 t3
  have h3 : (∀ i j, R i j ≠ 1) ↔ Sec5Cond3 a b c d l1 l2 l3 t2 t3 := by
    rw [hR]
    simp only [forall_fin_three_iff, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Sec5Cond3, ne_eq, CharTwo.add_eq_zero]
    constructor
    · rintro ⟨⟨e00, e01, e02⟩, ⟨e10, e11, e12⟩, ⟨e20, e21, e22⟩⟩
      exact ⟨e00, e10, e20, e01, e02, e11, e12, e21, e22⟩
    · rintro ⟨e00, e10, e20, e01, e02, e11, e12, e21, e22⟩
      exact ⟨⟨e00, e01, e02⟩, ⟨e10, e11, e12⟩, ⟨e20, e21, e22⟩⟩
  have h4 : ((∀ i, Function.Injective (fun j ↦ R i j)) ∧
      (∀ j, Function.Injective (fun i ↦ R i j))) ↔
      Sec5Cond4 a b c d l1 l2 l3 t2 t3 := by
    have hinj3 : ∀ f : Fin 3 → F, Function.Injective f ↔
        f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := fun f ↦ by
      constructor
      · intro hf
        exact ⟨fun h ↦ absurd (hf h) (by decide), fun h ↦ absurd (hf h) (by decide),
          fun h ↦ absurd (hf h) (by decide)⟩
      · rintro ⟨h01, h02, h12⟩ x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [ne_comm]
    simp only [hinj3, forall_fin_three_iff, hR, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two, Sec5Cond4]
    have hmul_ne : ∀ {u x y : F}, u ≠ 0 → (u * x ≠ u * y ↔ x ≠ y) := fun hu ↦
      ⟨fun h hxy ↦ h (by rw [hxy]), fun h hux ↦ h (mul_left_cancel₀ hu hux)⟩
    have hrmul_ne : ∀ {u x y : F}, u ≠ 0 → (x * u ≠ y * u ↔ x ≠ y) := fun hu ↦
      ⟨fun h hxy ↦ h (by rw [hxy]), fun h hux ↦ h (mul_right_cancel₀ hu hux)⟩
    have hchar : ∀ {x y : F}, x + y ≠ 0 ↔ x ≠ y := fun {_ _} ↦ not_congr CharTwo.add_eq_zero
    simp only [hchar]
    constructor
    · rintro ⟨⟨⟨hr01, hr02, hr03⟩, ⟨hr11, hr12, hr13⟩, ⟨hr21, hr22, hr23⟩⟩,
        ⟨hc01, hc02, hc03⟩, ⟨hc11, hc12, hc13⟩, ⟨hc21, hc22, hc23⟩⟩
      refine ⟨(hmul_ne hl1).mp (by simpa using hr01.symm),
        (hmul_ne hl1).mp (by simpa using hr02.symm),
        (hmul_ne hl1).mp hr03, hc01, hc03, hc02.symm,
        (hmul_ne hl2).mp (by simpa [mul_assoc, mul_left_comm] using hr12.symm),
        (hmul_ne hl2).mp (by simpa [mul_assoc, mul_left_comm] using hr13),
        (hmul_ne hl3).mp (by simpa [mul_assoc, mul_left_comm] using hr21.symm),
        (hmul_ne hl3).mp (by simpa [mul_assoc, mul_left_comm] using hr22.symm),
        (hmul_ne hl3).mp (by simpa [mul_assoc, mul_left_comm] using hr23),
        (hmul_ne hl2).mp (by simpa [mul_assoc, mul_left_comm] using hr11.symm),
        (hrmul_ne ht2).mp hc11.symm, (hrmul_ne ht2).mp hc12.symm, (hrmul_ne ht2).mp hc13,
        (hrmul_ne ht3).mp hc21.symm, (hrmul_ne ht3).mp hc22.symm, (hrmul_ne ht3).mp hc23⟩
    · rintro ⟨ht21, ht31, ht23, hl12, hl23, hl31, hbt3, hab, hct2, hdt3, hcd, hat2,
        hal2, hcl3, hac, hbl2, hdl3, hbd⟩
      refine ⟨⟨⟨by intro h; exact ht21 (mul_left_cancel₀ hl1 (by simpa using h.symm)),
          by intro h; exact ht31 (mul_left_cancel₀ hl1 (by simpa using h.symm)),
          (hmul_ne hl1).mpr ht23⟩,
        ⟨by intro h; exact hat2 (mul_left_cancel₀ hl2 (by linear_combination -h)),
          by intro h; exact hbt3 (mul_left_cancel₀ hl2 (by linear_combination -h)),
          by intro h; exact hab (mul_left_cancel₀ hl2 (by linear_combination h))⟩,
        ⟨by intro h; exact hct2 (mul_left_cancel₀ hl3 (by linear_combination -h)),
          by intro h; exact hdt3 (mul_left_cancel₀ hl3 (by linear_combination -h)),
          by intro h; exact hcd (mul_left_cancel₀ hl3 (by linear_combination h))⟩⟩,
        ⟨hl12, hl31.symm, hl23⟩,
        ⟨(hrmul_ne ht2).mpr hal2.symm, (hrmul_ne ht2).mpr hcl3.symm, (hrmul_ne ht2).mpr hac⟩,
        ⟨(hrmul_ne ht3).mpr hbl2.symm, (hrmul_ne ht3).mpr hdl3.symm, (hrmul_ne ht3).mpr hbd⟩⟩
  constructor
  · intro h
    exact ⟨h1.mp h.isMDS, h2.mp ⟨h.det_replaceRowOnes_ne_zero, h.det_replaceColOnes_ne_zero,
      h.det_replaceRowColOnes_ne_zero⟩, h3.mp h.entry_ne_one,
      h4.mp ⟨h.row_injective, h.col_injective⟩, h.det_sub_allOnes_ne_zero⟩
  · rintro ⟨hc1, hc2, hc3, hc4, hc5⟩
    obtain ⟨hr, hc, hrc⟩ := h2.mpr hc2
    obtain ⟨hri, hci⟩ := h4.mpr hc4
    exact ⟨h1.mpr hc1, hr, hc, hrc, h3.mpr hc3, hri, hci, hc5⟩

end ParameterizedSection5

/-! ### Tables 1 and 2 for $\mathbb{F}_{2^2}$ (`Fintype.card F = 4`, `main.tex:767, 826, 836`) -/

section CardFour

/-- **Table 1 ($\mathbb{F}_{2^2}$)**: there are `0` representative MDS matrices of order `4` over
any field of cardinality `4`. -/
theorem card_repMDS_four_card_four {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 4) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsRepMatrix M ∧ IsMDSMatrix M } = 0 := by
  classical
  have hempty : IsEmpty { M : Matrix (Fin 4) (Fin 4) F // IsRepMatrix M ∧ IsMDSMatrix M } := by
    refine ⟨fun ⟨M, hrep, hmds⟩ ↦ ?_⟩
    let R : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j ↦ M i.succ j.succ
    have hMeq : M = repMatrix R := by
      ext i j
      cases i using Fin.cases with
      | zero => rw [hrep.zero_left, repMatrix_zero_left]
      | succ i' =>
        cases j using Fin.cases with
        | zero => rw [hrep.zero_right, repMatrix_zero_right]
        | succ j' => rw [repMatrix_succ_succ]; rfl
    have hcond : SatisfiesRepConditions R := (hMeq ▸ hmds).satisfiesRepConditions
    let S : Finset F := Finset.univ.image (fun j : Fin 3 ↦ R 0 j)
    have hScard : S.card = 3 := by
      rw [Finset.card_image_of_injective _ (hcond.row_injective 0), Finset.card_univ,
        Fintype.card_fin]
    have hsub : S ⊆ Finset.univ \ ({0, 1} : Finset F) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hcond.isMDS.entry_ne_zero 0 j, hcond.entry_ne_one 0 j⟩
    have hle := Finset.card_le_card hsub
    rw [hScard, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair (zero_ne_one : (0 : F) ≠ 1), hcard] at hle
    omega
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

/-- **Table 1 ($\mathbb{F}_{2^2}$)**: there are `0` MDS matrices of order `4` over any field of
cardinality `4`. -/
theorem card_mds_four_card_four {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = 4) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsMDSMatrix M } = 0 := by
  rw [card_mdsMatrix_eq_pow_mul_card_repMDS, card_repMDS_four_card_four hcard, mul_zero]

/-- **Table 2 ($\mathbb{F}_{2^2}$)**: there are `0` involutory-liftable representative MDS matrices
of order `4` over any field of cardinality `4`. -/
theorem card_repInvolutoryMDS_four_card_four {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 4) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F //
        IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } = 0 := by
  classical
  have hempty : IsEmpty { M : Matrix (Fin 4) (Fin 4) F //
      IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } := by
    refine ⟨fun ⟨M, hrep, hmds, _⟩ ↦ ?_⟩
    have h0 := card_repMDS_four_card_four hcard
    have hpos : 0 < Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsRepMatrix M ∧ IsMDSMatrix M } :=
      Nat.card_pos_iff.mpr ⟨⟨⟨M, hrep, hmds⟩⟩, inferInstance⟩
    omega
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

/-- **Table 2 ($\mathbb{F}_{2^2}$)**: there are `0` involutory MDS matrices of order `4` over any
field of cardinality `4`. -/
theorem card_involutoryMDS_four_card_four {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 4) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsInvolutory M ∧ IsMDSMatrix M } = 0 := by
  have hchar : CharP F 2 := (charP_two_of_card_eq_two_pow (m := 2) hcard).1
  rw [card_involutoryMDS_eq_pow_mul_card_repInvolutoryMDS_char_two,
    card_repInvolutoryMDS_four_card_four hcard, mul_zero]

end CardFour

end

end Papers.arxiv_2403_10372
