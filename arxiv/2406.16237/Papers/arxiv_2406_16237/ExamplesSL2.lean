module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Matheus Cavalheiro, Alexandre José
   Santana, Eduardo Celso Viscovini, "An accessibility condition for discrete-time linear
   systems on Lie groups", arXiv:2406.16237, https://arxiv.org/abs/2406.16237. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16237.AdRank
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Example 1: Discrete-Time Linear Systems on `SL(2, ℝ)`

Formalization of Section 3.2, Example 1 (`main.tex` lines 665–878) of Cavalheiro, Santana, and
Viscovini, *An accessibility condition for discrete-time linear systems on Lie groups*
(`arXiv:2406.16237v1`), on the canonical carrier `Matrix.SpecialLinearGroup (Fin 2) ℝ`:
* conjugation `C_h(g) = h * g * h⁻¹` by `h ∈ GL(2, ℝ)`, exact `2 × 2` inverse formula, general
  conjugation entry formulas (`lines 710–715`) and `ℝ⁴ → ℝ⁴` derivative matrix (`lines 719–727`),
  and Lean disproof of the swapped off-diagonals in the printed inverse formula (`lines 690–694`);
* identification of `GroupLieAlgebra 𝓘(ℝ, SL2Model) SL2` with trace-zero matrices and explicit
  formulas for `d(C_h)_1` and `d̂ F_u` (`lines 667, 836–847`);
* the concrete unipotent system `h = exp [[0, 1], [0, 0]] = [[1, 1], [0, 1]]` and
  `F(u) = [[1 + u, -u], [u, 1 - u]]` (`lines 729–878`), including:
  - matrix exponential identity `exp M = I + M = h` (`lines 750–764`),
  - `f₀` and `df₀` (`lines 768–779`),
  - Lean disproof of the misprinted 3-step matrix, Jacobian, and everywhere-full-rank claim
    (`lines 791–821`) alongside the exact regular pair witness `(1, 0)` at horizon `k = 3`,
  - `dim W = 1` (`lines 850–856`), Kalman matrix columns `(X₀, T X₀, T² X₀)` with full rank `3`,
    `accessibilitySubalgebra = ⊤`, `SatisfiesAdRank`, local controllability, openness of `R(1)` and
    `C(1)`, `IsAccessible`, and the control set `D = cl(R(1)) ∩ C(1)` containing `1` in its
    interior.

## Source correspondence

Compiled `main.tex` (`arXiv:2406.16237v1`):
* Section 3.2, Example 1: lines 665–878.
-/

@[expose] public section

noncomputable section

open Filter Function Manifold Set TauCeti.Lie
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2406_16237

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The canonical real special linear group `SL(2, ℝ)`. -/
abbrev SL2 : Type := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Model tangent space `Fin 3 → ℝ` of `SL(2, ℝ)`. -/
abbrev SL2Model : Type := Matrix.SpecialLinearGroup.Model (Fin 2) ℝ

/-- Construct a `2 × 2` matrix from its four entries. -/
def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp] theorem mat2_00 {α : Type*} (a b c d : α) : mat2 a b c d 0 0 = a := rfl
@[simp] theorem mat2_01 {α : Type*} (a b c d : α) : mat2 a b c d 0 1 = b := rfl
@[simp] theorem mat2_10 {α : Type*} (a b c d : α) : mat2 a b c d 1 0 = c := rfl
@[simp] theorem mat2_11 {α : Type*} (a b c d : α) : mat2 a b c d 1 1 = d := rfl

section ConjugationAndErratum1

/-- Conjugation automorphism `C_h(g) = h * g * h⁻¹` on `SL(2, ℝ)` for `h ∈ GL(2, ℝ)`. -/
def conjGL (h : GL (Fin 2) ℝ) : SL2 ≃* SL2 where
  toFun g :=
    ⟨(h : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ), by
      have hu : (h : Matrix (Fin 2) (Fin 2) ℝ) *
          ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := h.mul_inv
      calc
        ((h : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
            ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).det
            = (h : Matrix (Fin 2) (Fin 2) ℝ).det * (g : Matrix (Fin 2) (Fin 2) ℝ).det *
                ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
              simp [Matrix.det_mul]
        _ = ((h : Matrix (Fin 2) (Fin 2) ℝ) *
              ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).det := by
            rw [g.2, mul_one, ← Matrix.det_mul]
        _ = 1 := by rw [hu, Matrix.det_one]⟩
  invFun g :=
    ⟨((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
        (h : Matrix (Fin 2) (Fin 2) ℝ), by
      have hu : ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          (h : Matrix (Fin 2) (Fin 2) ℝ) = 1 := h.inv_mul
      calc
        (((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
            (h : Matrix (Fin 2) (Fin 2) ℝ)).det
            = ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det *
                (g : Matrix (Fin 2) (Fin 2) ℝ).det *
                (h : Matrix (Fin 2) (Fin 2) ℝ).det := by
              simp [Matrix.det_mul]
        _ = (((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
              (h : Matrix (Fin 2) (Fin 2) ℝ)).det := by
            rw [g.2, mul_one, ← Matrix.det_mul]
        _ = 1 := by rw [hu, Matrix.det_one]⟩
  left_inv g := by
    apply Subtype.ext
    have hL : ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        (h : Matrix (Fin 2) (Fin 2) ℝ) = 1 := h.inv_mul
    calc
      ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((h : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
            ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) *
          (h : Matrix (Fin 2) (Fin 2) ℝ)
          = (((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
              (h : Matrix (Fin 2) (Fin 2) ℝ)) *
              (g : Matrix (Fin 2) (Fin 2) ℝ) *
              (((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                (h : Matrix (Fin 2) (Fin 2) ℝ)) := by
            simp only [mul_assoc]
      _ = (g : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hL, one_mul, mul_one]
  right_inv g := by
    apply Subtype.ext
    let hM : Matrix (Fin 2) (Fin 2) ℝ := h.val
    let hiM : Matrix (Fin 2) (Fin 2) ℝ := h⁻¹.val
    have hR : hM * hiM = 1 := h.mul_inv
    change hM * (hiM * (g : Matrix (Fin 2) (Fin 2) ℝ) * hM) * hiM =
      (g : Matrix (Fin 2) (Fin 2) ℝ)
    simp only [mul_assoc]
    rw [hR, mul_one, ← mul_assoc, hR, one_mul]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    let hM : Matrix (Fin 2) (Fin 2) ℝ := h.val
    let hiM : Matrix (Fin 2) (Fin 2) ℝ := h⁻¹.val
    have hL : hiM * hM = 1 := h.inv_mul
    change hM * ((g₁ * g₂ : SL2) : Matrix (Fin 2) (Fin 2) ℝ) * hiM =
      (hM * (g₁ : Matrix (Fin 2) (Fin 2) ℝ) * hiM) *
        (hM * (g₂ : Matrix (Fin 2) (Fin 2) ℝ) * hiM)
    rw [Matrix.SpecialLinearGroup.coe_mul]
    calc
      hM * ((g₁ : Matrix (Fin 2) (Fin 2) ℝ) * (g₂ : Matrix (Fin 2) (Fin 2) ℝ)) * hiM
          = hM * (g₁ : Matrix (Fin 2) (Fin 2) ℝ) * (1 * (g₂ : Matrix (Fin 2) (Fin 2) ℝ)) * hiM := by
            simp only [one_mul, mul_assoc]
      _ = hM * (g₁ : Matrix (Fin 2) (Fin 2) ℝ) * ((hiM * hM) * (g₂ : Matrix (Fin 2) (Fin 2) ℝ)) *
            hiM := by
            rw [hL]
      _ = (hM * (g₁ : Matrix (Fin 2) (Fin 2) ℝ) * hiM) *
            (hM * (g₂ : Matrix (Fin 2) (Fin 2) ℝ) * hiM) := by
            simp only [mul_assoc]

@[simp]
theorem coe_conjGL (h : GL (Fin 2) ℝ) (g : SL2) :
    (conjGL h g : Matrix (Fin 2) (Fin 2) ℝ) =
      (h : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := rfl

@[simp]
theorem conjGL_symm (h : GL (Fin 2) ℝ) : (conjGL h).symm = conjGL h⁻¹ := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  change (((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
      (h : Matrix (Fin 2) (Fin 2) ℝ)) =
    ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
      ((((h⁻¹)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
  simp

theorem continuous_conjGL (h : GL (Fin 2) ℝ) : Continuous (conjGL h) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

/-- True inverse formula for any `h ∈ GL(2, ℝ)`:
`h⁻¹ = (h₁₁ h₂₂ - h₁₂ h₂₁)⁻¹ • [[h₂₂, -h₁₂], [-h₂₁, h₁₁]]`. -/
theorem gl2_inv_eq (h : GL (Fin 2) ℝ) :
    ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0)⁻¹ •
        mat2 (h.val 1 1) (-h.val 0 1) (-h.val 1 0) (h.val 0 0) := by
  set d := h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0
  have hdet : d ≠ 0 := by
    dsimp [d]
    rw [← Matrix.det_fin_two h.val]
    exact Matrix.GeneralLinearGroup.det_ne_zero h
  have hmul_eq : h.val * (d⁻¹ • mat2 (h.val 1 1) (-h.val 0 1) (-h.val 1 0) (h.val 0 0)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
        mat2, Matrix.of_apply, Matrix.one_apply]
    · norm_num; field_simp [hdet]; dsimp [d]; ring
    · norm_num; ring
    · norm_num; ring
    · norm_num; field_simp [hdet]; dsimp [d]; ring
  have hL : ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * h.val = 1 := h.inv_mul
  calc
    ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
        = ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * 1 := (Matrix.mul_one _).symm
    _ = ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          (h.val * (d⁻¹ • mat2 (h.val 1 1) (-h.val 0 1) (-h.val 1 0) (h.val 0 0))) := by
        rw [hmul_eq]
    _ = (((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * h.val) *
          (d⁻¹ • mat2 (h.val 1 1) (-h.val 0 1) (-h.val 1 0) (h.val 0 0)) := by
        rw [Matrix.mul_assoc]
    _ = d⁻¹ • mat2 (h.val 1 1) (-h.val 0 1) (-h.val 1 0) (h.val 0 0) := by
        rw [hL, Matrix.one_mul]

/-- The matrix inverse formula printed in `main.tex` lines 690–694 (with `-h₂₁` and `-h₁₂`
swapped relative to the true adjugate). -/
def paperPrintedInv2 (h : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (h 0 0 * h 1 1 - h 1 0 * h 0 1)⁻¹ • mat2 (h 1 1) (-h 1 0) (-h 0 1) (h 0 0)

/-- **Erratum (`main.tex` lines 690–694)**: `paperPrintedInv2 h` swaps `-h₂₁` and `-h₁₂`, so for
`h = [[1, 1], [0, 1]] ∈ GL(2, ℝ)` the product `h * paperPrintedInv2 h = [[0, 1], [-1, 1]] ≠ 1`. -/
theorem erratum_gl2_inverse :
    ∃ h : GL (Fin 2) ℝ,
      h.val * paperPrintedInv2 h.val ≠ 1 ∧
        ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ≠ paperPrintedInv2 h.val := by
  let h : GL (Fin 2) ℝ :=
    { val := mat2 1 1 0 1
      inv := mat2 1 (-1) 0 1
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
  refine ⟨h, ?_, ?_⟩
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp [h, paperPrintedInv2, Matrix.mul_apply] at h00
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    simp [h, paperPrintedInv2] at h01

/-- Exact entry formulas for `f₀(g) = h g h⁻¹` (`main.tex` lines 710–715), matching the true
inverse `h⁻¹`. -/
theorem conjGL_entries (h : GL (Fin 2) ℝ) (g : SL2) :
    let h₁₁ := h.val 0 0; let h₁₂ := h.val 0 1
    let h₂₁ := h.val 1 0; let h₂₂ := h.val 1 1
    let g₁₁ := g.val 0 0; let g₁₂ := g.val 0 1
    let g₂₁ := g.val 1 0; let g₂₂ := g.val 1 1
    (conjGL h g).val 0 0 =
        (g₁₂ * h₁₁ * h₂₁ + g₂₂ * h₁₂ * h₂₁ - g₁₁ * h₁₁ * h₂₂ - g₂₁ * h₁₂ * h₂₂) /
          (h₁₂ * h₂₁ - h₁₁ * h₂₂) ∧
      (conjGL h g).val 0 1 =
        (g₁₂ * h₁₁ ^ 2 - h₁₂ * (g₁₁ * h₁₁ - g₂₂ * h₁₁ + g₂₁ * h₁₂)) /
          (-h₁₂ * h₂₁ + h₁₁ * h₂₂) ∧
      (conjGL h g).val 1 0 =
        (-g₁₂ * h₂₁ ^ 2 + h₂₂ * (g₁₁ * h₂₁ - g₂₂ * h₂₁ + g₂₁ * h₂₂)) /
          (-h₁₂ * h₂₁ + h₁₁ * h₂₂) ∧
      (conjGL h g).val 1 1 =
        (g₁₂ * h₁₁ * h₂₁ + g₂₂ * h₁₁ * h₂₂ - h₁₂ * (g₁₁ * h₂₁ + g₂₁ * h₂₂)) /
          (-h₁₂ * h₂₁ + h₁₁ * h₂₂) := by
  dsimp only
  set d := h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0
  have hdet : d ≠ 0 := by
    dsimp [d]
    rw [← Matrix.det_fin_two h.val]
    exact Matrix.GeneralLinearGroup.det_ne_zero h
  have hd0 : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = d := rfl
  have hd1 : h.val 0 1 * h.val 1 0 - h.val 0 0 * h.val 1 1 = -d := by dsimp [d]; ring
  have hd2 : -h.val 0 1 * h.val 1 0 + h.val 0 0 * h.val 1 1 = d := by dsimp [d]; ring
  simp only [coe_conjGL, gl2_inv_eq, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]
  rw [hd0, hd1, hd2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hdet] <;> ring

/-- Flattened `ℝ⁴ → ℝ⁴` representation `(g₁₁, g₁₂, g₂₁, g₂₂) ↦ entries(h * g * h⁻¹)` of
conjugation (`main.tex` line 717). -/
def conjMatR4 (h : GL (Fin 2) ℝ) (g : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    h.val * mat2 (g 0) (g 1) (g 2) (g 3) * ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  ![M 0 0, M 0 1, M 1 0, M 1 1]

/-- Exact `4 × 4` Jacobian matrix `df₀` from `main.tex` lines 719–727. -/
def conjMatR4Jac (h : GL (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let h₁₁ := h.val 0 0; let h₁₂ := h.val 0 1
  let h₂₁ := h.val 1 0; let h₂₂ := h.val 1 1
  let d := h₁₁ * h₂₂ - h₁₂ * h₂₁
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(h₁₁ * h₂₂) / (-d)
    | 0, 1 => (h₁₁ * h₂₁) / (-d)
    | 0, 2 => -(h₁₂ * h₂₂) / (-d)
    | 0, 3 => (h₁₂ * h₂₁) / (-d)
    | 1, 0 => -(h₁₁ * h₁₂) / d
    | 1, 1 => h₁₁ ^ 2 / d
    | 1, 2 => -(h₁₂ ^ 2) / d
    | 1, 3 => (h₁₁ * h₁₂) / d
    | 2, 0 => (h₂₁ * h₂₂) / d
    | 2, 1 => -(h₂₁ ^ 2) / d
    | 2, 2 => h₂₂ ^ 2 / d
    | 2, 3 => -(h₂₁ * h₂₂) / d
    | 3, 0 => -(h₁₂ * h₂₁) / d
    | 3, 1 => (h₁₁ * h₂₁) / d
    | 3, 2 => -(h₁₂ * h₂₂) / d
    | 3, 3 => (h₁₁ * h₂₂) / d

/-- Since `conjMatR4 h` is linear, its Fréchet derivative at every `g` is given by `conjMatR4Jac h`
(`main.tex` lines 719–727). -/
theorem fderiv_conjMatR4 (h : GL (Fin 2) ℝ) (g v : Fin 4 → ℝ) :
    fderiv ℝ (conjMatR4 h) g v = Matrix.mulVec (conjMatR4Jac h) v := by
  have hlin : (conjMatR4 h : (Fin 4 → ℝ) → Fin 4 → ℝ) =
      (Matrix.toLin' (conjMatR4Jac h)).toContinuousLinearMap := by
    have hdet : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 ≠ 0 := by
      rw [← Matrix.det_fin_two h.val]
      exact Matrix.GeneralLinearGroup.det_ne_zero h
    have hneg : -(h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0) ≠ 0 := neg_ne_zero.mpr hdet
    ext x i
    fin_cases i
    · change conjMatR4 h x 0 = Matrix.mulVec (conjMatR4Jac h) x 0
      simp only [conjMatR4, gl2_inv_eq, conjMatR4Jac, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, mat2_00, mat2_01,
        mat2_10, mat2_11, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero]
      field_simp [hdet, hneg]; ring
    · change conjMatR4 h x 1 = Matrix.mulVec (conjMatR4Jac h) x 1
      simp only [conjMatR4, gl2_inv_eq, conjMatR4Jac, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, mat2_00, mat2_01,
        mat2_10, mat2_11, smul_eq_mul, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hdet]; ring
    · change conjMatR4 h x 2 = Matrix.mulVec (conjMatR4Jac h) x 2
      have hvec2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := by simp
      simp only [conjMatR4, hvec2, gl2_inv_eq, conjMatR4Jac, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
        mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul, Fin.isValue]
      field_simp [hdet]; ring
    · change conjMatR4 h x 3 = Matrix.mulVec (conjMatR4Jac h) x 3
      have hvec3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := by simp
      simp only [conjMatR4, hvec3, gl2_inv_eq, conjMatR4Jac, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
        mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul, Fin.isValue]
      field_simp [hdet]; ring
  rw [hlin, ContinuousLinearMap.fderiv]
  rfl

end ConjugationAndErratum1

section LieAlgebraIdentification

/-- Canonical tangent embedding
`𝔤 = GroupLieAlgebra 𝓘(ℝ, SL2Model) SL2 →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ` given by the
differential at `1` of the subtype inclusion. -/
def sl2TangentToMatrix :
    GroupLieAlgebra 𝓘(ℝ, SL2Model) SL2 →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  mvfderiv 𝓘(ℝ, SL2Model) (fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) 1

theorem sl2TangentToMatrix_injective : Function.Injective sl2TangentToMatrix := by
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, SL2Model) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) 1) :=
    (Matrix.SpecialLinearGroup.isSmoothEmbedding_subtypeVal (n := Fin 2)
      (𝕜 := ℝ)).1.mfderiv_injective (by simp) 1
  intro X Y hXY
  apply hinj
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)).injective
  exact hXY

theorem range_sl2TangentToMatrix :
    LinearMap.range sl2TangentToMatrix.toLinearMap =
      (Matrix.traceLinearMap (Fin 2) ℝ ℝ).ker :=
  Matrix.SpecialLinearGroup.range_mvfderiv_subtypeVal_one (n := Fin 2) (𝕜 := ℝ)

theorem finrank_sl2Model : Module.finrank ℝ SL2Model = 3 := by
  simp [SL2Model]

/-- Action of `d(C_h)_1` on `sl2TangentToMatrix X` (`main.tex` line 667):
`dι₁ (d(C_h)_1 X) = h * (dι₁ X) * h⁻¹`. -/
theorem sl2TangentToMatrix_conjGL (h : GL (Fin 2) ℝ)
    (X : GroupLieAlgebra 𝓘(ℝ, SL2Model) SL2) :
    sl2TangentToMatrix
        (((conjGL h).toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)) X) =
      (h : Matrix (Fin 2) (Fin 2) ℝ) * sl2TangentToMatrix X *
        ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
  let hM : Matrix (Fin 2) (Fin 2) ℝ := h.val
  let hiM : Matrix (Fin 2) (Fin 2) ℝ := ((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  let Lc : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun A ↦ hM * A * hiM
      map_add' := fun A B ↦ by simp [mul_add, add_mul]
      map_smul' := fun c A ↦ by simp
      cont := (continuous_const.mul continuous_id).mul continuous_const }
  have hval_diff : MDifferentiableAt 𝓘(ℝ, SL2Model) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) 1 :=
    (Matrix.SpecialLinearGroup.contMDiff_subtypeVal (k := ω).mdifferentiable (by simp)) 1
  have hconj_diff : MDifferentiableAt 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model) (conjGL h) 1 :=
    ((TauCeti.Lie.contMDiff_of_continuous_monoidHom (conjGL h).toMonoidHom
      (continuous_conjGL h)).mdifferentiable (by simp)) 1
  have hLHS :
      sl2TangentToMatrix
          (((conjGL h).toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)) X) =
        mvfderiv 𝓘(ℝ, SL2Model)
          ((fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) ∘ conjGL h) 1 X := by
    rw [MonoidHom.groupLieAlgebraMap_apply, sl2TangentToMatrix]
    change mvfderiv 𝓘(ℝ, SL2Model) (fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) 1
      (mfderiv 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model) (conjGL h) 1 X) = _
    rw [mvfderiv_comp_apply_of_eq 1 hval_diff hconj_diff (map_one (conjGL h)) X]
  have hRHS :
      hM * sl2TangentToMatrix X * hiM =
        mvfderiv 𝓘(ℝ, SL2Model)
          (Lc ∘ fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) 1 X :=
    (Lc.mvfderiv_comp_apply hval_diff X).symm
  have hfun :
      ((fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) ∘ conjGL h) =
        (Lc ∘ fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) := by
    funext A
    rfl
  rw [hLHS, hRHS, hfun]

/-- Right-invariant derivative `d̂ F_u(v)` in `sl(2, ℝ)` equals `dF_u(v) * F(u)⁻¹`
(`main.tex` lines 832–847). -/
theorem sl2TangentToMatrix_addHatDeriv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → SL2} {u : V} (hF : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, SL2Model) F u) (v : V) :
    sl2TangentToMatrix (addHatDeriv 𝓘(ℝ, SL2Model) F u v) =
      fderiv ℝ (fun w ↦ (F w : Matrix (Fin 2) (Fin 2) ℝ)) u v *
        (((F u)⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℝ) := by
  let _ : ContMDiffMul 𝓘(ℝ, SL2Model) 1 SL2 := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let R_inv : SL2 → SL2 := (· * (F u)⁻¹)
  let L_right : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun A ↦ A * (((F u)⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℝ)
      map_add' := fun A B ↦ by simp [add_mul]
      map_smul' := fun c A ↦ by simp
      cont := continuous_id.mul continuous_const }
  have hR_diff : MDifferentiableAt 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model) R_inv (F u) :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, SL2Model)) (n := 1)
      (a := (F u)⁻¹)).mdifferentiable one_ne_zero) (F u)
  have hval_diff1 : MDifferentiableAt 𝓘(ℝ, SL2Model) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) 1 :=
    (Matrix.SpecialLinearGroup.contMDiff_subtypeVal (k := ω).mdifferentiable (by simp)) 1
  have hval_diffFu : MDifferentiableAt 𝓘(ℝ, SL2Model) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) (F u) :=
    (Matrix.SpecialLinearGroup.contMDiff_subtypeVal (k := ω).mdifferentiable (by simp)) (F u)
  have hRF_at : (R_inv ∘ F) u = 1 := mul_inv_cancel (F u)
  have hLHS :
      sl2TangentToMatrix (addHatDeriv 𝓘(ℝ, SL2Model) F u v) =
        fderiv ℝ (fun w ↦ ((R_inv ∘ F) w : Matrix (Fin 2) (Fin 2) ℝ)) u v := by
    let v' : TangentSpace 𝓘(ℝ, V) u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm v
    have hv' : (v' : V) = v := NormedSpace.fromTangentSpace_symm_apply u v
    have hc1 := mfderiv_comp_apply u hR_diff hF v'
    have hc2 := mvfderiv_comp_apply_of_eq u hval_diff1 (hR_diff.comp u hF) hRF_at v'
    have hcomp_eq :
        ((fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) ∘ (R_inv ∘ F)) =
          fun w ↦ ((R_inv ∘ F) w : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    rw [addHatDeriv_apply, sl2TangentToMatrix]
    change mvfderiv 𝓘(ℝ, SL2Model) (fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) 1
        (mfderiv 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model) R_inv (F u)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, SL2Model) F u v')) = _
    rw [← hc1, ← hc2, hcomp_eq, TauCeti.mvfderiv_eq_fderiv_apply, hv']
  have hfun :
      (fun w ↦ ((R_inv ∘ F) w : Matrix (Fin 2) (Fin 2) ℝ)) =
        L_right ∘ (fun w ↦ (F w : Matrix (Fin 2) (Fin 2) ℝ)) := by
    funext w
    exact Matrix.SpecialLinearGroup.coe_mul (F w) (F u)⁻¹
  have hFm_diff : DifferentiableAt ℝ (fun w ↦ (F w : Matrix (Fin 2) (Fin 2) ℝ)) u :=
    (hval_diffFu.comp u hF).differentiableAt
  have hc_fderiv : fderiv ℝ (L_right ∘ fun w ↦ (F w : Matrix (Fin 2) (Fin 2) ℝ)) u =
      L_right.comp (fderiv ℝ (fun w ↦ (F w : Matrix (Fin 2) (Fin 2) ℝ)) u) := by
    rw [fderiv_comp u L_right.differentiableAt hFm_diff, L_right.fderiv]
  rw [hLHS, hfun, hc_fderiv]
  rfl

end LieAlgebraIdentification

section NumericSL2Example

/-- Shear matrix `h = [[1, 1], [0, 1]] ∈ GL(2, ℝ)` (`main.tex` line 731). -/
def hSL2 : GL (Fin 2) ℝ where
  val := mat2 1 1 0 1
  inv := mat2 1 (-1) 0 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem hSL2_val : (hSL2 : Matrix (Fin 2) (Fin 2) ℝ) = mat2 1 1 0 1 := rfl

theorem hSL2_inv_val : ((hSL2⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = mat2 1 (-1) 0 1 :=
  rfl

theorem hSL2_sq_val : ((hSL2 ^ 2 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = mat2 1 2 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, Units.val_mul, hSL2_val, Matrix.mul_apply, Fin.sum_univ_two,
      mat2, Matrix.of_apply] <;> norm_num

theorem hSL2_sq_inv_val :
    (((hSL2 ^ 2)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = mat2 1 (-2) 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, mul_inv_rev, Units.val_mul, hSL2_inv_val, Matrix.mul_apply,
      Fin.sum_univ_two, mat2, Matrix.of_apply] <;> norm_num

/-- Nilpotent matrix `M = [[0, 1], [0, 0]]` (`main.tex` line 752). -/
def nilM : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 0 0

theorem nilM_sq : nilM ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two, nilM, Matrix.mul_apply]

/-- **Matrix exponential (`main.tex` lines 758–764)**: `exp M = I + M = [[1, 1], [0, 1]] = h`. -/
theorem exp_nilM_eq_hSL2 : NormedSpace.exp nilM = hSL2.val := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hpow : ∀ n : ℕ, 2 ≤ n → nilM ^ n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, nilM_sq, zero_mul]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Finset.sum_range_succ, nilM, hSL2]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [hpow n hn, smul_zero]

/-- Explicit `f₀(g) = h g h⁻¹` for `h = [[1, 1], [0, 1]]` (`main.tex` line 768). -/
theorem conjGL_hSL2_entries (g : SL2) :
    (conjGL hSL2 g).val =
      mat2 (g.val 0 0 + g.val 1 0) (-g.val 0 0 + g.val 0 1 - g.val 1 0 + g.val 1 1)
        (g.val 1 0) (g.val 1 1 - g.val 1 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [coe_conjGL, hSL2_val, hSL2_inv_val, Matrix.mul_apply, Fin.sum_univ_two,
      mat2, Matrix.of_apply] <;> ring

/-- Flattened derivative `df₀` for `h = [[1, 1], [0, 1]]` (`main.tex` lines 773–779). -/
theorem fderiv_conjMatR4_hSL2 (g v : Fin 4 → ℝ) :
    fderiv ℝ (conjMatR4 hSL2) g v =
      ![v 0 + v 2, -v 0 + v 1 - v 2 + v 3, v 2, -v 2 + v 3] := by
  rw [fderiv_conjMatR4 hSL2 g v]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, conjMatR4Jac, hSL2_val, mat2]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, conjMatR4Jac, hSL2_val, mat2]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, conjMatR4Jac, hSL2_val, mat2]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, conjMatR4Jac, hSL2_val, mat2]

/-- Generator matrix `X₀ = [[1, -1], [1, -1]] ∈ sl(2, ℝ)` (`main.tex` line 860). -/
def sl2X0Mat : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 (-1) 1 (-1)

theorem sl2X0Mat_sq : sl2X0Mat * sl2X0Mat = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2X0Mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Control curve `F(u) = [[1 + u, -u], [u, 1 - u]] ∈ SL(2, ℝ)` (`main.tex` line 739). -/
def F_sl2 (u : ℝ) : SL2 :=
  ⟨mat2 (1 + u) (-u) u (1 - u), by
    rw [Matrix.det_fin_two]
    simp
    ring⟩

@[simp]
theorem F_sl2_val (u : ℝ) : (F_sl2 u : Matrix (Fin 2) (Fin 2) ℝ) = mat2 (1 + u) (-u) u (1 - u) :=
  rfl

@[simp]
theorem F_sl2_zero : F_sl2 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem F_sl2_inv_val (u : ℝ) :
    (((F_sl2 u)⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℝ) = mat2 (1 - u) u (-u) (1 + u) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F_sl2_val]

private theorem F_sl2_val_eq_affine :
    (fun u : ℝ ↦ (F_sl2 u : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun u : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + u • sl2X0Mat := by
  funext u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2X0Mat]; ring

theorem contMDiff_F_sl2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, SL2Model) ω F_sl2 := by
  rw [(Matrix.SpecialLinearGroup.isSmoothEmbedding_subtypeVal (n := Fin 2)
    (𝕜 := ℝ)).contMDiff_iff_comp]
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ω
    (fun u : ℝ ↦ (F_sl2 u : Matrix (Fin 2) (Fin 2) ℝ))
  rw [F_sl2_val_eq_affine, contMDiff_iff_contDiff]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

theorem continuous_F_sl2 : Continuous F_sl2 :=
  contMDiff_F_sl2.continuous

/-- The 3-step matrix printed in `main.tex` lines 791–796, which omits `w` from column 2. -/
def paperPrintedSL2Traj3 (u v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2
    ((w + 1) * ((u + 1) * (2 * v + 1) - u * v))
    ((-u * (1 - 2 * v) - 4 * (1 + u) * v) + (-u * v + (1 + u) * (1 + 2 * v)))
    (((1 - u) * v + u * (1 + 2 * v)) * (1 + w))
    (((1 - u) * (1 - 2 * v) - 4 * u * v) + ((1 - u) * v + u * (1 + 2 * v)))

/-- The partial-derivative tensor printed in `main.tex` lines 799–818, whose `(0, 1)` and `(1, 1)`
entries have zero `w`-derivative. -/
def paperPrintedSL2Jac3 (u v w : ℝ) : Matrix (Fin 2) (Fin 2) (Fin 3 → ℝ) :=
  mat2
    ![(1 + v) * (1 + w), (2 + u) * (1 + w), 1 + 2 * v + u * (1 + v)]
    ![-v, -2 - u, 0]
    ![(1 + v) * (1 + w), (1 + u) * (1 + w), v + u * (1 + v)]
    ![-v, -1 - u, 0]

/-- Three-step trajectory formula `f_u(f_v(f_w(1))) = F(u) * C_h(F(v)) * C_{h²}(F(w))`
(`main.tex` line 784). -/
theorem trajFin_F_sl2_three (w v u : ℝ) :
    trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 ![w, v, u] =
      F_sl2 u * conjGL hSL2 (F_sl2 v) * conjGL (hSL2 ^ 2) (F_sl2 w) := by
  have hmul : ∀ g : SL2, conjGL hSL2 (conjGL hSL2 g) = conjGL (hSL2 ^ 2) g := fun g ↦ by
    apply Subtype.ext
    simp only [coe_conjGL, pow_two, mul_inv_rev, Units.val_mul, mul_assoc]
  simp only [trajFin_succ, trajFin_zero, linearStep_apply, map_one, mul_one, map_mul,
    Fin.last, Matrix.vecCons]
  rw [hmul, mul_assoc]
  rfl

/-- **Erratum (`main.tex` lines 791–819)**: the printed 3-step matrix fails to lie in `SL(2, ℝ)`
(at `(0, 0, 1)` it gives `[[2, 1], [0, 1]]` with determinant `2 ≠ 1` instead of
`[[4, -9], [1, -2]]`, and at `(0, 0, 0)` it gives `[[1, 1], [0, 1]] ≠ 1`), and its printed
Jacobian has `∂_{w} M_{01} = 0` at `(0, 0, 0)` whereas the true derivative has
`∂_{w} M_{01} = -9 ≠ 0`. -/
theorem erratum_sl2_traj3 :
    paperPrintedSL2Traj3 0 0 1 = mat2 2 1 0 1 ∧
      (paperPrintedSL2Traj3 0 0 1).det = 2 ∧
      (paperPrintedSL2Traj3 0 0 1).det ≠ 1 ∧
      ((trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 ![1, 0, 0] : SL2) :
        Matrix (Fin 2) (Fin 2) ℝ) = mat2 4 (-9) 1 (-2) ∧
      paperPrintedSL2Traj3 0 0 0 ≠ 1 ∧
      paperPrintedSL2Jac3 0 0 0 0 1 2 = 0 ∧
      (fderiv ℝ (fun q : Fin 3 → ℝ ↦
        ((trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 q : SL2) : Matrix (Fin 2) (Fin 2) ℝ))
          0 (Pi.single 0 1)) 0 1 = -9 := by
  have htr :
      ((trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 ![1, 0, 0] : SL2) :
        Matrix (Fin 2) (Fin 2) ℝ) = mat2 4 (-9) 1 (-2) := by
    rw [trajFin_F_sl2_three, F_sl2_zero, map_one, one_mul, one_mul, coe_conjGL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hSL2_sq_val, hSL2_sq_inv_val, F_sl2_val, Matrix.mul_apply, Fin.sum_univ_two,
        mat2, Matrix.of_apply] <;> norm_num
  have hjac :
      (fderiv ℝ (fun q : Fin 3 → ℝ ↦
        ((trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 q : SL2) : Matrix (Fin 2) (Fin 2) ℝ))
          0 (Pi.single 0 1)) 0 1 = -9 := by
    let φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun w ↦ ((trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 (w • Pi.single 0 1) : SL2) :
        Matrix (Fin 2) (Fin 2) ℝ)
    have hφ_eq : φ = fun w : ℝ ↦ (conjGL (hSL2 ^ 2) (F_sl2 w) : Matrix (Fin 2) (Fin 2) ℝ) := by
      funext w
      have hvec : (w • Pi.single (0 : Fin 3) (1 : ℝ)) = ![w, 0, 0] := by
        ext k; fin_cases k <;> simp
      dsimp only [φ]
      rw [hvec, trajFin_F_sl2_three]
      simp [F_sl2_zero]
    have hline : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦
        ((trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 q : SL2) : Matrix (Fin 2) (Fin 2) ℝ)) 0 := by
      let ψ := conjGL hSL2
      have hψ := continuous_conjGL hSL2
      have hstep : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, SL2Model)) 𝓘(ℝ, SL2Model) 1
          (fun p : ℝ × SL2 ↦ linearStep F_sl2 ψ p.1 p.2) :=
        ((contMDiff_F_sl2.of_le (by simp)).comp contMDiff_fst).mul
          (((TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ.toMonoidHom hψ).of_le
            (by simp)).comp contMDiff_snd)
      have htraj := contMDiffOn_trajFin 𝓘(ℝ, SL2Model) (linearStep F_sl2 ψ)
        (U := Set.univ) (Uhat := Set.univ) (by simp) hstep.contMDiffOn 3 1
      have htraj_all : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, SL2Model) 1
          (trajFin (linearStep F_sl2 ψ) 3 1) := by
        rw [← contMDiffOn_univ]
        simpa [Set.pi_univ] using htraj
      have hval := Matrix.SpecialLinearGroup.contMDiff_subtypeVal
        (n := Fin 2) (𝕜 := ℝ) (k := (1 : ℕ∞ω))
      exact ((hval.comp htraj_all).mdifferentiable one_ne_zero 0).differentiableAt
    have hcomp_apply : fderiv ℝ φ 0 1 =
        fderiv ℝ (fun q : Fin 3 → ℝ ↦
          ((trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 q : SL2) : Matrix (Fin 2) (Fin 2) ℝ))
          0 (Pi.single 0 1) := by
      let e₀ : Fin 3 → ℝ := Pi.single (0 : Fin 3) (1 : ℝ)
      have hdrv_has :
          HasFDerivAt (fun w : ℝ ↦ w • e₀) ((1 : ℝ →L[ℝ] ℝ).smulRight e₀) 0 :=
        (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e₀
      have hdrv : fderiv ℝ (fun w : ℝ ↦ w • e₀) 0 1 = e₀ := by
        rw [hdrv_has.fderiv]
        simp
      have hline' : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦
          ((trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 q : SL2) : Matrix (Fin 2) (Fin 2) ℝ))
          ((0 : ℝ) • e₀) := by
        simpa using hline
      change fderiv ℝ ((fun q : Fin 3 → ℝ ↦
        ((trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 q : SL2) : Matrix (Fin 2) (Fin 2) ℝ)) ∘
        fun w : ℝ ↦ w • e₀) 0 1 = _
      rw [fderiv_comp 0 hline' (differentiableAt_id.smul_const _)]
      simp [ContinuousLinearMap.comp_apply, hdrv, e₀]
    have hφ_expr : φ = fun w : ℝ ↦
        (1 : Matrix (Fin 2) (Fin 2) ℝ) + w • mat2 3 (-9) 1 (-3) := by
      rw [hφ_eq]
      funext w
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [coe_conjGL, hSL2_sq_val, hSL2_sq_inv_val, F_sl2_val, Matrix.mul_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
          mat2, Matrix.of_apply] <;> norm_num <;> ring
    have hφ_has : HasFDerivAt φ ((1 : ℝ →L[ℝ] ℝ).smulRight (mat2 (3 : ℝ) (-9) 1 (-3))) 0 := by
      rw [hφ_expr]
      exact ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (mat2 (3 : ℝ) (-9) 1 (-3))).const_add
        (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hφ_fderiv : fderiv ℝ φ 0 1 = mat2 3 (-9) 1 (-3) := by
      rw [hφ_has.fderiv]
      simp
    rw [← hcomp_apply, hφ_fderiv, mat2_01]
  refine ⟨?_, ?_, ?_, htr, ?_, ?_, hjac⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [paperPrintedSL2Traj3]; norm_num
  · simp [paperPrintedSL2Traj3, Matrix.det_fin_two]; norm_num
  · simp [paperPrintedSL2Traj3, Matrix.det_fin_two]
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    simp [paperPrintedSL2Traj3] at h01
  · simp [paperPrintedSL2Jac3]

/-- Right-invariant derivative formula `d̂ F_u(v) = v • [[1, -1], [1, -1]]`
(`main.tex` lines 836–847). -/
theorem sl2TangentToMatrix_addHatDeriv_F_sl2 (u v : ℝ) :
    sl2TangentToMatrix (addHatDeriv 𝓘(ℝ, SL2Model) F_sl2 u v) = v • sl2X0Mat := by
  have hF_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, SL2Model) F_sl2 u :=
    (contMDiff_F_sl2.mdifferentiable (by simp)) u
  rw [sl2TangentToMatrix_addHatDeriv hF_diff v]
  have hfd_has :
      HasFDerivAt (fun w : ℝ ↦ (F_sl2 w : Matrix (Fin 2) (Fin 2) ℝ))
        ((1 : ℝ →L[ℝ] ℝ).smulRight sl2X0Mat) u := by
    rw [F_sl2_val_eq_affine]
    exact ((hasFDerivAt_id (𝕜 := ℝ) u).smul_const sl2X0Mat).const_add
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hfd : fderiv ℝ (fun w ↦ (F_sl2 w : Matrix (Fin 2) (Fin 2) ℝ)) u v = v • sl2X0Mat := by
    rw [hfd_has.fderiv]
    simp
  rw [hfd, F_sl2_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.smul_apply, sl2X0Mat, Fin.sum_univ_two] <;> ring

theorem addHatDeriv_F_sl2_eq_smul (u v : ℝ) :
    addHatDeriv 𝓘(ℝ, SL2Model) F_sl2 u v = v • addHatDeriv 𝓘(ℝ, SL2Model) F_sl2 0 1 := by
  apply sl2TangentToMatrix_injective
  rw [map_smul, sl2TangentToMatrix_addHatDeriv_F_sl2, sl2TangentToMatrix_addHatDeriv_F_sl2,
    one_smul]

/-- Explicit Kalman columns `(X₀, T X₀, T² X₀)` in `sl(2, ℝ)` matching `main.tex` lines 865–870. -/
theorem sl2_kalman_vecs :
    let X₀ := addHatDeriv 𝓘(ℝ, SL2Model) F_sl2 0 1
    let T := ((conjGL hSL2).toMonoidHom.groupLieAlgebraMap
      𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)).toLinearMap
    sl2TangentToMatrix X₀ = mat2 1 (-1) 1 (-1) ∧
      sl2TangentToMatrix (T X₀) = mat2 2 (-4) 1 (-2) ∧
      sl2TangentToMatrix ((T ^ 2) X₀) = mat2 3 (-9) 1 (-3) := by
  intro X₀ T
  have h0 : sl2TangentToMatrix X₀ = mat2 1 (-1) 1 (-1) := by
    simpa [X₀, one_smul, sl2X0Mat] using sl2TangentToMatrix_addHatDeriv_F_sl2 0 1
  have h1 : sl2TangentToMatrix (T X₀) = mat2 2 (-4) 1 (-2) := by
    change sl2TangentToMatrix
      (((conjGL hSL2).toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)) X₀) = _
    rw [sl2TangentToMatrix_conjGL, h0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hSL2_val, hSL2_inv_val, Matrix.mul_apply, Fin.sum_univ_two, mat2,
        Matrix.of_apply] <;> norm_num
  have h2 : sl2TangentToMatrix ((T ^ 2) X₀) = mat2 3 (-9) 1 (-3) := by
    rw [pow_two, mul_apply_eq_comp]
    change sl2TangentToMatrix
      (((conjGL hSL2).toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)) (T X₀)) = _
    rw [sl2TangentToMatrix_conjGL, h1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hSL2_val, hSL2_inv_val, Matrix.mul_apply, Fin.sum_univ_two, mat2,
        Matrix.of_apply] <;> norm_num
  exact ⟨h0, h1, h2⟩

/-- The Kalman columns `(X₀, T X₀, T² X₀)` form a basis of `𝔤 = GroupLieAlgebra 𝓘(ℝ, SL2Model) SL2`
(`rank(𝒦) = 3 = dim SL(2, ℝ)`, `main.tex` line 872). -/
theorem sl2_kalman_linearIndependent :
    let X₀ := addHatDeriv 𝓘(ℝ, SL2Model) F_sl2 0 1
    let T := ((conjGL hSL2).toMonoidHom.groupLieAlgebraMap
      𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)).toLinearMap
    LinearIndependent ℝ ![X₀, T X₀, (T ^ 2) X₀] := by
  intro X₀ T
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmat := congrArg sl2TangentToMatrix hc
  rw [map_zero, map_sum, Fin.sum_univ_three] at hmat
  have hvecs := sl2_kalman_vecs
  have hsum : (c 0 • sl2TangentToMatrix X₀ + c 1 • sl2TangentToMatrix (T X₀)) +
      c 2 • sl2TangentToMatrix ((T ^ 2) X₀) = 0 := by
    simpa [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, add_assoc] using hmat
  rw [hvecs.1, hvecs.2.1, hvecs.2.2] at hsum
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hsum
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hsum
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hsum
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, mat2_00, mat2_01, mat2_10,
    smul_eq_mul] at h00 h01 h10
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  fin_cases i <;> assumption

/-- **Erratum (`main.tex` line 821)**: even for the true 3-step map `G₃`, at `(w, v, u) = (0,-2,0)`
its differential has rank `< 3` (since `C_h(F(-2))` conjugates `T² X₀` to `X₀`), refuting the
claim that `G₃` has rank `3` everywhere on `(int U)³` whenever `-2 ∈ int U`. -/
theorem not_isRegularPair_F_sl2_at_neg_two (U : Set ℝ) :
    ¬ IsRegularPair 𝓘(ℝ, SL2Model) (linearStep F_sl2 (conjGL hSL2)) U 3 1 ![0, -2, 0] := by
  rintro ⟨_, _, hsurj⟩
  let _ : ContMDiffMul 𝓘(ℝ, SL2Model) 1 SL2 := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let G₃ : (Fin 3 → ℝ) → SL2 := trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1
  let q₀ : Fin 3 → ℝ := ![0, -2, 0]
  have hF_diff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, SL2Model) F_sl2 t := fun t ↦
    (contMDiff_F_sl2.mdifferentiable (by simp)) t
  have hconj_diff : ∀ g : SL2, MDifferentiableAt 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model) (conjGL hSL2) g :=
    fun g ↦ ((TauCeti.Lie.contMDiff_of_continuous_monoidHom (conjGL hSL2).toMonoidHom
      (continuous_conjGL hSL2)).mdifferentiable (by simp)) g
  let pr : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hG₃_fun : G₃ = fun q : Fin 3 → ℝ ↦
      F_sl2 (q 2) * conjGL hSL2 (F_sl2 (q 1)) * conjGL (hSL2 ^ 2) (F_sl2 (q 0)) := by
    funext q
    have hq : q = ![q 0, q 1, q 2] := by ext i; fin_cases i <;> rfl
    rw [hq]
    change trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 ![q 0, q 1, q 2] = _
    rw [trajFin_F_sl2_three]
    rfl
  have hp2 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, SL2Model)
      (fun q : Fin 3 → ℝ ↦ F_sl2 (q 2)) q₀ :=
    (hF_diff _).comp q₀ (pr 2).differentiableAt.mdifferentiableAt
  have hp1 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, SL2Model)
      (fun q : Fin 3 → ℝ ↦ conjGL hSL2 (F_sl2 (q 1))) q₀ :=
    (hconj_diff _).comp q₀ ((hF_diff _).comp q₀ (pr 1).differentiableAt.mdifferentiableAt)
  have hp0 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, SL2Model)
      (fun q : Fin 3 → ℝ ↦ conjGL (hSL2 ^ 2) (F_sl2 (q 0))) q₀ := by
    have hc := ((TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := 𝓘(ℝ, SL2Model))
      (I' := 𝓘(ℝ, SL2Model)) (conjGL (hSL2 ^ 2)).toMonoidHom
      (continuous_conjGL (hSL2 ^ 2))).mdifferentiable (by simp)) (F_sl2 (q₀ 0))
    exact hc.comp q₀ ((hF_diff _).comp q₀ (pr 0).differentiableAt.mdifferentiableAt)
  have hadd_rel : ∀ d : Fin 3 → ℝ,
      let M := sl2TangentToMatrix (addHatDeriv 𝓘(ℝ, SL2Model) G₃ q₀ d)
      3 * M 0 0 + M 0 1 - 2 * M 1 0 = 0 := by
    intro d
    rw [show G₃ = fun q : Fin 3 → ℝ ↦
        (F_sl2 (q 2) * conjGL hSL2 (F_sl2 (q 1))) * conjGL (hSL2 ^ 2) (F_sl2 (q 0)) from hG₃_fun]
    have hp21 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, SL2Model)
        (fun q : Fin 3 → ℝ ↦ F_sl2 (q 2) * conjGL hSL2 (F_sl2 (q 1))) q₀ :=
      ((contMDiff_mul (I := 𝓘(ℝ, SL2Model)) (G := SL2) (n := ∞)).mdifferentiable (by simp)
        (F_sl2 (q₀ 2), conjGL hSL2 (F_sl2 (q₀ 1)))).comp q₀ (hp2.prodMk hp1)
    have hmul_full := addHatDeriv_mul 𝓘(ℝ, SL2Model) hp21 hp0 d
    have hmul_21 := addHatDeriv_mul 𝓘(ℝ, SL2Model) hp2 hp1 d
    rw [hmul_full, hmul_21, map_add, map_add]
    have h2_at : F_sl2 (q₀ 2) = 1 := F_sl2_zero
    have hq1_at : q₀ 1 = -2 := rfl
    have had2 : sl2TangentToMatrix (addHatDeriv 𝓘(ℝ, SL2Model)
        (fun q : Fin 3 → ℝ ↦ F_sl2 (q 2)) q₀ d) = d 2 • sl2X0Mat := by
      have hc : (fun q : Fin 3 → ℝ ↦ F_sl2 (q 2)) = F_sl2 ∘ pr 2 := rfl
      rw [hc, addHatDeriv_comp_fderiv 𝓘(ℝ, SL2Model) (hF_diff _) (pr 2).differentiableAt d]
      simpa [pr] using sl2TangentToMatrix_addHatDeriv_F_sl2 (q₀ 2) (d 2)
    have had1 : sl2TangentToMatrix (addHatDeriv 𝓘(ℝ, SL2Model)
        (fun q : Fin 3 → ℝ ↦ conjGL hSL2 (F_sl2 (q 1))) q₀ d) = d 1 • mat2 2 (-4) 1 (-2) := by
      have hc : (fun q : Fin 3 → ℝ ↦ conjGL hSL2 (F_sl2 (q 1))) =
          ((conjGL hSL2).toMonoidHom : SL2 → SL2) ∘ (fun q : Fin 3 → ℝ ↦ F_sl2 (q 1)) := rfl
      have hsub : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, SL2Model)
          (fun q : Fin 3 → ℝ ↦ F_sl2 (q 1)) q₀ :=
        (hF_diff _).comp q₀ (pr 1).differentiableAt.mdifferentiableAt
      rw [hc, addHatDeriv_monoidHom 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model) (conjGL hSL2).toMonoidHom
        (continuous_conjGL hSL2) hsub, ContinuousLinearMap.comp_apply, sl2TangentToMatrix_conjGL]
      have h1d : sl2TangentToMatrix (addHatDeriv 𝓘(ℝ, SL2Model)
          (fun q : Fin 3 → ℝ ↦ F_sl2 (q 1)) q₀ d) = d 1 • sl2X0Mat := by
        have hc' : (fun q : Fin 3 → ℝ ↦ F_sl2 (q 1)) = F_sl2 ∘ pr 1 := rfl
        rw [hc', addHatDeriv_comp_fderiv 𝓘(ℝ, SL2Model) (hF_diff _) (pr 1).differentiableAt d]
        simpa [pr] using sl2TangentToMatrix_addHatDeriv_F_sl2 (q₀ 1) (d 1)
      rw [h1d]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [hSL2_val, hSL2_inv_val, Matrix.mul_apply, Matrix.smul_apply, sl2X0Mat,
          Fin.sum_univ_two, mat2, Matrix.of_apply, smul_eq_mul] <;> ring
    have had0 : sl2TangentToMatrix (addHatDeriv 𝓘(ℝ, SL2Model)
        (fun q : Fin 3 → ℝ ↦ conjGL (hSL2 ^ 2) (F_sl2 (q 0))) q₀ d) =
        d 0 • mat2 3 (-9) 1 (-3) := by
      have hc : (fun q : Fin 3 → ℝ ↦ conjGL (hSL2 ^ 2) (F_sl2 (q 0))) =
          ((conjGL (hSL2 ^ 2)).toMonoidHom : SL2 → SL2) ∘
            (fun q : Fin 3 → ℝ ↦ F_sl2 (q 0)) := rfl
      have hsub : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, SL2Model)
          (fun q : Fin 3 → ℝ ↦ F_sl2 (q 0)) q₀ :=
        (hF_diff _).comp q₀ (pr 0).differentiableAt.mdifferentiableAt
      rw [hc, addHatDeriv_monoidHom 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)
        (conjGL (hSL2 ^ 2)).toMonoidHom (continuous_conjGL (hSL2 ^ 2)) hsub,
        ContinuousLinearMap.comp_apply, sl2TangentToMatrix_conjGL]
      have h0d : sl2TangentToMatrix (addHatDeriv 𝓘(ℝ, SL2Model)
          (fun q : Fin 3 → ℝ ↦ F_sl2 (q 0)) q₀ d) = d 0 • sl2X0Mat := by
        have hc' : (fun q : Fin 3 → ℝ ↦ F_sl2 (q 0)) = F_sl2 ∘ pr 0 := rfl
        rw [hc', addHatDeriv_comp_fderiv 𝓘(ℝ, SL2Model) (hF_diff _) (pr 0).differentiableAt d]
        simpa [pr] using sl2TangentToMatrix_addHatDeriv_F_sl2 (q₀ 0) (d 0)
      rw [h0d]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [hSL2_sq_val, hSL2_sq_inv_val, Matrix.mul_apply, Matrix.smul_apply, sl2X0Mat,
          Fin.sum_univ_two, mat2, Matrix.of_apply, smul_eq_mul] <;> ring
    have had_ad1 : sl2TangentToMatrix (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, SL2Model))
        (F_sl2 (q₀ 2)) (addHatDeriv 𝓘(ℝ, SL2Model)
          (fun q : Fin 3 → ℝ ↦ conjGL hSL2 (F_sl2 (q 1))) q₀ d)) =
        d 1 • mat2 2 (-4) 1 (-2) := by
      rw [h2_at, TauCeti.Lie.tangentAd_one]
      exact had1
    have hconj_ad : ∀ (g : SL2) (Y : GroupLieAlgebra 𝓘(ℝ, SL2Model) SL2),
        sl2TangentToMatrix (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, SL2Model)) g Y) =
          (g : Matrix (Fin 2) (Fin 2) ℝ) * sl2TangentToMatrix Y *
            ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro g Y
      let Lg : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
        { toFun := fun A ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) * A *
            ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℝ)
          map_add' := fun A B ↦ by simp [mul_add, add_mul]
          map_smul' := fun c A ↦ by simp
          cont := (continuous_const.mul continuous_id).mul continuous_const }
      have hval_diff : MDifferentiableAt 𝓘(ℝ, SL2Model) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
          (fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) 1 :=
        (Matrix.SpecialLinearGroup.contMDiff_subtypeVal (k := ω).mdifferentiable (by simp)) 1
      have hcd_diff : MDifferentiableAt 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)
          (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, SL2Model)) (n := 1) g) 1 :=
        ((TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, SL2Model)) (n := 1) g).mdifferentiable
          one_ne_zero) 1
      have hLHS :
          sl2TangentToMatrix (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, SL2Model)) g Y) =
            mvfderiv 𝓘(ℝ, SL2Model)
              ((fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) ∘
                TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, SL2Model)) (n := 1) g) 1 Y := by
        rw [TauCeti.Lie.tangentAd_apply, TauCeti.Lie.adjointContinuousLinearMap_apply,
          sl2TangentToMatrix, mvfderiv_comp_apply_of_eq 1 hval_diff hcd_diff (by simp) Y]
      have hRHS :
          (g : Matrix (Fin 2) (Fin 2) ℝ) * sl2TangentToMatrix Y *
              ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℝ) =
            mvfderiv 𝓘(ℝ, SL2Model)
              (Lg ∘ fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) 1 Y :=
        (Lg.mvfderiv_comp_apply hval_diff Y).symm
      have hfun :
          ((fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) ∘
            TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, SL2Model)) (n := 1) g) =
            (Lg ∘ fun A : SL2 ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) := by
        funext A
        simp [Lg, TauCeti.Lie.conjDiffeomorph_apply, Matrix.SpecialLinearGroup.coe_mul]
      rw [hLHS, hRHS, hfun]
    have had_ad2 : sl2TangentToMatrix (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, SL2Model))
        (F_sl2 (q₀ 2) * conjGL hSL2 (F_sl2 (q₀ 1)))
        (addHatDeriv 𝓘(ℝ, SL2Model)
          (fun q : Fin 3 → ℝ ↦ conjGL (hSL2 ^ 2) (F_sl2 (q 0))) q₀ d)) =
        d 0 • sl2X0Mat := by
      rw [hconj_ad, had0, h2_at, one_mul, hq1_at]
      have hinv2 : (F_sl2 (-2))⁻¹ = F_sl2 2 := by
        rw [inv_eq_iff_mul_eq_one]
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [F_sl2_val, Matrix.mul_apply, Fin.sum_univ_two, mat2, Matrix.of_apply,
            Matrix.one_apply] <;> norm_num
      have hinv_mat : (((conjGL hSL2 (F_sl2 (-2)))⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℝ) =
          (conjGL hSL2 (F_sl2 2) : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [← map_inv, hinv2]
      rw [hinv_mat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [coe_conjGL, hSL2_val, hSL2_inv_val, F_sl2_val, sl2X0Mat, Matrix.mul_apply,
          Matrix.smul_apply, Fin.sum_univ_two, mat2, Matrix.of_apply, smul_eq_mul] <;> ring
    rw [had2, had_ad1, had_ad2]
    dsimp only
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sl2X0Mat, mat2_00, mat2_01,
      mat2_10]
    ring
  have hZ_mem : mat2 (3 : ℝ) (-9) 1 (-3) ∈
      LinearMap.range sl2TangentToMatrix.toLinearMap := by
    rw [range_sl2TangentToMatrix, LinearMap.mem_ker, Matrix.traceLinearMap_apply]
    simp [Matrix.trace, Fin.sum_univ_two]
  rcases hZ_mem with ⟨Z, hZ⟩
  obtain ⟨d, hd⟩ := hsurj (rightTranslateEquiv 𝓘(ℝ, SL2Model) (G₃ q₀) Z)
  let d₀ : Fin 3 → ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) q₀ d
  have hd_hat : addHatDeriv 𝓘(ℝ, SL2Model) G₃ q₀ d₀ = Z := by
    rw [addHatDeriv_apply]
    change (rightTranslateEquiv 𝓘(ℝ, SL2Model) (G₃ q₀)).symm
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, SL2Model) G₃ q₀ d) = Z
    rw [hd, ContinuousLinearEquiv.symm_apply_apply]
  have hrel := hadd_rel d₀
  rw [hd_hat] at hrel
  dsimp only at hrel
  change let M := sl2TangentToMatrix.toLinearMap Z; 3 * M 0 0 + M 0 1 - 2 * M 1 0 = 0 at hrel
  rw [hZ] at hrel
  dsimp only [mat2, Matrix.of_apply] at hrel
  norm_num at hrel

/-- **Theorem (`\ref{adrank}` condition for `SL(2, ℝ)`, `main.tex` line 874)**: the system on
`SL(2, ℝ)` satisfies the ad-rank condition. -/
theorem satisfiesAdRank_F_sl2 :
    SatisfiesAdRank 𝓘(ℝ, SL2Model) F_sl2 (conjGL hSL2) := by
  let X₀ := addHatDeriv 𝓘(ℝ, SL2Model) F_sl2 0 1
  let T := ((conjGL hSL2).toMonoidHom.groupLieAlgebraMap
    𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)).toLinearMap
  have hspan : Submodule.span ℝ (Set.range ![X₀, T X₀, (T ^ 2) X₀]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hcard :
        Module.finrank ℝ (Submodule.span ℝ (Set.range ![X₀, T X₀, (T ^ 2) X₀])) = 3 := by
      rw [finrank_span_eq_card sl2_kalman_linearIndependent, Fintype.card_fin]
    exact hcard.trans finrank_sl2Model.symm
  let S := smallestInvariantSubspace T
    (LinearMap.range (addHatDeriv 𝓘(ℝ, SL2Model) F_sl2 0).toLinearMap)
  have hX₀ : X₀ ∈ S := le_smallestInvariantSubspace _ _ ⟨1, rfl⟩
  have hT1 : T X₀ ∈ S := map_smallestInvariantSubspace_le _ _ ⟨X₀, hX₀, rfl⟩
  have hT2 : (T ^ 2) X₀ ∈ S := by
    rw [pow_two, mul_apply_eq_comp]
    exact map_smallestInvariantSubspace_le _ _ ⟨T X₀, hT1, rfl⟩
  apply top_le_iff.mp
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · exact hX₀
  · exact hT1
  · exact hT2

theorem isRegularPair_F_sl2_zero {U : Set ℝ} (h0 : (0 : ℝ) ∈ interior U) :
    IsRegularPair 𝓘(ℝ, SL2Model) (linearStep F_sl2 (conjGL hSL2)) U 3 1 0 := by
  have hfin : Module.finrank ℝ SL2Model = 3 := finrank_sl2Model
  rw [← hfin]
  exact isRegularPair_trajFin_zero_of_satisfiesAdRank 𝓘(ℝ, SL2Model) F_sl2 (conjGL hSL2)
    (continuous_conjGL hSL2) ((conjGL_symm hSL2).symm ▸ continuous_conjGL hSL2⁻¹) h0
    ((contMDiff_F_sl2.mdifferentiable (by simp)) 0) F_sl2_zero satisfiesAdRank_F_sl2
    (by simp)

/-- Dimension of the control-derivative span `W` is `1` (`main.tex` lines 850–856). -/
theorem finrank_controlDerivSpan_F_sl2 {U : Set ℝ} (h0 : (0 : ℝ) ∈ U) :
    Module.finrank ℝ (controlDerivSpan 𝓘(ℝ, SL2Model) F_sl2 U) = 1 := by
  let X₀ := addHatDeriv 𝓘(ℝ, SL2Model) F_sl2 0 1
  have hX₀_ne : X₀ ≠ 0 := by
    intro heq
    have hm := congrArg sl2TangentToMatrix heq
    rw [map_zero, sl2TangentToMatrix_addHatDeriv_F_sl2] at hm
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hm
    simp [sl2X0Mat] at h00
  have heq : controlDerivSpan 𝓘(ℝ, SL2Model) F_sl2 U = Submodule.span ℝ {X₀} := by
    apply le_antisymm
    · rw [controlDerivSpan_eq_span, Submodule.span_le]
      rintro _ ⟨x, _, y, rfl⟩
      rw [addHatDeriv_F_sl2_eq_smul]
      exact Submodule.smul_mem _ y (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact mem_controlDerivSpan_of_mem 𝓘(ℝ, SL2Model) h0 1
  rw [heq, finrank_span_singleton hX₀_ne]

/-- The accessibility Lie subalgebra `h` of the `SL(2, ℝ)` system equals `sl(2, ℝ)`
(`main.tex` line 872). -/
theorem accessibilitySubalgebra_F_sl2_eq_top {U : Set ℝ} (h0 : (0 : ℝ) ∈ interior U) :
    accessibilitySubalgebra 𝓘(ℝ, SL2Model) F_sl2 (conjGL hSL2) (interior U) = ⊤ := by
  have hV : controlAdSpan 𝓘(ℝ, SL2Model) F_sl2 (conjGL hSL2) (interior U) = ⊤ := by
    apply top_le_iff.mp
    have had : smallestInvariantSubspace
        ((conjGL hSL2).toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, SL2Model) 𝓘(ℝ, SL2Model)).toLinearMap
        (LinearMap.range (addHatDeriv 𝓘(ℝ, SL2Model) F_sl2 0).toLinearMap) = ⊤ :=
      satisfiesAdRank_F_sl2
    rw [← had]
    refine smallestInvariantSubspace_le ?_ (map_smallestInvariantSubspace_le _ _)
    rintro _ ⟨v, rfl⟩
    exact le_smallestInvariantSubspace _ _ (mem_controlDerivSpan_of_mem 𝓘(ℝ, SL2Model) h0 v)
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule]
  apply top_le_iff.mp
  rw [← hV]
  exact LieSubalgebra.subset_lieSpan

/-- Local reachability, local controllability, openness, accessibility, and control set existence
for the `SL(2, ℝ)` system on any compact convex neighborhood `U ∋ 0`
(`main.tex` lines 821, 872–878). -/
theorem sl2_system_properties {U : Set ℝ} (h0 : (0 : ℝ) ∈ interior U) :
    (1 : SL2) ∈ hatReachableSetAt 𝓘(ℝ, SL2Model) (linearStep F_sl2 (conjGL hSL2)) U 3 1 ∧
      (1 : SL2) ∈ interior (reachableSet (linearStep F_sl2 (conjGL hSL2)) U 1) ∧
      (1 : SL2) ∈ interior (controllableSet (linearStep F_sl2 (conjGL hSL2)) U 1) ∧
      IsOpen (reachableSet (linearStep F_sl2 (conjGL hSL2)) U 1) ∧
      IsOpen (controllableSet (linearStep F_sl2 (conjGL hSL2)) U 1) ∧
      IsAccessible (linearStep F_sl2 (conjGL hSL2)) U ∧
      ∃ D : Set SL2,
        IsControlSet (linearStep F_sl2 (conjGL hSL2)) U D ∧
          (1 : SL2) ∈ interior D ∧
          D = closure (reachableSet (linearStep F_sl2 (conjGL hSL2)) U 1) ∩
            controllableSet (linearStep F_sl2 (conjGL hSL2)) U 1 := by
  have hψ : Continuous (conjGL hSL2) := continuous_conjGL hSL2
  have hψ_inv : Continuous (conjGL hSL2).symm :=
    (conjGL_symm hSL2).symm ▸ continuous_conjGL hSL2⁻¹
  have hF_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, SL2Model) 1 F_sl2 (interior U) :=
    (contMDiff_F_sl2.of_le (by simp)).contMDiffOn
  refine ⟨⟨0, isRegularPair_F_sl2_zero h0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change trajFin (linearStep F_sl2 (conjGL hSL2)) 3 1 ![0, 0, 0] = 1
    simp only [trajFin_F_sl2_three, F_sl2_zero, map_one, mul_one]
  · exact one_mem_interior_reachableSet_of_satisfiesAdRank 𝓘(ℝ, SL2Model) F_sl2 (conjGL hSL2)
      hψ hψ_inv h0 hF_c1 F_sl2_zero satisfiesAdRank_F_sl2
  · exact one_mem_interior_controllableSet_of_satisfiesAdRank 𝓘(ℝ, SL2Model) F_sl2 (conjGL hSL2)
      hψ hψ_inv h0 hF_c1 F_sl2_zero satisfiesAdRank_F_sl2
  · exact isOpen_reachableSet_of_satisfiesAdRank 𝓘(ℝ, SL2Model) F_sl2 (conjGL hSL2)
      hψ hψ_inv h0 hF_c1 F_sl2_zero satisfiesAdRank_F_sl2
  · exact isOpen_controllableSet_of_satisfiesAdRank 𝓘(ℝ, SL2Model) F_sl2 (conjGL hSL2)
      hψ hψ_inv h0 hF_c1 F_sl2_zero satisfiesAdRank_F_sl2
  · exact isAccessible_linearStep_of_satisfiesAdRank 𝓘(ℝ, SL2Model) F_sl2 (conjGL hSL2)
      hψ hψ_inv h0 hF_c1 F_sl2_zero satisfiesAdRank_F_sl2
  · obtain ⟨hcs, h1⟩ := isControlSet_closure_reachableSet_inter_controllableSet 𝓘(ℝ, SL2Model)
      F_sl2 (conjGL hSL2) hψ hψ_inv h0 hF_c1 F_sl2_zero satisfiesAdRank_F_sl2
    exact ⟨_, hcs, h1, rfl⟩

end NumericSL2Example

end Papers.arxiv_2406_16237
