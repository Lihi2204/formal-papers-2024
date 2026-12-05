module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennett L. Dela Rosa, Juan Paolo C. Santos,
   "On commutators of unipotent matrices of index 2", arXiv:2409.13339,
   https://arxiv.org/abs/2409.13339, DOI: https://doi.org/10.1016/j.laa.2025.02.003. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2409_13339.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13339.UnipotentPrelims
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

/-!
# Commutators of `U_2`-Matrices in `SL_2(F)`

Formalizes Section 3.0 (`rmk:uniform`, `prop:trace`, `thm:J2(1)`, `thm:J2(-1)`, `cor:-I_2`,
`lem:hou`) of Dela Rosa and Santos (`arXiv:2409.13339`), together with lightweight `2 × 2`
matrix and `GL_2` constructors avoiding nested 2D literal macros. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_13339

open Matrix
open scoped MatrixGroups

/-! ### 1. Lightweight `2 × 2` matrix API -/

section Mat2API

variable {R : Type*}

/-- Construct a `2 × 2` matrix from its four entries without nested literal macros. -/
def mat2 (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

theorem mat2_def (a b c d : R) :
    mat2 a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := by rfl

@[simp] theorem mat2_zero_zero (a b c d : R) : mat2 a b c d 0 0 = a := by rfl
@[simp] theorem mat2_zero_one (a b c d : R) : mat2 a b c d 0 1 = b := by rfl
@[simp] theorem mat2_one_zero (a b c d : R) : mat2 a b c d 1 0 = c := by rfl
@[simp] theorem mat2_one_one (a b c d : R) : mat2 a b c d 1 1 = d := by rfl

theorem mat2_eq_iff {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R} :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨ha, hb, hc, hd⟩ ↦ by subst ha hb hc hd; rfl⟩
  · simpa using congrFun (congrFun h 0) 0
  · simpa using congrFun (congrFun h 0) 1
  · simpa using congrFun (congrFun h 1) 0
  · simpa using congrFun (congrFun h 1) 1

theorem mat2_eta (M : Matrix (Fin 2) (Fin 2) R) :
    mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem mat2_smul {α : Type*} [SMul α R] (s : α) (a b c d : R) :
    s • mat2 a b c d = mat2 (s • a) (s • b) (s • c) (s • d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem mat2_mul [Semiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem mat2_det [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; simp

theorem mat2_trace [AddCommMonoid R] (a b c d : R) :
    (mat2 a b c d).trace = a + d := by
  rw [Matrix.trace_fin_two]; simp

theorem mat2_mem_range_scalar_iff [Semiring R] (a b c d : R) :
    mat2 a b c d ∈ Set.range (Matrix.scalar (Fin 2)) ↔ b = 0 ∧ c = 0 ∧ a = d := by
  rw [TauCeti.mem_range_scalar_fin_two_iff]
  simp only [mat2_zero_one, mat2_one_zero, mat2_zero_zero, mat2_one_one]

/-- Lift a `2 × 2` matrix over a field with nonzero determinant to `GL (Fin 2) F`. -/
def mat2GL {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c ≠ 0) : GL (Fin 2) F where
  val := mat2 a b c d
  inv := (a * d - b * c)⁻¹ • mat2 d (-b) (-c) a
  val_inv := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) F) = mat2 1 0 0 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.mul_smul, mat2_mul, mat2_smul, h1, mat2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [smul_eq_mul] <;> field_simp <;> ring
  inv_val := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) F) = mat2 1 0 0 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.smul_mul, mat2_mul, mat2_smul, h1, mat2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [smul_eq_mul] <;> field_simp <;> ring

@[simp] theorem coe_mat2GL {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    ((mat2GL a b c d hdet : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = mat2 a b c d := by rfl

theorem coe_inv_mat2GL {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    (((mat2GL a b c d hdet)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (a * d - b * c)⁻¹ • mat2 d (-b) (-c) a := by rfl

/-- Lift an arbitrary invertible `2 × 2` matrix over a field to `GL (Fin 2) F`. -/
def toGL2 {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (hdet : A.det ≠ 0) :
    GL (Fin 2) F :=
  { val := A
    inv := ((mat2GL (A 0 0) (A 0 1) (A 1 0) (A 1 1)
      (by simpa [Matrix.det_fin_two] using hdet))⁻¹ : GL (Fin 2) F).val
    val_inv := by
      have hA : A = mat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) := (mat2_eta A).symm
      conv_lhs => arg 1; rw [hA]
      exact (mat2GL (A 0 0) (A 0 1) (A 1 0) (A 1 1)
        (by simpa [Matrix.det_fin_two] using hdet)).val_inv
    inv_val := by
      have hA : A = mat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) := (mat2_eta A).symm
      conv_lhs => arg 2; rw [hA]
      exact (mat2GL (A 0 0) (A 0 1) (A 1 0) (A 1 1)
        (by simpa [Matrix.det_fin_two] using hdet)).inv_val }

@[simp] theorem coe_toGL2 {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F)
    (hdet : A.det ≠ 0) :
    ((toGL2 A hdet : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = A := by rfl

end Mat2API

/-! ### 2. Classification of `2 × 2` `U_2`-matrices (`rmk:uniform`) -/

section UniformSL2

variable {F : Type*} [Field F]

/-- Entrywise characterization of `U_2` for matrices of the form `mat2 (1 + a) b c (1 - a)`. -/
theorem isUnipotentOfIndex_two_mat2_iff (a b c : F) :
    IsUnipotentOfIndex 2 (mat2 (1 + a) b c (1 - a)) ↔
      ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧ a ^ 2 + b * c = 0 := by
  rw [isUnipotentOfIndex_two_iff]
  have hsub : mat2 (1 + a) b c (1 - a) - 1 = mat2 a b c (-a) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq : (mat2 a b c (-a)) ^ 2 =
      mat2 (a ^ 2 + b * c) 0 0 (a ^ 2 + b * c) := by
    rw [sq, mat2_mul]
    exact mat2_eq_iff.mpr ⟨by ring, by ring, by ring, by ring⟩
  have hsq0 : (mat2 (1 + a) b c (1 - a) - 1) ^ 2 = 0 ↔ a ^ 2 + b * c = 0 := by
    rw [hsub, hsq, show (0 : Matrix (Fin 2) (Fin 2) F) = mat2 0 0 0 0 from by
      ext i j; fin_cases i <;> fin_cases j <;> simp, mat2_eq_iff]
    simp
  have hne : mat2 (1 + a) b c (1 - a) ≠ 1 ↔ ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
    rw [← sub_ne_zero, hsub, ne_eq,
      show (0 : Matrix (Fin 2) (Fin 2) F) = mat2 0 0 0 0 from by
        ext i j; fin_cases i <;> fin_cases j <;> simp, mat2_eq_iff]
    simp only [neg_eq_zero, not_iff_not]
    exact ⟨fun ⟨ha, hb, hc, _⟩ ↦ ⟨ha, hb, hc⟩, fun ⟨ha, hb, hc⟩ ↦ ⟨ha, hb, hc, ha⟩⟩
  rw [hsq0, hne, and_comm]

/-- **Proposition `rmk:uniform`**: a matrix `A ∈ SL_2(F)` is a `U_2`-matrix if and only if
`A = mat2 (1 + a) b c (1 - a)` for some `a, b, c ∈ F` not all zero with `a ^ 2 + b * c = 0`. -/
theorem isUnipotentOfIndex_two_sl2_iff (A : SL(2, F)) :
    IsUnipotentOfIndex 2 (A : Matrix (Fin 2) (Fin 2) F) ↔
      ∃ a b c : F, ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧ a ^ 2 + b * c = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) F) = mat2 (1 + a) b c (1 - a) := by
  constructor
  · intro hA
    have htr : (A : Matrix (Fin 2) (Fin 2) F).trace = (2 : ℕ) :=
      trace_eq_dim_of_isUnipotentOfIndex hA
    rw [Matrix.trace_fin_two] at htr
    let a : F := (A : Matrix (Fin 2) (Fin 2) F) 0 0 - 1
    let b : F := (A : Matrix (Fin 2) (Fin 2) F) 0 1
    let c : F := (A : Matrix (Fin 2) (Fin 2) F) 1 0
    have h11 : (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 - a := by
      have h2 : ((2 : ℕ) : F) = 1 + 1 := by norm_num
      linear_combination htr - h2
    have hmat : (A : Matrix (Fin 2) (Fin 2) F) = mat2 (1 + a) b c (1 - a) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, h11]
    have hdet := A.det_coe
    rw [hmat, mat2_det] at hdet
    have hquad : a ^ 2 + b * c = 0 := by linear_combination -hdet
    have hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0) :=
      ((isUnipotentOfIndex_two_mat2_iff a b c).mp (hmat ▸ hA)).1
    exact ⟨a, b, c, hne, hquad, hmat⟩
  · rintro ⟨a, b, c, hne, hquad, hmat⟩
    rw [hmat]
    exact (isUnipotentOfIndex_two_mat2_iff a b c).mpr ⟨hne, hquad⟩

end UniformSL2

/-! ### 3. Trace characterization of `U_2`-commutators in `SL_2(F)` (`prop:trace`) -/

section TraceCharacterization

variable {F : Type*} [Field F]

private lemma isSimilar_upperJordanBlock_two_one_of_isUnipotent {X : Matrix (Fin 2) (Fin 2) F}
    (hX : IsUnipotentOfIndex 2 X) : IsSimilar X (upperJordanBlock 2 (1 : F)) := by
  obtain ⟨l, r, h0, hsum, hr0, hanti, hrpos, hsim⟩ :=
    isSimilar_jordanNormalMatrix_of_isUnipotentOfIndex hX
  obtain rfl : l = 1 := by
    by_contra hl
    have hl2 : 2 ≤ l := by omega
    have hsum_ge : ∑ i : Fin l, r i ≥ r ⟨0, h0⟩ + r ⟨1, hl2⟩ := by
      have hmem0 : (⟨0, h0⟩ : Fin l) ∈ (Finset.univ : Finset (Fin l)) := Finset.mem_univ _
      have hmem1 : (⟨1, hl2⟩ : Fin l) ∈ (Finset.univ : Finset (Fin l)).erase ⟨0, h0⟩ :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ r hmem0, ← Finset.add_sum_erase _ r hmem1]
      omega
    have hpos1 := hrpos ⟨1, hl2⟩
    omega
  simpa [Matrix.jordanNormalMatrix_fin_one] using hsim

private lemma isSimilar_companionFinTwo_of_not_scalar {A : Matrix (Fin 2) (Fin 2) F}
    (hns : A ∉ Set.range (Matrix.scalar (Fin 2))) :
    IsSimilar A (TauCeti.companionFinTwo A.trace A.det) := by
  obtain ⟨P, hPdet, hAP⟩ := TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo hns
  let u := toGL2 P hPdet
  refine ⟨u⁻¹, ?_⟩
  change u⁻¹.val * A * (u⁻¹)⁻¹.val = TauCeti.companionFinTwo A.trace A.det
  rw [inv_inv]
  have hu : u.val = P := by rfl
  rw [hu, mul_assoc, hAP, ← mul_assoc]
  have hinv : u⁻¹.val * u.val = 1 := u.inv_mul
  rw [hu] at hinv
  rw [hinv, one_mul]

/-- **Theorem `prop:trace` (matrix version)**: a nonscalar matrix `A ∈ M_2(F)` with `A.det = 1`
is a commutator of `U_2`-matrices if and only if `A.trace = 2 + α ^ 2` for some `α ≠ 0`. -/
theorem isUnipotentCommutator_two_of_det_eq_one_iff_trace_eq {A : Matrix (Fin 2) (Fin 2) F}
    (hdet : A.det = 1) (hns : A ∉ Set.range (Matrix.scalar (Fin 2))) :
    IsUnipotentCommutator 2 A ↔ ∃ α : F, α ≠ 0 ∧ A.trace = 2 + α ^ 2 := by
  constructor
  · intro hA
    obtain ⟨X, Y, hX, hY, rfl⟩ := isUnipotentCommutator_iff.mp hA
    obtain ⟨P, hP⟩ := isSimilar_upperJordanBlock_two_one_of_isUnipotent hX
    let J : GL (Fin 2) F := mat2GL 1 1 0 1 (by ring_nf; exact one_ne_zero)
    have hJ : (J : Matrix (Fin 2) (Fin 2) F) = upperJordanBlock 2 (1 : F) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, upperJordanBlock_apply]
    have hP_eq : P * X * P⁻¹ = J := Units.ext (by
      change P.val * X.val * P⁻¹.val = J.val
      rw [hJ]; exact hP)
    let Y' : GL (Fin 2) F := P * Y * P⁻¹
    have hY'_unip : IsUnipotentOfIndex 2 Y'.val :=
      (IsUnipotentOfIndex.conj_iff P Y.val).mpr hY
    have hY'_det : Y'.val.det = 1 := hY'_unip.det_eq_one
    let Y'_sl : SL(2, F) := ⟨Y'.val, hY'_det⟩
    obtain ⟨a, b, c, hne, hquad, hY'mat⟩ := (isUnipotentOfIndex_two_sl2_iff Y'_sl).mp hY'_unip
    have hY'val : Y'.val = mat2 (1 + a) b c (1 - a) := hY'mat
    have hJval : J.val = mat2 1 1 0 1 := by rfl
    have hJinv : J⁻¹.val = mat2 1 (-1) 0 1 := by
      have hmul : J.val * mat2 1 (-1) 0 1 = 1 := by
        rw [hJval, mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp
      have hinvJ : J⁻¹.val * J.val = 1 := J.inv_mul
      calc
        J⁻¹.val = J⁻¹.val * (J.val * mat2 1 (-1) 0 1) := by rw [hmul, mul_one]
        _ = (J⁻¹.val * J.val) * mat2 1 (-1) 0 1 := (mul_assoc _ _ _).symm
        _ = mat2 1 (-1) 0 1 := by rw [hinvJ, one_mul]
    have hY'inv : Y'⁻¹.val = mat2 (1 - a) (-b) (-c) (1 + a) := by
      have hmul : Y'.val * mat2 (1 - a) (-b) (-c) (1 + a) = 1 := by
        have h1 : (1 : Matrix (Fin 2) (Fin 2) F) = mat2 1 0 0 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hY'val, mat2_mul, h1, mat2_eq_iff]
        refine ⟨by linear_combination -hquad, by ring, by ring, by linear_combination -hquad⟩
      have hinvY : Y'⁻¹.val * Y'.val = 1 := Y'.inv_mul
      calc
        Y'⁻¹.val = Y'⁻¹.val * (Y'.val * mat2 (1 - a) (-b) (-c) (1 + a)) := by
          rw [hmul, mul_one]
        _ = (Y'⁻¹.val * Y'.val) * mat2 (1 - a) (-b) (-c) (1 + a) := (mul_assoc _ _ _).symm
        _ = mat2 (1 - a) (-b) (-c) (1 + a) := by rw [hinvY, one_mul]
    have hconj : P.val * (X * Y * X⁻¹ * Y⁻¹).val * P⁻¹.val =
        (J * Y' * J⁻¹ * Y'⁻¹).val := by
      have hP1 : P * X * P⁻¹ = J := hP_eq
      have hP2 : P * X⁻¹ * P⁻¹ = J⁻¹ := by
        calc
          P * X⁻¹ * P⁻¹ = (P * X * P⁻¹)⁻¹ := by simp [_root_.mul_inv_rev, mul_assoc]
          _ = J⁻¹ := congrArg Inv.inv hP1
      have hP3 : P * Y⁻¹ * P⁻¹ = Y'⁻¹ := by simp [Y', _root_.mul_inv_rev, mul_assoc]
      have hgrp : P * (X * Y * X⁻¹ * Y⁻¹) * P⁻¹ = J * Y' * J⁻¹ * Y'⁻¹ := by
        calc
          P * (X * Y * X⁻¹ * Y⁻¹) * P⁻¹
              = (P * X * P⁻¹) * (P * Y * P⁻¹) * (P * X⁻¹ * P⁻¹) * (P * Y⁻¹ * P⁻¹) := by
            simp only [mul_assoc, inv_mul_cancel_left]
          _ = J * Y' * J⁻¹ * Y'⁻¹ := by rw [hP1, hP2, hP3]
      simpa only [Units.val_mul, mul_assoc] using congrArg Units.val hgrp
    by_cases hc : c = 0
    · obtain rfl : a = 0 := by
        have ha2 : a ^ 2 = 0 := by rw [hc, mul_zero, add_zero] at hquad; exact hquad
        exact sq_eq_zero_iff.mp ha2
      have hcomm1 : (J * Y' * J⁻¹ * Y'⁻¹).val = 1 := by
        rw [Units.val_mul, Units.val_mul, Units.val_mul, hJval, hY'val, hJinv, hY'inv, hc]
        rw [mat2_mul, mat2_mul, mat2_mul]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have h1 : (X * Y * X⁻¹ * Y⁻¹ : GL (Fin 2) F).val = 1 := by
        rw [hcomm1] at hconj
        calc
          (X * Y * X⁻¹ * Y⁻¹).val =
              P⁻¹.val * (P.val * (X * Y * X⁻¹ * Y⁻¹).val * P⁻¹.val) * P.val := by
            simp [mul_assoc]
          _ = P⁻¹.val * 1 * P.val := by rw [hconj]
          _ = 1 := by simp
      exact False.elim (hns ⟨1, by simp [Matrix.scalar_apply, ← h1]⟩)
    · have htr_eq : (X * Y * X⁻¹ * Y⁻¹ : GL (Fin 2) F).val.trace =
          (J * Y' * J⁻¹ * Y'⁻¹).val.trace := by
        have hsim : IsSimilar (X * Y * X⁻¹ * Y⁻¹ : GL (Fin 2) F).val
            (J * Y' * J⁻¹ * Y'⁻¹).val := ⟨P, hconj⟩
        exact hsim.trace_eq
      rw [htr_eq, Units.val_mul, Units.val_mul, Units.val_mul, hJval, hY'val, hJinv, hY'inv,
        mat2_mul, mat2_mul, mat2_mul, mat2_trace]
      refine ⟨c, hc, ?_⟩
      linear_combination -2 * hquad
  · rintro ⟨α, hα, htr⟩
    have hsim : IsSimilar A (mat2 0 (-1) 1 (2 + α ^ 2)) := by
      have hcomp := isSimilar_companionFinTwo_of_not_scalar hns
      rw [htr, hdet] at hcomp
      have heq : TauCeti.companionFinTwo (2 + α ^ 2) (1 : F) = mat2 0 (-1) 1 (2 + α ^ 2) := by
        ext i j; rw [TauCeti.companionFinTwo_def]; fin_cases i <;> fin_cases j <;> simp
      rwa [heq] at hcomp
    let s : F := α ^ 2 + α + 1
    let X : GL (Fin 2) F := mat2GL 1 (α ^ 2) 0 1 (by ring_nf; exact one_ne_zero)
    let Y : GL (Fin 2) F := mat2GL (1 - α⁻¹ * s) (-α⁻¹ * s ^ 2) α⁻¹ (1 + α⁻¹ * s) (by
      have hmul : (1 - α⁻¹ * s) * (1 + α⁻¹ * s) - (-α⁻¹ * s ^ 2) * α⁻¹ = 1 := by
        field_simp; ring
      rw [hmul]; exact one_ne_zero)
    have hX : IsUnipotentOfIndex 2 X.val := by
      have hmat : X.val = mat2 (1 + 0) (α ^ 2) 0 (1 - 0) := by
        rw [coe_mat2GL, mat2_eq_iff]; simp
      rw [hmat]
      exact (isUnipotentOfIndex_two_mat2_iff 0 (α ^ 2) 0).mpr
        ⟨fun ⟨_, hb, _⟩ ↦ hα (sq_eq_zero_iff.mp hb), by ring⟩
    have hY : IsUnipotentOfIndex 2 Y.val := by
      have hmat : Y.val = mat2 (1 + (-α⁻¹ * s)) (-α⁻¹ * s ^ 2) α⁻¹ (1 - (-α⁻¹ * s)) := by
        rw [coe_mat2GL, mat2_eq_iff]
        exact ⟨by ring, rfl, rfl, by ring⟩
      rw [hmat]
      exact (isUnipotentOfIndex_two_mat2_iff (-α⁻¹ * s) (-α⁻¹ * s ^ 2) α⁻¹).mpr
        ⟨fun ⟨_, _, hc⟩ ↦ hα (inv_eq_zero.mp hc), by ring⟩
    have hXval : X.val = mat2 1 (α ^ 2) 0 1 := rfl
    have hXinv : X⁻¹.val = mat2 1 (-α ^ 2) 0 1 := by
      have hmul : X.val * mat2 1 (-α ^ 2) 0 1 = 1 := by
        have h1 : (1 : Matrix (Fin 2) (Fin 2) F) = mat2 1 0 0 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hXval, mat2_mul, h1, mat2_eq_iff]; refine ⟨by ring, by ring, by ring, by ring⟩
      calc
        X⁻¹.val = X⁻¹.val * (X.val * mat2 1 (-α ^ 2) 0 1) := by rw [hmul, mul_one]
        _ = (X⁻¹.val * X.val) * mat2 1 (-α ^ 2) 0 1 := (mul_assoc _ _ _).symm
        _ = mat2 1 (-α ^ 2) 0 1 := by rw [X.inv_mul, one_mul]
    have hYval : Y.val = mat2 (1 - α⁻¹ * s) (-α⁻¹ * s ^ 2) α⁻¹ (1 + α⁻¹ * s) := rfl
    have hYinv : Y⁻¹.val = mat2 (1 + α⁻¹ * s) (α⁻¹ * s ^ 2) (-α⁻¹) (1 - α⁻¹ * s) := by
      have hmul : Y.val * mat2 (1 + α⁻¹ * s) (α⁻¹ * s ^ 2) (-α⁻¹) (1 - α⁻¹ * s) = 1 := by
        have h1 : (1 : Matrix (Fin 2) (Fin 2) F) = mat2 1 0 0 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hYval, mat2_mul, h1, mat2_eq_iff]
        refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
      calc
        Y⁻¹.val = Y⁻¹.val * (Y.val * mat2 (1 + α⁻¹ * s) (α⁻¹ * s ^ 2) (-α⁻¹) (1 - α⁻¹ * s)) := by
          rw [hmul, mul_one]
        _ = (Y⁻¹.val * Y.val) * mat2 (1 + α⁻¹ * s) (α⁻¹ * s ^ 2) (-α⁻¹) (1 - α⁻¹ * s) :=
          (mul_assoc _ _ _).symm
        _ = mat2 (1 + α⁻¹ * s) (α⁻¹ * s ^ 2) (-α⁻¹) (1 - α⁻¹ * s) := by rw [Y.inv_mul, one_mul]
    have hcomm : (X * Y * X⁻¹ * Y⁻¹).val = mat2 0 (-1) 1 (2 + α ^ 2) := by
      rw [Units.val_mul, Units.val_mul, Units.val_mul, hXval, hYval, hXinv, hYinv,
        mat2_mul, mat2_mul, mat2_mul, mat2_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [s] <;> field_simp <;> ring
    have hC : IsUnipotentCommutator 2 (mat2 0 (-1) 1 (2 + α ^ 2)) := by
      rw [isUnipotentCommutator_iff]
      exact ⟨X, Y, hX, hY, hcomm.symm⟩
    exact hC.of_isSimilar hsim.symm

/-- **Theorem `prop:trace`**: a nonscalar matrix `A ∈ SL_2(F)` is a commutator of `U_2`-matrices
if and only if `tr(A) = 2 + α ^ 2` for some nonzero `α ∈ F`. -/
theorem isUnipotentCommutator_two_sl2_iff_trace_eq {A : SL(2, F)}
    (hns : (A : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2))) :
    IsUnipotentCommutator 2 (A : Matrix (Fin 2) (Fin 2) F) ↔
      ∃ α : F, α ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) F).trace = 2 + α ^ 2 :=
  isUnipotentCommutator_two_of_det_eq_one_iff_trace_eq A.det_coe hns

end TraceCharacterization

/-! ### 4. Corollaries in `SL_2(F)` (`thm:J2(1)`, `thm:J2(-1)`, `cor:-I_2`, `lem:hou`) -/

section SL2Corollaries

variable {F : Type*} [Field F]

/-- **Corollary `thm:J2(1)` (general nonscalar trace-2 form)**: any nonscalar matrix in
`SL_2(F)` with trace `2` is not a commutator of `U_2`-matrices. -/
theorem not_isUnipotentCommutator_two_of_trace_eq_two {A : SL(2, F)}
    (hns : (A : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)))
    (htr : (A : Matrix (Fin 2) (Fin 2) F).trace = 2) :
    ¬ IsUnipotentCommutator 2 (A : Matrix (Fin 2) (Fin 2) F) := by
  intro hcomm
  obtain ⟨α, hα, htr'⟩ := (isUnipotentCommutator_two_sl2_iff_trace_eq hns).mp hcomm
  rw [htr] at htr'
  have hsq : α ^ 2 = 0 := by linear_combination -htr'
  exact hα (sq_eq_zero_iff.mp hsq)

/-- **Corollary `thm:J2(1)`**: `J_2(1) ∈ SL_2(F)` is not a commutator of `U_2`-matrices. -/
theorem not_isUnipotentCommutator_two_upperJordanBlock_two_one :
    ¬ IsUnipotentCommutator 2 (upperJordanBlock 2 (1 : F)) := by
  let J : SL(2, F) := ⟨upperJordanBlock 2 1, by
    rw [← jordanFormBlock_eq_upperJordanBlock, Matrix.det_jordanFormBlock]; ring⟩
  have hns : (J : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [TauCeti.mem_range_scalar_fin_two_iff]
    intro ⟨h01, _⟩
    have h1 : (upperJordanBlock 2 (1 : F)) 0 1 = 1 :=
      upperJordanBlock_apply_superdiag 2 1 rfl
    exact one_ne_zero (h1.symm.trans h01)
  have htr : (J : Matrix (Fin 2) (Fin 2) F).trace = 2 := by
    change (upperJordanBlock 2 (1 : F)).trace = 2
    rw [Matrix.trace_fin_two, upperJordanBlock_apply_diag, upperJordanBlock_apply_diag]
    ring
  exact not_isUnipotentCommutator_two_of_trace_eq_two hns htr

/-- **Corollary `thm:J2(-1)`**: if `char(F) ≠ 2`, then `J_2(-1) ∈ SL_2(F)` is a commutator of
`U_2`-matrices if and only if `-1` is a square in `F`. -/
theorem isUnipotentCommutator_two_upperJordanBlock_two_neg_one_iff (hchar : (2 : F) ≠ 0) :
    IsUnipotentCommutator 2 (upperJordanBlock 2 (-1 : F)) ↔ ∃ a : F, (-1 : F) = a ^ 2 := by
  have hdet : (upperJordanBlock 2 (-1 : F)).det = 1 := by
    rw [← jordanFormBlock_eq_upperJordanBlock, Matrix.det_jordanFormBlock]
    ring
  have hns : upperJordanBlock 2 (-1 : F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [TauCeti.mem_range_scalar_fin_two_iff]
    intro ⟨h01, _⟩
    have h1 : (upperJordanBlock 2 (-1 : F)) 0 1 = 1 :=
      upperJordanBlock_apply_superdiag 2 (-1) rfl
    exact one_ne_zero (h1.symm.trans h01)
  have htr : (upperJordanBlock 2 (-1 : F)).trace = -2 := by
    rw [Matrix.trace_fin_two, upperJordanBlock_apply_diag, upperJordanBlock_apply_diag]
    ring
  rw [isUnipotentCommutator_two_of_det_eq_one_iff_trace_eq hdet hns, htr]
  constructor
  · rintro ⟨α, _, hα⟩
    refine ⟨2⁻¹ * α, ?_⟩
    have h4 : (α ^ 2) = -4 := by linear_combination -hα
    calc
      -1 = (2⁻¹) ^ 2 * (-4) := by field_simp; ring
      _ = (2⁻¹) ^ 2 * α ^ 2 := by rw [h4]
      _ = (2⁻¹ * α) ^ 2 := by ring
  · rintro ⟨a, ha⟩
    refine ⟨2 * a, mul_ne_zero hchar fun h ↦ by
      rw [h, sq, mul_zero] at ha; exact one_ne_zero (by linear_combination -ha), ?_⟩
    calc
      -2 = 2 + 4 * (-1) := by ring
      _ = 2 + 4 * a ^ 2 := by rw [← ha]
      _ = 2 + (2 * a) ^ 2 := by ring

/-- **Corollary `cor:-I_2`**: if `char(F) ≠ 2`, then `-I_2` is a product of two commutators of
`U_2`-matrices if and only if `-1 = a ^ 2 + b ^ 2` for some nonzero `a, b ∈ F`. -/
theorem isProdOfCommutators_neg_one_fin_two_iff (hchar : (2 : F) ≠ 0) :
    IsProdOfCommutators 2 2 (-1 : Matrix (Fin 2) (Fin 2) F) ↔
      ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ (-1 : F) = a ^ 2 + b ^ 2 := by
  constructor
  · intro h
    obtain ⟨cs, hlen, hcs, hprod⟩ := isProdOfCommutators_iff.mp h
    obtain ⟨A, B, rfl⟩ : ∃ A B, cs = [A, B] := by
      rcases cs with _ | ⟨A, _ | ⟨B, _ | ⟨C, cs⟩⟩⟩ <;> simp at hlen
      exact ⟨A, B, rfl⟩
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have hAc : IsUnipotentCommutator 2 A := hcs A (by simp)
    have hBc : IsUnipotentCommutator 2 B := hcs B (by simp)
    have hAdet : A.det = 1 := hAc.det_eq_one
    have hBdet : B.det = 1 := hBc.det_eq_one
    have hn1_ne_one : (-1 : Matrix (Fin 2) (Fin 2) F) ≠ 1 := by
      intro heq
      have h00 := congrFun (congrFun heq 0) 0
      simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
      exact hchar (by linear_combination -h00)
    have hAns : A ∉ Set.range (Matrix.scalar (Fin 2)) := by
      intro hscal
      obtain rfl : A = 1 := eq_one_of_mem_range_scalar_of_isUnipotentCommutator hscal hAc
      rw [one_mul] at hprod
      have hBn : B = -1 := hprod.symm
      rw [hBn] at hBc
      have hneg1_scal : (-1 : Matrix (Fin 2) (Fin 2) F) ∈ Set.range (Matrix.scalar (Fin 2)) :=
        ⟨-1, by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]⟩
      exact hn1_ne_one (eq_one_of_mem_range_scalar_of_isUnipotentCommutator hneg1_scal hBc)
    have hBns : B ∉ Set.range (Matrix.scalar (Fin 2)) := by
      intro hscal
      obtain rfl : B = 1 := eq_one_of_mem_range_scalar_of_isUnipotentCommutator hscal hBc
      rw [mul_one] at hprod
      have hAn : A = -1 := hprod.symm
      rw [hAn] at hAc
      have hneg1_scal : (-1 : Matrix (Fin 2) (Fin 2) F) ∈ Set.range (Matrix.scalar (Fin 2)) :=
        ⟨-1, by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]⟩
      exact hn1_ne_one (eq_one_of_mem_range_scalar_of_isUnipotentCommutator hneg1_scal hAc)
    obtain ⟨α, hα, hAtr⟩ := (isUnipotentCommutator_two_of_det_eq_one_iff_trace_eq hAdet hAns).mp hAc
    obtain ⟨β, hβ, hBtr⟩ := (isUnipotentCommutator_two_of_det_eq_one_iff_trace_eq hBdet hBns).mp hBc
    have hB_eq : B = -(mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0)) := by
      have hA_eta : A = mat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) := (mat2_eta A).symm
      have hinvA : mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) * A = 1 := by
        conv_lhs => arg 2; rw [hA_eta]
        have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
          simpa [Matrix.det_fin_two] using hAdet
        have h1 : (1 : Matrix (Fin 2) (Fin 2) F) = mat2 1 0 0 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [mat2_mul, h1, mat2_eq_iff]
        refine ⟨by linear_combination hdet', by ring, by ring, by linear_combination hdet'⟩
      calc
        B = 1 * B := (one_mul B).symm
        _ = (mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) * A) * B := by rw [hinvA]
        _ = mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) * (A * B) := mul_assoc _ _ _
        _ = -(mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0)) := by rw [← hprod, mul_neg, mul_one]
    have htr_rel : B.trace = -A.trace := by
      rw [hB_eq, Matrix.trace_neg, mat2_trace, Matrix.trace_fin_two, add_comm]
    refine ⟨2⁻¹ * α, 2⁻¹ * β, mul_ne_zero (inv_ne_zero hchar) hα,
      mul_ne_zero (inv_ne_zero hchar) hβ, ?_⟩
    have hsum : α ^ 2 + β ^ 2 = -4 := by linear_combination -hBtr + htr_rel - hAtr
    calc
      -1 = (2⁻¹) ^ 2 * (-4) := by field_simp; ring
      _ = (2⁻¹) ^ 2 * (α ^ 2 + β ^ 2) := by rw [hsum]
      _ = (2⁻¹ * α) ^ 2 + (2⁻¹ * β) ^ 2 := by ring
  · rintro ⟨a, b, ha, hb, hab⟩
    let α : F := 2 * a
    let β : F := 2 * b
    have hα : α ≠ 0 := mul_ne_zero hchar ha
    have hβ : β ≠ 0 := mul_ne_zero hchar hb
    let A : Matrix (Fin 2) (Fin 2) F := mat2 2 1 (2 * α ^ 2 - 1) (α ^ 2)
    let B : Matrix (Fin 2) (Fin 2) F := mat2 (-α ^ 2) 1 (2 * α ^ 2 - 1) (-2)
    have hAdet : A.det = 1 := by rw [mat2_det]; ring
    have hBdet : B.det = 1 := by rw [mat2_det]; ring
    have hAns : A ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rw [mat2_mem_range_scalar_iff]; exact fun h ↦ one_ne_zero h.1
    have hBns : B ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rw [mat2_mem_range_scalar_iff]; exact fun h ↦ one_ne_zero h.1
    have hAc : IsUnipotentCommutator 2 A :=
      (isUnipotentCommutator_two_of_det_eq_one_iff_trace_eq hAdet hAns).mpr
        ⟨α, hα, by rw [mat2_trace]⟩
    have hBc : IsUnipotentCommutator 2 B := by
      refine (isUnipotentCommutator_two_of_det_eq_one_iff_trace_eq hBdet hBns).mpr ⟨β, hβ, ?_⟩
      rw [mat2_trace]
      have hsum : α ^ 2 + β ^ 2 = -4 := by
        calc
          α ^ 2 + β ^ 2 = 4 * (a ^ 2 + b ^ 2) := by ring
          _ = 4 * (-1) := by rw [← hab]
          _ = -4 := by ring
      linear_combination -hsum
    have hAB : (-1 : Matrix (Fin 2) (Fin 2) F) = A * B := by
      rw [mat2_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [isProdOfCommutators_iff]
    refine ⟨[A, B], rfl, fun C hC ↦ ?_, by simp [hAB]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    exact hC.elim (fun h ↦ h ▸ hAc) (fun h ↦ h ▸ hBc)

/-- Variant of `cor:-I_2` in terms of `IsProdAtMostCommutators 2 2 (-1)`. -/
theorem isProdAtMostCommutators_neg_one_fin_two_iff (hchar : (2 : F) ≠ 0) :
    IsProdAtMostCommutators 2 2 (-1 : Matrix (Fin 2) (Fin 2) F) ↔
      ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ (-1 : F) = a ^ 2 + b ^ 2 := by
  rw [← isProdOfCommutators_neg_one_fin_two_iff hchar]
  constructor
  · intro h
    obtain ⟨t, ht, hAt⟩ := isProdAtMostCommutators_iff.mp h
    have hn1_ne_one : (-1 : Matrix (Fin 2) (Fin 2) F) ≠ 1 := by
      intro heq
      have h00 := congrFun (congrFun heq 0) 0
      simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
      exact hchar (by linear_combination -h00)
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hn1_ne_one (isProdOfCommutators_zero_iff.mp hAt)
    have ht1 : t ≠ 1 := by
      rintro rfl
      rw [isProdOfCommutators_one_iff] at hAt
      have hscal : (-1 : Matrix (Fin 2) (Fin 2) F) ∈ Set.range (Matrix.scalar (Fin 2)) :=
        ⟨-1, by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]⟩
      exact hn1_ne_one (eq_one_of_mem_range_scalar_of_isUnipotentCommutator hscal hAt)
    obtain rfl : t = 2 := by omega
    exact hAt
  · intro h
    rw [isProdAtMostCommutators_iff]
    exact ⟨2, le_rfl, h⟩

/-- **Corollary `lem:hou`**: for `a ∈ F \ {-1, 0, 1}`, `diag(a, a⁻¹)` is a commutator of
`U_2`-matrices if and only if `a` is a square in `F`. -/
theorem isUnipotentCommutator_two_diagonal_fin_two_iff {a : F}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (han1 : a ≠ -1) :
    IsUnipotentCommutator 2 (Matrix.diagonal ![a, a⁻¹]) ↔ ∃ b : F, a = b ^ 2 := by
  have hdet : (Matrix.diagonal ![a, a⁻¹]).det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [mul_inv_cancel₀ ha0]
  have hne_inv : a ≠ a⁻¹ := by
    intro heq
    have hsq : (a - 1) * (a + 1) = 0 := by
      have h1 : a * a = 1 := by
        calc
          a * a = a * a⁻¹ := by nth_rw 2 [heq]
          _ = 1 := mul_inv_cancel₀ ha0
      linear_combination h1
    rcases mul_eq_zero.mp hsq with h | h
    · exact ha1 (sub_eq_zero.mp h)
    · exact han1 (eq_neg_of_add_eq_zero_left h)
  have hns : Matrix.diagonal ![a, a⁻¹] ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [TauCeti.mem_range_scalar_fin_two_iff]
    intro ⟨_, _, h01⟩
    exact hne_inv h01
  have htr : (Matrix.diagonal ![a, a⁻¹]).trace = a + a⁻¹ := by
    rw [Matrix.trace_fin_two]; simp
  rw [isUnipotentCommutator_two_of_det_eq_one_iff_trace_eq hdet hns, htr]
  constructor
  · rintro ⟨α, hα, htr_eq⟩
    refine ⟨(a - 1) * α⁻¹, ?_⟩
    have hquad : a ^ 2 - 2 * a + 1 = a * α ^ 2 := by
      have h' : a + a⁻¹ - 2 = α ^ 2 := by linear_combination htr_eq
      calc
        a ^ 2 - 2 * a + 1 = a * (a + a⁻¹ - 2) := by field_simp; ring
        _ = a * α ^ 2 := by rw [h']
    have hcalc : ((a - 1) * α⁻¹) ^ 2 = a := by
      calc
        ((a - 1) * α⁻¹) ^ 2 = (a ^ 2 - 2 * a + 1) * (α ^ 2)⁻¹ := by ring
        _ = (a * α ^ 2) * (α ^ 2)⁻¹ := by rw [hquad]
        _ = a := mul_inv_cancel_right₀ (pow_ne_zero 2 hα) a
    exact hcalc.symm
  · rintro ⟨b, rfl⟩
    have hb0 : b ≠ 0 := fun h ↦ ha0 (by simp [h])
    have hbne : b ≠ b⁻¹ := by
      intro h
      have hsq : b ^ 2 = 1 := by
        calc
          b ^ 2 = b * b := sq b
          _ = b * b⁻¹ := by nth_rw 2 [h]
          _ = 1 := mul_inv_cancel₀ hb0
      exact ha1 hsq
    refine ⟨b - b⁻¹, sub_ne_zero.mpr hbne, ?_⟩
    field_simp
    ring

end SL2Corollaries

end Papers.arxiv_2409_13339
