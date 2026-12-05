module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Igor Ya. Subbotin, "Some three-dimensional non-nilpotent Leibniz algebras: automorphism
   groups", arXiv:2407.14692, https://arxiv.org/abs/2407.14692. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14692.AlgebraL1.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The Automorphism Group of `L₁`

This module formalizes Section 2, Theorem 2.1 of Leonid A. Kurdachenko, Oleksandr O. Pypka, and
Igor Ya. Subbotin, *Some three-dimensional non-nilpotent Leibniz algebras: automorphism groups*
(`arXiv:2407.14692v1`, <https://arxiv.org/abs/2407.14692>).

Over any field `F`, the canonical matrix representation `Ξ : Aut(L₁) → GL₃(F)` in the basis
`(e₁, e₂, e₃)` identifies `Aut(L₁)` with the subgroup of matrices `autMatrix1 α₂ α₃ β₂ β₃`, and
`Aut(L₁) ≃* GL₂(F)`. The stabilizers `C₁ = C_G(e₁)` and `C₂ = C_G(e₂)` each decompose as
semidirect products `(F, +) ⋊ Fˣ`, generate `Aut(L₁)` (`C₁ ⊔ C₂ = ⊤`), and satisfy
`g ∈ C₂ * C₁ ↔ (g e₃).c₃ ≠ 0` (the open Bruhat cell); the Weyl-reflection automorphism
`autCounterexample` lies outside both `C₂ * C₁` and `C₁ * C₂`.

## Main declarations

- `NonNilpotentLeibnizL1.autMatrix1`, `NonNilpotentLeibnizL1.matrixSubgroup1`,
  `NonNilpotentLeibnizL1.range_toGLMonoidHom_eq_matrixSubgroup1`,
  `NonNilpotentLeibnizL1.autMulEquivMatrixSubgroup1`,
  `NonNilpotentLeibnizL1.autMulEquivGL2`: matrix group `Ξ(G) ≤ GL₃(F)` and group isomorphism
  `Aut(L₁) ≃* GL₂(F)`.
- `NonNilpotentLeibnizL1.subgroupC1`, `NonNilpotentLeibnizL1.subgroupC2`,
  `NonNilpotentLeibnizL1.mem_map_toGLMonoidHom_subgroupC1_iff`,
  `NonNilpotentLeibnizL1.mem_map_toGLMonoidHom_subgroupC2_iff`,
  `NonNilpotentLeibnizL1.mem_coe_subgroupC2_mul_coe_subgroupC1_iff`,
  `NonNilpotentLeibnizL1.subgroupC1_sup_subgroupC2_eq_top`,
  `NonNilpotentLeibnizL1.autCounterexample_notMem_C2_mul_C1`,
  `NonNilpotentLeibnizL1.autCounterexample_notMem_C1_mul_C2`: stabilizers `C₁ = C_G(e₁)` and
  `C₂ = C_G(e₂)`, open-cell factorization, generation of `Aut(L₁)`, and explicit witness outside
  both two-factor products `C₂ * C₁` and `C₁ * C₂`.
- `NonNilpotentLeibnizL1.subgroupC3`, `NonNilpotentLeibnizL1.subgroupC4`,
  `NonNilpotentLeibnizL1.semidirectMulEquivSubgroupC1`,
  `NonNilpotentLeibnizL1.normalSubgroupC2`, `NonNilpotentLeibnizL1.complementSubgroupC2`,
  `NonNilpotentLeibnizL1.semidirectMulEquivSubgroupC2`,
  `NonNilpotentLeibnizL1.automorphism_group_structure`: semidirect product decompositions of
  `C₁` and `C₂` and full Theorem 2.1 summary.

## Source correspondence

- `main.tex`, Section 2, Theorem 2.1 (lines 70–393):
  `NonNilpotentLeibnizL1.autMatrix1`, `NonNilpotentLeibnizL1.matrixSubgroup1`,
  `NonNilpotentLeibnizL1.range_toGLMonoidHom_eq_matrixSubgroup1`,
  `NonNilpotentLeibnizL1.autMulEquivMatrixSubgroup1`, `NonNilpotentLeibnizL1.autMulEquivGL2`,
  `NonNilpotentLeibnizL1.subgroupC1`, `NonNilpotentLeibnizL1.subgroupC2`,
  `NonNilpotentLeibnizL1.mem_map_toGLMonoidHom_subgroupC1_iff`,
  `NonNilpotentLeibnizL1.mem_map_toGLMonoidHom_subgroupC2_iff`,
  `NonNilpotentLeibnizL1.mem_coe_subgroupC2_mul_coe_subgroupC1_iff`,
  `NonNilpotentLeibnizL1.subgroupC1_sup_subgroupC2_eq_top`,
  `NonNilpotentLeibnizL1.subgroupC3`, `NonNilpotentLeibnizL1.subgroupC4`,
  `NonNilpotentLeibnizL1.semidirectMulEquivSubgroupC1`,
  `NonNilpotentLeibnizL1.normalSubgroupC2`, `NonNilpotentLeibnizL1.complementSubgroupC2`,
  `NonNilpotentLeibnizL1.semidirectMulEquivSubgroupC2`,
  `NonNilpotentLeibnizL1.automorphism_group_structure`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14692

open scoped Pointwise

universe u

namespace NonNilpotentLeibnizL1

/-! ### Automorphism matrices and bridge to `GL₂` -/

section AutomorphismMatrices

variable {R : Type u} [CommRing R]

/-- The `3 × 3` matrix `Matrix.of ![![1, 0, 0], ![α₂, β₂, α₂], ![α₃, β₃, 1 + α₃]]` representing
an automorphism of `L₁` in the canonical basis `(e₁, e₂, e₃)`. -/
def autMatrix1 (α₂ α₃ β₂ β₃ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, 0, 0], ![α₂, β₂, α₂], ![α₃, β₃, 1 + α₃]]

@[simp, grind =] theorem autMatrix1_zero_zero (α₂ α₃ β₂ β₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ 0 0 = 1 := rfl
@[simp, grind =] theorem autMatrix1_zero_one (α₂ α₃ β₂ β₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ 0 1 = 0 := rfl
@[simp, grind =] theorem autMatrix1_zero_two (α₂ α₃ β₂ β₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ 0 2 = 0 := rfl
@[simp, grind =] theorem autMatrix1_one_zero (α₂ α₃ β₂ β₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ 1 0 = α₂ := rfl
@[simp, grind =] theorem autMatrix1_one_one (α₂ α₃ β₂ β₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ 1 1 = β₂ := rfl
@[simp, grind =] theorem autMatrix1_one_two (α₂ α₃ β₂ β₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ 1 2 = α₂ := rfl
@[simp, grind =] theorem autMatrix1_two_zero (α₂ α₃ β₂ β₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ 2 0 = α₃ := rfl
@[simp, grind =] theorem autMatrix1_two_one (α₂ α₃ β₂ β₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ 2 1 = β₃ := rfl
@[simp, grind =] theorem autMatrix1_two_two (α₂ α₃ β₂ β₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ 2 2 = 1 + α₃ := rfl

/-- At `(0, 0, 1, 0)`, `autMatrix1` equals the `3 × 3` identity matrix. -/
@[simp]
theorem autMatrix1_zero_zero_one_zero : autMatrix1 (0 : R) 0 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplication law for matrices of the form `autMatrix1`. -/
theorem autMatrix1_mul (α₂ α₃ β₂ β₃ γ₂ γ₃ κ₂ κ₃ : R) :
    autMatrix1 α₂ α₃ β₂ β₃ * autMatrix1 γ₂ γ₃ κ₂ κ₃ =
      autMatrix1 (α₂ + β₂ * γ₂ + α₂ * γ₃) (α₃ + β₃ * γ₂ + (1 + α₃) * γ₃)
        (β₂ * κ₂ + α₂ * κ₃) (β₃ * κ₂ + (1 + α₃) * κ₃) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Determinant formula `det (autMatrix1 α₂ α₃ β₂ β₃) = β₂ * (1 + α₃) - α₂ * β₃`. -/
@[simp]
theorem det_autMatrix1 (α₂ α₃ β₂ β₃ : R) :
    (autMatrix1 α₂ α₃ β₂ β₃).det = β₂ * (1 + α₃) - α₂ * β₃ := by
  rw [Matrix.det_fin_three]; simp

/-- Embedding `M₂(R) → M₃(R)` sending `σ` to `autMatrix1 (σ 0 1) (σ 1 1 - 1) (σ 0 0) (σ 1 0)`. -/
def gl2ToAutMatrix1 (σ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  autMatrix1 (σ 0 1) (σ 1 1 - 1) (σ 0 0) (σ 1 0)

theorem gl2ToAutMatrix1_apply (σ : Matrix (Fin 2) (Fin 2) R) :
    gl2ToAutMatrix1 σ = autMatrix1 (σ 0 1) (σ 1 1 - 1) (σ 0 0) (σ 1 0) := rfl

/-- Projection `Φ : M₃(R) → M₂(R)` extracting `![![M 1 1, M 1 0], ![M 2 1, M 2 2]]`. -/
def autMatrix1ToGL2 (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![M 1 1, M 1 0], ![M 2 1, M 2 2]]

@[simp]
theorem gl2ToAutMatrix1_one : gl2ToAutMatrix1 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gl2ToAutMatrix1]

theorem gl2ToAutMatrix1_mul (σ τ : Matrix (Fin 2) (Fin 2) R) :
    gl2ToAutMatrix1 (σ * τ) = gl2ToAutMatrix1 σ * gl2ToAutMatrix1 τ := by
  rw [gl2ToAutMatrix1, gl2ToAutMatrix1, gl2ToAutMatrix1, autMatrix1_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp]
theorem det_gl2ToAutMatrix1 (σ : Matrix (Fin 2) (Fin 2) R) :
    (gl2ToAutMatrix1 σ).det = σ.det := by
  rw [gl2ToAutMatrix1, det_autMatrix1, Matrix.det_fin_two]; ring

@[simp]
theorem autMatrix1ToGL2_gl2ToAutMatrix1 (σ : Matrix (Fin 2) (Fin 2) R) :
    autMatrix1ToGL2 (gl2ToAutMatrix1 σ) = σ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [autMatrix1ToGL2, gl2ToAutMatrix1]

@[simp]
theorem gl2ToAutMatrix1_autMatrix1ToGL2 (α₂ α₃ β₂ β₃ : R) :
    gl2ToAutMatrix1 (autMatrix1ToGL2 (autMatrix1 α₂ α₃ β₂ β₃)) = autMatrix1 α₂ α₃ β₂ β₃ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [autMatrix1ToGL2, gl2ToAutMatrix1]

/-- Explicit automorphism of `NonNilpotentLeibnizL1 R` associated to any `u : GL₂(R)`. -/
def autOfGL2 (u : Matrix.GeneralLinearGroup (Fin 2) R) :
    LeftLeibnizAlgebra.Aut R (NonNilpotentLeibnizL1 R) where
  toLinearEquiv :=
    { toFun := fun x ↦
        ⟨x.c₁,
          (u : Matrix (Fin 2) (Fin 2) R) 0 1 * x.c₁ +
            (u : Matrix (Fin 2) (Fin 2) R) 0 0 * x.c₂ +
            (u : Matrix (Fin 2) (Fin 2) R) 0 1 * x.c₃,
          ((u : Matrix (Fin 2) (Fin 2) R) 1 1 - 1) * x.c₁ +
            (u : Matrix (Fin 2) (Fin 2) R) 1 0 * x.c₂ +
            (u : Matrix (Fin 2) (Fin 2) R) 1 1 * x.c₃⟩
      invFun := fun y ↦
        ⟨y.c₁,
          (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 * y.c₁ +
            (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 0 * y.c₂ +
            (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 * y.c₃,
          ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 1 - 1) * y.c₁ +
            (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 0 * y.c₂ +
            (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 1 * y.c₃⟩
      left_inv := fun x ↦ by
        have h00 := congrFun (congrFun u.inv_mul 0) 0
        have h01 := congrFun (congrFun u.inv_mul 0) 1
        have h10 := congrFun (congrFun u.inv_mul 1) 0
        have h11 := congrFun (congrFun u.inv_mul 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
        ext
        · rfl
        · dsimp only
          calc _ = ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 0 * (u : Matrix (Fin 2) (Fin 2) R) 0 1 +
                  (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 * (u : Matrix (Fin 2) (Fin 2) R) 1 1) *
                  x.c₁ +
                ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 0 * (u : Matrix (Fin 2) (Fin 2) R) 0 0 +
                  (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 * (u : Matrix (Fin 2) (Fin 2) R) 1 0) *
                  x.c₂ +
                ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 0 * (u : Matrix (Fin 2) (Fin 2) R) 0 1 +
                  (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 * (u : Matrix (Fin 2) (Fin 2) R) 1 1) *
                  x.c₃ := by ring
            _ = x.c₂ := by rw [h01, h00]; ring
        · dsimp only
          calc _ = (((↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 0 * (u : Matrix (Fin 2) (Fin 2) R) 0 1 +
                  (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 1 * (u : Matrix (Fin 2) (Fin 2) R) 1 1) -
                  1) * x.c₁ +
                ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 0 * (u : Matrix (Fin 2) (Fin 2) R) 0 0 +
                  (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 1 * (u : Matrix (Fin 2) (Fin 2) R) 1 0) *
                  x.c₂ +
                ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 0 * (u : Matrix (Fin 2) (Fin 2) R) 0 1 +
                  (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 1 * (u : Matrix (Fin 2) (Fin 2) R) 1 1) *
                  x.c₃ := by ring
            _ = x.c₃ := by rw [h11, h10]; ring
      right_inv := fun y ↦ by
        have h00 := congrFun (congrFun u.mul_inv 0) 0
        have h01 := congrFun (congrFun u.mul_inv 0) 1
        have h10 := congrFun (congrFun u.mul_inv 1) 0
        have h11 := congrFun (congrFun u.mul_inv 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
        ext
        · rfl
        · dsimp only
          calc _ = ((u : Matrix (Fin 2) (Fin 2) R) 0 0 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 +
                  (u : Matrix (Fin 2) (Fin 2) R) 0 1 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 1) *
                  y.c₁ +
                ((u : Matrix (Fin 2) (Fin 2) R) 0 0 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 0 +
                  (u : Matrix (Fin 2) (Fin 2) R) 0 1 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 0) *
                  y.c₂ +
                ((u : Matrix (Fin 2) (Fin 2) R) 0 0 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 +
                  (u : Matrix (Fin 2) (Fin 2) R) 0 1 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 1) *
                  y.c₃ := by ring
            _ = y.c₂ := by rw [h01, h00]; ring
        · dsimp only
          calc _ = (((u : Matrix (Fin 2) (Fin 2) R) 1 0 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 +
                  (u : Matrix (Fin 2) (Fin 2) R) 1 1 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 1) -
                  1) * y.c₁ +
                ((u : Matrix (Fin 2) (Fin 2) R) 1 0 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 0 +
                  (u : Matrix (Fin 2) (Fin 2) R) 1 1 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 0) *
                  y.c₂ +
                ((u : Matrix (Fin 2) (Fin 2) R) 1 0 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 +
                  (u : Matrix (Fin 2) (Fin 2) R) 1 1 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) 1 1) *
                  y.c₃ := by ring
            _ = y.c₃ := by rw [h11, h10]; ring
      map_add' := fun x y ↦ by ext <;> simp <;> ring
      map_smul' := fun r x ↦ by ext <;> simp <;> ring }
  map_lie' := fun x y ↦ by
    ext <;> simp <;> ring

@[simp]
theorem toMatrixMonoidHom_autOfGL2 (u : Matrix.GeneralLinearGroup (Fin 2) R) :
    LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis R) (autOfGL2 u) =
      gl2ToAutMatrix1 (u : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, autOfGL2, gl2ToAutMatrix1]

end AutomorphismMatrices

/-! ### Automorphism group of `L₁` over a field and isomorphism with `GL₂(F)` -/

section AutomorphismGroupField

/-- The subgroup of `GL₃(F)` of invertible matrices of the form `autMatrix1 α₂ α₃ β₂ β₃`. -/
def matrixSubgroup1 (F : Type u) [Field F] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {M | ∃ α₂ α₃ β₂ β₃ : F,
    (M : Matrix (Fin 3) (Fin 3) F) = autMatrix1 α₂ α₃ β₂ β₃}
  one_mem' := ⟨0, 0, 1, 0, autMatrix1_zero_zero_one_zero.symm⟩
  mul_mem' := by
    rintro M N ⟨α₂, α₃, β₂, β₃, hM⟩ ⟨γ₂, γ₃, κ₂, κ₃, hN⟩
    exact ⟨_, _, _, _, by rw [Units.val_mul, hM, hN, autMatrix1_mul]⟩
  inv_mem' := by
    rintro M ⟨α₂, α₃, β₂, β₃, hM⟩
    have hdet : IsUnit (autMatrix1ToGL2 (autMatrix1 α₂ α₃ β₂ β₃)).det := by
      have hm : IsUnit (M : Matrix (Fin 3) (Fin 3) F).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
      rw [hM, ← gl2ToAutMatrix1_autMatrix1ToGL2 α₂ α₃ β₂ β₃, det_gl2ToAutMatrix1] at hm
      exact hm
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    have hMeq : (M : Matrix (Fin 3) (Fin 3) F) =
        gl2ToAutMatrix1 (u : Matrix (Fin 2) (Fin 2) F) := by
      rw [hM, ← gl2ToAutMatrix1_autMatrix1ToGL2 α₂ α₃ β₂ β₃, hu]
    refine ⟨(↑u⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1,
      (↑u⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1,
      (↑u⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0,
      (↑u⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0, ?_⟩
    have hinv : (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F).val *
        gl2ToAutMatrix1 (u : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [← hMeq]; exact M.inv_val
    calc (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F).val
        = (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F).val *
            (gl2ToAutMatrix1 (u : Matrix (Fin 2) (Fin 2) F) *
              gl2ToAutMatrix1 (↑u⁻¹ : Matrix (Fin 2) (Fin 2) F)) := by
            rw [← gl2ToAutMatrix1_mul, Units.mul_inv, gl2ToAutMatrix1_one, mul_one]
      _ = ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F).val *
            gl2ToAutMatrix1 (u : Matrix (Fin 2) (Fin 2) F)) *
            gl2ToAutMatrix1 (↑u⁻¹ : Matrix (Fin 2) (Fin 2) F) := by rw [mul_assoc]
      _ = gl2ToAutMatrix1 (↑u⁻¹ : Matrix (Fin 2) (Fin 2) F) := by rw [hinv, one_mul]

@[simp, grind =] theorem mem_matrixSubgroup1_iff {F : Type u} [Field F]
    {M : Matrix.GeneralLinearGroup (Fin 3) F} :
    M ∈ matrixSubgroup1 F ↔
      ∃ α₂ α₃ β₂ β₃ : F, (M : Matrix (Fin 3) (Fin 3) F) = autMatrix1 α₂ α₃ β₂ β₃ := Iff.rfl

/-- Explicit matrix form of any automorphism of `NonNilpotentLeibnizL1 F` in `basis F`. -/
theorem toMatrixMonoidHom_eq_autMatrix1 {F : Type u} [Field F]
    (f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)) :
    LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) f =
      autMatrix1 (f (e₁ F)).c₂ (f (e₁ F)).c₃ (f (e₂ F)).c₂ (f (e₂ F)).c₃ := by
  set a := f (e₁ F)
  set b := f (e₂ F)
  set c := f (e₃ F)
  have he₁₁ : c = ⁅a, a⁆ := by simpa [a, c] using f.map_lie (e₁ F) (e₁ F)
  have he₁₃ : c = ⁅a, c⁆ := by simpa [a, c] using f.map_lie (e₁ F) (e₃ F)
  have he₁₂ : b = ⁅a, b⁆ := by simpa [a, b] using f.map_lie (e₁ F) (e₂ F)
  have hc₁ : c.c₁ = 0 := by simpa using congrArg c₁ he₁₁
  have hb₁ : b.c₁ = 0 := by simpa using congrArg c₁ he₁₂
  have eq1 : c.c₂ = a.c₁ * a.c₂ := by simpa using congrArg c₂ he₁₁
  have eq2 : c.c₃ = a.c₁ * (a.c₁ + a.c₃) := by simpa using congrArg c₃ he₁₁
  have eq3 : c.c₂ = a.c₁ * c.c₂ := by simpa using congrArg c₂ he₁₃
  have eq5 : b.c₂ = a.c₁ * b.c₂ := by simpa using congrArg c₂ he₁₂
  have hdet_unit : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) f).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) f).isUnit
  have hdet_val : (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) f).det =
      a.c₁ * (b.c₂ * c.c₃ - b.c₃ * c.c₂) := by
    rw [Matrix.det_fin_three]; simp [a, b, c, hb₁, hc₁]; ring
  rw [hdet_val, isUnit_iff_ne_zero] at hdet_unit
  have hsub_ne : b.c₂ * c.c₃ - b.c₃ * c.c₂ ≠ 0 := right_ne_zero_of_mul hdet_unit
  have ha₁ : a.c₁ = 1 := by
    by_cases hb₂0 : b.c₂ = 0
    · have hc₂0 : c.c₂ ≠ 0 := fun hc0 ↦ hsub_ne (by simp [hb₂0, hc0])
      apply mul_right_cancel₀ hc₂0; simpa using eq3.symm
    · apply mul_right_cancel₀ hb₂0; simpa using eq5.symm
  rw [ha₁, one_mul] at eq1 eq2
  have hc₂ : c.c₂ = a.c₂ := eq1
  have hc₃ : c.c₃ = 1 + a.c₃ := eq2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c, ha₁, hb₁, hc₁, hc₂, hc₃]

/-- The image of `LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)` under
`toGLMonoidHom (basis F)` equals `matrixSubgroup1 F`. -/
theorem range_toGLMonoidHom_eq_matrixSubgroup1 (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F)).range = matrixSubgroup1 F := by
  ext M
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(f (e₁ F)).c₂, (f (e₁ F)).c₃, (f (e₂ F)).c₂, (f (e₂ F)).c₃,
      toMatrixMonoidHom_eq_autMatrix1 f⟩
  · rintro ⟨α₂, α₃, β₂, β₃, hM⟩
    have hdet : IsUnit (autMatrix1ToGL2 (autMatrix1 α₂ α₃ β₂ β₃)).det := by
      have hm : IsUnit (M : Matrix (Fin 3) (Fin 3) F).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
      rw [hM, ← gl2ToAutMatrix1_autMatrix1ToGL2 α₂ α₃ β₂ β₃, det_gl2ToAutMatrix1] at hm
      exact hm
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    refine ⟨autOfGL2 u, Units.ext ?_⟩
    rw [LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, toMatrixMonoidHom_autOfGL2, hu,
      gl2ToAutMatrix1_autMatrix1ToGL2, ← hM]

/-- Canonical group isomorphism `Aut F (NonNilpotentLeibnizL1 F) ≃* matrixSubgroup1 F`. -/
noncomputable def autMulEquivMatrixSubgroup1 (F : Type u) [Field F] :
    LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F) ≃* matrixSubgroup1 F :=
  (LeftLeibnizAlgebra.Aut.mulEquivRangeGL (basis F)).trans
    (MulEquiv.subgroupCongr (range_toGLMonoidHom_eq_matrixSubgroup1 F))

/-- Canonical group isomorphism `Aut F (NonNilpotentLeibnizL1 F) ≃* GL₂(F)`. -/
noncomputable def autMulEquivGL2 (F : Type u) [Field F] :
    LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F) ≃*
      Matrix.GeneralLinearGroup (Fin 2) F :=
  let φ : Matrix.GeneralLinearGroup (Fin 2) F →*
      LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F) :=
    { toFun := fun u ↦ autOfGL2 u
      map_one' := LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by simp)
      map_mul' := fun u v ↦ LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by
        simp [gl2ToAutMatrix1_mul]) }
  MulEquiv.symm <| MulEquiv.ofBijective φ
    ⟨fun u v h ↦ Units.ext <| by
        have hm := congrArg (autMatrix1ToGL2 ∘ LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F)) h
        simpa [φ] using hm,
     fun f ↦ by
        have hM := toMatrixMonoidHom_eq_autMatrix1 f
        have hdet : IsUnit (autMatrix1ToGL2
            (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) f)).det := by
          have hm : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) f).det :=
            (Matrix.isUnit_iff_isUnit_det _).mp
              (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) f).isUnit
          rw [hM, ← gl2ToAutMatrix1_autMatrix1ToGL2, det_gl2ToAutMatrix1] at hm
          rwa [hM]
        obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
        refine ⟨u, LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) ?_⟩
        change LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) (autOfGL2 u) = _
        rw [toMatrixMonoidHom_autOfGL2, hu, hM, gl2ToAutMatrix1_autMatrix1ToGL2]⟩

@[simp]
theorem autMulEquivGL2_symm_apply {F : Type u} [Field F]
    (u : Matrix.GeneralLinearGroup (Fin 2) F) :
    (autMulEquivGL2 F).symm u = autOfGL2 u := rfl

@[simp]
theorem autMulEquivGL2_apply_val {F : Type u} [Field F]
    (f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)) :
    ((autMulEquivGL2 F f : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      autMatrix1ToGL2 (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) f) := by
  have h := (autMulEquivGL2 F).symm_apply_apply f
  have hm := congrArg (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F)) h
  simp only [autMulEquivGL2_symm_apply, toMatrixMonoidHom_autOfGL2] at hm
  have hm' := congrArg autMatrix1ToGL2 hm
  simpa only [autMatrix1ToGL2_gl2ToAutMatrix1] using hm'

end AutomorphismGroupField

/-! ### Stabilizers `C₁ = C_G(e₁)` and `C₂ = C_G(e₂)`, open cell, and generation -/

section StabilizersAndSemidirect

variable (F : Type u) [Field F]

/-- The centralizer subgroup `C₁ = C_G(e₁)` in `Aut F (NonNilpotentLeibnizL1 F)`. -/
def subgroupC1 : Subgroup (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)) :=
  LeftLeibnizAlgebra.Aut.stabilizer F (NonNilpotentLeibnizL1 F) (e₁ F)

/-- The centralizer subgroup `C₂ = C_G(e₂)` in `Aut F (NonNilpotentLeibnizL1 F)`. -/
def subgroupC2 : Subgroup (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)) :=
  LeftLeibnizAlgebra.Aut.stabilizer F (NonNilpotentLeibnizL1 F) (e₂ F)

variable {F}

@[simp, grind =] theorem mem_subgroupC1_iff
    {f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)} :
    f ∈ subgroupC1 F ↔ f (e₁ F) = e₁ F := Iff.rfl

@[simp, grind =] theorem mem_subgroupC2_iff
    {f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)} :
    f ∈ subgroupC2 F ↔ f (e₂ F) = e₂ F := Iff.rfl

/-- Matrix characterization of `Ξ(C₁)` in `GL₃(F)`. -/
theorem mem_map_toGLMonoidHom_subgroupC1_iff
    {M : Matrix.GeneralLinearGroup (Fin 3) F} :
    M ∈ (subgroupC1 F).map (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F)) ↔
      ∃ β₂ β₃ : F, (M : Matrix (Fin 3) (Fin 3) F) =
        Matrix.of ![![1, 0, 0], ![0, β₂, 0], ![0, β₃, 1]] := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨f, hfC1, rfl⟩
    rw [mem_subgroupC1_iff] at hfC1
    have hM := toMatrixMonoidHom_eq_autMatrix1 f
    rw [hfC1] at hM
    refine ⟨(f (e₂ F)).c₂, (f (e₂ F)).c₃, ?_⟩
    rw [LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, hM]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨β₂, β₃, hM⟩
    have hdet : IsUnit (autMatrix1ToGL2 (autMatrix1 0 0 β₂ β₃)).det := by
      have hm : IsUnit (M : Matrix (Fin 3) (Fin 3) F).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
      have hMeq : (M : Matrix (Fin 3) (Fin 3) F) = autMatrix1 0 0 β₂ β₃ := by
        rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hMeq, ← gl2ToAutMatrix1_autMatrix1ToGL2 0 0 β₂ β₃, det_gl2ToAutMatrix1] at hm
      exact hm
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    refine ⟨autOfGL2 u, ?_, Units.ext ?_⟩
    · rw [mem_subgroupC1_iff]
      apply (basis F).repr.injective
      ext i
      have hcol := congrFun (congrFun (toMatrixMonoidHom_autOfGL2 u) i) 0
      simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_zero] at hcol
      rw [hcol, hu]
      fin_cases i <;> simp [gl2ToAutMatrix1, autMatrix1ToGL2]
    · rw [LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, toMatrixMonoidHom_autOfGL2, hu, hM]
      ext i j; fin_cases i <;> fin_cases j <;> simp [gl2ToAutMatrix1, autMatrix1ToGL2]

/-- Matrix characterization of `Ξ(C₂)` in `GL₃(F)`. -/
theorem mem_map_toGLMonoidHom_subgroupC2_iff
    {M : Matrix.GeneralLinearGroup (Fin 3) F} :
    M ∈ (subgroupC2 F).map (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F)) ↔
      ∃ α₂ α₃ : F, (M : Matrix (Fin 3) (Fin 3) F) =
        Matrix.of ![![1, 0, 0], ![α₂, 1, α₂], ![α₃, 0, 1 + α₃]] := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨f, hfC2, rfl⟩
    rw [mem_subgroupC2_iff] at hfC2
    have hM := toMatrixMonoidHom_eq_autMatrix1 f
    rw [hfC2] at hM
    refine ⟨(f (e₁ F)).c₂, (f (e₁ F)).c₃, ?_⟩
    rw [LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, hM]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨α₂, α₃, hM⟩
    have hdet : IsUnit (autMatrix1ToGL2 (autMatrix1 α₂ α₃ 1 0)).det := by
      have hm : IsUnit (M : Matrix (Fin 3) (Fin 3) F).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
      have hMeq : (M : Matrix (Fin 3) (Fin 3) F) = autMatrix1 α₂ α₃ 1 0 := by
        rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hMeq, ← gl2ToAutMatrix1_autMatrix1ToGL2 α₂ α₃ 1 0, det_gl2ToAutMatrix1] at hm
      exact hm
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    refine ⟨autOfGL2 u, ?_, Units.ext ?_⟩
    · rw [mem_subgroupC2_iff]
      apply (basis F).repr.injective
      ext i
      have hcol := congrFun (congrFun (toMatrixMonoidHom_autOfGL2 u) i) 1
      simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_one] at hcol
      rw [hcol, hu]
      fin_cases i <;> simp [gl2ToAutMatrix1, autMatrix1ToGL2]
    · rw [LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, toMatrixMonoidHom_autOfGL2, hu, hM]
      ext i j; fin_cases i <;> fin_cases j <;> simp [gl2ToAutMatrix1, autMatrix1ToGL2]

/-- Open-cell factorization criterion: an automorphism `f` of `L₁` lies in the product set
`C₂ * C₁` if and only if `(f e₃).c₃ ≠ 0` (i.e. `1 + α₃ ≠ 0`). -/
theorem mem_coe_subgroupC2_mul_coe_subgroupC1_iff
    {f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)} :
    f ∈ (subgroupC2 F : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F))) *
        (subgroupC1 F : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F))) ↔
      (f (e₃ F)).c₃ ≠ 0 := by
  have hMf := toMatrixMonoidHom_eq_autMatrix1 f
  have he₃ : (f (e₃ F)).c₃ = 1 + (f (e₁ F)).c₃ := by
    have h22 := congrFun (congrFun hMf 2) 2
    simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_two, repr_basis_two,
      autMatrix1_two_two] at h22
    exact h22
  rw [Set.mem_mul]
  constructor
  · rintro ⟨g₂, hg₂, g₁, hg₁, rfl⟩ h0
    have hMg₂ := toMatrixMonoidHom_eq_autMatrix1 g₂
    have hMg₁ := toMatrixMonoidHom_eq_autMatrix1 g₁
    rw [mem_subgroupC2_iff.mp hg₂] at hMg₂
    rw [mem_subgroupC1_iff.mp hg₁] at hMg₁
    have hprod := congrFun (congrFun
      ((map_mul (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F)) g₂ g₁).trans
        (by rw [hMg₂, hMg₁, autMatrix1_mul])) 2) 2
    simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_two, repr_basis_two,
      autMatrix1_two_two] at hprod
    rw [h0] at hprod
    have h1 : 1 + (g₂ (e₁ F)).c₃ = 0 := by simpa using hprod.symm
    have hdet : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g₂).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) g₂).isUnit
    rw [hMg₂, det_autMatrix1, h1] at hdet
    simp at hdet
  · intro hne
    rw [he₃] at hne
    set α₂ := (f (e₁ F)).c₂
    set α₃ := (f (e₁ F)).c₃
    set β₂ := (f (e₂ F)).c₂
    set β₃ := (f (e₂ F)).c₃
    set κ₃ := β₃ * (1 + α₃)⁻¹
    set κ₂ := β₂ - α₂ * β₃ * (1 + α₃)⁻¹
    have hdetf : β₂ * (1 + α₃) - α₂ * β₃ ≠ 0 := by
      have hm := (Matrix.isUnit_iff_isUnit_det _).mp
        (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) f).isUnit
      rw [LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, hMf, det_autMatrix1, isUnit_iff_ne_zero] at hm
      exact hm
    have hκ₂_ne : κ₂ ≠ 0 := by
      intro h0
      apply hdetf
      have h1 : β₂ * (1 + α₃) = α₂ * β₃ := by
        calc β₂ * (1 + α₃) = (κ₂ + α₂ * β₃ * (1 + α₃)⁻¹) * (1 + α₃) := by
              simp only [κ₂]; ring
          _ = α₂ * β₃ * ((1 + α₃)⁻¹ * (1 + α₃)) := by rw [h0]; ring
          _ = α₂ * β₃ := by rw [inv_mul_cancel₀ hne, mul_one]
      exact sub_eq_zero.mpr h1
    have hdet2 : IsUnit (autMatrix1ToGL2 (autMatrix1 α₂ α₃ 1 0)).det := by
      rw [← det_gl2ToAutMatrix1, gl2ToAutMatrix1_autMatrix1ToGL2, det_autMatrix1,
        isUnit_iff_ne_zero]
      simpa using hne
    have hdet1 : IsUnit (autMatrix1ToGL2 (autMatrix1 0 0 κ₂ κ₃)).det := by
      rw [← det_gl2ToAutMatrix1, gl2ToAutMatrix1_autMatrix1ToGL2, det_autMatrix1,
        isUnit_iff_ne_zero]
      simpa using hκ₂_ne
    obtain ⟨u₂, hu₂⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet2
    obtain ⟨u₁, hu₁⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet1
    refine ⟨autOfGL2 u₂, ?_, autOfGL2 u₁, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_subgroupC2_iff]
      apply (basis F).repr.injective
      ext i
      have hcol := congrFun (congrFun (toMatrixMonoidHom_autOfGL2 u₂) i) 1
      simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_one] at hcol
      rw [hcol, hu₂, gl2ToAutMatrix1_autMatrix1ToGL2]
      fin_cases i <;> simp
    · rw [SetLike.mem_coe, mem_subgroupC1_iff]
      apply (basis F).repr.injective
      ext i
      have hcol := congrFun (congrFun (toMatrixMonoidHom_autOfGL2 u₁) i) 0
      simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_zero] at hcol
      rw [hcol, hu₁, gl2ToAutMatrix1_autMatrix1ToGL2]
      fin_cases i <;> simp
    · apply LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F)
      rw [map_mul, toMatrixMonoidHom_autOfGL2, toMatrixMonoidHom_autOfGL2, hu₂, hu₁,
        gl2ToAutMatrix1_autMatrix1ToGL2, gl2ToAutMatrix1_autMatrix1ToGL2, autMatrix1_mul, hMf]
      congr 1
      · ring
      · ring
      · simp only [κ₂, κ₃]; ring
      · simp only [κ₃, zero_mul, zero_add]
        rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]

/-- Lower-triangular `GL₂(F)` element `![![u, 0], ![c, 1]]` for `u : Fˣ`, `c : F`. -/
def gl2Lower (u : Fˣ) (c : F) : Matrix.GeneralLinearGroup (Fin 2) F where
  val := Matrix.of ![![(u : F), 0], ![c, 1]]
  inv := Matrix.of ![![(↑u⁻¹ : F), 0], ![-c * (↑u⁻¹ : F), 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem gl2Lower_apply (u : Fˣ) (c : F) :
    (gl2Lower u c : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![(u : F), 0], ![c, 1]] := rfl

/-- Upper-triangular `GL₂(F)` element `![![1, c], ![0, u]]` for `c : F`, `u : Fˣ`. -/
def gl2Upper (c : F) (u : Fˣ) : Matrix.GeneralLinearGroup (Fin 2) F where
  val := Matrix.of ![![1, c], ![0, (u : F)]]
  inv := Matrix.of ![![1, -c * (↑u⁻¹ : F)], ![0, (↑u⁻¹ : F)]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem gl2Upper_apply (c : F) (u : Fˣ) :
    (gl2Upper c u : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![1, c], ![0, (u : F)]] := rfl

variable (F) in
/-- Invertible Weyl-reflection matrix `![![0, 1], ![-1, 0]]` in `GL₂(F)`. -/
def gl2Weyl : Matrix.GeneralLinearGroup (Fin 2) F where
  val := Matrix.of ![![0, 1], ![-1, 0]]
  inv := Matrix.of ![![0, -1], ![1, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every lower-triangular `GL₂(F)` element `gl2Lower u c` induces an automorphism in `C₁`. -/
theorem autOfGL2_gl2Lower_mem_C1 (u : Fˣ) (c : F) :
    autOfGL2 (gl2Lower u c) ∈ subgroupC1 F := by
  rw [mem_subgroupC1_iff]
  apply (basis F).repr.injective
  ext i
  have hcol := congrFun (congrFun (toMatrixMonoidHom_autOfGL2 (gl2Lower u c)) i) 0
  simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_zero] at hcol
  rw [hcol]
  fin_cases i <;> simp [gl2ToAutMatrix1]

/-- Every upper-triangular `GL₂(F)` element `gl2Upper c u` induces an automorphism in `C₂`. -/
theorem autOfGL2_gl2Upper_mem_C2 (c : F) (u : Fˣ) :
    autOfGL2 (gl2Upper c u) ∈ subgroupC2 F := by
  rw [mem_subgroupC2_iff]
  apply (basis F).repr.injective
  ext i
  have hcol := congrFun (congrFun (toMatrixMonoidHom_autOfGL2 (gl2Upper c u)) i) 1
  simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_one] at hcol
  rw [hcol]
  fin_cases i <;> simp [gl2ToAutMatrix1]

variable (F) in
/-- Concrete automorphism `autOfGL2 (gl2Weyl F)` of `L₁` lying outside `C₂ * C₁` and `C₁ * C₂`. -/
def autCounterexample :
    LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F) :=
  autOfGL2 (gl2Weyl F)

/-- `autCounterexample F` does not belong to `C₂ * C₁`. -/
theorem autCounterexample_notMem_C2_mul_C1 :
    autCounterexample F ∉
      (subgroupC2 F : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F))) *
        (subgroupC1 F : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F))) := by
  rw [mem_coe_subgroupC2_mul_coe_subgroupC1_iff, Classical.not_not]
  have h22 := congrFun (congrFun (toMatrixMonoidHom_autOfGL2 (gl2Weyl F)) 2) 2
  simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_two, repr_basis_two,
    gl2ToAutMatrix1_apply, gl2Weyl, autMatrix1_two_two, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero] at h22
  simpa [autCounterexample, gl2Weyl] using h22

/-- `autCounterexample F` does not belong to `C₁ * C₂`. -/
theorem autCounterexample_notMem_C1_mul_C2 :
    autCounterexample F ∉
      (subgroupC1 F : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F))) *
        (subgroupC2 F : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F))) := by
  rw [Set.mem_mul]
  rintro ⟨g₁, hg₁, g₂, hg₂, heq⟩
  have hMg₁ := toMatrixMonoidHom_eq_autMatrix1 g₁
  have hMg₂ := toMatrixMonoidHom_eq_autMatrix1 g₂
  rw [mem_subgroupC1_iff.mp hg₁] at hMg₁
  rw [mem_subgroupC2_iff.mp hg₂] at hMg₂
  have hm := congrArg (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F)) heq
  rw [map_mul, hMg₁, hMg₂, autMatrix1_mul] at hm
  have h11 := congrFun (congrFun hm 1) 1
  simp only [autCounterexample, toMatrixMonoidHom_autOfGL2, gl2ToAutMatrix1_apply, gl2Weyl,
    autMatrix1_one_one, Matrix.of_apply, Matrix.cons_val_zero,
    e₁_c₂, e₂_c₂, e₂_c₃, mul_zero, add_zero, mul_one] at h11
  have hdet : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g₁).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) g₁).isUnit
  rw [hMg₁, det_autMatrix1, h11] at hdet
  simp at hdet

/-- Unconditionally, `C₁` and `C₂` generate `Aut F (NonNilpotentLeibnizL1 F)` (`C₁ ⊔ C₂ = ⊤`). -/
theorem subgroupC1_sup_subgroupC2_eq_top :
    subgroupC1 F ⊔ subgroupC2 F = ⊤ := by
  have autOfGL2_mul (u v : Matrix.GeneralLinearGroup (Fin 2) F) :
      autOfGL2 (u * v) = autOfGL2 u * autOfGL2 v :=
    LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by simp [gl2ToAutMatrix1_mul])
  have hweyl_eq : gl2Weyl F = gl2Lower 1 (-1) * gl2Upper 1 1 * gl2Lower 1 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gl2Weyl, gl2Lower, gl2Upper, Matrix.mul_apply, Fin.sum_univ_two]
  have hW : autCounterexample F ∈ subgroupC1 F ⊔ subgroupC2 F := by
    rw [autCounterexample, hweyl_eq, autOfGL2_mul, autOfGL2_mul]
    exact mul_mem
      (mul_mem (Subgroup.mem_sup_left (autOfGL2_gl2Lower_mem_C1 1 (-1)))
        (Subgroup.mem_sup_right (autOfGL2_gl2Upper_mem_C2 1 1)))
      (Subgroup.mem_sup_left (autOfGL2_gl2Lower_mem_C1 1 (-1)))
  rw [eq_top_iff]
  intro f _
  by_cases h3 : (f (e₃ F)).c₃ ≠ 0
  · obtain ⟨g₂, hg₂, g₁, hg₁, rfl⟩ :=
      Set.mem_mul.mp (mem_coe_subgroupC2_mul_coe_subgroupC1_iff.mpr h3)
    exact mul_mem (Subgroup.mem_sup_right hg₂) (Subgroup.mem_sup_left hg₁)
  · rw [ne_eq, not_not] at h3
    have hdet : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) f).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) f).isUnit
    have hMf := toMatrixMonoidHom_eq_autMatrix1 f
    have h13 : 1 + (f (e₁ F)).c₃ = 0 := by
      have h22 := congrFun (congrFun hMf 2) 2
      simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_two, repr_basis_two,
        autMatrix1_two_two] at h22
      exact h22.symm.trans h3
    rw [hMf, det_autMatrix1, h13, mul_zero, zero_sub, isUnit_iff_ne_zero, neg_ne_zero] at hdet
    have h23 : (f (e₂ F)).c₃ ≠ 0 := right_ne_zero_of_mul hdet
    have hfW3 : ((f * autCounterexample F) (e₃ F)).c₃ ≠ 0 := by
      have hm := congrFun (congrFun
        ((map_mul (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F)) f
          (autCounterexample F)).trans (by
          rw [hMf, autCounterexample, toMatrixMonoidHom_autOfGL2])) 2) 2
      simp only [LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply, basis_two, repr_basis_two,
        Matrix.mul_apply, Fin.sum_univ_three, gl2ToAutMatrix1, gl2Weyl,
        autMatrix1_two_zero, autMatrix1_two_one, autMatrix1_two_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hm
      rw [hm]
      simpa [h13] using h23
    obtain ⟨g₂, hg₂, g₁, hg₁, hprod⟩ :=
      Set.mem_mul.mp (mem_coe_subgroupC2_mul_coe_subgroupC1_iff.mpr hfW3)
    have hfW_mem : f * autCounterexample F ∈ subgroupC1 F ⊔ subgroupC2 F := by
      rw [← hprod]
      exact mul_mem (Subgroup.mem_sup_right hg₂) (Subgroup.mem_sup_left hg₁)
    simpa using mul_mem hfW_mem (inv_mem hW)

end StabilizersAndSemidirect

end NonNilpotentLeibnizL1

end Papers.arxiv_2407_14692
