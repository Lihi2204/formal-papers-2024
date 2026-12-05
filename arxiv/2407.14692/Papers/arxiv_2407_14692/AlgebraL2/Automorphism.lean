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

public import Papers.arxiv_2407_14692.AlgebraL2.Basic
public import Mathlib.GroupTheory.Complement

/-!
# The Automorphism Group of `L₂(μ)`

This module formalizes Section 3, Theorem 3.1 of Leonid A. Kurdachenko, Oleksandr O. Pypka, and
Igor Ya. Subbotin, *Some three-dimensional non-nilpotent Leibniz algebras: automorphism groups*
(`arXiv:2407.14692v1`, <https://arxiv.org/abs/2407.14692>).

Over any field `F` with `μ ≠ 0`, the canonical matrix representation `Ξ : Aut(L₂(μ)) → GL₃(F)` in
the basis `(e₁, e₂, e₃)` identifies `Aut(L₂(μ))` with the subgroup of matrices of the form
`autMatrix β₁ β₂` (`β₁ ∈ Fˣ`, `β₂ ∈ F`). Moreover, `Aut(L₂(μ))` is abelian and decomposes as
the internal direct product `C × A` of `C = C_G(F · e₃) ≃* Multiplicative F` and `A ≃* Fˣ`.

## Main declarations

- `NonNilpotentLeibnizL2.autMatrix`, `NonNilpotentLeibnizL2.autGL`,
  `NonNilpotentLeibnizL2.autOfUnits`, `NonNilpotentLeibnizL2.matrixSubgroup`,
  `NonNilpotentLeibnizL2.range_toGLMonoidHom_eq_matrixSubgroup`,
  `NonNilpotentLeibnizL2.autMulEquivMatrixSubgroup`,
  `NonNilpotentLeibnizL2.mem_range_toMatrixMonoidHom_iff_autMatrix`: matrix group `Ξ(G) ≤ GL₃(F)`
  and group isomorphism `Aut(L₂(μ)) ≃* matrixSubgroup F` for `μ ≠ 0`.
- `NonNilpotentLeibnizL2.aut_mul_comm`, `NonNilpotentLeibnizL2.autCommGroup`: commutativity of
  `Aut(L₂(μ))` for `μ ≠ 0`.
- `NonNilpotentLeibnizL2.map_span_e₃`, `NonNilpotentLeibnizL2.centralizerC`,
  `NonNilpotentLeibnizL2.multiplicativeMulEquivCentralizerC`,
  `NonNilpotentLeibnizL2.subgroupA`, `NonNilpotentLeibnizL2.unitsMulEquivSubgroupA`,
  `NonNilpotentLeibnizL2.centralizerProdSubgroupAMulEquiv`,
  `NonNilpotentLeibnizL2.multiplicativeProdUnitsMulEquivAut`,
  `NonNilpotentLeibnizL2.automorphism_group_structure`: `G`-invariance of `F · e₃`, structure of
  `C ≃* Multiplicative F` and `A ≃* Fˣ`, and direct-product decomposition `G = C × A` (Section 3,
  Theorem 3.1).

## Source correspondence

- `main.tex`, Section 3, Theorem 3.1 (lines 404–607):
  `NonNilpotentLeibnizL2.autMatrix`, `NonNilpotentLeibnizL2.matrixSubgroup`,
  `NonNilpotentLeibnizL2.range_toGLMonoidHom_eq_matrixSubgroup`,
  `NonNilpotentLeibnizL2.autMulEquivMatrixSubgroup`, `NonNilpotentLeibnizL2.aut_mul_comm`,
  `NonNilpotentLeibnizL2.autCommGroup`, `NonNilpotentLeibnizL2.map_span_e₃`,
  `NonNilpotentLeibnizL2.centralizerC`,
  `NonNilpotentLeibnizL2.multiplicativeMulEquivCentralizerC`,
  `NonNilpotentLeibnizL2.subgroupA`, `NonNilpotentLeibnizL2.unitsMulEquivSubgroupA`,
  `NonNilpotentLeibnizL2.centralizerProdSubgroupAMulEquiv`,
  `NonNilpotentLeibnizL2.multiplicativeProdUnitsMulEquivAut`,
  `NonNilpotentLeibnizL2.automorphism_group_structure`.

## Formalization Notes

None (Theorem 3.1 holds verbatim; see `Papers/arxiv_2407_14692/AlgebraL2/Basic.lean` and
`README.md#formalization-notes` regarding `ζ^right(L₂)` in `main.tex` line 401).
-/

@[expose] public section

namespace Papers.arxiv_2407_14692

open scoped Pointwise

universe u

namespace NonNilpotentLeibnizL2

/-! ### Automorphism matrices, explicit automorphisms, and matrix group -/

section AutomorphismMatrices

variable {R : Type u} [CommRing R]

/-- The `3 × 3` matrix `Matrix.of ![![1, 0, 0], ![0, β₁, 0], ![β₁ - 1, β₂, β₁]]` representing an
automorphism of `L₂(μ)` in the canonical basis `(e₁, e₂, e₃)`. -/
def autMatrix (β₁ β₂ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, 0, 0], ![0, β₁, 0], ![β₁ - 1, β₂, β₁]]

/-- Definitional formula for `autMatrix β₁ β₂`. -/
theorem autMatrix_def (β₁ β₂ : R) :
    autMatrix β₁ β₂ = Matrix.of ![![1, 0, 0], ![0, β₁, 0], ![β₁ - 1, β₂, β₁]] := rfl

@[simp, grind =] theorem autMatrix_zero_zero (β₁ β₂ : R) : autMatrix β₁ β₂ 0 0 = 1 := rfl
@[simp, grind =] theorem autMatrix_zero_one (β₁ β₂ : R) : autMatrix β₁ β₂ 0 1 = 0 := rfl
@[simp, grind =] theorem autMatrix_zero_two (β₁ β₂ : R) : autMatrix β₁ β₂ 0 2 = 0 := rfl
@[simp, grind =] theorem autMatrix_one_zero (β₁ β₂ : R) : autMatrix β₁ β₂ 1 0 = 0 := rfl
@[simp, grind =] theorem autMatrix_one_one (β₁ β₂ : R) : autMatrix β₁ β₂ 1 1 = β₁ := rfl
@[simp, grind =] theorem autMatrix_one_two (β₁ β₂ : R) : autMatrix β₁ β₂ 1 2 = 0 := rfl
@[simp, grind =] theorem autMatrix_two_zero (β₁ β₂ : R) : autMatrix β₁ β₂ 2 0 = β₁ - 1 := rfl
@[simp, grind =] theorem autMatrix_two_one (β₁ β₂ : R) : autMatrix β₁ β₂ 2 1 = β₂ := rfl
@[simp, grind =] theorem autMatrix_two_two (β₁ β₂ : R) : autMatrix β₁ β₂ 2 2 = β₁ := rfl

/-- At `(1, 0)`, `autMatrix` equals the `3 × 3` identity matrix. -/
@[simp]
theorem autMatrix_one_zero_eq_one : autMatrix (1 : R) 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplication law
`autMatrix β₁ β₂ * autMatrix σ₁ σ₂ = autMatrix (β₁ * σ₁) (β₂ * σ₁ + β₁ * σ₂)`. -/
theorem autMatrix_mul (β₁ β₂ σ₁ σ₂ : R) :
    autMatrix β₁ β₂ * autMatrix σ₁ σ₂ = autMatrix (β₁ * σ₁) (β₂ * σ₁ + β₁ * σ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Any two matrices of the form `autMatrix` over a commutative ring commute. -/
theorem autMatrix_mul_comm (β₁ β₂ σ₁ σ₂ : R) :
    autMatrix β₁ β₂ * autMatrix σ₁ σ₂ = autMatrix σ₁ σ₂ * autMatrix β₁ β₂ := by
  rw [autMatrix_mul, autMatrix_mul]
  congr 1 <;> ring

/-- The determinant of `autMatrix β₁ β₂` equals `β₁ ^ 2`. -/
@[simp]
theorem det_autMatrix (β₁ β₂ : R) : (autMatrix β₁ β₂).det = β₁ ^ 2 := by
  rw [Matrix.det_fin_three]; simp; ring

/-- Bundled invertible `GL₃(R)` element associated to `u : Rˣ` and `β₂ : R`. -/
def autGL (u : Rˣ) (β₂ : R) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := autMatrix (u : R) β₂
  inv := autMatrix (↑u⁻¹ : R) (-((↑u⁻¹ : R) ^ 2 * β₂))
  val_inv := by
    have hu : (u : R) * (↑u⁻¹ : R) = 1 := u.val_inv
    rw [autMatrix_mul, hu]
    have h0 : β₂ * (↑u⁻¹ : R) + (u : R) * -((↑u⁻¹ : R) ^ 2 * β₂) = 0 := by
      calc β₂ * (↑u⁻¹ : R) + (u : R) * -((↑u⁻¹ : R) ^ 2 * β₂)
          = β₂ * (↑u⁻¹ : R) - ((u : R) * (↑u⁻¹ : R)) * (↑u⁻¹ : R) * β₂ := by ring
        _ = 0 := by rw [hu]; ring
    rw [h0, autMatrix_one_zero_eq_one]
  inv_val := by
    have hu : (↑u⁻¹ : R) * (u : R) = 1 := u.inv_val
    rw [autMatrix_mul, hu]
    have h0 : -((↑u⁻¹ : R) ^ 2 * β₂) * (u : R) + (↑u⁻¹ : R) * β₂ = 0 := by
      calc -((↑u⁻¹ : R) ^ 2 * β₂) * (u : R) + (↑u⁻¹ : R) * β₂
          = -((↑u⁻¹ : R) * ((↑u⁻¹ : R) * (u : R)) * β₂) + (↑u⁻¹ : R) * β₂ := by ring
        _ = 0 := by rw [hu]; ring
    rw [h0, autMatrix_one_zero_eq_one]

@[simp] theorem coe_autGL (u : Rˣ) (β₂ : R) :
    ((autGL u β₂ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      autMatrix (u : R) β₂ := rfl

@[simp] theorem autGL_inv (u : Rˣ) (β₂ : R) :
    (autGL u β₂)⁻¹ = autGL u⁻¹ (-((↑u⁻¹ : R) ^ 2 * β₂)) := by ext i j; rfl

/-- Explicit left Leibniz algebra automorphism of `NonNilpotentLeibnizL2 R μ` associated to
`u : Rˣ` and `β₂ : R`, acting by `(c₁, c₂, c₃) ↦ (c₁, u c₂, (u - 1) c₁ + β₂ c₂ + u c₃)`. -/
def autOfUnits {μ : R} (u : Rˣ) (β₂ : R) :
    LeftLeibnizAlgebra.Aut R (NonNilpotentLeibnizL2 R μ) where
  toLinearEquiv :=
    { toFun := fun x ↦
        ⟨x.c₁, (u : R) * x.c₂, ((u : R) - 1) * x.c₁ + β₂ * x.c₂ + (u : R) * x.c₃⟩
      invFun := fun y ↦
        ⟨y.c₁, (↑u⁻¹ : R) * y.c₂,
          ((↑u⁻¹ : R) - 1) * y.c₁ - (↑u⁻¹ : R) ^ 2 * β₂ * y.c₂ + (↑u⁻¹ : R) * y.c₃⟩
      left_inv := fun x ↦ by
        have hu : (↑u⁻¹ : R) * (u : R) = 1 := u.inv_val
        ext
        · rfl
        · change (↑u⁻¹ : R) * ((u : R) * x.c₂) = x.c₂
          rw [← mul_assoc, hu, one_mul]
        · change ((↑u⁻¹ : R) - 1) * x.c₁ - (↑u⁻¹ : R) ^ 2 * β₂ * ((u : R) * x.c₂) +
              (↑u⁻¹ : R) * (((u : R) - 1) * x.c₁ + β₂ * x.c₂ + (u : R) * x.c₃) = x.c₃
          calc
            ((↑u⁻¹ : R) - 1) * x.c₁ - (↑u⁻¹ : R) ^ 2 * β₂ * ((u : R) * x.c₂) +
                (↑u⁻¹ : R) * (((u : R) - 1) * x.c₁ + β₂ * x.c₂ + (u : R) * x.c₃)
              = (((↑u⁻¹ : R) * (u : R)) - 1) * x.c₁ +
                  (1 - (↑u⁻¹ : R) * (u : R)) * (↑u⁻¹ : R) * β₂ * x.c₂ +
                  ((↑u⁻¹ : R) * (u : R)) * x.c₃ := by ring
            _ = x.c₃ := by rw [hu]; ring
      right_inv := fun y ↦ by
        have hu : (u : R) * (↑u⁻¹ : R) = 1 := u.val_inv
        ext
        · rfl
        · change (u : R) * ((↑u⁻¹ : R) * y.c₂) = y.c₂
          rw [← mul_assoc, hu, one_mul]
        · change ((u : R) - 1) * y.c₁ + β₂ * ((↑u⁻¹ : R) * y.c₂) +
              (u : R) * (((↑u⁻¹ : R) - 1) * y.c₁ - (↑u⁻¹ : R) ^ 2 * β₂ * y.c₂ +
                (↑u⁻¹ : R) * y.c₃) = y.c₃
          calc
            ((u : R) - 1) * y.c₁ + β₂ * ((↑u⁻¹ : R) * y.c₂) +
                (u : R) * (((↑u⁻¹ : R) - 1) * y.c₁ - (↑u⁻¹ : R) ^ 2 * β₂ * y.c₂ +
                  (↑u⁻¹ : R) * y.c₃)
              = (((u : R) * (↑u⁻¹ : R)) - 1) * y.c₁ +
                  (1 - (u : R) * (↑u⁻¹ : R)) * (↑u⁻¹ : R) * β₂ * y.c₂ +
                  ((u : R) * (↑u⁻¹ : R)) * y.c₃ := by ring
            _ = y.c₃ := by rw [hu]; ring
      map_add' := fun x y ↦ by ext <;> simp <;> ring
      map_smul' := fun r x ↦ by ext <;> simp <;> ring }
  map_lie' x y := by ext <;> simp <;> ring

/-- Definitional formula for `autOfUnits u β₂ x`. -/
theorem autOfUnits_def {μ : R} (u : Rˣ) (β₂ : R) (x : NonNilpotentLeibnizL2 R μ) :
    autOfUnits u β₂ x =
      ⟨x.c₁, (u : R) * x.c₂, ((u : R) - 1) * x.c₁ + β₂ * x.c₂ + (u : R) * x.c₃⟩ := rfl

@[simp, grind =] theorem autOfUnits_c₁ {μ : R} (u : Rˣ) (β₂ : R)
    (x : NonNilpotentLeibnizL2 R μ) : (autOfUnits u β₂ x).c₁ = x.c₁ := rfl
@[simp, grind =] theorem autOfUnits_c₂ {μ : R} (u : Rˣ) (β₂ : R)
    (x : NonNilpotentLeibnizL2 R μ) : (autOfUnits u β₂ x).c₂ = (u : R) * x.c₂ := rfl
@[simp, grind =] theorem autOfUnits_c₃ {μ : R} (u : Rˣ) (β₂ : R)
    (x : NonNilpotentLeibnizL2 R μ) :
    (autOfUnits u β₂ x).c₃ = ((u : R) - 1) * x.c₁ + β₂ * x.c₂ + (u : R) * x.c₃ := rfl

/-- Composition formula for `autOfUnits`. -/
theorem autOfUnits_mul {μ : R} (u v : Rˣ) (β₂ σ₂ : R) :
    autOfUnits (μ := μ) u β₂ * autOfUnits v σ₂ =
      autOfUnits (u * v) (β₂ * (v : R) + (u : R) * σ₂) := by
  ext x <;> simp [mul_apply_eq_comp] <;> ring

/-- At `(1, 0)`, `autOfUnits` is the identity automorphism. -/
@[simp]
theorem autOfUnits_one_zero {μ : R} : autOfUnits (μ := μ) (1 : Rˣ) (0 : R) = 1 := by
  ext x <;> simp

/-- The matrix of `autOfUnits u β₂` in `basis R μ` equals `autMatrix (u : R) β₂`. -/
@[simp]
theorem toMatrixMonoidHom_autOfUnits {μ : R} (u : Rˣ) (β₂ : R) :
    LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis R μ) (autOfUnits u β₂) =
      autMatrix (u : R) β₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `GL₃(R)` image of `autOfUnits u β₂` in `basis R μ` equals `autGL u β₂`. -/
@[simp]
theorem toGLMonoidHom_autOfUnits {μ : R} (u : Rˣ) (β₂ : R) :
    LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis R μ) (autOfUnits u β₂) = autGL u β₂ :=
  Units.ext (toMatrixMonoidHom_autOfUnits u β₂)

end AutomorphismMatrices

/-! ### Automorphism group of `L₂(μ)` over a field for `μ ≠ 0` -/

section AutomorphismGroupField

private lemma ne_zero_of_eq_autMatrix {F : Type u} [Field F]
    {M : Matrix.GeneralLinearGroup (Fin 3) F} {β₁ β₂ : F}
    (hM : (M : Matrix (Fin 3) (Fin 3) F) = autMatrix β₁ β₂) : β₁ ≠ 0 := by
  have hdet : IsUnit (autMatrix β₁ β₂).det := by
    rw [← hM]; exact (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
  rw [det_autMatrix, isUnit_iff_ne_zero] at hdet
  exact fun h0 ↦ hdet (by rw [h0, zero_pow two_ne_zero])

/-- The subgroup of `GL₃(F)` consisting of invertible matrices of the form `autMatrix β₁ β₂`
(`β₁, β₂ ∈ F`). -/
def matrixSubgroup (F : Type u) [Field F] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {M | ∃ β₁ β₂ : F, (M : Matrix (Fin 3) (Fin 3) F) = autMatrix β₁ β₂}
  one_mem' := ⟨1, 0, autMatrix_one_zero_eq_one.symm⟩
  mul_mem' := by
    rintro M N ⟨β₁, β₂, hM⟩ ⟨σ₁, σ₂, hN⟩
    exact ⟨β₁ * σ₁, β₂ * σ₁ + β₁ * σ₂, by rw [Units.val_mul, hM, hN, autMatrix_mul]⟩
  inv_mem' := by
    rintro M ⟨β₁, β₂, hM⟩
    let u : Fˣ := Units.mk0 β₁ (ne_zero_of_eq_autMatrix hM)
    have hMeq : M = autGL u β₂ := Units.ext hM
    exact ⟨↑u⁻¹, -((↑u⁻¹ : F) ^ 2 * β₂), by rw [hMeq, autGL_inv]; rfl⟩

/-- Definitional carrier formula for `matrixSubgroup F`. -/
theorem matrixSubgroup_def (F : Type u) [Field F] :
    (matrixSubgroup F : Set (Matrix.GeneralLinearGroup (Fin 3) F)) =
      {M : Matrix.GeneralLinearGroup (Fin 3) F |
        ∃ β₁ β₂ : F, (M : Matrix (Fin 3) (Fin 3) F) = autMatrix β₁ β₂} := rfl

@[simp, grind =] theorem mem_matrixSubgroup_iff {F : Type u} [Field F]
    {M : Matrix.GeneralLinearGroup (Fin 3) F} :
    M ∈ matrixSubgroup F ↔
      ∃ β₁ β₂ : F, (M : Matrix (Fin 3) (Fin 3) F) = autMatrix β₁ β₂ := Iff.rfl

private lemma mem_matrixSubgroup_iff_autGL {F : Type u} [Field F]
    {M : Matrix.GeneralLinearGroup (Fin 3) F} :
    M ∈ matrixSubgroup F ↔ ∃ (u : Fˣ) (β₂ : F), M = autGL u β₂ :=
  ⟨fun ⟨β₁, β₂, hM⟩ ↦ ⟨Units.mk0 β₁ (ne_zero_of_eq_autMatrix hM), β₂, Units.ext hM⟩,
   fun ⟨u, β₂, hM⟩ ↦ ⟨u, β₂, hM ▸ rfl⟩⟩

section NonzeroParam

variable {F : Type u} [Field F] {μ : F}

/-- Every automorphism `f` of `NonNilpotentLeibnizL2 F μ` with `μ ≠ 0` has matrix
`autMatrix (f (e₂ F μ)).c₂ (f (e₂ F μ)).c₃` with `(f (e₂ F μ)).c₂ ≠ 0` in `basis F μ`. -/
private lemma toMatrixMonoidHom_eq_autMatrix_of_ne_zero (hμ : μ ≠ 0)
    (f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) :
    (f (e₂ F μ)).c₂ ≠ 0 ∧
      LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F μ) f =
        autMatrix (f (e₂ F μ)).c₂ (f (e₂ F μ)).c₃ := by
  set a := f (e₁ F μ)
  set b := f (e₂ F μ)
  set c := f (e₃ F μ)
  have he₁₁ : c = ⁅a, a⁆ := by simpa [a, c] using f.map_lie (e₁ F μ) (e₁ F μ)
  have he₁₃ : c = ⁅a, c⁆ := by simpa [a, c] using f.map_lie (e₁ F μ) (e₃ F μ)
  have he₁₂ : b + μ • c = ⁅a, b⁆ := by simpa [a, b, c] using f.map_lie (e₁ F μ) (e₂ F μ)
  have hc₁ : c.c₁ = 0 := by simpa using congrArg c₁ he₁₁
  have hb₁ : b.c₁ = 0 := by simpa [hc₁] using congrArg c₁ he₁₂
  have eq1 : c.c₂ = a.c₁ * a.c₂ := by simpa using congrArg c₂ he₁₁
  have eq2 : c.c₃ = a.c₁ * (a.c₁ + μ * a.c₂ + a.c₃) := by simpa using congrArg c₃ he₁₁
  have eq3 : c.c₂ = a.c₁ * c.c₂ := by simpa using congrArg c₂ he₁₃
  have eq5 : b.c₂ + μ * c.c₂ = a.c₁ * b.c₂ := by simpa using congrArg c₂ he₁₂
  have eq6 : b.c₃ + μ * c.c₃ = a.c₁ * (μ * b.c₂ + b.c₃) := by
    simpa [hb₁] using congrArg c₃ he₁₂
  have hdet_unit : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F μ) f).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ) f).isUnit
  have hdet_val : (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F μ) f).det =
      a.c₁ * (b.c₂ * c.c₃ - b.c₃ * c.c₂) := by
    rw [Matrix.det_fin_three]; simp [a, b, c, hb₁, hc₁]; ring
  rw [hdet_val, isUnit_iff_ne_zero] at hdet_unit
  have hsub_ne : b.c₂ * c.c₃ - b.c₃ * c.c₂ ≠ 0 := right_ne_zero_of_mul hdet_unit
  have hb₂ : b.c₂ ≠ 0 := by
    intro hb₂0
    have hμc : μ * c.c₂ = 0 := by simpa [hb₂0] using eq5
    have hc₂0 : c.c₂ = 0 := (mul_eq_zero.mp hμc).resolve_left hμ
    exact hsub_ne (by simp [hb₂0, hc₂0])
  have ha₁ : a.c₁ = 1 := by
    by_cases hc₂0 : c.c₂ = 0
    · apply mul_right_cancel₀ hb₂; simpa [hc₂0] using eq5.symm
    · apply mul_right_cancel₀ hc₂0; simpa using eq3.symm
  rw [ha₁, one_mul] at eq1 eq2 eq5 eq6
  have hc₂ : c.c₂ = 0 := (mul_eq_zero.mp (by simpa using eq5)).resolve_left hμ
  have ha₂ : a.c₂ = 0 := by rw [hc₂] at eq1; exact eq1.symm
  have hc₃_eq : c.c₃ = b.c₂ :=
    mul_left_cancel₀ hμ (add_left_cancel (eq6.trans (add_comm _ _)))
  have ha₃ : a.c₃ = b.c₂ - 1 := by
    rw [ha₂, mul_zero, add_zero, hc₃_eq] at eq2
    rw [eq2]; ring
  refine ⟨hb₂, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c, ha₁, ha₂, ha₃, hb₁, hc₁, hc₂, hc₃_eq]

/-- When `μ ≠ 0`, the image of `LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)` under the
canonical representation `toGLMonoidHom (basis F μ)` equals `matrixSubgroup F`. -/
theorem range_toGLMonoidHom_eq_matrixSubgroup (hμ : μ ≠ 0) :
    (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ)).range = matrixSubgroup F := by
  ext M
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(f (e₂ F μ)).c₂, (f (e₂ F μ)).c₃,
      (toMatrixMonoidHom_eq_autMatrix_of_ne_zero hμ f).2⟩
  · intro hM
    obtain ⟨u, β₂, rfl⟩ := mem_matrixSubgroup_iff_autGL.mp hM
    exact ⟨autOfUnits u β₂, toGLMonoidHom_autOfUnits u β₂⟩

/-- Canonical group isomorphism `Aut F (NonNilpotentLeibnizL2 F μ) ≃* matrixSubgroup F` for
`μ ≠ 0`. -/
noncomputable def autMulEquivMatrixSubgroup (hμ : μ ≠ 0) :
    LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ) ≃* matrixSubgroup F :=
  (LeftLeibnizAlgebra.Aut.mulEquivRangeGL (basis F μ)).trans
    (MulEquiv.subgroupCongr (range_toGLMonoidHom_eq_matrixSubgroup hμ))

@[simp]
theorem coe_autMulEquivMatrixSubgroup_apply (hμ : μ ≠ 0)
    (f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) :
    (autMulEquivMatrixSubgroup hμ f : Matrix.GeneralLinearGroup (Fin 3) F) =
      LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ) f := rfl

@[simp]
theorem autMulEquivMatrixSubgroup_symm_apply (hμ : μ ≠ 0) (M : matrixSubgroup F)
    (x : NonNilpotentLeibnizL2 F μ) :
    (autMulEquivMatrixSubgroup hμ).symm M x =
      Matrix.toLin (basis F μ) (basis F μ) (M.1 : Matrix (Fin 3) (Fin 3) F) x := rfl

/-- Explicit `3 × 3` matrix characterization of `Set.range (toMatrixMonoidHom (basis F μ))` when
`μ ≠ 0`: a matrix represents an automorphism of `L₂(μ)` if and only if it equals `autMatrix β₁ β₂`
with `β₁ ≠ 0`. -/
theorem mem_range_toMatrixMonoidHom_iff_autMatrix (hμ : μ ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) F} :
    M ∈ Set.range (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F μ)) ↔
      ∃ β₁ β₂ : F, β₁ ≠ 0 ∧ M = autMatrix β₁ β₂ := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨hb₂, hM⟩ := toMatrixMonoidHom_eq_autMatrix_of_ne_zero hμ f
    exact ⟨(f (e₂ F μ)).c₂, (f (e₂ F μ)).c₃, hb₂, hM⟩
  · rintro ⟨β₁, β₂, hβ₁, rfl⟩
    exact ⟨autOfUnits (Units.mk0 β₁ hβ₁) β₂, toMatrixMonoidHom_autOfUnits _ β₂⟩

/-- Every automorphism `f` of `NonNilpotentLeibnizL2 F μ` (`μ ≠ 0`) equals `autOfUnits u β₂` for
some `u : Fˣ` and `β₂ : F`. -/
theorem exists_eq_autOfUnits (hμ : μ ≠ 0)
    (f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) :
    ∃ (u : Fˣ) (β₂ : F), f = autOfUnits u β₂ := by
  obtain ⟨hb₂, hM⟩ := toMatrixMonoidHom_eq_autMatrix_of_ne_zero hμ f
  refine ⟨Units.mk0 (f (e₂ F μ)).c₂ hb₂, (f (e₂ F μ)).c₃,
    LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F μ) ?_⟩
  rw [hM, toMatrixMonoidHom_autOfUnits]
  rfl

/-- For `μ ≠ 0`, any two automorphisms of `NonNilpotentLeibnizL2 F μ` commute. -/
theorem aut_mul_comm (hμ : μ ≠ 0)
    (f g : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) :
    f * g = g * f := by
  apply LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F μ)
  rw [map_mul, map_mul]
  obtain ⟨_, hMf⟩ := toMatrixMonoidHom_eq_autMatrix_of_ne_zero hμ f
  obtain ⟨_, hMg⟩ := toMatrixMonoidHom_eq_autMatrix_of_ne_zero hμ g
  rw [hMf, hMg, autMatrix_mul_comm]

/-- Commutative group structure on `LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)` when
`μ ≠ 0`. -/
@[instance_reducible]
def autCommGroup (hμ : μ ≠ 0) :
    CommGroup (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) :=
  { LeibnizEquiv.instGroup with mul_comm := aut_mul_comm hμ }

/-! ### `G`-invariance of `F · e₃`, subgroups `C` and `A`, and direct product `G = C × A` -/

/-- When `μ ≠ 0`, the one-dimensional subspace `Submodule.span F {e₃ F μ}` is invariant under every
automorphism `f` of `NonNilpotentLeibnizL2 F μ`. -/
theorem map_span_e₃ (hμ : μ ≠ 0)
    (f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) :
    (Submodule.span F ({e₃ F μ} : Set (NonNilpotentLeibnizL2 F μ))).map
        f.toLinearEquiv.toLinearMap =
      Submodule.span F ({e₃ F μ} : Set (NonNilpotentLeibnizL2 F μ)) := by
  obtain ⟨u, β₂, rfl⟩ := exists_eq_autOfUnits hμ f
  have he₃_img : autOfUnits u β₂ (e₃ F μ) = (u : F) • e₃ F μ := by ext <;> simp
  rw [Submodule.map_span, Set.image_singleton]
  change Submodule.span F ({autOfUnits u β₂ (e₃ F μ)} : Set (NonNilpotentLeibnizL2 F μ)) = _
  rw [he₃_img, Submodule.span_singleton_smul_eq u.isUnit]

end NonzeroParam

section SubgroupsCA

/-- The centralizer subgroup `C = C_G(F · e₃)` in `Aut F (NonNilpotentLeibnizL2 F μ)` fixing the
one-dimensional subspace `F · e₃` pointwise. -/
def centralizerC (F : Type u) [Field F] (μ : F) :
    Subgroup (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) :=
  LeftLeibnizAlgebra.Aut.fixingSubgroup F (NonNilpotentLeibnizL2 F μ)
    (Submodule.span F ({e₃ F μ} : Set (NonNilpotentLeibnizL2 F μ)) :
      Set (NonNilpotentLeibnizL2 F μ))

/-- Definitional formula for `centralizerC F μ`. -/
theorem centralizerC_def (F : Type u) [Field F] (μ : F) :
    centralizerC F μ =
      LeftLeibnizAlgebra.Aut.fixingSubgroup F (NonNilpotentLeibnizL2 F μ)
        (Submodule.span F ({e₃ F μ} : Set (NonNilpotentLeibnizL2 F μ)) :
          Set (NonNilpotentLeibnizL2 F μ)) := rfl

/-- `centralizerC F μ` agrees with the elementwise stabilizer of `e₃ F μ`. -/
theorem centralizerC_eq_stabilizer (F : Type u) [Field F] (μ : F) :
    centralizerC F μ =
      LeftLeibnizAlgebra.Aut.stabilizer F (NonNilpotentLeibnizL2 F μ) (e₃ F μ) :=
  LeftLeibnizAlgebra.Aut.fixingSubgroup_span_singleton (e₃ F μ)

@[simp, grind =] theorem mem_centralizerC_iff {F : Type u} [Field F] {μ : F}
    {f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)} :
    f ∈ centralizerC F μ ↔ f (e₃ F μ) = e₃ F μ := by
  rw [centralizerC_eq_stabilizer, LeftLeibnizAlgebra.Aut.mem_stabilizer_iff]

/-- For every `σ : F`, `autOfUnits 1 σ` belongs to `centralizerC F μ`. -/
theorem autOfUnits_one_mem_centralizerC {F : Type u} [Field F] {μ : F} (σ : F) :
    autOfUnits (μ := μ) (1 : Fˣ) σ ∈ centralizerC F μ := by
  rw [mem_centralizerC_iff]; ext <;> simp

/-- Matrix characterization of `Ξ(C)` in `GL₃(F)` when `μ ≠ 0`. -/
theorem mem_map_toGLMonoidHom_centralizerC_iff {F : Type u} [Field F] {μ : F} (hμ : μ ≠ 0)
    {M : Matrix.GeneralLinearGroup (Fin 3) F} :
    M ∈ (centralizerC F μ).map (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ)) ↔
      ∃ σ : F, (M : Matrix (Fin 3) (Fin 3) F) =
        Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, σ, 1]] := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨f, hfC, rfl⟩
    obtain ⟨u, σ, rfl⟩ := exists_eq_autOfUnits hμ f
    rw [mem_centralizerC_iff] at hfC
    have hu1 : (u : F) = 1 := by simpa using congrArg c₃ hfC
    refine ⟨σ, ?_⟩
    rw [LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, toMatrixMonoidHom_autOfUnits]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hu1]
  · rintro ⟨σ, hM⟩
    refine ⟨autOfUnits 1 σ, autOfUnits_one_mem_centralizerC σ, Units.ext ?_⟩
    rw [LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, toMatrixMonoidHom_autOfUnits, hM]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Group isomorphism `Multiplicative F ≃* centralizerC F μ` between the additive group of `F` and
`C = C_G(F · e₃)` when `μ ≠ 0`. -/
def multiplicativeMulEquivCentralizerC {F : Type u} [Field F] {μ : F} (hμ : μ ≠ 0) :
    Multiplicative F ≃* centralizerC F μ where
  toFun x := ⟨autOfUnits 1 (Multiplicative.toAdd x), autOfUnits_one_mem_centralizerC _⟩
  invFun f := Multiplicative.ofAdd (f.1 (e₂ F μ)).c₃
  left_inv x := by simp
  right_inv f := Subtype.ext <| by
    obtain ⟨u, σ, hfu⟩ := exists_eq_autOfUnits hμ f.1
    have hfC : f.1 (e₃ F μ) = e₃ F μ := mem_centralizerC_iff.mp f.2
    change autOfUnits 1 (f.1 (e₂ F μ)).c₃ = f.1
    rw [hfu] at hfC ⊢
    have hu : u = 1 := Units.ext (by simpa using congrArg c₃ hfC)
    subst hu
    simp
  map_mul' x y := Subtype.ext <| by
    change autOfUnits 1 (Multiplicative.toAdd (x * y)) =
      autOfUnits 1 (Multiplicative.toAdd x) * autOfUnits 1 (Multiplicative.toAdd y)
    rw [toAdd_mul, autOfUnits_mul]
    congr 1 <;> simp

@[simp]
theorem coe_multiplicativeMulEquivCentralizerC_apply {F : Type u} [Field F] {μ : F}
    (hμ : μ ≠ 0) (x : Multiplicative F) :
    (multiplicativeMulEquivCentralizerC hμ x :
      LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) =
      autOfUnits 1 (Multiplicative.toAdd x) := rfl

@[simp]
theorem multiplicativeMulEquivCentralizerC_symm_apply {F : Type u} [Field F] {μ : F}
    (hμ : μ ≠ 0) (f : centralizerC F μ) :
    Multiplicative.toAdd ((multiplicativeMulEquivCentralizerC hμ).symm f) =
      (f.1 (e₂ F μ)).c₃ := rfl

/-- Auxiliary subgroup of `GL₃(F)` consisting of invertible matrices of the form
`Matrix.of ![![1, 0, 0], ![0, β, 0], ![β - 1, 0, β]]` (`β ∈ F`). -/
def matrixSubgroupA (F : Type u) [Field F] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {M | ∃ β : F, (M : Matrix (Fin 3) (Fin 3) F) =
    Matrix.of ![![1, 0, 0], ![0, β, 0], ![β - 1, 0, β]]}
  one_mem' := ⟨1, autMatrix_one_zero_eq_one.symm⟩
  mul_mem' := by
    rintro M N ⟨β, hM⟩ ⟨σ, hN⟩
    refine ⟨β * σ, ?_⟩
    change (M : Matrix (Fin 3) (Fin 3) F) * (N : Matrix (Fin 3) (Fin 3) F) = autMatrix (β * σ) 0
    rw [hM, hN, ← autMatrix_def β 0, ← autMatrix_def σ 0, autMatrix_mul]
    simp
  inv_mem' := by
    rintro M ⟨β, hM⟩
    have hM' : (M : Matrix (Fin 3) (Fin 3) F) = autMatrix β 0 := hM
    let u : Fˣ := Units.mk0 β (ne_zero_of_eq_autMatrix hM')
    have hMeq : M = autGL u 0 := Units.ext hM'
    exact ⟨↑u⁻¹, by rw [hMeq, autGL_inv]; simp [autMatrix_def]⟩

/-- The subgroup `A ≤ Aut F (NonNilpotentLeibnizL2 F μ)` defined as the preimage under
`toGLMonoidHom (basis F μ)` of the matrices
`Matrix.of ![![1, 0, 0], ![0, β, 0], ![β - 1, 0, β]]`. -/
noncomputable def subgroupA (F : Type u) [Field F] (μ : F) :
    Subgroup (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) :=
  (matrixSubgroupA F).comap (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ))

/-- Definitional formula for `subgroupA F μ`. -/
theorem subgroupA_def (F : Type u) [Field F] (μ : F) :
    subgroupA F μ =
      (matrixSubgroupA F).comap (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ)) := rfl

@[simp, grind =] theorem mem_subgroupA_iff {F : Type u} [Field F] {μ : F}
    {f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)} :
    f ∈ subgroupA F μ ↔
      ∃ β : F, LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F μ) f =
        Matrix.of ![![1, 0, 0], ![0, β, 0], ![β - 1, 0, β]] := Iff.rfl

/-- For every `u : Fˣ`, `autOfUnits u 0` belongs to `subgroupA F μ`. -/
theorem autOfUnits_zero_mem_subgroupA {F : Type u} [Field F] {μ : F} (u : Fˣ) :
    autOfUnits (μ := μ) u 0 ∈ subgroupA F μ :=
  ⟨u, toMatrixMonoidHom_autOfUnits u 0⟩

private lemma exists_eq_autOfUnits_of_mem_subgroupA {F : Type u} [Field F] {μ : F}
    {f : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)} (hf : f ∈ subgroupA F μ) :
    ∃ u : Fˣ, f = autOfUnits u 0 := by
  obtain ⟨β, hM⟩ := mem_subgroupA_iff.mp hf
  have hM' : ((LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ) f :
      Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = autMatrix β 0 := hM
  refine ⟨Units.mk0 β (ne_zero_of_eq_autMatrix hM'),
    LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F μ) ?_⟩
  rw [hM, ← autMatrix_def β 0, toMatrixMonoidHom_autOfUnits]
  rfl

/-- Matrix characterization of `Ξ(A)` in `GL₃(F)`. -/
theorem mem_map_toGLMonoidHom_subgroupA_iff {F : Type u} [Field F] {μ : F}
    {M : Matrix.GeneralLinearGroup (Fin 3) F} :
    M ∈ (subgroupA F μ).map (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ)) ↔
      ∃ β : F, (M : Matrix (Fin 3) (Fin 3) F) =
        Matrix.of ![![1, 0, 0], ![0, β, 0], ![β - 1, 0, β]] := by
  rw [Subgroup.mem_map]
  refine ⟨fun ⟨_, hfA, hM⟩ ↦ hM ▸ hfA, fun ⟨β, hM⟩ ↦ ?_⟩
  have hM' : (M : Matrix (Fin 3) (Fin 3) F) = autMatrix β 0 := hM
  let u : Fˣ := Units.mk0 β (ne_zero_of_eq_autMatrix hM')
  exact ⟨autOfUnits u 0, autOfUnits_zero_mem_subgroupA u,
    Units.ext ((toMatrixMonoidHom_autOfUnits u 0).trans hM'.symm)⟩

/-- Group isomorphism `Fˣ ≃* subgroupA F μ` between the multiplicative group of `F` and `A`. -/
noncomputable def unitsMulEquivSubgroupA (F : Type u) [Field F] (μ : F) :
    Fˣ ≃* subgroupA F μ :=
  MulEquiv.ofBijective
    ({ toFun := fun u ↦ ⟨autOfUnits u 0, autOfUnits_zero_mem_subgroupA u⟩
       map_one' := Subtype.ext autOfUnits_one_zero
       map_mul' := fun u v ↦ Subtype.ext <| by
         change autOfUnits (u * v) 0 = autOfUnits u 0 * autOfUnits v 0
         rw [autOfUnits_mul]; simp } : Fˣ →* subgroupA F μ)
    ⟨fun u v h ↦ Units.ext <| by
        have hc := congrArg (fun g : subgroupA F μ ↦ (g.1 (e₂ F μ)).c₂) h
        simpa using hc,
     fun f ↦ by
        obtain ⟨u, hfu⟩ := exists_eq_autOfUnits_of_mem_subgroupA f.2
        exact ⟨u, Subtype.ext hfu.symm⟩⟩

@[simp]
theorem coe_unitsMulEquivSubgroupA_apply {F : Type u} [Field F] {μ : F} (u : Fˣ) :
    (unitsMulEquivSubgroupA F μ u :
      LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) = autOfUnits u 0 := rfl

/-- The intersection `centralizerC F μ ⊓ subgroupA F μ` is trivial (`⊥`). -/
@[simp]
theorem centralizerC_inf_subgroupA_eq_bot (F : Type u) [Field F] (μ : F) :
    centralizerC F μ ⊓ subgroupA F μ = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rcases Subgroup.mem_inf.mp hf with ⟨hfC, hfA⟩
  obtain ⟨u, rfl⟩ := exists_eq_autOfUnits_of_mem_subgroupA hfA
  rw [mem_centralizerC_iff] at hfC
  have hu : u = 1 := Units.ext (by simpa using congrArg c₃ hfC)
  subst hu
  rw [Subgroup.mem_bot, autOfUnits_one_zero]

/-- The subgroups `centralizerC F μ` and `subgroupA F μ` have trivial intersection (`Disjoint`). -/
theorem disjoint_centralizerC_subgroupA (F : Type u) [Field F] (μ : F) :
    Disjoint (centralizerC F μ) (subgroupA F μ) :=
  disjoint_iff.mpr (centralizerC_inf_subgroupA_eq_bot F μ)

section DirectProduct

variable {F : Type u} [Field F] {μ : F}

/-- When `μ ≠ 0`, `centralizerC F μ` is a normal subgroup of `Aut F (NonNilpotentLeibnizL2 F μ)`. -/
theorem centralizerC_normal (hμ : μ ≠ 0) : (centralizerC F μ).Normal :=
  ⟨fun c hc g ↦ by rw [aut_mul_comm hμ g c, mul_assoc, mul_inv_cancel, mul_one]; exact hc⟩

/-- When `μ ≠ 0`, `subgroupA F μ` is a normal subgroup of `Aut F (NonNilpotentLeibnizL2 F μ)`. -/
theorem subgroupA_normal (hμ : μ ≠ 0) : (subgroupA F μ).Normal :=
  ⟨fun a ha g ↦ by rw [aut_mul_comm hμ g a, mul_assoc, mul_inv_cancel, mul_one]; exact ha⟩

/-- Every automorphism of `NonNilpotentLeibnizL2 F μ` (`μ ≠ 0`) factors as `c * a` with
`c ∈ centralizerC F μ` and `a ∈ subgroupA F μ`. -/
theorem coe_centralizerC_mul_coe_subgroupA (hμ : μ ≠ 0) :
    (centralizerC F μ : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ))) *
      (subgroupA F μ : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ))) =
      Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro f
  obtain ⟨u, β₂, rfl⟩ := exists_eq_autOfUnits hμ f
  rw [Set.mem_mul]
  refine ⟨autOfUnits 1 (β₂ * (↑u⁻¹ : F)), autOfUnits_one_mem_centralizerC _,
    autOfUnits u 0, autOfUnits_zero_mem_subgroupA u, ?_⟩
  rw [autOfUnits_mul]
  simp

/-- When `μ ≠ 0`, `centralizerC F μ` and `subgroupA F μ` generate the full automorphism group. -/
theorem centralizerC_sup_subgroupA_eq_top (hμ : μ ≠ 0) :
    centralizerC F μ ⊔ subgroupA F μ = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : f ∈
      (centralizerC F μ : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ))) *
        (subgroupA F μ : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ))) := by
    rw [coe_centralizerC_mul_coe_subgroupA hμ]; trivial
  obtain ⟨c, hc, a, ha, rfl⟩ := Set.mem_mul.mp hf
  exact mul_mem (Subgroup.mem_sup_left hc) (Subgroup.mem_sup_right ha)

/-- Internal direct-product isomorphism
`centralizerC F μ × subgroupA F μ ≃* Aut F (NonNilpotentLeibnizL2 F μ)` sending `(c, a) ↦ c * a`
when `μ ≠ 0`. -/
noncomputable def centralizerProdSubgroupAMulEquiv (hμ : μ ≠ 0) :
    centralizerC F μ × subgroupA F μ ≃*
      LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ) :=
  MulEquiv.ofBijective
    ({ toFun := fun p ↦ p.1.1 * p.2.1
       map_one' := mul_one 1
       map_mul' := fun p q ↦ by
         change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
         let _ := autCommGroup hμ
         exact mul_mul_mul_comm p.1.1 q.1.1 p.2.1 q.2.1 } :
      centralizerC F μ × subgroupA F μ →*
        LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ))
    ⟨fun p q h ↦ by
        change p.1.1 * p.2.1 = q.1.1 * q.2.1 at h
        have heq : (q.1⁻¹ * p.1).1 = (q.2 * p.2⁻¹).1 := by
          change q.1.1⁻¹ * p.1.1 = q.2.1 * p.2.1⁻¹
          calc q.1.1⁻¹ * p.1.1
              = q.1.1⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by
                rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
            _ = q.1.1⁻¹ * (q.1.1 * q.2.1) * p.2.1⁻¹ := by rw [h]
            _ = q.2.1 * p.2.1⁻¹ := by rw [← mul_assoc q.1.1⁻¹, inv_mul_cancel, one_mul]
        have hmem : (q.1⁻¹ * p.1).1 ∈ centralizerC F μ ⊓ subgroupA F μ :=
          Subgroup.mem_inf.mpr ⟨(q.1⁻¹ * p.1).2, heq ▸ (q.2 * p.2⁻¹).2⟩
        rw [centralizerC_inf_subgroupA_eq_bot, Subgroup.mem_bot] at hmem
        have hp1 : p.1 = q.1 := (inv_mul_eq_one.mp (Subtype.ext hmem)).symm
        have hp2 : p.2 = q.2 :=
          (mul_inv_eq_one.mp (Subtype.ext (heq.symm.trans hmem))).symm
        exact Prod.ext hp1 hp2,
     fun f ↦ by
        have hf : f ∈
            (centralizerC F μ : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ))) *
              (subgroupA F μ : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ))) := by
          rw [coe_centralizerC_mul_coe_subgroupA hμ]; trivial
        obtain ⟨c, hc, a, ha, rfl⟩ := Set.mem_mul.mp hf
        exact ⟨(⟨c, hc⟩, ⟨a, ha⟩), rfl⟩⟩

@[simp]
theorem centralizerProdSubgroupAMulEquiv_apply (hμ : μ ≠ 0)
    (p : centralizerC F μ × subgroupA F μ) :
    centralizerProdSubgroupAMulEquiv hμ p = p.1.1 * p.2.1 := rfl

/-- When `μ ≠ 0`, `centralizerC F μ` and `subgroupA F μ` are complementary subgroups in
`Aut F (NonNilpotentLeibnizL2 F μ)`. -/
theorem isComplement'_centralizerC_subgroupA (hμ : μ ≠ 0) :
    (centralizerC F μ).IsComplement' (subgroupA F μ) :=
  (centralizerProdSubgroupAMulEquiv hμ).bijective

/-- External direct-product group isomorphism
`Multiplicative F × Fˣ ≃* Aut F (NonNilpotentLeibnizL2 F μ)` when `μ ≠ 0`. -/
noncomputable def multiplicativeProdUnitsMulEquivAut (hμ : μ ≠ 0) :
    Multiplicative F × Fˣ ≃* LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ) :=
  ((multiplicativeMulEquivCentralizerC hμ).prodCongr (unitsMulEquivSubgroupA F μ)).trans
    (centralizerProdSubgroupAMulEquiv hμ)

@[simp]
theorem multiplicativeProdUnitsMulEquivAut_apply (hμ : μ ≠ 0)
    (p : Multiplicative F × Fˣ) :
    multiplicativeProdUnitsMulEquivAut hμ p =
      autOfUnits 1 (Multiplicative.toAdd p.1) * autOfUnits p.2 0 := rfl

/-- Complete structure of the automorphism group `G = Aut(L₂(μ))` over any field `F` with
`μ ≠ 0`: `Ξ(G) = matrixSubgroup F`, `G` is abelian, `Ξ(C)` and `Ξ(A)` have the explicit
triangular matrix forms, `C ≃* Multiplicative F`, `A ≃* Fˣ`, `Disjoint C A`, `C * A = univ`,
and `C × A ≃* G`. -/
theorem automorphism_group_structure (hμ : μ ≠ 0) :
    (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ)).range = matrixSubgroup F ∧
      (∀ f g : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ), f * g = g * f) ∧
      (∀ M : Matrix.GeneralLinearGroup (Fin 3) F,
        M ∈ (centralizerC F μ).map (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ)) ↔
          ∃ σ : F, (M : Matrix (Fin 3) (Fin 3) F) =
            Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, σ, 1]]) ∧
      (∀ M : Matrix.GeneralLinearGroup (Fin 3) F,
        M ∈ (subgroupA F μ).map (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F μ)) ↔
          ∃ β : F, (M : Matrix (Fin 3) (Fin 3) F) =
            Matrix.of ![![1, 0, 0], ![0, β, 0], ![β - 1, 0, β]]) ∧
      Nonempty (Multiplicative F ≃* centralizerC F μ) ∧
      Nonempty (Fˣ ≃* subgroupA F μ) ∧
      Disjoint (centralizerC F μ) (subgroupA F μ) ∧
      (centralizerC F μ : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ))) *
        (subgroupA F μ : Set (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ))) =
        Set.univ ∧
      Nonempty
        (centralizerC F μ × subgroupA F μ ≃*
          LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL2 F μ)) :=
  ⟨range_toGLMonoidHom_eq_matrixSubgroup hμ,
   aut_mul_comm hμ,
   fun _ ↦ mem_map_toGLMonoidHom_centralizerC_iff hμ,
   fun _ ↦ mem_map_toGLMonoidHom_subgroupA_iff,
   ⟨multiplicativeMulEquivCentralizerC hμ⟩,
   ⟨unitsMulEquivSubgroupA F μ⟩,
   disjoint_centralizerC_subgroupA F μ,
   coe_centralizerC_mul_coe_subgroupA hμ,
   ⟨centralizerProdSubgroupAMulEquiv hμ⟩⟩

end DirectProduct

end SubgroupsCA

end AutomorphismGroupField

end NonNilpotentLeibnizL2

end Papers.arxiv_2407_14692
