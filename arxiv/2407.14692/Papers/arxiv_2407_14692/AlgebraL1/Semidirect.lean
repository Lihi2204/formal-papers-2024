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

public import Papers.arxiv_2407_14692.AlgebraL1.Automorphism
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Semidirect-Product Decompositions of the Stabilizers `C₁` and `C₂` in `Aut(L₁)`

This module completes Section 2, Theorem 2.1 of Leonid A. Kurdachenko, Oleksandr O. Pypka, and
Igor Ya. Subbotin, *Some three-dimensional non-nilpotent Leibniz algebras: automorphism groups*
(`arXiv:2407.14692v1`, <https://arxiv.org/abs/2407.14692>), by decomposing the two stabilizers
`C₁ = C_G(e₁)` and `C₂ = C_G(e₂)` as external semidirect products `(F, +) ⋊ Fˣ` and assembling
the full Theorem 2.1 structural summary.

## Main declarations

- `NonNilpotentLeibnizL1.subgroupC3`, `NonNilpotentLeibnizL1.subgroupC4`,
  `NonNilpotentLeibnizL1.semidirectActC1`,
  `NonNilpotentLeibnizL1.semidirectMulEquivSubgroupC1`: normal subgroup `C₃ ≃* Multiplicative F`,
  complement `C₄ ≃* Fˣ`, and external semidirect product `Multiplicative F ⋊ Fˣ ≃* C₁`.
- `NonNilpotentLeibnizL1.normalSubgroupC2`, `NonNilpotentLeibnizL1.complementSubgroupC2`,
  `NonNilpotentLeibnizL1.semidirectActC2`,
  `NonNilpotentLeibnizL1.semidirectMulEquivSubgroupC2`: normal subgroup `N₂ ≃* Multiplicative F`,
  complement `D₂ ≃* Fˣ`, and external semidirect product `Multiplicative F ⋊ Fˣ ≃* C₂`.
- `NonNilpotentLeibnizL1.automorphism_group_structure`: complete Theorem 2.1 summary for
  `Aut(L₁)`.

## Source correspondence

- `main.tex`, Section 2, Theorem 2.1 (lines 70–393):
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

/-! ### Semidirect-product decompositions of `C₁` and `C₂` -/

section SemidirectDecompositions

/-- Canonical embedding `Multiplicative F →* subgroupC1 F` sending `x` to the lower-triangular
unipotent element with `(3, 2)`-entry `Multiplicative.toAdd x`. -/
def c3Hom (F : Type u) [Field F] : Multiplicative F →* subgroupC1 F where
  toFun x := ⟨autOfGL2 (gl2Lower 1 (Multiplicative.toAdd x)),
    autOfGL2_gl2Lower_mem_C1 1 (Multiplicative.toAdd x)⟩
  map_one' := Subtype.ext <| LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by
    rw [Subgroup.coe_one, toMatrixMonoidHom_autOfGL2, MonoidHom.map_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [gl2ToAutMatrix1_apply])
  map_mul' x y := Subtype.ext <| LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by
    rw [Subgroup.coe_mul, MonoidHom.map_mul, toMatrixMonoidHom_autOfGL2,
      toMatrixMonoidHom_autOfGL2, toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm])

@[simp]
theorem coe_c3Hom_apply (F : Type u) [Field F] (x : Multiplicative F) :
    ((c3Hom F x : subgroupC1 F) : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)) =
      autOfGL2 (gl2Lower 1 (Multiplicative.toAdd x)) := rfl

/-- Canonical embedding `Fˣ →* subgroupC1 F` sending `u` to the diagonal element with
`(2, 2)`-entry `u`. -/
def c4Hom (F : Type u) [Field F] : Fˣ →* subgroupC1 F where
  toFun u := ⟨autOfGL2 (gl2Lower u 0), autOfGL2_gl2Lower_mem_C1 u 0⟩
  map_one' := Subtype.ext <| LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by
    rw [Subgroup.coe_one, toMatrixMonoidHom_autOfGL2, MonoidHom.map_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [gl2ToAutMatrix1_apply])
  map_mul' u v := Subtype.ext <| LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by
    rw [Subgroup.coe_mul, MonoidHom.map_mul, toMatrixMonoidHom_autOfGL2,
      toMatrixMonoidHom_autOfGL2, toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])

@[simp]
theorem coe_c4Hom_apply (F : Type u) [Field F] (u : Fˣ) :
    ((c4Hom F u : subgroupC1 F) : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)) =
      autOfGL2 (gl2Lower u 0) := rfl

/-- Normal subgroup `C₃ ≤ C₁`, isomorphic to the additive group `Multiplicative F`. -/
def subgroupC3 (F : Type u) [Field F] : Subgroup (subgroupC1 F) :=
  (c3Hom F).range

/-- Complement subgroup `C₄ ≤ C₁`, isomorphic to the multiplicative group `Fˣ`. -/
def subgroupC4 (F : Type u) [Field F] : Subgroup (subgroupC1 F) :=
  (c4Hom F).range

/-- Group isomorphism `Multiplicative F ≃* subgroupC3 F`. -/
noncomputable def multiplicativeMulEquivSubgroupC3 (F : Type u) [Field F] :
    Multiplicative F ≃* subgroupC3 F :=
  MulEquiv.ofBijective (c3Hom F).rangeRestrict
    ⟨fun x y h ↦ Multiplicative.toAdd.injective (by
        have hm := congrArg (fun g : subgroupC3 F ↦
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1.1 2 1) h
        change LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) (c3Hom F x).1 2 1 =
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) (c3Hom F y).1 2 1 at hm
        simp only [coe_c3Hom_apply, toMatrixMonoidHom_autOfGL2, gl2ToAutMatrix1_apply,
          gl2Lower_apply, autMatrix1_two_one, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero] at hm
        exact hm),
     fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩

/-- Group isomorphism `Fˣ ≃* subgroupC4 F`. -/
noncomputable def unitsMulEquivSubgroupC4 (F : Type u) [Field F] :
    Fˣ ≃* subgroupC4 F :=
  MulEquiv.ofBijective (c4Hom F).rangeRestrict
    ⟨fun u v h ↦ Units.ext (by
        have hm := congrArg (fun g : subgroupC4 F ↦
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1.1 1 1) h
        change LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) (c4Hom F u).1 1 1 =
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) (c4Hom F v).1 1 1 at hm
        simp only [coe_c4Hom_apply, toMatrixMonoidHom_autOfGL2, gl2ToAutMatrix1_apply,
          gl2Lower_apply, autMatrix1_one_one, Matrix.of_apply, Matrix.cons_val_zero] at hm
        exact hm),
     fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩

/-- Conjugation action of `Fˣ` on `Multiplicative F` inside `C₁`. -/
def semidirectActC1 (F : Type u) [Field F] : Fˣ →* MulAut (Multiplicative F) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : F) * Multiplicative.toAdd x)
      invFun := fun y ↦ Multiplicative.ofAdd ((u : F) * Multiplicative.toAdd y)
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective; simp
      right_inv := fun y ↦ by
        apply Multiplicative.toAdd.injective; simp
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective; simp [mul_add] }
  map_one' := MulEquiv.ext fun x ↦ by
    apply Multiplicative.toAdd.injective; simp
  map_mul' u v := MulEquiv.ext fun x ↦ by
    apply Multiplicative.toAdd.injective; simp [mul_comm, mul_assoc]

@[simp]
theorem toAdd_semidirectActC1_apply (F : Type u) [Field F] (u : Fˣ) (x : Multiplicative F) :
    Multiplicative.toAdd (semidirectActC1 F u x) = (↑u⁻¹ : F) * Multiplicative.toAdd x := rfl

private lemma c4Hom_mul_c3Hom (F : Type u) [Field F] (u : Fˣ) (x : Multiplicative F) :
    c4Hom F u * c3Hom F x = c3Hom F (semidirectActC1 F u x) * c4Hom F u := by
  apply Subtype.ext
  apply LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F)
  change LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) ((c4Hom F u).1 * (c3Hom F x).1) =
    LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F)
      ((c3Hom F (semidirectActC1 F u x)).1 * (c4Hom F u).1)
  rw [MonoidHom.map_mul, MonoidHom.map_mul, coe_c3Hom_apply, coe_c4Hom_apply, coe_c3Hom_apply,
    toMatrixMonoidHom_autOfGL2, toMatrixMonoidHom_autOfGL2,
    toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul, ← gl2ToAutMatrix1_mul]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_right_comm]

/-- `C₃` is a normal subgroup of `C₁`. -/
theorem subgroupC3_normal (F : Type u) [Field F] : (subgroupC3 F).Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ g
    have hgM := toMatrixMonoidHom_eq_autMatrix1 g.1
    rw [mem_subgroupC1_iff.mp g.2] at hgM
    have hdet : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) g.1).isUnit
    rw [hgM, det_autMatrix1, e₁_c₂, e₁_c₃, add_zero, mul_one, zero_mul, sub_zero,
      isUnit_iff_ne_zero] at hdet
    let u : Fˣ := Units.mk0 (g.1 (e₂ F)).c₂ hdet
    have hgeq : g = c3Hom F (Multiplicative.ofAdd ((g.1 (e₂ F)).c₃ * (↑u⁻¹ : F))) * c4Hom F u := by
      apply Subtype.ext
      apply LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F)
      change LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1 =
        LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F)
          ((c3Hom F (Multiplicative.ofAdd ((g.1 (e₂ F)).c₃ * (↑u⁻¹ : F)))).1 * (c4Hom F u).1)
      rw [MonoidHom.map_mul, coe_c3Hom_apply, coe_c4Hom_apply, toMatrixMonoidHom_autOfGL2,
        toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul, hgM]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gl2ToAutMatrix1_apply, u, mul_assoc, inv_mul_cancel₀ hdet]
    rw [hgeq, mul_assoc, mul_assoc]
    refine mul_mem ⟨_, rfl⟩ ?_
    rw [mul_inv_rev, ← mul_assoc, c4Hom_mul_c3Hom, mul_assoc (c3Hom F _), ← mul_assoc (c4Hom F u),
      mul_inv_cancel, one_mul, ← map_inv, ← map_mul]
    exact ⟨_, rfl⟩

/-- External semidirect-product isomorphism `Multiplicative F ⋊[semidirectActC1 F] Fˣ ≃* C₁`. -/
noncomputable def semidirectMulEquivSubgroupC1 (F : Type u) [Field F] :
    Multiplicative F ⋊[semidirectActC1 F] Fˣ ≃* subgroupC1 F :=
  MulEquiv.ofBijective
    (SemidirectProduct.lift (c3Hom F) (c4Hom F) fun u ↦ MonoidHom.ext fun x ↦ by
      change c3Hom F (semidirectActC1 F u x) = c4Hom F u * c3Hom F x * (c4Hom F u)⁻¹
      rw [c4Hom_mul_c3Hom, mul_assoc, mul_inv_cancel, mul_one])
    ⟨fun p q h ↦ by
        have hm := congrArg (fun g : subgroupC1 F ↦
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1) h
        dsimp only [SemidirectProduct.lift, MonoidHom.coe_mk, OneHom.coe_mk] at hm
        simp only [Subgroup.coe_mul, MonoidHom.map_mul, coe_c3Hom_apply, coe_c4Hom_apply,
          toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul] at hm
        have h11 := congrFun (congrFun hm 1) 1
        have h21 := congrFun (congrFun hm 2) 1
        simp only [gl2ToAutMatrix1_apply, gl2Lower_apply, autMatrix1_one_one, autMatrix1_two_one,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, zero_mul, add_zero] at h11 h21
        have hr : p.right = q.right := Units.ext (by simpa using h11)
        have hl : p.left = q.left := Multiplicative.toAdd.injective (by
          have h21' : Multiplicative.toAdd p.left * (p.right : F) =
              Multiplicative.toAdd q.left * (q.right : F) := by simpa using h21
          rw [hr] at h21'
          exact mul_right_cancel₀ q.right.ne_zero h21')
        exact SemidirectProduct.ext hl hr,
     fun g ↦ by
        have hgM := toMatrixMonoidHom_eq_autMatrix1 g.1
        rw [mem_subgroupC1_iff.mp g.2] at hgM
        have hdet : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp
            (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) g.1).isUnit
        rw [hgM, det_autMatrix1, e₁_c₂, e₁_c₃, add_zero, mul_one, zero_mul, sub_zero,
          isUnit_iff_ne_zero] at hdet
        let u : Fˣ := Units.mk0 (g.1 (e₂ F)).c₂ hdet
        refine ⟨⟨Multiplicative.ofAdd ((g.1 (e₂ F)).c₃ * (↑u⁻¹ : F)), u⟩, ?_⟩
        apply Subtype.ext
        apply LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F)
        dsimp only [SemidirectProduct.lift, MonoidHom.coe_mk, OneHom.coe_mk]
        simp only [Subgroup.coe_mul, MonoidHom.map_mul, coe_c3Hom_apply, coe_c4Hom_apply,
          toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul, hgM]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [gl2ToAutMatrix1_apply, u, mul_assoc, inv_mul_cancel₀ hdet]⟩

/-- Canonical embedding `Multiplicative F →* subgroupC2 F` corresponding to `UT₂(F)`. -/
def n2Hom (F : Type u) [Field F] : Multiplicative F →* subgroupC2 F where
  toFun x := ⟨autOfGL2 (gl2Upper (Multiplicative.toAdd x) 1),
    autOfGL2_gl2Upper_mem_C2 (Multiplicative.toAdd x) 1⟩
  map_one' := Subtype.ext <| LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by
    rw [Subgroup.coe_one, toMatrixMonoidHom_autOfGL2, MonoidHom.map_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [gl2ToAutMatrix1_apply])
  map_mul' x y := Subtype.ext <| LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by
    rw [Subgroup.coe_mul, MonoidHom.map_mul, toMatrixMonoidHom_autOfGL2,
      toMatrixMonoidHom_autOfGL2, toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm])

@[simp]
theorem coe_n2Hom_apply (F : Type u) [Field F] (x : Multiplicative F) :
    ((n2Hom F x : subgroupC2 F) : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)) =
      autOfGL2 (gl2Upper (Multiplicative.toAdd x) 1) := rfl

/-- Canonical embedding `Fˣ →* subgroupC2 F` corresponding to `diag(1, σ₂₂)`. -/
def d2Hom (F : Type u) [Field F] : Fˣ →* subgroupC2 F where
  toFun u := ⟨autOfGL2 (gl2Upper 0 u), autOfGL2_gl2Upper_mem_C2 0 u⟩
  map_one' := Subtype.ext <| LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by
    rw [Subgroup.coe_one, toMatrixMonoidHom_autOfGL2, MonoidHom.map_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [gl2ToAutMatrix1_apply])
  map_mul' u v := Subtype.ext <| LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F) (by
    rw [Subgroup.coe_mul, MonoidHom.map_mul, toMatrixMonoidHom_autOfGL2,
      toMatrixMonoidHom_autOfGL2, toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])

@[simp]
theorem coe_d2Hom_apply (F : Type u) [Field F] (u : Fˣ) :
    ((d2Hom F u : subgroupC2 F) : LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F)) =
      autOfGL2 (gl2Upper 0 u) := rfl

/-- Normal subgroup `N₂ ≤ C₂` (corresponding to `UT₂(F)`), isomorphic to `Multiplicative F`. -/
def normalSubgroupC2 (F : Type u) [Field F] : Subgroup (subgroupC2 F) :=
  (n2Hom F).range

/-- Complement subgroup `D₂ ≤ C₂` (corresponding to `diag(1, σ₂₂)`), isomorphic to `Fˣ`. -/
def complementSubgroupC2 (F : Type u) [Field F] : Subgroup (subgroupC2 F) :=
  (d2Hom F).range

/-- Group isomorphism `Multiplicative F ≃* normalSubgroupC2 F`. -/
noncomputable def multiplicativeMulEquivNormalSubgroupC2 (F : Type u) [Field F] :
    Multiplicative F ≃* normalSubgroupC2 F :=
  MulEquiv.ofBijective (n2Hom F).rangeRestrict
    ⟨fun x y h ↦ Multiplicative.toAdd.injective (by
        have hm := congrArg (fun g : normalSubgroupC2 F ↦
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1.1 1 0) h
        change LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) (n2Hom F x).1 1 0 =
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) (n2Hom F y).1 1 0 at hm
        simp only [coe_n2Hom_apply, toMatrixMonoidHom_autOfGL2, gl2ToAutMatrix1_apply,
          gl2Upper_apply, autMatrix1_one_zero, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hm
        exact hm),
     fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩

/-- Group isomorphism `Fˣ ≃* complementSubgroupC2 F`. -/
noncomputable def unitsMulEquivComplementSubgroupC2 (F : Type u) [Field F] :
    Fˣ ≃* complementSubgroupC2 F :=
  MulEquiv.ofBijective (d2Hom F).rangeRestrict
    ⟨fun u v h ↦ Units.ext (by
        have hm := congrArg (fun g : complementSubgroupC2 F ↦
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1.1 2 2) h
        change LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) (d2Hom F u).1 2 2 =
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) (d2Hom F v).1 2 2 at hm
        simp only [coe_d2Hom_apply, toMatrixMonoidHom_autOfGL2, gl2ToAutMatrix1_apply,
          gl2Upper_apply, autMatrix1_two_two, Matrix.of_apply, Matrix.cons_val_one] at hm
        simpa using hm),
     fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩

/-- Conjugation action of `Fˣ` on `Multiplicative F` inside `C₂`. -/
def semidirectActC2 (F : Type u) [Field F] : Fˣ →* MulAut (Multiplicative F) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : F) * Multiplicative.toAdd x)
      invFun := fun y ↦ Multiplicative.ofAdd ((u : F) * Multiplicative.toAdd y)
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective; simp
      right_inv := fun y ↦ by
        apply Multiplicative.toAdd.injective; simp
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective; simp [mul_add] }
  map_one' := MulEquiv.ext fun x ↦ by
    apply Multiplicative.toAdd.injective; simp
  map_mul' u v := MulEquiv.ext fun x ↦ by
    apply Multiplicative.toAdd.injective; simp [mul_comm, mul_assoc]

@[simp]
theorem toAdd_semidirectActC2_apply (F : Type u) [Field F] (u : Fˣ) (x : Multiplicative F) :
    Multiplicative.toAdd (semidirectActC2 F u x) = (↑u⁻¹ : F) * Multiplicative.toAdd x := rfl

private lemma d2Hom_mul_n2Hom (F : Type u) [Field F] (u : Fˣ) (x : Multiplicative F) :
    d2Hom F u * n2Hom F x = n2Hom F (semidirectActC2 F u x) * d2Hom F u := by
  apply Subtype.ext
  apply LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F)
  change LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) ((d2Hom F u).1 * (n2Hom F x).1) =
    LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F)
      ((n2Hom F (semidirectActC2 F u x)).1 * (d2Hom F u).1)
  rw [MonoidHom.map_mul, MonoidHom.map_mul, coe_n2Hom_apply, coe_d2Hom_apply, coe_n2Hom_apply,
    toMatrixMonoidHom_autOfGL2, toMatrixMonoidHom_autOfGL2,
    toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul, ← gl2ToAutMatrix1_mul]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_right_comm]

/-- `normalSubgroupC2 F` is a normal subgroup of `C₂`. -/
theorem normalSubgroupC2_normal (F : Type u) [Field F] : (normalSubgroupC2 F).Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ g
    have hgM := toMatrixMonoidHom_eq_autMatrix1 g.1
    rw [mem_subgroupC2_iff.mp g.2] at hgM
    have hdet : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) g.1).isUnit
    rw [hgM, det_autMatrix1, e₂_c₂, e₂_c₃, one_mul, mul_zero, sub_zero,
      isUnit_iff_ne_zero] at hdet
    let u : Fˣ := Units.mk0 (1 + (g.1 (e₁ F)).c₃) hdet
    have hgeq : g = n2Hom F (Multiplicative.ofAdd ((g.1 (e₁ F)).c₂ * (↑u⁻¹ : F))) * d2Hom F u := by
      apply Subtype.ext
      apply LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F)
      change LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1 =
        LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F)
          ((n2Hom F (Multiplicative.ofAdd ((g.1 (e₁ F)).c₂ * (↑u⁻¹ : F)))).1 * (d2Hom F u).1)
      rw [MonoidHom.map_mul, coe_n2Hom_apply, coe_d2Hom_apply, toMatrixMonoidHom_autOfGL2,
        toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul, hgM]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gl2ToAutMatrix1_apply, u, mul_assoc, inv_mul_cancel₀ hdet]
    rw [hgeq, mul_assoc, mul_assoc]
    refine mul_mem ⟨_, rfl⟩ ?_
    rw [mul_inv_rev, ← mul_assoc, d2Hom_mul_n2Hom, mul_assoc (n2Hom F _), ← mul_assoc (d2Hom F u),
      mul_inv_cancel, one_mul, ← map_inv, ← map_mul]
    exact ⟨_, rfl⟩

/-- External semidirect-product isomorphism `Multiplicative F ⋊[semidirectActC2 F] Fˣ ≃* C₂`. -/
noncomputable def semidirectMulEquivSubgroupC2 (F : Type u) [Field F] :
    Multiplicative F ⋊[semidirectActC2 F] Fˣ ≃* subgroupC2 F :=
  MulEquiv.ofBijective
    (SemidirectProduct.lift (n2Hom F) (d2Hom F) fun u ↦ MonoidHom.ext fun x ↦ by
      change n2Hom F (semidirectActC2 F u x) = d2Hom F u * n2Hom F x * (d2Hom F u)⁻¹
      rw [d2Hom_mul_n2Hom, mul_assoc, mul_inv_cancel, mul_one])
    ⟨fun p q h ↦ by
        have hm := congrArg (fun g : subgroupC2 F ↦
          LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1) h
        dsimp only [SemidirectProduct.lift, MonoidHom.coe_mk, OneHom.coe_mk] at hm
        simp only [Subgroup.coe_mul, MonoidHom.map_mul, coe_n2Hom_apply, coe_d2Hom_apply,
          toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul] at hm
        have h10 := congrFun (congrFun hm 1) 0
        have h22 := congrFun (congrFun hm 2) 2
        simp only [gl2ToAutMatrix1_apply, gl2Upper_apply, autMatrix1_one_zero, autMatrix1_two_two,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, zero_mul, zero_add] at h10 h22
        have hr : p.right = q.right := Units.ext (by simpa using h22)
        have hl : p.left = q.left := Multiplicative.toAdd.injective (by
          have h10' : Multiplicative.toAdd p.left * (p.right : F) =
              Multiplicative.toAdd q.left * (q.right : F) := by simpa using h10
          rw [hr] at h10'
          exact mul_right_cancel₀ q.right.ne_zero h10')
        exact SemidirectProduct.ext hl hr,
     fun g ↦ by
        have hgM := toMatrixMonoidHom_eq_autMatrix1 g.1
        rw [mem_subgroupC2_iff.mp g.2] at hgM
        have hdet : IsUnit (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis F) g.1).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp
            (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) g.1).isUnit
        rw [hgM, det_autMatrix1, e₂_c₂, e₂_c₃, one_mul, mul_zero, sub_zero,
          isUnit_iff_ne_zero] at hdet
        let u : Fˣ := Units.mk0 (1 + (g.1 (e₁ F)).c₃) hdet
        refine ⟨⟨Multiplicative.ofAdd ((g.1 (e₁ F)).c₂ * (↑u⁻¹ : F)), u⟩, ?_⟩
        apply Subtype.ext
        apply LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_injective (basis F)
        dsimp only [SemidirectProduct.lift, MonoidHom.coe_mk, OneHom.coe_mk]
        simp only [Subgroup.coe_mul, MonoidHom.map_mul, coe_n2Hom_apply, coe_d2Hom_apply,
          toMatrixMonoidHom_autOfGL2, ← gl2ToAutMatrix1_mul, hgM]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [gl2ToAutMatrix1_apply, u, mul_assoc, inv_mul_cancel₀ hdet]⟩

/-- Complete structure of the automorphism group `G = Aut(L₁)` over any field `F` (Section 2,
Theorem 2.1): `Ξ(G) = matrixSubgroup1 F`, `G ≃* GL₂(F)`, `Ξ(C₁)` and `Ξ(C₂)` have the explicit
triangular matrix forms, `C₁ ⊔ C₂ = ⊤`, `C₂ * C₁` is the open cell `{f | (f e₃).c₃ ≠ 0}`, and
both `C₁` and `C₂` decompose as semidirect products `Multiplicative F ⋊ Fˣ`. -/
theorem automorphism_group_structure (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F)).range = matrixSubgroup1 F ∧
      Nonempty
        (LeftLeibnizAlgebra.Aut F (NonNilpotentLeibnizL1 F) ≃*
          Matrix.GeneralLinearGroup (Fin 2) F) ∧
      (∀ M : Matrix.GeneralLinearGroup (Fin 3) F,
        M ∈ (subgroupC1 F).map (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F)) ↔
          ∃ β₂ β₃ : F, (M : Matrix (Fin 3) (Fin 3) F) =
            Matrix.of ![![1, 0, 0], ![0, β₂, 0], ![0, β₃, 1]]) ∧
      (∀ M : Matrix.GeneralLinearGroup (Fin 3) F,
        M ∈ (subgroupC2 F).map (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F)) ↔
          ∃ α₂ α₃ : F, (M : Matrix (Fin 3) (Fin 3) F) =
            Matrix.of ![![1, 0, 0], ![α₂, 1, α₂], ![α₃, 0, 1 + α₃]]) ∧
      subgroupC1 F ⊔ subgroupC2 F = ⊤ ∧
      (subgroupC3 F).Normal ∧
      Nonempty (Multiplicative F ≃* subgroupC3 F) ∧
      Nonempty (Fˣ ≃* subgroupC4 F) ∧
      Nonempty (Multiplicative F ⋊[semidirectActC1 F] Fˣ ≃* subgroupC1 F) ∧
      (normalSubgroupC2 F).Normal ∧
      Nonempty (Multiplicative F ≃* normalSubgroupC2 F) ∧
      Nonempty (Fˣ ≃* complementSubgroupC2 F) ∧
      Nonempty (Multiplicative F ⋊[semidirectActC2 F] Fˣ ≃* subgroupC2 F) :=
  ⟨range_toGLMonoidHom_eq_matrixSubgroup1 F,
   ⟨autMulEquivGL2 F⟩,
   fun _ ↦ mem_map_toGLMonoidHom_subgroupC1_iff,
   fun _ ↦ mem_map_toGLMonoidHom_subgroupC2_iff,
   subgroupC1_sup_subgroupC2_eq_top,
   subgroupC3_normal F,
   ⟨multiplicativeMulEquivSubgroupC3 F⟩,
   ⟨unitsMulEquivSubgroupC4 F⟩,
   ⟨semidirectMulEquivSubgroupC1 F⟩,
   normalSubgroupC2_normal F,
   ⟨multiplicativeMulEquivNormalSubgroupC2 F⟩,
   ⟨unitsMulEquivComplementSubgroupC2 F⟩,
   ⟨semidirectMulEquivSubgroupC2 F⟩⟩

end SemidirectDecompositions

end NonNilpotentLeibnizL1

end Papers.arxiv_2407_14692
