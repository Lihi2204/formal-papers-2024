module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Bernardo Leite da Cunha,
   Samuel A. Lopes, "A classification of nilpotent compatible Lie algebras", arXiv:2406.04036v2,
   https://arxiv.org/abs/2406.04036, DOI: https://doi.org/10.1007/s12215-024-01126-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import PaperLib.Algebra.Lie.CompatibleLie.Cohomology

import Mathlib.Tactic.Abel

/-!
# Automorphism, Cohomology, and Central Extension Transport Under Switch and Isomorphisms

This file formalizes Section 4.1 (Propositions 4.1, 4.2, and 4.3) of Manuel Ladra,
Bernardo Leite da Cunha, and Samuel A. Lopes, *A classification of nilpotent compatible Lie
algebras* (`arXiv:2406.04036v2`), over standard Lean axioms:

* **Proposition 4.1 (`switchautEquiv`, `switchautSkewEquiv`, `switchautSwitchedEquiv`)**:
  conjugation `ψ ↦ φ⁻¹ ∘ ψ ∘ φ` induces group isomorphisms `Aut(L') ≃* Aut(L)` for any
  compatible isomorphism `φ : L ≃ L'` and any compatible skew-isomorphism `φ : L ≃_s L'`. In
  particular, `Aut(L^s) ≃* Aut(L)` with equal underlying linear maps on `L`.
* **Proposition 4.2 (`switchcohomEquiv`, `switchSecondCohomologyEquiv`, `switchcohomSkewEquiv`,
  `switchSecondCohomologySkewEquiv`, `CompatibleTwoCocycle.switch`)**:
  pullback along a compatible isomorphism `φ : L ≃ L'` (via `ω ↦ ω ∘ (φ × φ)`) or along a
  compatible skew-isomorphism `φ : L ≃_s L'` (via `(ω₁, ω₂) ↦ (ω₂, ω₁) ∘ (φ × φ)`) induces
  `R`-linear isomorphisms `Z²(L', V) ≃ₗ[R] Z²(L, V)` preserving coboundaries `B²` and descending
  to `H²(L', V) ≃ₗ[R] H²(L, V)`. In particular, `(ω₁, ω₂) ↦ (ω₂, ω₁)` gives an `R`-linear
  isomorphism `Z²(L, V) ≃ₗ[R] Z²(L^s, V)`.
* **Proposition 4.3 (`switchextEquiv`)**:
  for any compatible `2`-cocycle `ω ∈ Z²(L, V)`, there is a canonical isomorphism of compatible
  Lie algebras `(L^s)_{ω^s} ≃ (L_ω)^s`.
-/

public section

namespace Papers.arxiv_2406_04036

open CompatibleLie
open scoped CompatibleLie

section GroupAut

universe u v

/-- Composition of compatible Lie automorphisms. -/
@[expose]
def compEndo {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    [CompatibleLieRing M]
    (f g : CompatibleLieEquiv R M M) : CompatibleLieEquiv R M M where
  toLinearEquiv := f.toLinearEquiv.trans g.toLinearEquiv
  map_bracket₁' x y := by
    change g (f ⁅x, y⁆₁) = ⁅g (f x), g (f y)⁆₁
    rw [f.map_bracket₁, g.map_bracket₁]
  map_bracket₂' x y := by
    change g (f ⁅x, y⁆₂) = ⁅g (f x), g (f y)⁆₂
    rw [f.map_bracket₂, g.map_bracket₂]

/-- Identity compatible Lie automorphism. -/
@[expose]
def idEndo {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    [CompatibleLieRing M] : CompatibleLieEquiv R M M where
  toLinearEquiv := LinearEquiv.refl R M
  map_bracket₁' _ _ := rfl
  map_bracket₂' _ _ := rfl

private theorem compEndo_apply {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    [CompatibleLieRing M]
    (f g : CompatibleLieEquiv R M M) (x : M) :
    compEndo f g x = g (f x) :=
  rfl

private theorem idEndo_apply {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    [CompatibleLieRing M] (x : M) :
    (idEndo : CompatibleLieEquiv R M M) x = x :=
  rfl

/-- Scoped group structure on `CompatibleLieEquiv R L L` under composition. -/
scoped instance instGroupCompatibleLieEquiv {R : Type u} {L : Type v}
    [CommRing R] [AddCommGroup L] [Module R L] [CompatibleLieRing L] :
    Group (CompatibleLieEquiv R L L) where
  mul f g := compEndo g f
  mul_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  one := idEndo
  one_mul _ := DFunLike.ext _ _ fun _ ↦ rfl
  mul_one _ := DFunLike.ext _ _ fun _ ↦ rfl
  inv := CompatibleLieEquiv.symm
  inv_mul_cancel f := DFunLike.ext _ _ fun x ↦ by
    change f.symm (f x) = x
    exact f.symm_apply_apply x

end GroupAut

open scoped Papers.arxiv_2406_04036

section SwitchCopy

universe u v w z

variable {R : Type u} {L : Type v} {L' : Type w} {V : Type z}
  [CommRing R] [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup L'] [Module R L'] [CompatibleLieRing L'] [CompatibleLieAlgebra R L']
  [AddCommGroup V] [Module R V]

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem compatibleLieEquiv_mul_apply (f g : CompatibleLieEquiv R L L) (x : L) :
    (f * g) x = f (g x) := by
  rfl

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem compatibleLieEquiv_one_apply (x : L) :
    (1 : CompatibleLieEquiv R L L) x = x := by
  rfl

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem compatibleLieEquiv_inv_apply (f : CompatibleLieEquiv R L L) (x : L) :
    f⁻¹ x = f.symm x := by
  rfl

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
private theorem coe_toLinearEquiv_symm (φ : CompatibleLieEquiv R L L') (y : L') :
    φ.toLinearEquiv.symm y = φ.symm y :=
  φ.toLinearEquiv.injective
    ((φ.toLinearEquiv.apply_symm_apply y).trans (φ.apply_symm_apply y).symm)

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
private theorem skew_coe_toLinearEquiv_symm (φ : CompatibleLieSkewEquiv R L L') (y : L') :
    φ.toLinearEquiv.symm y = φ.symm y :=
  φ.toLinearEquiv.injective
    ((φ.toLinearEquiv.apply_symm_apply y).trans (φ.apply_symm_apply y).symm)

private def conjByEquiv (φ : CompatibleLieEquiv R L L')
    (ψ : CompatibleLieEquiv R L' L') : CompatibleLieEquiv R L L where
  toLinearEquiv := φ.toLinearEquiv.trans (ψ.toLinearEquiv.trans φ.toLinearEquiv.symm)
  map_bracket₁' x y := by
    change φ.toLinearEquiv.symm (ψ (φ ⁅x, y⁆₁)) =
      ⁅φ.toLinearEquiv.symm (ψ (φ x)), φ.toLinearEquiv.symm (ψ (φ y))⁆₁
    rw [coe_toLinearEquiv_symm, coe_toLinearEquiv_symm, coe_toLinearEquiv_symm]
    apply φ.toLinearEquiv.injective
    change φ (φ.symm (ψ (φ ⁅x, y⁆₁))) = φ ⁅φ.symm (ψ (φ x)), φ.symm (ψ (φ y))⁆₁
    rw [φ.apply_symm_apply, φ.map_bracket₁, ψ.map_bracket₁, φ.map_bracket₁,
      φ.apply_symm_apply, φ.apply_symm_apply]
  map_bracket₂' x y := by
    change φ.toLinearEquiv.symm (ψ (φ ⁅x, y⁆₂)) =
      ⁅φ.toLinearEquiv.symm (ψ (φ x)), φ.toLinearEquiv.symm (ψ (φ y))⁆₂
    rw [coe_toLinearEquiv_symm, coe_toLinearEquiv_symm, coe_toLinearEquiv_symm]
    apply φ.toLinearEquiv.injective
    change φ (φ.symm (ψ (φ ⁅x, y⁆₂))) = φ ⁅φ.symm (ψ (φ x)), φ.symm (ψ (φ y))⁆₂
    rw [φ.apply_symm_apply, φ.map_bracket₂, ψ.map_bracket₂, φ.map_bracket₂,
      φ.apply_symm_apply, φ.apply_symm_apply]

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
private theorem conjByEquiv_apply (φ : CompatibleLieEquiv R L L')
    (ψ : CompatibleLieEquiv R L' L') (x : L) :
    conjByEquiv φ ψ x = φ.symm (ψ (φ x)) := by
  change φ.toLinearEquiv.symm (ψ (φ x)) = φ.symm (ψ (φ x))
  exact coe_toLinearEquiv_symm φ (ψ (φ x))

/-- **Proposition 4.1(a)**: an isomorphism `φ : L ≃ L'` induces a group isomorphism
`Aut(L') ≃* Aut(L)` given by `ψ ↦ φ⁻¹ ∘ ψ ∘ φ`. -/
def switchautEquiv (φ : CompatibleLieEquiv R L L') :
    CompatibleLieEquiv R L' L' ≃* CompatibleLieEquiv R L L where
  toFun := conjByEquiv φ
  invFun := conjByEquiv φ.symm
  left_inv ψ := DFunLike.ext _ _ fun x ↦ by
    simp [conjByEquiv_apply]
  right_inv η := DFunLike.ext _ _ fun x ↦ by
    simp [conjByEquiv_apply]
  map_mul' ψ₁ ψ₂ := DFunLike.ext _ _ fun x ↦ by
    simp [conjByEquiv_apply]

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem switchautEquiv_apply (φ : CompatibleLieEquiv R L L')
    (ψ : CompatibleLieEquiv R L' L') (x : L) :
    switchautEquiv φ ψ x = φ.symm (ψ (φ x)) :=
  conjByEquiv_apply φ ψ x

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem switchautEquiv_symm_apply (φ : CompatibleLieEquiv R L L')
    (η : CompatibleLieEquiv R L L) (x : L') :
    (switchautEquiv φ).symm η x = φ (η (φ.symm x)) := by
  change conjByEquiv φ.symm η x = φ (η (φ.symm x))
  rw [conjByEquiv_apply]
  have hsymm : φ.symm.symm (η (φ.symm x)) = φ (η (φ.symm x)) := by
    apply φ.symm.toLinearEquiv.injective
    change φ.symm (φ.symm.symm (η (φ.symm x))) = φ.symm (φ (η (φ.symm x)))
    rw [φ.symm.apply_symm_apply, φ.symm_apply_apply]
  exact hsymm

private def conjBySkew (φ : CompatibleLieSkewEquiv R L L')
    (ψ : CompatibleLieEquiv R L' L') : CompatibleLieEquiv R L L where
  toLinearEquiv := φ.toLinearEquiv.trans (ψ.toLinearEquiv.trans φ.toLinearEquiv.symm)
  map_bracket₁' x y := by
    change φ.toLinearEquiv.symm (ψ (φ ⁅x, y⁆₁)) =
      ⁅φ.toLinearEquiv.symm (ψ (φ x)), φ.toLinearEquiv.symm (ψ (φ y))⁆₁
    rw [skew_coe_toLinearEquiv_symm, skew_coe_toLinearEquiv_symm, skew_coe_toLinearEquiv_symm]
    apply φ.toLinearEquiv.injective
    change φ (φ.symm (ψ (φ ⁅x, y⁆₁))) = φ ⁅φ.symm (ψ (φ x)), φ.symm (ψ (φ y))⁆₁
    rw [φ.apply_symm_apply, φ.map_bracket₁₂, ψ.map_bracket₂, φ.map_bracket₁₂,
      φ.apply_symm_apply, φ.apply_symm_apply]
  map_bracket₂' x y := by
    change φ.toLinearEquiv.symm (ψ (φ ⁅x, y⁆₂)) =
      ⁅φ.toLinearEquiv.symm (ψ (φ x)), φ.toLinearEquiv.symm (ψ (φ y))⁆₂
    rw [skew_coe_toLinearEquiv_symm, skew_coe_toLinearEquiv_symm, skew_coe_toLinearEquiv_symm]
    apply φ.toLinearEquiv.injective
    change φ (φ.symm (ψ (φ ⁅x, y⁆₂))) = φ ⁅φ.symm (ψ (φ x)), φ.symm (ψ (φ y))⁆₂
    rw [φ.apply_symm_apply, φ.map_bracket₂₁, ψ.map_bracket₁, φ.map_bracket₂₁,
      φ.apply_symm_apply, φ.apply_symm_apply]

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
private theorem conjBySkew_apply (φ : CompatibleLieSkewEquiv R L L')
    (ψ : CompatibleLieEquiv R L' L') (x : L) :
    conjBySkew φ ψ x = φ.symm (ψ (φ x)) := by
  change φ.toLinearEquiv.symm (ψ (φ x)) = φ.symm (ψ (φ x))
  exact skew_coe_toLinearEquiv_symm φ (ψ (φ x))

/-- **Proposition 4.1(b)**: a skew-isomorphism `φ : L ≃_s L'` induces a group isomorphism
`Aut(L') ≃* Aut(L)` given by `ψ ↦ φ⁻¹ ∘ ψ ∘ φ`. -/
def switchautSkewEquiv (φ : CompatibleLieSkewEquiv R L L') :
    CompatibleLieEquiv R L' L' ≃* CompatibleLieEquiv R L L where
  toFun := conjBySkew φ
  invFun := conjBySkew φ.symm
  left_inv ψ := DFunLike.ext _ _ fun x ↦ by
    simp [conjBySkew_apply]
  right_inv η := DFunLike.ext _ _ fun x ↦ by
    simp [conjBySkew_apply]
  map_mul' ψ₁ ψ₂ := DFunLike.ext _ _ fun x ↦ by
    simp [conjBySkew_apply]

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem switchautSkewEquiv_apply (φ : CompatibleLieSkewEquiv R L L')
    (ψ : CompatibleLieEquiv R L' L') (x : L) :
    switchautSkewEquiv φ ψ x = φ.symm (ψ (φ x)) :=
  conjBySkew_apply φ ψ x

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem switchautSkewEquiv_symm_apply (φ : CompatibleLieSkewEquiv R L L')
    (η : CompatibleLieEquiv R L L) (x : L') :
    (switchautSkewEquiv φ).symm η x = φ (η (φ.symm x)) := by
  change conjBySkew φ.symm η x = φ (η (φ.symm x))
  rw [conjBySkew_apply]
  have hsymm : φ.symm.symm (η (φ.symm x)) = φ (η (φ.symm x)) := by
    apply φ.symm.toLinearEquiv.injective
    change φ.symm (φ.symm.symm (η (φ.symm x))) = φ.symm (φ (η (φ.symm x)))
    rw [φ.symm.apply_symm_apply, φ.symm_apply_apply]
  exact hsymm

/-- Special case of **Proposition 4.1(b)**: `Aut(L^s) ≃* Aut(L)` via the canonical
skew-isomorphism `switchEquiv : L ≃_s L^s`. -/
def switchautSwitchedEquiv :
    CompatibleLieEquiv R (CompatibleLieAlgebra.Switched L) (CompatibleLieAlgebra.Switched L) ≃*
      CompatibleLieEquiv R L L :=
  switchautSkewEquiv (CompatibleLieSkewEquiv.switchEquiv :
    CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L))

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem switchautSwitchedEquiv_apply
    (ψ : CompatibleLieEquiv R (CompatibleLieAlgebra.Switched L)
      (CompatibleLieAlgebra.Switched L)) (x : L) :
    switchautSwitchedEquiv ψ x =
      (CompatibleLieSkewEquiv.switchEquiv :
        CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm
        (ψ ((CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)) x)) :=
  switchautSkewEquiv_apply _ ψ x

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem switchautSwitchedEquiv_symm_apply
    (η : CompatibleLieEquiv R L L) (y : CompatibleLieAlgebra.Switched L) :
    ((switchautSwitchedEquiv (R := R) (L := L)).symm η) y =
      (CompatibleLieSkewEquiv.switchEquiv :
        CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L))
        (η ((CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm y)) :=
  switchautSkewEquiv_symm_apply _ η y

omit [CompatibleLieAlgebra R L] in
/-- Under the canonical linear identification `Switched L ≃ₗ[R] L`, the isomorphism
`Aut(L^s) ≃* Aut(L)` conjugates the underlying `R`-linear automorphism. -/
theorem switchautSwitchedEquiv_toLinearEquiv
    (ψ : CompatibleLieEquiv R (CompatibleLieAlgebra.Switched L)
      (CompatibleLieAlgebra.Switched L)) :
    (switchautSwitchedEquiv ψ).toLinearEquiv =
      (CompatibleLieSkewEquiv.switchEquiv :
        CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).toLinearEquiv.trans
        (ψ.toLinearEquiv.trans
          (CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R L
              (CompatibleLieAlgebra.Switched L)).toLinearEquiv.symm) := by
  ext x
  change switchautSwitchedEquiv ψ x =
    (CompatibleLieSkewEquiv.switchEquiv :
      CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).toLinearEquiv.symm
      (ψ ((CompatibleLieSkewEquiv.switchEquiv :
        CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)) x))
  simp [switchautSwitchedEquiv_apply, skew_coe_toLinearEquiv_symm]

private def pullbackCocycle (φ : CompatibleLieEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) : CompatibleTwoCocycle R L V :=
  CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ ω.val₁ (φ x) (φ y)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    { toFun := fun x ↦
        { toFun := fun y ↦ ω.val₂ (φ x) (φ y)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    (fun _ ↦ by simp)
    (fun _ ↦ by simp)
    (fun x y z ↦ by simpa using ω.cocycle₁_id (φ x) (φ y) (φ z))
    (fun x y z ↦ by simpa using ω.cocycle₂_id (φ x) (φ y) (φ z))
    (fun x y z ↦ by simpa using ω.mixed_cocycle (φ x) (φ y) (φ z))

/-- **Proposition 4.2(a)**: an isomorphism `φ : L ≃ L'` induces an `R`-linear isomorphism
`Z²(L', V) ≃ₗ[R] Z²(L, V)` given by `ω ↦ ω ∘ (φ × φ)`. -/
def switchcohomEquiv (φ : CompatibleLieEquiv R L L') :
    CompatibleTwoCocycle R L' V ≃ₗ[R] CompatibleTwoCocycle R L V where
  toFun := pullbackCocycle φ
  invFun := pullbackCocycle φ.symm
  left_inv ω := by ext x y <;> simp [pullbackCocycle]
  right_inv ω := by ext x y <;> simp [pullbackCocycle]
  map_add' ω₁ ω₂ := by ext x y <;> simp [pullbackCocycle]
  map_smul' r ω := by ext x y <;> simp [pullbackCocycle]

@[simp]
theorem switchcohomEquiv_val₁ (φ : CompatibleLieEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) (x y : L) :
    (switchcohomEquiv (V := V) φ ω).val₁ x y = ω.val₁ (φ x) (φ y) := by
  simp [switchcohomEquiv, pullbackCocycle]

@[simp]
theorem switchcohomEquiv_val₂ (φ : CompatibleLieEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) (x y : L) :
    (switchcohomEquiv (V := V) φ ω).val₂ x y = ω.val₂ (φ x) (φ y) := by
  simp [switchcohomEquiv, pullbackCocycle]

/-- `switchcohomEquiv φ` pulls back coboundaries `d₁₂(ψ)` to coboundaries `d₁₂(ψ ∘ φ)`. -/
theorem switchcohomEquiv_d₁₂Compatible (φ : CompatibleLieEquiv R L L') (ψ : L' →ₗ[R] V) :
    switchcohomEquiv (V := V) φ (d₁₂Compatible R L' V ψ) =
      d₁₂Compatible R L V (ψ.comp φ.toLinearEquiv.toLinearMap) := by
  ext x y
  · simp only [switchcohomEquiv_val₁, d₁₂Compatible_val₁, LinearMap.comp_apply]
    change ψ ⁅φ x, φ y⁆₁ = ψ (φ ⁅x, y⁆₁)
    exact congr_arg ψ (φ.map_bracket₁ x y).symm
  · simp only [switchcohomEquiv_val₂, d₁₂Compatible_val₂, LinearMap.comp_apply]
    change ψ ⁅φ x, φ y⁆₂ = ψ (φ ⁅x, y⁆₂)
    exact congr_arg ψ (φ.map_bracket₂ x y).symm

/-- `switchcohomEquiv φ` maps the coboundary submodule `B²(L', V)` onto `B²(L, V)`. -/
theorem map_coboundaryRange_switchcohomEquiv (φ : CompatibleLieEquiv R L L') :
    Submodule.map (switchcohomEquiv (V := V) φ).toLinearMap
        (LinearMap.range (d₁₂Compatible R L' V)) =
      LinearMap.range (d₁₂Compatible R L V) := by
  ext ω
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
    exact ⟨ψ.comp φ.toLinearEquiv.toLinearMap, (switchcohomEquiv_d₁₂Compatible φ ψ).symm⟩
  · rintro ⟨ψ, rfl⟩
    refine ⟨d₁₂Compatible R L' V (ψ.comp φ.symm.toLinearEquiv.toLinearMap),
      ⟨ψ.comp φ.symm.toLinearEquiv.toLinearMap, rfl⟩, ?_⟩
    rw [switchcohomEquiv_d₁₂Compatible]
    congr 1
    ext x
    exact congr_arg ψ (φ.symm_apply_apply x)

private noncomputable def secondCohomologyMapOfEquiv (φ : CompatibleLieEquiv R L L') :
    CompatibleSecondCohomology R L' V →ₗ[R] CompatibleSecondCohomology R L V where
  toFun c :=
    secondCohomologyMk R L V
      (switchcohomEquiv (V := V) φ
        (Classical.choose (secondCohomologyMk_surjective R L' V c)))
  map_add' c₁ c₂ := by
    have h1 := Classical.choose_spec (secondCohomologyMk_surjective R L' V c₁)
    have h2 := Classical.choose_spec (secondCohomologyMk_surjective R L' V c₂)
    have h12 := Classical.choose_spec (secondCohomologyMk_surjective R L' V (c₁ + c₂))
    rw [← map_add]
    rw [secondCohomologyMk_eq_iff]
    have heq : secondCohomologyMk R L' V
          (Classical.choose (secondCohomologyMk_surjective R L' V (c₁ + c₂))) =
        secondCohomologyMk R L' V
          (Classical.choose (secondCohomologyMk_surjective R L' V c₁) +
           Classical.choose (secondCohomologyMk_surjective R L' V c₂)) := by
      rw [map_add, h1, h2, h12]
    rcases (secondCohomologyMk_eq_iff R L' V).mp heq with ⟨ψ, hψ⟩
    refine ⟨ψ.comp φ.toLinearEquiv.toLinearMap, ?_⟩
    rw [← switchcohomEquiv_d₁₂Compatible, hψ, map_sub, map_add]
  map_smul' r c := by
    have h := Classical.choose_spec (secondCohomologyMk_surjective R L' V c)
    have hr := Classical.choose_spec (secondCohomologyMk_surjective R L' V (r • c))
    simp only [RingHom.id_apply]
    rw [← map_smul, secondCohomologyMk_eq_iff]
    have heq : secondCohomologyMk R L' V
          (Classical.choose (secondCohomologyMk_surjective R L' V (r • c))) =
        secondCohomologyMk R L' V
          (r • Classical.choose (secondCohomologyMk_surjective R L' V c)) := by
      rw [map_smul, h, hr]
    rcases (secondCohomologyMk_eq_iff R L' V).mp heq with ⟨ψ, hψ⟩
    refine ⟨ψ.comp φ.toLinearEquiv.toLinearMap, ?_⟩
    rw [← switchcohomEquiv_d₁₂Compatible, hψ, map_sub, map_smul]

private theorem secondCohomologyMapOfEquiv_mk (φ : CompatibleLieEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) :
    secondCohomologyMapOfEquiv (V := V) φ (secondCohomologyMk R L' V ω) =
      secondCohomologyMk R L V (switchcohomEquiv (V := V) φ ω) := by
  dsimp only [secondCohomologyMapOfEquiv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [secondCohomologyMk_eq_iff]
  have h := Classical.choose_spec
    (secondCohomologyMk_surjective R L' V (secondCohomologyMk R L' V ω))
  rcases (secondCohomologyMk_eq_iff R L' V).mp h with ⟨ψ, hψ⟩
  refine ⟨ψ.comp φ.toLinearEquiv.toLinearMap, ?_⟩
  rw [← switchcohomEquiv_d₁₂Compatible, hψ, map_sub]

/-- Induced isomorphism `H²(L', V) ≃ₗ[R] H²(L, V)` for `φ : L ≃ L'`. -/
noncomputable def switchSecondCohomologyEquiv (φ : CompatibleLieEquiv R L L') :
    CompatibleSecondCohomology R L' V ≃ₗ[R] CompatibleSecondCohomology R L V :=
  LinearEquiv.ofLinearMap
    (secondCohomologyMapOfEquiv (V := V) φ)
    (secondCohomologyMapOfEquiv (V := V) φ.symm)
    (LinearMap.ext fun c ↦ by
      rcases secondCohomologyMk_surjective R L V c with ⟨ω, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, secondCohomologyMapOfEquiv_mk]
      congr 1; ext x y <;> simp)
    (LinearMap.ext fun c ↦ by
      rcases secondCohomologyMk_surjective R L' V c with ⟨ω, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, secondCohomologyMapOfEquiv_mk]
      congr 1; ext x y <;> simp)

@[simp]
theorem switchSecondCohomologyEquiv_mk (φ : CompatibleLieEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) :
    switchSecondCohomologyEquiv (V := V) φ (secondCohomologyMk R L' V ω) =
      secondCohomologyMk R L V (switchcohomEquiv (V := V) φ ω) :=
  secondCohomologyMapOfEquiv_mk φ ω

private def skewPullbackCocycle (φ : CompatibleLieSkewEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) : CompatibleTwoCocycle R L V :=
  CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ ω.val₂ (φ x) (φ y)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    { toFun := fun x ↦
        { toFun := fun y ↦ ω.val₁ (φ x) (φ y)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    (fun _ ↦ by simp)
    (fun _ ↦ by simp)
    (fun x y z ↦ by simpa using ω.cocycle₂_id (φ x) (φ y) (φ z))
    (fun x y z ↦ by simpa using ω.cocycle₁_id (φ x) (φ y) (φ z))
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ.map_bracket₂₁, φ.map_bracket₁₂]
      have hm := ω.mixed_cocycle (φ x) (φ y) (φ z)
      calc
        ω.val₂ ⁅φ x, φ y⁆₁ (φ z) + ω.val₂ ⁅φ z, φ x⁆₁ (φ y) + ω.val₂ ⁅φ y, φ z⁆₁ (φ x) +
            ω.val₁ ⁅φ x, φ y⁆₂ (φ z) + ω.val₁ ⁅φ z, φ x⁆₂ (φ y) + ω.val₁ ⁅φ y, φ z⁆₂ (φ x)
          = ω.val₁ ⁅φ x, φ y⁆₂ (φ z) + ω.val₁ ⁅φ z, φ x⁆₂ (φ y) + ω.val₁ ⁅φ y, φ z⁆₂ (φ x) +
            ω.val₂ ⁅φ x, φ y⁆₁ (φ z) + ω.val₂ ⁅φ z, φ x⁆₁ (φ y) + ω.val₂ ⁅φ y, φ z⁆₁ (φ x) := by
          abel
        _ = 0 := hm)

/-- **Proposition 4.2(b)**: a skew-isomorphism `φ : L ≃_s L'` induces an `R`-linear isomorphism
`Z²(L', V) ≃ₗ[R] Z²(L, V)` given by `(ω₁, ω₂) ↦ (ω₂, ω₁) ∘ (φ × φ)`. -/
def switchcohomSkewEquiv (φ : CompatibleLieSkewEquiv R L L') :
    CompatibleTwoCocycle R L' V ≃ₗ[R] CompatibleTwoCocycle R L V where
  toFun := skewPullbackCocycle φ
  invFun := skewPullbackCocycle φ.symm
  left_inv ω := by ext x y <;> simp [skewPullbackCocycle]
  right_inv ω := by ext x y <;> simp [skewPullbackCocycle]
  map_add' ω₁ ω₂ := by ext x y <;> simp [skewPullbackCocycle]
  map_smul' r ω := by ext x y <;> simp [skewPullbackCocycle]

@[simp]
theorem switchcohomSkewEquiv_val₁ (φ : CompatibleLieSkewEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) (x y : L) :
    (switchcohomSkewEquiv (V := V) φ ω).val₁ x y = ω.val₂ (φ x) (φ y) := by
  simp [switchcohomSkewEquiv, skewPullbackCocycle]

@[simp]
theorem switchcohomSkewEquiv_val₂ (φ : CompatibleLieSkewEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) (x y : L) :
    (switchcohomSkewEquiv (V := V) φ ω).val₂ x y = ω.val₁ (φ x) (φ y) := by
  simp [switchcohomSkewEquiv, skewPullbackCocycle]

/-- `switchcohomSkewEquiv φ` pulls back coboundaries `d₁₂(ψ)` to coboundaries `d₁₂(ψ ∘ φ)`. -/
theorem switchcohomSkewEquiv_d₁₂Compatible (φ : CompatibleLieSkewEquiv R L L') (ψ : L' →ₗ[R] V) :
    switchcohomSkewEquiv (V := V) φ (d₁₂Compatible R L' V ψ) =
      d₁₂Compatible R L V (ψ.comp φ.toLinearEquiv.toLinearMap) := by
  ext x y
  · simp only [switchcohomSkewEquiv_val₁, d₁₂Compatible_val₁, d₁₂Compatible_val₂,
      LinearMap.comp_apply]
    exact (congr_arg ψ (φ.map_bracket₁₂ x y)).symm
  · simp only [switchcohomSkewEquiv_val₂, d₁₂Compatible_val₁, d₁₂Compatible_val₂,
      LinearMap.comp_apply]
    exact (congr_arg ψ (φ.map_bracket₂₁ x y)).symm

/-- `switchcohomSkewEquiv φ` maps the coboundary submodule `B²(L', V)` onto `B²(L, V)`. -/
theorem map_coboundaryRange_switchcohomSkewEquiv (φ : CompatibleLieSkewEquiv R L L') :
    Submodule.map (switchcohomSkewEquiv (V := V) φ).toLinearMap
        (LinearMap.range (d₁₂Compatible R L' V)) =
      LinearMap.range (d₁₂Compatible R L V) := by
  ext ω
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
    exact ⟨ψ.comp φ.toLinearEquiv.toLinearMap, (switchcohomSkewEquiv_d₁₂Compatible φ ψ).symm⟩
  · rintro ⟨ψ, rfl⟩
    refine ⟨d₁₂Compatible R L' V (ψ.comp φ.symm.toLinearEquiv.toLinearMap),
      ⟨ψ.comp φ.symm.toLinearEquiv.toLinearMap, rfl⟩, ?_⟩
    rw [switchcohomSkewEquiv_d₁₂Compatible]
    congr 1
    ext x
    exact congr_arg ψ (φ.symm_apply_apply x)

private noncomputable def secondCohomologyMapOfSkewEquiv (φ : CompatibleLieSkewEquiv R L L') :
    CompatibleSecondCohomology R L' V →ₗ[R] CompatibleSecondCohomology R L V where
  toFun c :=
    secondCohomologyMk R L V
      (switchcohomSkewEquiv (V := V) φ
        (Classical.choose (secondCohomologyMk_surjective R L' V c)))
  map_add' c₁ c₂ := by
    have h1 := Classical.choose_spec (secondCohomologyMk_surjective R L' V c₁)
    have h2 := Classical.choose_spec (secondCohomologyMk_surjective R L' V c₂)
    have h12 := Classical.choose_spec (secondCohomologyMk_surjective R L' V (c₁ + c₂))
    rw [← map_add, secondCohomologyMk_eq_iff]
    have heq : secondCohomologyMk R L' V
          (Classical.choose (secondCohomologyMk_surjective R L' V (c₁ + c₂))) =
        secondCohomologyMk R L' V
          (Classical.choose (secondCohomologyMk_surjective R L' V c₁) +
           Classical.choose (secondCohomologyMk_surjective R L' V c₂)) := by
      rw [map_add, h1, h2, h12]
    rcases (secondCohomologyMk_eq_iff R L' V).mp heq with ⟨ψ, hψ⟩
    refine ⟨ψ.comp φ.toLinearEquiv.toLinearMap, ?_⟩
    rw [← switchcohomSkewEquiv_d₁₂Compatible, hψ, map_sub, map_add]
  map_smul' r c := by
    have h := Classical.choose_spec (secondCohomologyMk_surjective R L' V c)
    have hr := Classical.choose_spec (secondCohomologyMk_surjective R L' V (r • c))
    simp only [RingHom.id_apply]
    rw [← map_smul, secondCohomologyMk_eq_iff]
    have heq : secondCohomologyMk R L' V
          (Classical.choose (secondCohomologyMk_surjective R L' V (r • c))) =
        secondCohomologyMk R L' V
          (r • Classical.choose (secondCohomologyMk_surjective R L' V c)) := by
      rw [map_smul, h, hr]
    rcases (secondCohomologyMk_eq_iff R L' V).mp heq with ⟨ψ, hψ⟩
    refine ⟨ψ.comp φ.toLinearEquiv.toLinearMap, ?_⟩
    rw [← switchcohomSkewEquiv_d₁₂Compatible, hψ, map_sub, map_smul]

private theorem secondCohomologyMapOfSkewEquiv_mk (φ : CompatibleLieSkewEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) :
    secondCohomologyMapOfSkewEquiv (V := V) φ (secondCohomologyMk R L' V ω) =
      secondCohomologyMk R L V (switchcohomSkewEquiv (V := V) φ ω) := by
  dsimp only [secondCohomologyMapOfSkewEquiv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [secondCohomologyMk_eq_iff]
  have h := Classical.choose_spec
    (secondCohomologyMk_surjective R L' V (secondCohomologyMk R L' V ω))
  rcases (secondCohomologyMk_eq_iff R L' V).mp h with ⟨ψ, hψ⟩
  refine ⟨ψ.comp φ.toLinearEquiv.toLinearMap, ?_⟩
  rw [← switchcohomSkewEquiv_d₁₂Compatible, hψ, map_sub]

/-- Induced isomorphism `H²(L', V) ≃ₗ[R] H²(L, V)` for a skew-isomorphism `φ : L ≃_s L'`. -/
noncomputable def switchSecondCohomologySkewEquiv (φ : CompatibleLieSkewEquiv R L L') :
    CompatibleSecondCohomology R L' V ≃ₗ[R] CompatibleSecondCohomology R L V :=
  LinearEquiv.ofLinearMap
    (secondCohomologyMapOfSkewEquiv (V := V) φ)
    (secondCohomologyMapOfSkewEquiv (V := V) φ.symm)
    (LinearMap.ext fun c ↦ by
      rcases secondCohomologyMk_surjective R L V c with ⟨ω, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, secondCohomologyMapOfSkewEquiv_mk]
      congr 1; ext x y <;> simp)
    (LinearMap.ext fun c ↦ by
      rcases secondCohomologyMk_surjective R L' V c with ⟨ω, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, secondCohomologyMapOfSkewEquiv_mk]
      congr 1; ext x y <;> simp)

@[simp]
theorem switchSecondCohomologySkewEquiv_mk (φ : CompatibleLieSkewEquiv R L L')
    (ω : CompatibleTwoCocycle R L' V) :
    switchSecondCohomologySkewEquiv (V := V) φ (secondCohomologyMk R L' V ω) =
      secondCohomologyMk R L V (switchcohomSkewEquiv (V := V) φ ω) :=
  secondCohomologyMapOfSkewEquiv_mk φ ω

/-- The canonical switch equivalence `Z²(L, V) ≃ₗ[R] Z²(L^s, V)` sending `(ω₁, ω₂)` to
`(ω₂, ω₁)`. -/
def CompatibleTwoCocycle.switch :
    CompatibleTwoCocycle R L V ≃ₗ[R]
      CompatibleTwoCocycle R (CompatibleLieAlgebra.Switched L) V :=
  (switchcohomSkewEquiv (V := V) (CompatibleLieSkewEquiv.switchEquiv :
    CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L))).symm

@[simp]
theorem CompatibleTwoCocycle.switch_val₁ (ω : CompatibleTwoCocycle R L V)
    (x y : CompatibleLieAlgebra.Switched L) :
    (CompatibleTwoCocycle.switch ω).val₁ x y =
      ω.val₂ ((CompatibleLieSkewEquiv.switchEquiv :
        CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm x)
        ((CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm y) :=
  switchcohomSkewEquiv_val₁ _ ω x y

@[simp]
theorem CompatibleTwoCocycle.switch_val₂ (ω : CompatibleTwoCocycle R L V)
    (x y : CompatibleLieAlgebra.Switched L) :
    (CompatibleTwoCocycle.switch ω).val₂ x y =
      ω.val₁ ((CompatibleLieSkewEquiv.switchEquiv :
        CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm x)
        ((CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm y) :=
  switchcohomSkewEquiv_val₂ _ ω x y

/-- Induced isomorphism `H²(L, V) ≃ₗ[R] H²(L^s, V)` on second compatible cohomology. -/
noncomputable def switchSecondCohomologySwitchedEquiv :
    CompatibleSecondCohomology R L V ≃ₗ[R]
      CompatibleSecondCohomology R (CompatibleLieAlgebra.Switched L) V :=
  (switchSecondCohomologySkewEquiv (V := V) (CompatibleLieSkewEquiv.switchEquiv :
    CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L))).symm

/-- **Proposition 4.3**: `(L^s)_{ω^s} ≅ (L_ω)^s` as compatible Lie algebras over `R`. -/
@[expose]
def switchextEquiv (ω : CompatibleTwoCocycle R L V) :
    CompatibleLieEquiv R
      (CompatibleCentralExtension R (CompatibleLieAlgebra.Switched L) V
        (CompatibleTwoCocycle.switch ω))
      (CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω)) where
  toLinearEquiv :=
    { toFun := fun p ↦
        (CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R (CompatibleCentralExtension R L V ω)
            (CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω)))
          ⟨(CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm p.base, p.fiber⟩
      invFun := fun q ↦
        ⟨(CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L))
            ((CompatibleLieSkewEquiv.switchEquiv :
              CompatibleLieSkewEquiv R (CompatibleCentralExtension R L V ω)
                (CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω))).symm q).base,
          ((CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R (CompatibleCentralExtension R L V ω)
              (CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω))).symm q).fiber⟩
      left_inv := fun p ↦ by simp
      right_inv := fun q ↦ by
        dsimp only
        rw [CompatibleLieSkewEquiv.symm_apply_apply]
        exact CompatibleLieSkewEquiv.apply_symm_apply _ q
      map_add' := fun p₁ p₂ ↦ by
        have hpair :
            (⟨(CompatibleLieSkewEquiv.switchEquiv :
                CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm
                (p₁ + p₂).base, (p₁ + p₂).fiber⟩ : CompatibleCentralExtension R L V ω) =
            ⟨(CompatibleLieSkewEquiv.switchEquiv :
                CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm p₁.base,
              p₁.fiber⟩ +
            ⟨(CompatibleLieSkewEquiv.switchEquiv :
                CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm p₂.base,
              p₂.fiber⟩ := by
          ext <;> simp
        rw [hpair, map_add]
      map_smul' := fun r p ↦ by
        have hpair :
            (⟨(CompatibleLieSkewEquiv.switchEquiv :
                CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm
                (r • p).base, (r • p).fiber⟩ : CompatibleCentralExtension R L V ω) =
            r • ⟨(CompatibleLieSkewEquiv.switchEquiv :
                CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm p.base,
              p.fiber⟩ := by
          ext <;> simp
        rw [hpair, map_smul]
        rfl }
  map_bracket₁' := fun p₁ p₂ ↦ by
    have hpair :
        (⟨(CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm
            ⁅p₁, p₂⁆₁.base, ⁅p₁, p₂⁆₁.fiber⟩ : CompatibleCentralExtension R L V ω) =
        ⁅(⟨(CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm p₁.base,
          p₁.fiber⟩ : CompatibleCentralExtension R L V ω),
          ⟨(CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm p₂.base,
          p₂.fiber⟩⁆₂ := by
      ext
      · simp [CompatibleCentralExtension.bracket₁_apply, CompatibleCentralExtension.bracket₂_apply]
      · simp [CompatibleCentralExtension.bracket₁_apply, CompatibleCentralExtension.bracket₂_apply]
    change (CompatibleLieSkewEquiv.switchEquiv :
        CompatibleLieSkewEquiv R (CompatibleCentralExtension R L V ω)
          (CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω)))
      ⟨(CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm
          ⁅p₁, p₂⁆₁.base, ⁅p₁, p₂⁆₁.fiber⟩ = _
    rw [hpair, CompatibleLieSkewEquiv.map_bracket₂₁]
    rfl
  map_bracket₂' := fun p₁ p₂ ↦ by
    have hpair :
        (⟨(CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm
            ⁅p₁, p₂⁆₂.base, ⁅p₁, p₂⁆₂.fiber⟩ : CompatibleCentralExtension R L V ω) =
        ⁅(⟨(CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm p₁.base,
          p₁.fiber⟩ : CompatibleCentralExtension R L V ω),
          ⟨(CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm p₂.base,
          p₂.fiber⟩⁆₁ := by
      ext
      · simp [CompatibleCentralExtension.bracket₁_apply, CompatibleCentralExtension.bracket₂_apply]
      · simp [CompatibleCentralExtension.bracket₁_apply, CompatibleCentralExtension.bracket₂_apply]
    change (CompatibleLieSkewEquiv.switchEquiv :
        CompatibleLieSkewEquiv R (CompatibleCentralExtension R L V ω)
          (CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω)))
      ⟨(CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm
          ⁅p₁, p₂⁆₂.base, ⁅p₁, p₂⁆₂.fiber⟩ = _
    rw [hpair, CompatibleLieSkewEquiv.map_bracket₁₂]
    rfl

@[simp]
theorem switchextEquiv_apply (ω : CompatibleTwoCocycle R L V)
    (p : CompatibleCentralExtension R (CompatibleLieAlgebra.Switched L) V
      (CompatibleTwoCocycle.switch ω)) :
    switchextEquiv ω p =
      (CompatibleLieSkewEquiv.switchEquiv :
        CompatibleLieSkewEquiv R (CompatibleCentralExtension R L V ω)
          (CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω)))
        ⟨(CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L)).symm p.base, p.fiber⟩ :=
  rfl

@[simp]
theorem switchextEquiv_symm_apply (ω : CompatibleTwoCocycle R L V)
    (q : CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω)) :
    (switchextEquiv ω).symm q =
      ⟨(CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L))
          ((CompatibleLieSkewEquiv.switchEquiv :
            CompatibleLieSkewEquiv R (CompatibleCentralExtension R L V ω)
              (CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω))).symm q).base,
        ((CompatibleLieSkewEquiv.switchEquiv :
          CompatibleLieSkewEquiv R (CompatibleCentralExtension R L V ω)
            (CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω))).symm
          q).fiber⟩ := by
  apply (switchextEquiv ω).toLinearEquiv.injective
  change (switchextEquiv ω) ((switchextEquiv ω).symm q) = (switchextEquiv ω) _
  rw [(switchextEquiv ω).apply_symm_apply, switchextEquiv_apply]
  dsimp only
  rw [CompatibleLieSkewEquiv.symm_apply_apply]
  exact (CompatibleLieSkewEquiv.apply_symm_apply
    (R := R) (L := CompatibleCentralExtension R L V ω)
    (L' := CompatibleLieAlgebra.Switched (CompatibleCentralExtension R L V ω)) _ q).symm

end SwitchCopy

end Papers.arxiv_2406_04036
