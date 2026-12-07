module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sami Mabrouk, Othmen Ncib, "Superalgebras
   with Homogeneous structures of Lie type", arXiv:2407.00618, https://arxiv.org/abs/2407.00618.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Superalgebra.SemiAlternative.Basic

/-!
# Core Definitions for Superalgebras with Homogeneous Structures of Lie Type

This module defines the parity-shifted Koszul sign and the algebraic structures introduced in
Section 2 of Mabrouk and Ncib (`arXiv:2407.00618v1`): Super-associative and supercommutative
superalgebras, left and right Super-Leibniz superalgebras, Super-Lie superalgebras of arbitrary
parity, Super-Lie admissible superalgebras, Super-left-symmetric and Super-right-symmetric
superalgebras, and Super-flexible superalgebras.

## Main declarations

- `shiftedKoszulSign`: the parity-shifted Koszul sign `(-1) ^ ((i + γ) * (j + γ)) : ℤˣ`.
- `IsSuperAssociativeSuper`, `IsSuperCommutativeSuper`: Definition 2.1.
- `IsLeftSuperLeibnizSuper`, `adLeft`, `IsRightSuperLeibnizSuper`, `adRight`: Definitions 2.2–2.3.
- `IsSuperLieSuperalgebra`: Definition 2.4.
- `superLieAdmissibleBracket`, `IsSuperLieAdmissibleSuper`: Definition 2.5.
- `IsSuperLeftSymmetricSuper`, `IsSuperRightSymmetricSuper`: Definition 2.6.
- `IsSuperFlexibleSuper`: Definition 2.7.
- `oppSuperMul`: opposite parity-twisted multiplication used in Proposition 2.1.
-/

public section

namespace Papers.arxiv_2407_00618

open Superalgebra

/-! ### Shifted Koszul sign -/

/-- The parity-shifted Koszul sign `(-1) ^ ((i + γ) * (j + γ)) ∈ ℤˣ` governing a homogeneous
bilinear operation of parity `γ : ZMod 2`. -/
@[expose]
def shiftedKoszulSign (γ i j : ZMod 2) : ℤˣ :=
  koszulSign (i + γ) (j + γ)

theorem shiftedKoszulSign_def (γ i j : ZMod 2) :
    shiftedKoszulSign γ i j = koszulSign (i + γ) (j + γ) := rfl

@[simp]
theorem shiftedKoszulSign_zero (i j : ZMod 2) :
    shiftedKoszulSign 0 i j = koszulSign i j := by
  simp [shiftedKoszulSign]

theorem shiftedKoszulSign_comm (γ i j : ZMod 2) :
    shiftedKoszulSign γ i j = shiftedKoszulSign γ j i :=
  koszulSign_comm (i + γ) (j + γ)

theorem shiftedKoszulSign_mul_self (γ i j : ZMod 2) :
    shiftedKoszulSign γ i j * shiftedKoszulSign γ i j = 1 :=
  koszulSign_mul_self (i + γ) (j + γ)

theorem shiftedKoszulSign_smul_eq_ite {M : Type*} [AddCommGroup M] (γ i j : ZMod 2) (x : M) :
    shiftedKoszulSign γ i j • x = if i + γ = 1 ∧ j + γ = 1 then -x else x :=
  koszulSign_smul_eq_ite (i + γ) (j + γ) x

/-! ### Section 2.1: Super-associative, Super-Leibniz, and Super-Lie superalgebras -/

section HomogeneousBilinearStructures
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- Definition 2.1: a *Super-associative superalgebra*
`(M, mul)` of parity `γ : ZMod 2` is an internally `ZMod 2`-graded `R`-module equipped with a
homogeneous bilinear map `mul` of parity `γ` satisfying `(x · y) · z = x · (y · z)`. -/
@[expose]
def IsSuperAssociativeSuper (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ γ mul ∧ LinearMap.IsAssociative mul

theorem isSuperAssociativeSuper_def (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperAssociativeSuper ℳ γ mul =
      (IsHomogeneousBilinearMap ℳ γ mul ∧ LinearMap.IsAssociative mul) := rfl

@[simp]
theorem isSuperAssociativeSuper_iff {γ : ZMod 2} {mul : M →ₗ[R] M →ₗ[R] M} :
    IsSuperAssociativeSuper ℳ γ mul ↔
      IsHomogeneousBilinearMap ℳ γ mul ∧ ∀ x y z : M, mul (mul x y) z = mul x (mul y z) :=
  Iff.rfl

/-- Definition 2.1 (supercommutativity): a homogeneous bilinear map `mul` of parity `γ` is
*supercommutative* if `mul x y = (-1)^((i+γ)(j+γ)) • mul y x` for `x ∈ ℳ i`, `y ∈ ℳ j`. -/
@[expose]
def IsSuperCommutativeSuper (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ γ mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
      mul x y = shiftedKoszulSign γ i j • mul y x

theorem isSuperCommutativeSuper_def (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperCommutativeSuper ℳ γ mul =
      (IsHomogeneousBilinearMap ℳ γ mul ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
          mul x y = shiftedKoszulSign γ i j • mul y x) := rfl

@[simp]
theorem isSuperCommutativeSuper_iff {γ : ZMod 2} {mul : M →ₗ[R] M →ₗ[R] M} :
    IsSuperCommutativeSuper ℳ γ mul ↔
      IsHomogeneousBilinearMap ℳ γ mul ∧
        ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j →
          mul x y = shiftedKoszulSign γ i j • mul y x :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ hx hy ↦ h₂ hx hy⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ hx hy ↦ h₂ _ _ _ _ hx hy⟩⟩

/-- Definition 2.2: a *left Super-Leibniz superalgebra* of
parity `γ : ZMod 2` satisfies `[x, [y, z]] = [[x, y], z] + (-1)^((i+γ)(j+γ)) [y, [x, z]]`. -/
@[expose]
def IsLeftSuperLeibnizSuper (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ γ br ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
      br x (br y z) = br (br x y) z + shiftedKoszulSign γ i j • br y (br x z)

theorem isLeftSuperLeibnizSuper_def (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) :
    IsLeftSuperLeibnizSuper ℳ γ br =
      (IsHomogeneousBilinearMap ℳ γ br ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
          br x (br y z) = br (br x y) z + shiftedKoszulSign γ i j • br y (br x z)) := rfl

@[simp]
theorem isLeftSuperLeibnizSuper_iff {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M} :
    IsLeftSuperLeibnizSuper ℳ γ br ↔
      IsHomogeneousBilinearMap ℳ γ br ∧
        ∀ (i j : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j →
          br x (br y z) = br (br x y) z + shiftedKoszulSign γ i j • br y (br x z) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ z hx hy ↦ h₂ z hx hy⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ z hx hy ↦ h₂ _ _ _ _ z hx hy⟩⟩

/-- Left adjoint multiplication `ad^L_x(y) = [x, y]` (Eq. (2.3)). -/
@[expose]
def adLeft (br : M →ₗ[R] M →ₗ[R] M) (x : M) : M →ₗ[R] M := br x

theorem adLeft_def (br : M →ₗ[R] M →ₗ[R] M) (x : M) : adLeft br x = br x := rfl

@[simp]
theorem adLeft_apply (br : M →ₗ[R] M →ₗ[R] M) (x y : M) : adLeft br x y = br x y := rfl

/-- Definition 2.3: a *right Super-Leibniz superalgebra* of
parity `γ : ZMod 2` satisfies `[[x, y], z] = [x, [y, z]] + (-1)^((j+γ)(k+γ)) [[x, z], y]`. -/
@[expose]
def IsRightSuperLeibnizSuper (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ γ br ∧
    ∀ ⦃j k : ZMod 2⦄ (x : M) ⦃y z : M⦄, y ∈ ℳ j → z ∈ ℳ k →
      br (br x y) z = br x (br y z) + shiftedKoszulSign γ j k • br (br x z) y

theorem isRightSuperLeibnizSuper_def (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) :
    IsRightSuperLeibnizSuper ℳ γ br =
      (IsHomogeneousBilinearMap ℳ γ br ∧
        ∀ ⦃j k : ZMod 2⦄ (x : M) ⦃y z : M⦄, y ∈ ℳ j → z ∈ ℳ k →
          br (br x y) z = br x (br y z) + shiftedKoszulSign γ j k • br (br x z) y) := rfl

@[simp]
theorem isRightSuperLeibnizSuper_iff {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M} :
    IsRightSuperLeibnizSuper ℳ γ br ↔
      IsHomogeneousBilinearMap ℳ γ br ∧
        ∀ (j k : ZMod 2) (x y z : M), y ∈ ℳ j → z ∈ ℳ k →
          br (br x y) z = br x (br y z) + shiftedKoszulSign γ j k • br (br x z) y :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ x _ _ hy hz ↦ h₂ x hy hz⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ x _ _ hy hz ↦ h₂ _ _ x _ _ hy hz⟩⟩

/-- Right adjoint multiplication `ad^R_x(y) = [y, x]` (Eq. (2.6)). -/
@[expose]
def adRight (br : M →ₗ[R] M →ₗ[R] M) (x : M) : M →ₗ[R] M := br.flip x

theorem adRight_def (br : M →ₗ[R] M →ₗ[R] M) (x : M) : adRight br x = br.flip x := rfl

@[simp]
theorem adRight_apply (br : M →ₗ[R] M →ₗ[R] M) (x y : M) : adRight br x y = br y x := rfl

/-- Definition 2.4: a *Super-Lie superalgebra* `(M, br)` of
parity `γ : ZMod 2` is a `ZMod 2`-graded `R`-module equipped with a homogeneous bilinear bracket
`br` of parity `γ` satisfying graded super-skewsymmetry and the cyclic graded super-Jacobi
identity. -/
@[expose]
def IsSuperLieSuperalgebra (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ γ br ∧
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
      br x y = -(shiftedKoszulSign γ i j • br y x)) ∧
    (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      shiftedKoszulSign γ i k • br x (br y z) +
        shiftedKoszulSign γ j i • br y (br z x) +
        shiftedKoszulSign γ k j • br z (br x y) = 0)

theorem isSuperLieSuperalgebra_def (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) :
    IsSuperLieSuperalgebra ℳ γ br =
      (IsHomogeneousBilinearMap ℳ γ br ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
          br x y = -(shiftedKoszulSign γ i j • br y x)) ∧
        (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          shiftedKoszulSign γ i k • br x (br y z) +
            shiftedKoszulSign γ j i • br y (br z x) +
            shiftedKoszulSign γ k j • br z (br x y) = 0)) := rfl

@[simp]
theorem isSuperLieSuperalgebra_iff {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M} :
    IsSuperLieSuperalgebra ℳ γ br ↔
      IsHomogeneousBilinearMap ℳ γ br ∧
        (∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j →
          br x y = -(shiftedKoszulSign γ i j • br y x)) ∧
        (∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          shiftedKoszulSign γ i k • br x (br y z) +
            shiftedKoszulSign γ j i • br y (br z x) +
            shiftedKoszulSign γ k j • br z (br x y) = 0) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, fun _ _ _ _ hx hy ↦ h₂ hx hy, fun _ _ _ _ _ _ hx hy hz ↦ h₃ hx hy hz⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, fun _ _ _ _ hx hy ↦ h₂ _ _ _ _ hx hy,
     fun _ _ _ _ _ _ hx hy hz ↦ h₃ _ _ _ _ _ _ hx hy hz⟩⟩

/-- Definition 2.6(1): a *Super-left-symmetric superalgebra* of parity
`γ : ZMod 2` satisfies `ass_mul(x, y, z) = (-1)^((i+γ)(j+γ)) ass_mul(y, x, z)`. -/
@[expose]
def IsSuperLeftSymmetricSuper (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ γ mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
      LinearMap.mulAssociator mul x y z =
        shiftedKoszulSign γ i j • LinearMap.mulAssociator mul y x z

theorem isSuperLeftSymmetricSuper_def (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperLeftSymmetricSuper ℳ γ mul =
      (IsHomogeneousBilinearMap ℳ γ mul ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
          LinearMap.mulAssociator mul x y z =
            shiftedKoszulSign γ i j • LinearMap.mulAssociator mul y x z) := rfl

@[simp]
theorem isSuperLeftSymmetricSuper_iff {γ : ZMod 2} {mul : M →ₗ[R] M →ₗ[R] M} :
    IsSuperLeftSymmetricSuper ℳ γ mul ↔
      IsHomogeneousBilinearMap ℳ γ mul ∧
        ∀ (i j : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j →
          LinearMap.mulAssociator mul x y z =
            shiftedKoszulSign γ i j • LinearMap.mulAssociator mul y x z :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ z hx hy ↦ h₂ z hx hy⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ z hx hy ↦ h₂ _ _ _ _ z hx hy⟩⟩

/-- Definition 2.6(2): a *Super-right-symmetric superalgebra* of parity
`γ : ZMod 2` satisfies `ass_mul(x, y, z) = (-1)^((j+γ)(k+γ)) ass_mul(x, z, y)`. -/
@[expose]
def IsSuperRightSymmetricSuper (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ γ mul ∧
    ∀ ⦃j k : ZMod 2⦄ (x : M) ⦃y z : M⦄, y ∈ ℳ j → z ∈ ℳ k →
      LinearMap.mulAssociator mul x y z =
        shiftedKoszulSign γ j k • LinearMap.mulAssociator mul x z y

theorem isSuperRightSymmetricSuper_def (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperRightSymmetricSuper ℳ γ mul =
      (IsHomogeneousBilinearMap ℳ γ mul ∧
        ∀ ⦃j k : ZMod 2⦄ (x : M) ⦃y z : M⦄, y ∈ ℳ j → z ∈ ℳ k →
          LinearMap.mulAssociator mul x y z =
            shiftedKoszulSign γ j k • LinearMap.mulAssociator mul x z y) := rfl

@[simp]
theorem isSuperRightSymmetricSuper_iff {γ : ZMod 2} {mul : M →ₗ[R] M →ₗ[R] M} :
    IsSuperRightSymmetricSuper ℳ γ mul ↔
      IsHomogeneousBilinearMap ℳ γ mul ∧
        ∀ (j k : ZMod 2) (x y z : M), y ∈ ℳ j → z ∈ ℳ k →
          LinearMap.mulAssociator mul x y z =
            shiftedKoszulSign γ j k • LinearMap.mulAssociator mul x z y :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ x _ _ hy hz ↦ h₂ x hy hz⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ x _ _ hy hz ↦ h₂ _ _ x _ _ hy hz⟩⟩

/-- Definition 2.7: a *Super-flexible superalgebra* of parity `γ : ZMod 2` satisfies
`ass_mul(x, y, z) = (-1)^((i+γ)(j+k) + (j+γ)(k+γ)) ass_mul(z, y, x)`. -/
@[expose]
def IsSuperFlexibleSuper (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ γ mul ∧
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      LinearMap.mulAssociator mul x y z =
        (koszulSign (i + γ) (j + k) * koszulSign (j + γ) (k + γ)) •
          LinearMap.mulAssociator mul z y x

theorem isSuperFlexibleSuper_def (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperFlexibleSuper ℳ γ mul =
      (IsHomogeneousBilinearMap ℳ γ mul ∧
        ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          LinearMap.mulAssociator mul x y z =
            (koszulSign (i + γ) (j + k) * koszulSign (j + γ) (k + γ)) •
              LinearMap.mulAssociator mul z y x) := rfl

@[simp]
theorem isSuperFlexibleSuper_iff {γ : ZMod 2} {mul : M →ₗ[R] M →ₗ[R] M} :
    IsSuperFlexibleSuper ℳ γ mul ↔
      IsHomogeneousBilinearMap ℳ γ mul ∧
        ∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          LinearMap.mulAssociator mul x y z =
            (koszulSign (i + γ) (j + k) * koszulSign (j + γ) (k + γ)) •
              LinearMap.mulAssociator mul z y x :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ _ _ hx hy hz ↦ h₂ hx hy hz⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ _ _ hx hy hz ↦ h₂ _ _ _ _ _ _ hx hy hz⟩⟩

end HomogeneousBilinearStructures

/-! ### Super-Lie admissible bracket and parity-twisted opposite multiplication -/

section AdmissibleAndOpp
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- The parity-twisted opposite multiplication `x ◁ y = (-1)^((i+γ)(j+γ)) (y ▷ x)` from
Proposition 2.1, extended bilinearly to all of `M`. -/
@[expose]
def oppSuperMul (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R
    (fun x y ↦
      shiftedKoszulSign γ 0 0 • mul (proj ℳ 0 y) (proj ℳ 0 x) +
      shiftedKoszulSign γ 0 1 • mul (proj ℳ 1 y) (proj ℳ 0 x) +
      shiftedKoszulSign γ 1 0 • mul (proj ℳ 0 y) (proj ℳ 1 x) +
      shiftedKoszulSign γ 1 1 • mul (proj ℳ 1 y) (proj ℳ 1 x))
    (fun x₁ x₂ y ↦ by
      simp only [map_add, smul_add]
      abel)
    (fun r x y ↦ by
      simp only [map_smul, smul_add]
      simp only [smul_comm _ r])
    (fun x y₁ y₂ ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]
      abel)
    (fun r x y ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_add]
      simp only [smul_comm _ r])

theorem oppSuperMul_apply_of_mem (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    oppSuperMul ℳ γ mul x y = shiftedKoszulSign γ i j • mul y x := by
  simp only [oppSuperMul, LinearMap.mk₂_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
        proj_of_mem_ne ℳ hx (by decide : (0 : ZMod 2) ≠ 1),
        proj_of_mem_ne ℳ hy (by decide : (0 : ZMod 2) ≠ 1)]
    · simp [proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
        proj_of_mem_ne ℳ hx (by decide : (0 : ZMod 2) ≠ 1),
        proj_of_mem_ne ℳ hy (by decide : (1 : ZMod 2) ≠ 0)]
  · rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
        proj_of_mem_ne ℳ hx (by decide : (1 : ZMod 2) ≠ 0),
        proj_of_mem_ne ℳ hy (by decide : (0 : ZMod 2) ≠ 1)]
    · simp [proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
        proj_of_mem_ne ℳ hx (by decide : (1 : ZMod 2) ≠ 0),
        proj_of_mem_ne ℳ hy (by decide : (1 : ZMod 2) ≠ 0)]

/-- The parity-shifted supercommutator `[x, y] = mul x y - (-1)^((i+γ)(j+γ)) mul y x`
(Eq. (2.10)), extended bilinearly to all of `M`. -/
@[expose]
def superLieAdmissibleBracket (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) :
    M →ₗ[R] M →ₗ[R] M :=
  mul - oppSuperMul ℳ γ mul

theorem superLieAdmissibleBracket_def (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) :
    superLieAdmissibleBracket ℳ γ mul = mul - oppSuperMul ℳ γ mul := rfl

theorem superLieAdmissibleBracket_apply_of_mem (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    superLieAdmissibleBracket ℳ γ mul x y =
      mul x y - shiftedKoszulSign γ i j • mul y x := by
  simp [superLieAdmissibleBracket, oppSuperMul_apply_of_mem ℳ γ mul hx hy]

/-- Definition 2.5: `(M, mul)` is a *Super-Lie admissible
superalgebra* of parity `γ : ZMod 2` if `mul` is homogeneous of parity `γ` and its parity-shifted
supercommutator `superLieAdmissibleBracket ℳ γ mul` defines a Super-Lie superalgebra. -/
@[expose]
def IsSuperLieAdmissibleSuper (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ γ mul ∧
    IsSuperLieSuperalgebra ℳ γ (superLieAdmissibleBracket ℳ γ mul)

theorem isSuperLieAdmissibleSuper_def (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperLieAdmissibleSuper ℳ γ mul =
      (IsHomogeneousBilinearMap ℳ γ mul ∧
        IsSuperLieSuperalgebra ℳ γ (superLieAdmissibleBracket ℳ γ mul)) := rfl

end AdmissibleAndOpp

end Papers.arxiv_2407_00618
