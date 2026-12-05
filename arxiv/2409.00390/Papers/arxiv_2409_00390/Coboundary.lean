module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v1,
   https://arxiv.org/abs/2409.00390v1, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.Bialgebras

/-!
# Coboundary Nearly Associative Bialgebras and the LR-Yang–Baxter Equation

Formalization of Section 7 (Part 1a: tensor-leg operators, the `LR`-Yang–Baxter equation,
coboundary comultiplication `coboundaryComul r`, adjoint operators, and the definition of
coboundary nearly associative bialgebras) of E. Barreiro, S. Benayadi, and C. Rizzo
(`arXiv:2409.00390v1`, `main.tex` lines `1592–1811`) under standard
Lean axioms. Coalgebra and bialgebra characterizations (Propositions 7.1 and 7.3, Theorem 7.10,
and Corollaries 7.16–7.17) live in `Papers.arxiv_2409_00390.CoboundaryBialgebras`.

## Main declarations

- **Tensor legs, `LRYBE`, coboundary comultiplication & adjoints (`main.tex:1600–1620, 1806`)**:
  `fourIdShift`, `fourMidAssoc`, `leg12Mul23`, `leg13Mul12`, `leg23Mul13`, `lrYBETensor`,
  `IsLRYBESolution`, `coboundaryComul`, `adLinear`, `dualAdLinear`, `IsCoboundaryNABialgebra`,
  `PrintedCoboundaryNearlyCoassoc`.

## Formalization Notes

- **Nearly coassociative operator equation (`main.tex:1625, 1863, 2031`)**:
  `PrintedCoboundaryNearlyCoassoc` captures the printed operator equation using `ξ`
  (`(TensorProduct.cyclicPermRight R A).symm`) instead of `ξ⁻¹`; the repaired characterizations are
  proved in `Papers.arxiv_2409_00390.CoboundaryBialgebras`.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

/-! ### 1. Tensor-leg operations, `LRYBE`, coboundary comultiplication, and adjoints -/

section FourTensorMaps

variable (R A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Four-tensor permutation `id ⊗ ξ` sending `(a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d)` to
`(a ⊗ₜ c) ⊗ₜ (d ⊗ₜ b)`. -/
def fourIdShift : (A ⊗[R] A) ⊗[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
    (TensorProduct.cyclicPermRight R A).symm.toLinearMap.lTensor A ∘ₗ
    (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap

/-- Definitional formula for `fourIdShift`. -/
theorem fourIdShift_def : fourIdShift R A =
    (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
      (TensorProduct.cyclicPermRight R A).symm.toLinearMap.lTensor A ∘ₗ
      (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap := by rfl

@[simp, grind =] theorem fourIdShift_tmul (a b c d : A) :
    fourIdShift R A ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)) = (a ⊗ₜ[R] c) ⊗ₜ[R] (d ⊗ₜ[R] b) := by
  simp [fourIdShift_def]

/-- Four-tensor reassociation sending `(a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d)` to `a ⊗ₜ ((b ⊗ₜ c) ⊗ₜ d)`. -/
def fourMidAssoc : (A ⊗[R] A) ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] ((A ⊗[R] A) ⊗[R] A) :=
  (TensorProduct.assoc R A A A).symm.toLinearMap.lTensor A ∘ₗ
    (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap

/-- Definitional formula for `fourMidAssoc`. -/
theorem fourMidAssoc_def : fourMidAssoc R A =
    (TensorProduct.assoc R A A A).symm.toLinearMap.lTensor A ∘ₗ
      (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap := by rfl

@[simp, grind =] theorem fourMidAssoc_tmul (a b c d : A) :
    fourMidAssoc R A ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)) = a ⊗ₜ[R] ((b ⊗ₜ[R] c) ⊗ₜ[R] d) := by
  simp [fourMidAssoc_def]

end FourTensorMaps

section TensorLegs

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Tensor-leg bilinear map `r₁₂ s₂₃` sending `(a ⊗ₜ b) (c ⊗ₜ d)` to `a ⊗ₜ ((b * c) ⊗ₜ d)`. -/
def leg12Mul23 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  TensorProduct.curry (((LinearMap.mul' R A).rTensor A).lTensor A ∘ₗ fourMidAssoc R A)

/-- Definitional formula for `leg12Mul23`. -/
theorem leg12Mul23_def : leg12Mul23 R A =
    TensorProduct.curry (((LinearMap.mul' R A).rTensor A).lTensor A ∘ₗ fourMidAssoc R A) := by rfl

@[simp, grind =] theorem leg12Mul23_tmul (a b c d : A) :
    leg12Mul23 R A (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] ((b * c) ⊗ₜ[R] d) := by
  simp [leg12Mul23_def]

/-- Tensor-leg bilinear map `r₁₃ s₁₂` sending `(a ⊗ₜ b) (c ⊗ₜ d)` to `(a * c) ⊗ₜ (d ⊗ₜ b)`. -/
def leg13Mul12 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  TensorProduct.curry
    (TensorProduct.map (LinearMap.mul' R A) (TensorProduct.comm R A A).toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap)

/-- Definitional formula for `leg13Mul12`. -/
theorem leg13Mul12_def : leg13Mul12 R A = TensorProduct.curry
    (TensorProduct.map (LinearMap.mul' R A) (TensorProduct.comm R A A).toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap) := by rfl

@[simp, grind =] theorem leg13Mul12_tmul (a b c d : A) :
    leg13Mul12 R A (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = (a * c) ⊗ₜ[R] (d ⊗ₜ[R] b) := by
  simp [leg13Mul12_def]

/-- Tensor-leg bilinear map `r₂₃ s₁₃` sending `(a ⊗ₜ b) (c ⊗ₜ d)` to `c ⊗ₜ (a ⊗ₜ (b * d))`. -/
def leg23Mul13 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  TensorProduct.curry ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.comm R A A).toLinearMap (LinearMap.mul' R A) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap)

/-- Definitional formula for `leg23Mul13`. -/
theorem leg23Mul13_def : leg23Mul13 R A = TensorProduct.curry
    ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.comm R A A).toLinearMap (LinearMap.mul' R A) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap) := by rfl

@[simp, grind =] theorem leg23Mul13_tmul (a b c d : A) :
    leg23Mul13 R A (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ[R] (a ⊗ₜ[R] (b * d)) := by
  simp [leg23Mul13_def]

end TensorLegs

section LRYBE

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The `LR`-Yang–Baxter tensor `LR(r) = r₁₂ r₂₃ - r₁₃ r₁₂ - r₂₃ r₁₃` (`main.tex:1609`). -/
def lrYBETensor (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  leg12Mul23 R A r r - leg13Mul12 R A r r - leg23Mul13 R A r r

/-- Definitional formula for `lrYBETensor`. -/
theorem lrYBETensor_def (r : A ⊗[R] A) :
    lrYBETensor R A r = leg12Mul23 R A r r - leg13Mul12 R A r r - leg23Mul13 R A r r := by rfl

@[simp, grind =] theorem lrYBETensor_zero : lrYBETensor R A (0 : A ⊗[R] A) = 0 := by
  simp [lrYBETensor_def]

@[simp, grind =] theorem lrYBETensor_neg (r : A ⊗[R] A) :
    lrYBETensor R A (-r) = lrYBETensor R A r := by
  simp [lrYBETensor_def]

/-- Definition 7.12 (`def: LR(r)`, `main.tex:1992`): `r : A ⊗[R] A` solves the *`LR`-Yang–Baxter
equation* (*LRYBE*) if `lrYBETensor R A r = 0`. -/
def IsLRYBESolution (r : A ⊗[R] A) : Prop := lrYBETensor R A r = 0

/-- Definitional formula for `IsLRYBESolution`. -/
theorem isLRYBESolution_def (r : A ⊗[R] A) :
    IsLRYBESolution R A r = (lrYBETensor R A r = 0) := by rfl

@[simp, grind =] theorem isLRYBESolution_iff (r : A ⊗[R] A) :
    IsLRYBESolution R A r ↔ lrYBETensor R A r = 0 := by rfl

/-- The zero tensor solves the `LR`-Yang–Baxter equation. -/
theorem isLRYBESolution_zero : IsLRYBESolution R A (0 : A ⊗[R] A) := lrYBETensor_zero R A

/-- Negating `r` preserves solutions of the `LR`-Yang–Baxter equation. -/
theorem isLRYBESolution_neg_iff (r : A ⊗[R] A) :
    IsLRYBESolution R A (-r) ↔ IsLRYBESolution R A r := by simp

end LRYBE

section CoboundaryComul

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Coboundary comultiplication `Δ_r(x) = (L_x ⊗ id)(r) - (id ⊗ R_x)(r)` (`main.tex:1616`). -/
def coboundaryComul (r : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun x := (LinearMap.mulLeft R x).rTensor A r - (LinearMap.mulRight R x).lTensor A r
  map_add' x y := by
    change (LinearMap.mul R A (x + y)).rTensor A r -
        ((LinearMap.mul R A).flip (x + y)).lTensor A r =
      ((LinearMap.mul R A x).rTensor A r - ((LinearMap.mul R A).flip x).lTensor A r) +
        ((LinearMap.mul R A y).rTensor A r - ((LinearMap.mul R A).flip y).lTensor A r)
    simp only [map_add, LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.add_apply]; abel
  map_smul' c x := by
    change (LinearMap.mul R A (c • x)).rTensor A r -
        ((LinearMap.mul R A).flip (c • x)).lTensor A r =
      c • ((LinearMap.mul R A x).rTensor A r - ((LinearMap.mul R A).flip x).lTensor A r)
    simp only [map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply,
      smul_sub]

/-- Definitional formula for `coboundaryComul`. -/
theorem coboundaryComul_def (r : A ⊗[R] A) (x : A) :
    coboundaryComul r x =
      (LinearMap.mulLeft R x).rTensor A r - (LinearMap.mulRight R x).lTensor A r := by rfl

@[simp, grind =] theorem coboundaryComul_apply (r : A ⊗[R] A) (x : A) :
    coboundaryComul r x =
      (LinearMap.mulLeft R x).rTensor A r - (LinearMap.mulRight R x).lTensor A r := by rfl

/-- Evaluation of `coboundaryComul` on a pure tensor `a ⊗ₜ[R] b`. -/
theorem coboundaryComul_tmul (a b x : A) :
    coboundaryComul (a ⊗ₜ[R] b) x = (x * a) ⊗ₜ[R] b - a ⊗ₜ[R] (b * x) := by
  rw [coboundaryComul_def]; rfl

@[simp] theorem coboundaryComul_zero : coboundaryComul (0 : A ⊗[R] A) = 0 := by ext x; simp

/-- Additivity of `coboundaryComul` in the tensor parameter `r`. -/
theorem coboundaryComul_add (r s : A ⊗[R] A) :
    coboundaryComul (r + s) = coboundaryComul r + coboundaryComul s := by
  ext x; simp only [coboundaryComul_apply, map_add, LinearMap.add_apply]; abel

@[simp] theorem coboundaryComul_neg (r : A ⊗[R] A) :
    coboundaryComul (-r) = -coboundaryComul r := by
  ext x; simp only [coboundaryComul_apply, map_neg, LinearMap.neg_apply]; abel

@[simp] theorem coboundaryComul_sub (r s : A ⊗[R] A) :
    coboundaryComul (r - s) = coboundaryComul r - coboundaryComul s := by
  ext x; simp only [coboundaryComul_apply, map_sub, LinearMap.sub_apply]; abel

/-- Scalar linearity of `coboundaryComul` in the tensor parameter `r`. -/
theorem coboundaryComul_smul (c : R) (r : A ⊗[R] A) :
    coboundaryComul (c • r) = c • coboundaryComul r := by
  ext x; simp only [coboundaryComul_apply, map_smul, LinearMap.smul_apply, smul_sub]

end CoboundaryComul

section AdjointOperators

section Explicit

variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Adjoint operator `ad_x = L_x - R_x` on `A` (`main.tex:1619`). -/
def adLinear : A →ₗ[R] Module.End R A where
  toFun x := LinearMap.mulLeft R x - LinearMap.mulRight R x
  map_add' _ _ := by ext z; simp [add_mul, mul_add]; abel
  map_smul' _ _ := by ext z; simp [smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Definitional formula for `adLinear`. -/
theorem adLinear_def (x : A) : adLinear R x = LinearMap.mulLeft R x - LinearMap.mulRight R x := by
  rfl

/-- Dual adjoint operator `ad^* = L^* - R^* = -(· ∘ ad)` on `Module.Dual R A`
(`main.tex:727, 2297, 2316`). -/
def dualAdLinear : A →ₗ[R] Module.End R (Module.Dual R A) :=
  dualLeftMap (LinearMap.mul R A).flip - dualRightMap (LinearMap.mul R A)

/-- Definitional formula for `dualAdLinear`. -/
theorem dualAdLinear_def :
    dualAdLinear R (A := A) =
      dualLeftMap (LinearMap.mul R A).flip - dualRightMap (LinearMap.mul R A) := by rfl

end Explicit

section Implicit

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

@[simp, grind =] theorem adLinear_apply (x y : A) : adLinear R x y = x * y - y * x := by
  rw [adLinear_def]; rfl

@[simp, grind =] theorem dualAdLinear_apply (x : A) (f : Module.Dual R A) (z : A) :
    dualAdLinear R x f z = f (z * x - x * z) := by
  rw [dualAdLinear_def]; simp [map_sub]

/-- Relation `dualAdLinear R = -(Module.Dual.transpose ∘ₗ adLinear R)`. -/
theorem dualAdLinear_eq_neg_transpose :
    dualAdLinear R (A := A) = -(Module.Dual.transpose ∘ₗ adLinear R) := by
  ext x f z
  simp [Module.Dual.transpose_apply, map_sub]

end Implicit

end AdjointOperators

section CoboundaryBialgebraDef

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Definition 7.5 (`main.tex:1806`): `(A, *, Δ)` is a *coboundary nearly associative bialgebra*
if there exists `r : A ⊗[R] A` with `Δ = coboundaryComul r` and `IsNearlyAssociativeBialgebra Δ`. -/
def IsCoboundaryNABialgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∃ r : A ⊗[R] A, Δ = coboundaryComul r ∧ IsNearlyAssociativeBialgebra Δ

/-- Definitional formula for `IsCoboundaryNABialgebra`. -/
theorem isCoboundaryNABialgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCoboundaryNABialgebra Δ =
      (∃ r : A ⊗[R] A, Δ = coboundaryComul r ∧ IsNearlyAssociativeBialgebra Δ) := by rfl

@[simp, grind =] theorem isCoboundaryNABialgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCoboundaryNABialgebra Δ ↔
      ∃ r : A ⊗[R] A, Δ = coboundaryComul r ∧ IsNearlyAssociativeBialgebra Δ := by rfl

/-- `coboundaryComul r` forms a coboundary nearly associative bialgebra iff it is a nearly
associative bialgebra. -/
theorem isCoboundaryNABialgebra_coboundaryComul (r : A ⊗[R] A) :
    IsCoboundaryNABialgebra (coboundaryComul r) ↔
      IsNearlyAssociativeBialgebra (coboundaryComul r) :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨r, rfl, h⟩⟩

/-- Printed (unrepaired `ξ`) operator equation from `main.tex:1625, 1863, 2031` for
`(coboundaryComul r)`. -/
def PrintedCoboundaryNearlyCoassoc (r : A ⊗[R] A) : Prop :=
  ∀ x : A,
    ((LinearMap.mul' R A ∘ₗ (adLinear R x).rTensor A).rTensor (A ⊗[R] A) +
        TensorProduct.map (LinearMap.mul' R A) ((adLinear R x).lTensor A))
        (fourIdShift R A (r ⊗ₜ[R] r)) -
      (((LinearMap.mul' R A ∘ₗ (adLinear R x).lTensor A).rTensor A).lTensor A +
        (TensorProduct.map (LinearMap.mul' R A) (adLinear R x)).lTensor A)
        (fourMidAssoc R A (r ⊗ₜ[R] r)) = 0

/-- Definitional formula for `PrintedCoboundaryNearlyCoassoc`. -/
theorem printedCoboundaryNearlyCoassoc_def (r : A ⊗[R] A) :
    PrintedCoboundaryNearlyCoassoc r = (∀ x : A,
      ((LinearMap.mul' R A ∘ₗ (adLinear R x).rTensor A).rTensor (A ⊗[R] A) +
          TensorProduct.map (LinearMap.mul' R A) ((adLinear R x).lTensor A))
          (fourIdShift R A (r ⊗ₜ[R] r)) -
        (((LinearMap.mul' R A ∘ₗ (adLinear R x).lTensor A).rTensor A).lTensor A +
          (TensorProduct.map (LinearMap.mul' R A) (adLinear R x)).lTensor A)
          (fourMidAssoc R A (r ⊗ₜ[R] r)) = 0) := by rfl

@[simp, grind =] theorem printedCoboundaryNearlyCoassoc_iff (r : A ⊗[R] A) :
    PrintedCoboundaryNearlyCoassoc r ↔ ∀ x : A,
      ((LinearMap.mul' R A ∘ₗ (adLinear R x).rTensor A).rTensor (A ⊗[R] A) +
          TensorProduct.map (LinearMap.mul' R A) ((adLinear R x).lTensor A))
          (fourIdShift R A (r ⊗ₜ[R] r)) -
        (((LinearMap.mul' R A ∘ₗ (adLinear R x).lTensor A).rTensor A).lTensor A +
          (TensorProduct.map (LinearMap.mul' R A) (adLinear R x)).lTensor A)
          (fourMidAssoc R A (r ⊗ₜ[R] r)) = 0 := by rfl

end CoboundaryBialgebraDef

end Papers.arxiv_2409_00390

end
