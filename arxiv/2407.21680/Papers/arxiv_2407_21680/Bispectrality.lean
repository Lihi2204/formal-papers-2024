/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Ignacio Zurrián, "The
   Pascal matrix, commuting tridiagonal operators and Fourier algebras", arXiv:2407.21680,
   https://arxiv.org/abs/2407.21680, DOI: https://doi.org/10.1016/j.laa.2025.09.023. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21680.DifferenceOperators
public import Mathlib.Basic.Complex.Basic

/-!
# Bispectrality of the Pascal Kernel and the Generalized Fourier Map

Formalization of discrete-discrete bispectrality, the bispectrality of the Pascal binomial kernel
`ψ(x, y) = x.choose y`, the left and right bispectral and Fourier subalgebras, the generalized
Fourier algebra anti-isomorphism `b_ψ`, and the action of `b_ψ` on the canonical generators `x`,
`δ_x`, and `x δ_x^*`.

## Main declarations

* `actLeftKernel`, `actRightKernel`, `IsBispectralKernel`, `IsNontriviallyBispectralKernel`,
  `pascalKernel`: left and right difference operator actions on bivariate kernels `ℕ → ℕ → R`,
  bispectrality predicates over `ℝ`/`ℂ`, and the Pascal binomial kernel.
* `actRightKernel_pascalKernel_eigen`, `actLeftKernel_pascalKernel_eigen`,
  `isNontriviallyBispectralKernel_pascalKernel`, `actLeftKernel_eq_actRightKernel_iff_semiInfMul`:
  bispectrality of the Pascal binomial kernel and matrix intertwining equivalence.
* `leftBispectralSubalgebra`, `rightBispectralSubalgebra`, `leftFourierSubalgebra`,
  `rightFourierSubalgebra`, `pascalFourierMap`, `pascalFourierAlgEquiv`: bispectral and Fourier
  subalgebras and the generalized Fourier anti-isomorphism `b_ψ`.
* `pascalFourierMap_coordDiffOp`, `pascalFourierMap_shiftDiffOp`,
  `pascalFourierMap_coordDiffOp_mul_adjShiftDiffOp`, `adjoin_le_leftFourierSubalgebra`,
  `adjoin_le_rightFourierSubalgebra`: generator images under `b_ψ` and subalgebra inclusions.

## Source correspondence

Corresponds to W. R. Casper and I. Zurrián, *The Pascal Matrix, Commuting Tridiagonal Operators
and Fourier Algebras* (`main.tex`), Section 2.1 and Section 2.2
(lines 430–540):
* Definition 2.1 (`\label{ddef:bispectrality}`, lines 430–434): `IsBispectralKernel`,
  `IsNontriviallyBispectralKernel`.
* Theorem 2.2 (`\label{tthm:bispectral}`, lines 442–447) and matrix bispectrality equivalence
  (line 472): `actRightKernel_pascalKernel_eigen`, `actLeftKernel_pascalKernel_eigen`,
  `isBispectralKernel_pascalKernel`, `isNontriviallyBispectralKernel_pascalKernel`,
  `actLeftKernel_eq_actRightKernel_iff_semiInfMul`.
* Bispectral and Fourier algebras, Equation (`\label{eqn:fourier map}`), Lemma 2.4 (lines 475–526),
  and Equation (`\label{Fourier-gen}`, lines 530–539): `leftBispectralSubalgebra`,
  `rightBispectralSubalgebra`, `leftFourierSubalgebra`, `rightFourierSubalgebra`,
  `pascalFourierMap`, `pascalFourierAlgEquiv`, `actLeftKernel_shiftDiffOp_pascalKernel`,
  `pascalFourierMap_coordDiffOp`, `pascalFourierMap_shiftDiffOp`,
  `pascalFourierMap_coordDiffOp_mul_adjShiftDiffOp`, `adjoin_le_leftFourierSubalgebra`,
  `adjoin_le_rightFourierSubalgebra`.
-/

namespace Papers.arxiv_2407_21680

open scoped Matrix

@[expose] public section

/-! ### 1. Kernel actions, bispectrality, and the Pascal binomial kernel -/

section KernelActions
variable {R : Type*} [CommRing R]

/-- Left action of `L : differenceSubalgebra R` on the first variable `x` of `ψ : ℕ → ℕ → R`. -/
def actLeftKernel (L : differenceSubalgebra R) (ψ : ℕ → ℕ → R) : ℕ → ℕ → R :=
  fun x y ↦ L.1 (fun x' ↦ ψ x' y) x

theorem actLeftKernel_def (L : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actLeftKernel L ψ = fun x y ↦ L.1 (fun x' ↦ ψ x' y) x := rfl
@[simp, grind =] theorem actLeftKernel_apply (L : differenceSubalgebra R) (ψ : ℕ → ℕ → R)
    (x y : ℕ) : actLeftKernel L ψ x y = L.1 (fun x' ↦ ψ x' y) x := rfl

/-- Right action of `M : differenceSubalgebra R` on the second variable `y` of `ψ : ℕ → ℕ → R`. -/
def actRightKernel (M : differenceSubalgebra R) (ψ : ℕ → ℕ → R) : ℕ → ℕ → R :=
  fun x y ↦ M.1 (fun y' ↦ ψ x y') y

theorem actRightKernel_def (M : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actRightKernel M ψ = fun x y ↦ M.1 (fun y' ↦ ψ x y') y := rfl
@[simp, grind =] theorem actRightKernel_apply (M : differenceSubalgebra R) (ψ : ℕ → ℕ → R)
    (x y : ℕ) : actRightKernel M ψ x y = M.1 (fun y' ↦ ψ x y') y := rfl

@[simp] theorem actLeftKernel_one (ψ : ℕ → ℕ → R) : actLeftKernel 1 ψ = ψ := by ext x y; simp
@[simp] theorem actLeftKernel_zero (ψ : ℕ → ℕ → R) : actLeftKernel 0 ψ = 0 := by ext x y; simp
@[simp] theorem actLeftKernel_zero_right (L : differenceSubalgebra R) : actLeftKernel L 0 = 0 := by
  ext x y; change L.1 0 x = 0; rw [map_zero, Pi.zero_apply]
theorem actLeftKernel_mul (L₁ L₂ : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actLeftKernel (L₁ * L₂) ψ = actLeftKernel L₁ (actLeftKernel L₂ ψ) := by ext x y; rfl
theorem actLeftKernel_add_left (L₁ L₂ : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actLeftKernel (L₁ + L₂) ψ = actLeftKernel L₁ ψ + actLeftKernel L₂ ψ := by ext x y; simp
theorem actLeftKernel_sub_left (L₁ L₂ : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actLeftKernel (L₁ - L₂) ψ = actLeftKernel L₁ ψ - actLeftKernel L₂ ψ := by ext x y; simp
theorem actLeftKernel_neg_left (L : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actLeftKernel (-L) ψ = -actLeftKernel L ψ := by ext x y; simp
theorem actLeftKernel_smul_left (c : R) (L : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actLeftKernel (c • L) ψ = c • actLeftKernel L ψ := by ext x y; simp
theorem actLeftKernel_algebraMap (c : R) (ψ : ℕ → ℕ → R) :
    actLeftKernel (algebraMap R (differenceSubalgebra R) c) ψ = c • ψ := by
  rw [Algebra.algebraMap_eq_smul_one, actLeftKernel_smul_left, actLeftKernel_one]

@[simp] theorem actRightKernel_one (ψ : ℕ → ℕ → R) : actRightKernel 1 ψ = ψ := by ext x y; simp
@[simp] theorem actRightKernel_zero (ψ : ℕ → ℕ → R) : actRightKernel 0 ψ = 0 := by ext x y; simp
@[simp] theorem actRightKernel_zero_right (M : differenceSubalgebra R) :
    actRightKernel M 0 = 0 := by ext x y; change M.1 0 y = 0; rw [map_zero, Pi.zero_apply]
theorem actRightKernel_mul (M₁ M₂ : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actRightKernel (M₁ * M₂) ψ = actRightKernel M₁ (actRightKernel M₂ ψ) := by ext x y; rfl
theorem actRightKernel_add_left (M₁ M₂ : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actRightKernel (M₁ + M₂) ψ = actRightKernel M₁ ψ + actRightKernel M₂ ψ := by ext x y; simp
theorem actRightKernel_sub_left (M₁ M₂ : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actRightKernel (M₁ - M₂) ψ = actRightKernel M₁ ψ - actRightKernel M₂ ψ := by ext x y; simp
theorem actRightKernel_neg_left (M : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actRightKernel (-M) ψ = -actRightKernel M ψ := by ext x y; simp
theorem actRightKernel_smul_left (c : R) (M : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actRightKernel (c • M) ψ = c • actRightKernel M ψ := by ext x y; simp
theorem actRightKernel_algebraMap (c : R) (ψ : ℕ → ℕ → R) :
    actRightKernel (algebraMap R (differenceSubalgebra R) c) ψ = c • ψ := by
  rw [Algebra.algebraMap_eq_smul_one, actRightKernel_smul_left, actRightKernel_one]

/-- Matrix representation of `actLeftKernel L ψ` as `π(L) ⋆ Ψ`. -/
theorem actLeftKernel_eq_semiInfMul (L : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    Matrix.of (actLeftKernel L ψ) = Matrix.semiInfMul (diffOpMatrix L) (Matrix.of ψ) := by
  ext x y; simp only [Matrix.of_apply, actLeftKernel_apply, Matrix.semiInfMul_apply]
  exact diffOp_apply_eq_finsum L (fun x' ↦ ψ x' y) x

/-- Matrix representation of `actRightKernel M ψ` as `Ψ ⋆ π(M)ᵀ`. -/
theorem actRightKernel_eq_semiInfMul (M : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    Matrix.of (actRightKernel M ψ) = Matrix.semiInfMul (Matrix.of ψ) (diffOpMatrix M)ᵀ := by
  ext x y
  simp only [Matrix.of_apply, actRightKernel_apply, Matrix.semiInfMul_apply, Matrix.transpose_apply]
  rw [diffOp_apply_eq_finsum M (fun y' ↦ ψ x y') y]
  exact finsum_congr fun _ ↦ mul_comm _ _

/-- Left difference-operator actions in `x` commute with right difference-operator actions in `y`.
-/
theorem actLeftKernel_actRightKernel_comm (L M : differenceSubalgebra R) (ψ : ℕ → ℕ → R) :
    actLeftKernel L (actRightKernel M ψ) = actRightKernel M (actLeftKernel L ψ) := by
  apply Matrix.of.injective
  have hcol : (diffOpMatrix M)ᵀ.IsColFiniteMatrix :=
    Matrix.isColFiniteMatrix_transpose_iff.mpr (isRowFiniteMatrix_diffOpMatrix M)
  rw [actLeftKernel_eq_semiInfMul, actRightKernel_eq_semiInfMul,
    actRightKernel_eq_semiInfMul, actLeftKernel_eq_semiInfMul,
    Matrix.semiInfMul_assoc_of_rowFinite_colFinite (isRowFiniteMatrix_diffOpMatrix L)
      (Matrix.of ψ) hcol]

end KernelActions

section BispectralityReal

/-- A kernel `ψ : ℕ → ℕ → ℝ` is bispectral (in the literal sense of the source definition) if there
exist real difference operators `L` in `x` and `M` in `y` together with complex eigenvalue
functions `f, g : ℕ → ℂ` such that `L · ψ = g(y) ψ` and `M · ψ = f(x) ψ`. -/
def IsBispectralKernel (ψ : ℕ → ℕ → ℝ) : Prop :=
  ∃ (L M : differenceSubalgebra ℝ) (f g : ℕ → ℂ),
    (∀ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) = g y * (ψ x y : ℂ)) ∧
      (∀ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) = f x * (ψ x y : ℂ))

theorem isBispectralKernel_def (ψ : ℕ → ℕ → ℝ) :
    IsBispectralKernel ψ =
      ∃ (L M : differenceSubalgebra ℝ) (f g : ℕ → ℂ),
        (∀ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) = g y * (ψ x y : ℂ)) ∧
          (∀ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) = f x * (ψ x y : ℂ)) := rfl

@[grind =] theorem isBispectralKernel_iff {ψ : ℕ → ℕ → ℝ} :
    IsBispectralKernel ψ ↔
      ∃ (L M : differenceSubalgebra ℝ) (f g : ℕ → ℂ),
        (∀ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) = g y * (ψ x y : ℂ)) ∧
          (∀ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) = f x * (ψ x y : ℂ)) := Iff.rfl

/-- Without a non-scalar / non-constancy condition on the eigenvalue functions, every kernel
`ψ : ℕ → ℕ → ℝ` trivially satisfies `IsBispectralKernel ψ` via zero operators and zero eigenvalues.
-/
theorem isBispectralKernel_every (ψ : ℕ → ℕ → ℝ) : IsBispectralKernel ψ :=
  ⟨0, 0, 0, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- A kernel `ψ : ℕ → ℕ → ℝ` is nontrivially bispectral if there exist difference operators
`L` in `x` and `M` in `y` and eigenvalue functions `f, g : ℕ → ℂ` satisfying `L · ψ = g(y) ψ` and
`M · ψ = f(x) ψ` such that neither `L · ψ` nor `M · ψ` reduces to a constant scalar multiple of `ψ`.
-/
def IsNontriviallyBispectralKernel (ψ : ℕ → ℕ → ℝ) : Prop :=
  ∃ (L M : differenceSubalgebra ℝ) (f g : ℕ → ℂ),
    (∀ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) = g y * (ψ x y : ℂ)) ∧
      (∀ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) = f x * (ψ x y : ℂ)) ∧
      (∀ c : ℂ, ∃ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) ≠ c * (ψ x y : ℂ)) ∧
      (∀ c : ℂ, ∃ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) ≠ c * (ψ x y : ℂ))

theorem isNontriviallyBispectralKernel_def (ψ : ℕ → ℕ → ℝ) :
    IsNontriviallyBispectralKernel ψ =
      ∃ (L M : differenceSubalgebra ℝ) (f g : ℕ → ℂ),
        (∀ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) = g y * (ψ x y : ℂ)) ∧
          (∀ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) = f x * (ψ x y : ℂ)) ∧
          (∀ c : ℂ, ∃ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) ≠ c * (ψ x y : ℂ)) ∧
          (∀ c : ℂ, ∃ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) ≠ c * (ψ x y : ℂ)) := rfl

@[grind =] theorem isNontriviallyBispectralKernel_iff {ψ : ℕ → ℕ → ℝ} :
    IsNontriviallyBispectralKernel ψ ↔
      ∃ (L M : differenceSubalgebra ℝ) (f g : ℕ → ℂ),
        (∀ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) = g y * (ψ x y : ℂ)) ∧
          (∀ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) = f x * (ψ x y : ℂ)) ∧
          (∀ c : ℂ, ∃ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) ≠ c * (ψ x y : ℂ)) ∧
          (∀ c : ℂ, ∃ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) ≠ c * (ψ x y : ℂ)) := Iff.rfl

/-- Every nontrivially bispectral kernel is bispectral. -/
theorem IsNontriviallyBispectralKernel.isBispectralKernel {ψ : ℕ → ℕ → ℝ}
    (hψ : IsNontriviallyBispectralKernel ψ) : IsBispectralKernel ψ := by
  obtain ⟨L, M, f, g, hL, hM, _, _⟩ := hψ; exact ⟨L, M, f, g, hL, hM⟩

/-- The identically zero kernel is not nontrivially bispectral. -/
theorem not_isNontriviallyBispectralKernel_zero : ¬ IsNontriviallyBispectralKernel 0 := by
  rintro ⟨L, _, _, _, _, _, hLne, _⟩
  obtain ⟨x, y, hne⟩ := hLne 0
  exact hne (by rw [actLeftKernel_zero_right]; simp)

/-- The constant kernel `(x, y) ↦ 1` is not nontrivially bispectral. -/
theorem not_isNontriviallyBispectralKernel_const_one :
    ¬ IsNontriviallyBispectralKernel (fun _ _ ↦ 1) := by
  rintro ⟨L, _, _, g, hL, _, hLne, _⟩
  obtain ⟨x, y, hne⟩ := hLne (g 0)
  have hx0 : ((actLeftKernel L (fun _ _ ↦ 1) x 0 : ℝ) : ℂ) = g 0 := by simpa using hL x 0
  have hxy : actLeftKernel L (fun _ _ ↦ 1) x y = actLeftKernel L (fun _ _ ↦ 1) x 0 := rfl
  exact hne (by rw [hxy, hx0]; simp)

end BispectralityReal

section PascalKernelExplicitR
variable (R : Type*) [CommRing R]

/-- The Pascal binomial kernel `ψ(x, y) = x.choose y` valued in `R`. -/
def pascalKernel (x y : ℕ) : R := (Nat.choose x y : R)
theorem pascalKernel_def : pascalKernel R = fun x y ↦ (Nat.choose x y : R) := rfl
@[simp, grind =] theorem pascalKernel_apply (x y : ℕ) :
    pascalKernel R x y = (Nat.choose x y : R) := rfl
@[simp] theorem matrix_of_pascalKernel :
    Matrix.of (pascalKernel R) = Matrix.lowerPascalInf R := by
  ext x y; simp [Matrix.lowerPascalInf_apply]

end PascalKernelExplicitR

end

public section

section PascalBispectral
variable {R : Type*} [CommRing R]

private lemma nat_pascal_right_eigen (x y : ℕ) :
    (y + 1) * x.choose (y + 1) + y * x.choose y = x * x.choose y := by
  rcases le_or_gt y x with hyx | hxy
  · calc
      (y + 1) * x.choose (y + 1) + y * x.choose y
          = x.choose (y + 1) * (y + 1) + x.choose y * y := by ac_rfl
      _ = x.choose y * (x - y) + x.choose y * y := by rw [Nat.choose_succ_right_eq]
      _ = x.choose y * (x - y + y) := (Nat.mul_add _ _ _).symm
      _ = x * x.choose y := by rw [Nat.sub_add_cancel hyx, Nat.mul_comm]
  · rw [Nat.choose_eq_zero_of_lt hxy, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hxy)]; simp

private lemma nat_pascal_left_step (m y : ℕ) :
    (m + 1) * m.choose y + y * (m + 1).choose y = (m + 1) * (m + 1).choose y := by
  rcases le_or_gt y (m + 1) with hym | hmy
  · calc
      (m + 1) * m.choose y + y * (m + 1).choose y
          = m.choose y * (m + 1) + (m + 1).choose y * y := by ac_rfl
      _ = (m + 1).choose y * (m + 1 - y) + (m + 1).choose y * y := by rw [Nat.choose_mul_succ_eq]
      _ = (m + 1).choose y * (m + 1 - y + y) := (Nat.mul_add _ _ _).symm
      _ = (m + 1) * (m + 1).choose y := by rw [Nat.sub_add_cancel hym, Nat.mul_comm]
  · rw [Nat.choose_eq_zero_of_lt hmy, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_lt hmy)]; simp

/-- Right bispectral eigenfunction equation `((y + 1) δ_y + y) ψ(x, y) = x ψ(x, y)` for the Pascal
kernel over any commutative ring `R`. -/
theorem actRightKernel_pascalKernel_eigen (x y : ℕ) :
    actRightKernel ((coordDiffOp R + 1) * shiftDiffOp R + coordDiffOp R) (pascalKernel R) x y =
      (x : R) * pascalKernel R x y := by
  have hcast := congr_arg (Nat.cast : ℕ → R) (nat_pascal_right_eigen x y)
  push_cast at hcast
  simpa only [actRightKernel_apply, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one,
    LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, one_apply_eq_self, coordDiffOp_apply,
    shiftDiffOp_apply, pascalKernel_apply, add_mul, one_mul] using hcast

/-- Left bispectral eigenfunction equation `(x - x δ_x^*) ψ(x, y) = y ψ(x, y)` for the Pascal
kernel over any commutative ring `R`. -/
theorem actLeftKernel_pascalKernel_eigen (x y : ℕ) :
    actLeftKernel (coordDiffOp R - coordDiffOp R * adjShiftDiffOp R) (pascalKernel R) x y =
      (y : R) * pascalKernel R x y := by
  cases x with
  | zero => cases y <;> simp
  | succ m =>
    have hcast := congr_arg (Nat.cast : ℕ → R) (nat_pascal_left_step m y)
    push_cast at hcast
    simp only [actLeftKernel_apply, Subalgebra.coe_sub, Subalgebra.coe_mul, LinearMap.sub_apply,
      Pi.sub_apply, mul_apply_eq_comp, coordDiffOp_apply, adjShiftDiffOp_apply,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      pascalKernel_apply, Nat.cast_add, Nat.cast_one]
    rw [← hcast]; ring

/-- The Pascal binomial kernel `pascalKernel ℝ` is nontrivially bispectral. -/
theorem isNontriviallyBispectralKernel_pascalKernel :
    IsNontriviallyBispectralKernel (pascalKernel ℝ) := by
  refine ⟨coordDiffOp ℝ - coordDiffOp ℝ * adjShiftDiffOp ℝ,
    (coordDiffOp ℝ + 1) * shiftDiffOp ℝ + coordDiffOp ℝ,
    fun x : ℕ ↦ (x : ℂ), fun y : ℕ ↦ (y : ℂ), ?_, ?_, ?_, ?_⟩
  · intro x y; rw [actLeftKernel_pascalKernel_eigen]; push_cast; rfl
  · intro x y; rw [actRightKernel_pascalKernel_eigen]; push_cast; rfl
  · intro c; by_cases hc : c = 0
    · refine ⟨1, 1, ?_⟩; rw [hc, actLeftKernel_pascalKernel_eigen]; simp
    · refine ⟨0, 0, ?_⟩; rw [actLeftKernel_pascalKernel_eigen]; simpa using Ne.symm hc
  · intro c; by_cases hc : c = 0
    · refine ⟨1, 0, ?_⟩; rw [hc, actRightKernel_pascalKernel_eigen]; simp
    · refine ⟨0, 0, ?_⟩; rw [actRightKernel_pascalKernel_eigen]; simpa using Ne.symm hc

/-- The Pascal binomial kernel `pascalKernel ℝ` is bispectral. -/
theorem isBispectralKernel_pascalKernel : IsBispectralKernel (pascalKernel ℝ) :=
  isNontriviallyBispectralKernel_pascalKernel.isBispectralKernel

/-- Matrix characterization of intertwined actions on `pascalKernel R`:
`L · ψ = M · ψ ↔ π(L) ⋆ Ψ = Ψ ⋆ π(M)ᵀ`. -/
theorem actLeftKernel_eq_actRightKernel_iff_semiInfMul (L M : differenceSubalgebra R) :
    actLeftKernel L (pascalKernel R) = actRightKernel M (pascalKernel R) ↔
      Matrix.semiInfMul (diffOpMatrix L) (Matrix.lowerPascalInf R) =
        Matrix.semiInfMul (Matrix.lowerPascalInf R) (diffOpMatrix M)ᵀ := by
  rw [← Matrix.of.injective.eq_iff, actLeftKernel_eq_semiInfMul, actRightKernel_eq_semiInfMul,
    matrix_of_pascalKernel]

end PascalBispectral

end

@[expose] public section

/-! ### 2. Bispectral subalgebras, Fourier subalgebras, and the generalized Fourier map -/

section BispectralAndFourierAlgebras
variable {R : Type*} [CommRing R]

/-- The left bispectral `R`-subalgebra `𝓑_x(ψ)` of difference operators `L` satisfying
`L · ψ(x, y) = g(y) ψ(x, y)` for some `g : ℕ → R`. -/
def leftBispectralSubalgebra (ψ : ℕ → ℕ → R) : Subalgebra R (differenceSubalgebra R) where
  carrier := {L : differenceSubalgebra R | ∃ g : ℕ → R, ∀ x y, actLeftKernel L ψ x y = g y * ψ x y}
  mul_mem' {L₁ L₂} h₁ h₂ := by
    obtain ⟨g₁, hg₁⟩ := h₁; obtain ⟨g₂, hg₂⟩ := h₂
    refine ⟨g₁ * g₂, fun x y ↦ ?_⟩
    have hfun : (fun x' ↦ actLeftKernel L₂ ψ x' y) = g₂ y • fun x' ↦ ψ x' y :=
      funext fun x' ↦ hg₂ x' y
    change L₁.1 (fun x' ↦ actLeftKernel L₂ ψ x' y) x = (g₁ y * g₂ y) * ψ x y
    rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, ← actLeftKernel_apply, hg₁ x y]; ring
  one_mem' := ⟨1, fun _ _ ↦ by simp⟩
  add_mem' {L₁ L₂} h₁ h₂ := by
    obtain ⟨g₁, hg₁⟩ := h₁; obtain ⟨g₂, hg₂⟩ := h₂
    refine ⟨g₁ + g₂, fun x y ↦ ?_⟩
    rw [actLeftKernel_add_left, Pi.add_apply, Pi.add_apply, hg₁ x y, hg₂ x y, Pi.add_apply, add_mul]
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, fun _ _ ↦ by simp⟩

@[simp, grind =] theorem mem_leftBispectralSubalgebra_iff {ψ : ℕ → ℕ → R}
    {L : differenceSubalgebra R} :
    L ∈ leftBispectralSubalgebra ψ ↔
      ∃ g : ℕ → R, ∀ x y, actLeftKernel L ψ x y = g y * ψ x y := Iff.rfl

/-- The right bispectral `R`-subalgebra `𝓑_y(ψ)` of difference operators `M` satisfying
`M · ψ(x, y) = f(x) ψ(x, y)` for some `f : ℕ → R`. -/
def rightBispectralSubalgebra (ψ : ℕ → ℕ → R) : Subalgebra R (differenceSubalgebra R) where
  carrier :=
    {M : differenceSubalgebra R | ∃ f : ℕ → R, ∀ x y, actRightKernel M ψ x y = f x * ψ x y}
  mul_mem' {M₁ M₂} h₁ h₂ := by
    obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂
    refine ⟨f₁ * f₂, fun x y ↦ ?_⟩
    have hfun : (fun y' ↦ actRightKernel M₂ ψ x y') = f₂ x • fun y' ↦ ψ x y' :=
      funext fun y' ↦ hf₂ x y'
    change M₁.1 (fun y' ↦ actRightKernel M₂ ψ x y') y = (f₁ x * f₂ x) * ψ x y
    rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, ← actRightKernel_apply, hf₁ x y]; ring
  one_mem' := ⟨1, fun _ _ ↦ by simp⟩
  add_mem' {M₁ M₂} h₁ h₂ := by
    obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂
    refine ⟨f₁ + f₂, fun x y ↦ ?_⟩
    rw [actRightKernel_add_left, Pi.add_apply, Pi.add_apply, hf₁ x y, hf₂ x y, Pi.add_apply,
      add_mul]
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, fun _ _ ↦ by simp⟩

@[simp, grind =] theorem mem_rightBispectralSubalgebra_iff {ψ : ℕ → ℕ → R}
    {M : differenceSubalgebra R} :
    M ∈ rightBispectralSubalgebra ψ ↔
      ∃ f : ℕ → R, ∀ x y, actRightKernel M ψ x y = f x * ψ x y := Iff.rfl

/-- The left Fourier `R`-subalgebra `𝓕_x(ψ)` of difference operators `L` admitting `M` with
`L · ψ = M · ψ`. -/
def leftFourierSubalgebra (ψ : ℕ → ℕ → R) : Subalgebra R (differenceSubalgebra R) where
  carrier := {L : differenceSubalgebra R | ∃ M : differenceSubalgebra R,
    actLeftKernel L ψ = actRightKernel M ψ}
  mul_mem' {L₁ L₂} h₁ h₂ := by
    obtain ⟨M₁, hM₁⟩ := h₁; obtain ⟨M₂, hM₂⟩ := h₂
    refine ⟨M₂ * M₁, ?_⟩
    rw [actLeftKernel_mul, hM₂, actLeftKernel_actRightKernel_comm, hM₁, ← actRightKernel_mul]
  one_mem' := ⟨1, by simp⟩
  add_mem' {L₁ L₂} h₁ h₂ := by
    obtain ⟨M₁, hM₁⟩ := h₁; obtain ⟨M₂, hM₂⟩ := h₂
    exact ⟨M₁ + M₂, by rw [actLeftKernel_add_left, hM₁, hM₂, actRightKernel_add_left]⟩
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' r := ⟨algebraMap R (differenceSubalgebra R) r, by
    rw [actLeftKernel_algebraMap, actRightKernel_algebraMap]⟩

@[simp, grind =] theorem mem_leftFourierSubalgebra_iff {ψ : ℕ → ℕ → R}
    {L : differenceSubalgebra R} :
    L ∈ leftFourierSubalgebra ψ ↔
      ∃ M : differenceSubalgebra R, actLeftKernel L ψ = actRightKernel M ψ := Iff.rfl

/-- The right Fourier `R`-subalgebra `𝓕_y(ψ)` of difference operators `M` admitting `L` with
`L · ψ = M · ψ`. -/
def rightFourierSubalgebra (ψ : ℕ → ℕ → R) : Subalgebra R (differenceSubalgebra R) where
  carrier := {M : differenceSubalgebra R | ∃ L : differenceSubalgebra R,
    actLeftKernel L ψ = actRightKernel M ψ}
  mul_mem' {M₁ M₂} h₁ h₂ := by
    obtain ⟨L₁, hL₁⟩ := h₁; obtain ⟨L₂, hL₂⟩ := h₂
    refine ⟨L₂ * L₁, ?_⟩
    rw [actLeftKernel_mul, hL₁, actLeftKernel_actRightKernel_comm, hL₂, ← actRightKernel_mul]
  one_mem' := ⟨1, by simp⟩
  add_mem' {M₁ M₂} h₁ h₂ := by
    obtain ⟨L₁, hL₁⟩ := h₁; obtain ⟨L₂, hL₂⟩ := h₂
    exact ⟨L₁ + L₂, by rw [actLeftKernel_add_left, hL₁, hL₂, actRightKernel_add_left]⟩
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' r := ⟨algebraMap R (differenceSubalgebra R) r, by
    rw [actLeftKernel_algebraMap, actRightKernel_algebraMap]⟩

@[simp, grind =] theorem mem_rightFourierSubalgebra_iff {ψ : ℕ → ℕ → R}
    {M : differenceSubalgebra R} :
    M ∈ rightFourierSubalgebra ψ ↔
      ∃ L : differenceSubalgebra R, actLeftKernel L ψ = actRightKernel M ψ := Iff.rfl

/-- The left bispectral subalgebra is contained in the left Fourier subalgebra. -/
theorem leftBispectralSubalgebra_le_leftFourierSubalgebra (ψ : ℕ → ℕ → R) :
    leftBispectralSubalgebra ψ ≤ leftFourierSubalgebra ψ := fun _ ⟨g, hg⟩ ↦
  ⟨mulDiffOp g, funext fun x ↦ funext fun y ↦ hg x y⟩

/-- The right bispectral subalgebra is contained in the right Fourier subalgebra. -/
theorem rightBispectralSubalgebra_le_rightFourierSubalgebra (ψ : ℕ → ℕ → R) :
    rightBispectralSubalgebra ψ ≤ rightFourierSubalgebra ψ := fun _ ⟨f, hf⟩ ↦
  ⟨mulDiffOp f, funext fun x ↦ funext fun y ↦ (hf x y).symm⟩

/-- Right kernel action on `pascalKernel R` is injective on `differenceSubalgebra R`. -/
theorem actRightKernel_pascalKernel_injective :
    Function.Injective fun M : differenceSubalgebra R ↦ actRightKernel M (pascalKernel R) := by
  intro M₁ M₂ h
  have hmat := congr_arg Matrix.of h
  rw [actRightKernel_eq_semiInfMul, actRightKernel_eq_semiInfMul, matrix_of_pascalKernel,
    Matrix.semiInfMul_lowerPascalInf_left_inj] at hmat
  exact diffOpMatrix_injective (Matrix.transpose_injective hmat)

/-- Left kernel action on `pascalKernel R` is injective on `differenceSubalgebra R`. -/
theorem actLeftKernel_pascalKernel_injective :
    Function.Injective fun L : differenceSubalgebra R ↦ actLeftKernel L (pascalKernel R) := by
  intro L₁ L₂ h
  have hmat := congr_arg Matrix.of h
  rw [actLeftKernel_eq_semiInfMul, actLeftKernel_eq_semiInfMul, matrix_of_pascalKernel] at hmat
  have hB : Matrix.semiInfMul (diffOpMatrix L₁) (Matrix.binomialTransformInf R) =
      Matrix.semiInfMul (diffOpMatrix L₂) (Matrix.binomialTransformInf R) := by
    rw [Matrix.binomialTransformInf_eq_semiInfMul,
      ← Matrix.semiInfMul_assoc_of_rowFinite_left (isRowFiniteMatrix_diffOpMatrix L₁)
        (Matrix.isRowFiniteMatrix_lowerPascalInf R),
      ← Matrix.semiInfMul_assoc_of_rowFinite_left (isRowFiniteMatrix_diffOpMatrix L₂)
        (Matrix.isRowFiniteMatrix_lowerPascalInf R), hmat]
  apply diffOpMatrix_injective
  calc
    diffOpMatrix L₁ = Matrix.semiInfMul (diffOpMatrix L₁) 1 := (Matrix.semiInfMul_one _).symm
    _ = Matrix.semiInfMul (diffOpMatrix L₁)
          (Matrix.semiInfMul (Matrix.binomialTransformInf R) (Matrix.binomialTransformInf R)) := by
          rw [Matrix.semiInfMul_binomialTransformInf_self]
    _ = Matrix.semiInfMul
          (Matrix.semiInfMul (diffOpMatrix L₁) (Matrix.binomialTransformInf R))
          (Matrix.binomialTransformInf R) :=
          (Matrix.semiInfMul_assoc_of_rowFinite_left (isRowFiniteMatrix_diffOpMatrix L₁)
            (Matrix.isRowFiniteMatrix_binomialTransformInf R) _).symm
    _ = Matrix.semiInfMul
          (Matrix.semiInfMul (diffOpMatrix L₂) (Matrix.binomialTransformInf R))
          (Matrix.binomialTransformInf R) := by rw [hB]
    _ = Matrix.semiInfMul (diffOpMatrix L₂)
          (Matrix.semiInfMul (Matrix.binomialTransformInf R) (Matrix.binomialTransformInf R)) :=
          Matrix.semiInfMul_assoc_of_rowFinite_left (isRowFiniteMatrix_diffOpMatrix L₂)
            (Matrix.isRowFiniteMatrix_binomialTransformInf R) _
    _ = Matrix.semiInfMul (diffOpMatrix L₂) 1 := by
          rw [Matrix.semiInfMul_binomialTransformInf_self]
    _ = diffOpMatrix L₂ := Matrix.semiInfMul_one _

/-- Every operator `L ∈ 𝓕_x(ψ)` for the Pascal kernel admits a unique intertwining right operator
`M` satisfying `L · ψ = M · ψ`. -/
theorem existsUnique_actRightKernel_pascalKernel
    (L : leftFourierSubalgebra (pascalKernel R)) :
    ∃! M : differenceSubalgebra R,
      actLeftKernel L.1 (pascalKernel R) = actRightKernel M (pascalKernel R) := by
  obtain ⟨M, hM⟩ := mem_leftFourierSubalgebra_iff.mp L.2
  exact ⟨M, hM, fun M' hM' ↦ actRightKernel_pascalKernel_injective (hM'.symm.trans hM)⟩

/-- The generalized Fourier map `b_ψ : 𝓕_x(ψ) → 𝓕_y(ψ)` for the Pascal kernel `ψ`, sending `L` to
the unique difference operator `M` such that `L · ψ = M · ψ`. -/
noncomputable def pascalFourierMap
    (L : leftFourierSubalgebra (pascalKernel R)) : rightFourierSubalgebra (pascalKernel R) :=
  ⟨(existsUnique_actRightKernel_pascalKernel L).choose,
    ⟨L.1, (existsUnique_actRightKernel_pascalKernel L).choose_spec.1⟩⟩

@[simp] theorem actRightKernel_pascalFourierMap
    (L : leftFourierSubalgebra (pascalKernel R)) :
    actRightKernel (pascalFourierMap L).1 (pascalKernel R) =
      actLeftKernel L.1 (pascalKernel R) :=
  ((existsUnique_actRightKernel_pascalKernel L).choose_spec.1).symm

/-- Defining characterization of `pascalFourierMap`: `b_ψ(L) = M ↔ L · ψ = M · ψ`. -/
theorem pascalFourierMap_eq_iff {L : leftFourierSubalgebra (pascalKernel R)}
    {M : rightFourierSubalgebra (pascalKernel R)} :
    pascalFourierMap L = M ↔
      actLeftKernel L.1 (pascalKernel R) = actRightKernel M.1 (pascalKernel R) :=
  ⟨fun h ↦ h ▸ (actRightKernel_pascalFourierMap L).symm, fun h ↦ Subtype.ext <|
    actRightKernel_pascalKernel_injective ((actRightKernel_pascalFourierMap L).trans h)⟩

theorem coe_pascalFourierMap_eq_iff {L : leftFourierSubalgebra (pascalKernel R)}
    {M : differenceSubalgebra R} :
    (pascalFourierMap L).1 = M ↔
      actLeftKernel L.1 (pascalKernel R) = actRightKernel M (pascalKernel R) :=
  ⟨fun h ↦ h ▸ (actRightKernel_pascalFourierMap L).symm, fun h ↦
    actRightKernel_pascalKernel_injective ((actRightKernel_pascalFourierMap L).trans h)⟩

/-- Matrix intertwining identity `π(L) ⋆ Ψ = Ψ ⋆ π(b_ψ(L))ᵀ` for `L ∈ 𝓕_x(ψ)`. -/
theorem semiInfMul_diffOpMatrix_pascalFourierMap
    (L : leftFourierSubalgebra (pascalKernel R)) :
    Matrix.semiInfMul (diffOpMatrix L.1) (Matrix.lowerPascalInf R) =
      Matrix.semiInfMul (Matrix.lowerPascalInf R) (diffOpMatrix (pascalFourierMap L).1)ᵀ :=
  (actLeftKernel_eq_actRightKernel_iff_semiInfMul L.1 (pascalFourierMap L).1).mp
    (actRightKernel_pascalFourierMap L).symm

@[simp] theorem pascalFourierMap_one :
    pascalFourierMap (1 : leftFourierSubalgebra (pascalKernel R)) = 1 :=
  pascalFourierMap_eq_iff.mpr rfl
@[simp] theorem pascalFourierMap_zero :
    pascalFourierMap (0 : leftFourierSubalgebra (pascalKernel R)) = 0 :=
  pascalFourierMap_eq_iff.mpr rfl
@[simp] theorem pascalFourierMap_add (L₁ L₂ : leftFourierSubalgebra (pascalKernel R)) :
    pascalFourierMap (L₁ + L₂) = pascalFourierMap L₁ + pascalFourierMap L₂ := by
  rw [pascalFourierMap_eq_iff]
  simp only [Subalgebra.coe_add, actLeftKernel_add_left, actRightKernel_add_left,
    actRightKernel_pascalFourierMap]
@[simp] theorem pascalFourierMap_sub (L₁ L₂ : leftFourierSubalgebra (pascalKernel R)) :
    pascalFourierMap (L₁ - L₂) = pascalFourierMap L₁ - pascalFourierMap L₂ := by
  rw [pascalFourierMap_eq_iff]
  simp only [Subalgebra.coe_sub, actLeftKernel_sub_left, actRightKernel_sub_left,
    actRightKernel_pascalFourierMap]
@[simp] theorem pascalFourierMap_neg (L : leftFourierSubalgebra (pascalKernel R)) :
    pascalFourierMap (-L) = -pascalFourierMap L := by
  rw [pascalFourierMap_eq_iff]
  simp only [Subalgebra.coe_neg, actLeftKernel_neg_left, actRightKernel_neg_left,
    actRightKernel_pascalFourierMap]
@[simp] theorem pascalFourierMap_smul (c : R) (L : leftFourierSubalgebra (pascalKernel R)) :
    pascalFourierMap (c • L) = c • pascalFourierMap L := by
  rw [pascalFourierMap_eq_iff]
  simp only [SetLike.val_smul, actLeftKernel_smul_left, actRightKernel_smul_left,
    actRightKernel_pascalFourierMap]
@[simp] theorem pascalFourierMap_algebraMap (c : R) :
    pascalFourierMap (algebraMap R (leftFourierSubalgebra (pascalKernel R)) c) =
      algebraMap R (rightFourierSubalgebra (pascalKernel R)) c := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, pascalFourierMap_smul,
    pascalFourierMap_one]

/-- Anti-multiplicativity `b_ψ(L₁ L₂) = b_ψ(L₂) b_ψ(L₁)` of the generalized Fourier map. -/
@[simp] theorem pascalFourierMap_mul (L₁ L₂ : leftFourierSubalgebra (pascalKernel R)) :
    pascalFourierMap (L₁ * L₂) = pascalFourierMap L₂ * pascalFourierMap L₁ := by
  rw [pascalFourierMap_eq_iff, Subalgebra.coe_mul, Subalgebra.coe_mul, actLeftKernel_mul,
    ← actRightKernel_pascalFourierMap L₂, actLeftKernel_actRightKernel_comm,
    ← actRightKernel_pascalFourierMap L₁, ← actRightKernel_mul]
@[simp] theorem pascalFourierMap_pow (L : leftFourierSubalgebra (pascalKernel R)) (n : ℕ) :
    pascalFourierMap (L ^ n) = pascalFourierMap L ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pascalFourierMap_mul, ih, ← pow_succ']

/-- The generalized Fourier map `pascalFourierMap` is a bijection from `𝓕_x(ψ)` onto `𝓕_y(ψ)`. -/
theorem bijective_pascalFourierMap : Function.Bijective (pascalFourierMap (R := R)) := by
  constructor
  · intro L₁ L₂ h
    apply Subtype.ext; apply actLeftKernel_pascalKernel_injective; dsimp only
    rw [← actRightKernel_pascalFourierMap L₁, h, actRightKernel_pascalFourierMap L₂]
  · intro M
    obtain ⟨L, hL⟩ := mem_rightFourierSubalgebra_iff.mp M.2
    exact ⟨⟨L, mem_leftFourierSubalgebra_iff.mpr ⟨M.1, hL⟩⟩, pascalFourierMap_eq_iff.mpr hL⟩

end BispectralAndFourierAlgebras

section PascalFourierEquivAndGenerators
variable (R : Type*) [CommRing R]

/-- Bundled `R`-algebra anti-isomorphism between the left and right Fourier subalgebras of the
Pascal kernel `pascalKernel R`. -/
noncomputable def pascalFourierAlgEquiv :
    leftFourierSubalgebra (pascalKernel R) ≃ₐ[R] (rightFourierSubalgebra (pascalKernel R))ᵐᵒᵖ :=
  AlgEquiv.ofBijective
    { toFun := fun L ↦ MulOpposite.op (pascalFourierMap L)
      map_one' := by simp
      map_mul' := fun L₁ L₂ ↦ by simp [← MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun L₁ L₂ ↦ by simp [MulOpposite.op_add]
      commutes' := fun c ↦ by simp }
    (MulOpposite.opEquiv.bijective.comp bijective_pascalFourierMap)

@[simp, grind =] theorem unop_pascalFourierAlgEquiv_apply
    (L : leftFourierSubalgebra (pascalKernel R)) :
    MulOpposite.unop (pascalFourierAlgEquiv R L) = pascalFourierMap L := rfl

@[simp] theorem pascalFourierMap_symm_pascalFourierAlgEquiv
    (M : (rightFourierSubalgebra (pascalKernel R))ᵐᵒᵖ) :
    pascalFourierMap ((pascalFourierAlgEquiv R).symm M) = MulOpposite.unop M :=
  congr_arg MulOpposite.unop ((pascalFourierAlgEquiv R).apply_symm_apply M)

/-- Pascal's recurrence expressed as the kernel operator identity `δ_x · ψ = (1 + δ_y^*) · ψ`. -/
theorem actLeftKernel_shiftDiffOp_pascalKernel :
    actLeftKernel (shiftDiffOp R) (pascalKernel R) =
      actRightKernel (1 + adjShiftDiffOp R) (pascalKernel R) := by
  ext x y; cases y with
  | zero => simp
  | succ k => simp [Nat.choose_succ_succ, add_comm]

/-- Left-to-right action identity `x · ψ = (y + (y + 1) δ_y) · ψ` on `pascalKernel R`. -/
theorem actLeftKernel_coordDiffOp_pascalKernel :
    actLeftKernel (coordDiffOp R) (pascalKernel R) =
      actRightKernel (coordDiffOp R + (coordDiffOp R + 1) * shiftDiffOp R) (pascalKernel R) := by
  ext x y; rw [add_comm (coordDiffOp R), actRightKernel_pascalKernel_eigen]; simp

/-- Left-to-right action identity `(x δ_x^*) · ψ = ((y + 1) δ_y) · ψ` on `pascalKernel R`. -/
theorem actLeftKernel_coordDiffOp_mul_adjShiftDiffOp_pascalKernel :
    actLeftKernel (coordDiffOp R * adjShiftDiffOp R) (pascalKernel R) =
      actRightKernel ((coordDiffOp R + 1) * shiftDiffOp R) (pascalKernel R) := by
  have h1 := actLeftKernel_coordDiffOp_pascalKernel R
  have h2 : actLeftKernel (coordDiffOp R - coordDiffOp R * adjShiftDiffOp R) (pascalKernel R) =
      actRightKernel (coordDiffOp R) (pascalKernel R) := by
    ext x y; rw [actLeftKernel_pascalKernel_eigen]; simp
  rw [← sub_sub_self (coordDiffOp R) (coordDiffOp R * adjShiftDiffOp R), actLeftKernel_sub_left,
    h1, h2, ← actRightKernel_sub_left, add_sub_cancel_left]

/-- Membership `x ∈ 𝓕_x(ψ)` for the Pascal kernel. -/
theorem coordDiffOp_mem_leftFourierSubalgebra :
    coordDiffOp R ∈ leftFourierSubalgebra (pascalKernel R) :=
  ⟨coordDiffOp R + (coordDiffOp R + 1) * shiftDiffOp R, actLeftKernel_coordDiffOp_pascalKernel R⟩

/-- Membership `δ_x ∈ 𝓕_x(ψ)` for the Pascal kernel. -/
theorem shiftDiffOp_mem_leftFourierSubalgebra :
    shiftDiffOp R ∈ leftFourierSubalgebra (pascalKernel R) :=
  ⟨adjShiftDiffOp R + 1, by rw [add_comm, actLeftKernel_shiftDiffOp_pascalKernel]⟩

/-- Membership `x δ_x^* ∈ 𝓕_x(ψ)` for the Pascal kernel. -/
theorem coordDiffOp_mul_adjShiftDiffOp_mem_leftFourierSubalgebra :
    coordDiffOp R * adjShiftDiffOp R ∈ leftFourierSubalgebra (pascalKernel R) :=
  ⟨(coordDiffOp R + 1) * shiftDiffOp R,
    actLeftKernel_coordDiffOp_mul_adjShiftDiffOp_pascalKernel R⟩

/-- Evaluation `b_ψ(x) = y + (y + 1) δ_y` of the generalized Fourier map. -/
@[simp] theorem pascalFourierMap_coordDiffOp :
    (pascalFourierMap ⟨coordDiffOp R, coordDiffOp_mem_leftFourierSubalgebra R⟩).1 =
      coordDiffOp R + (coordDiffOp R + 1) * shiftDiffOp R :=
  coe_pascalFourierMap_eq_iff.mpr (actLeftKernel_coordDiffOp_pascalKernel R)

/-- Evaluation `b_ψ(δ_x) = δ_y^* + 1` of the generalized Fourier map. -/
@[simp] theorem pascalFourierMap_shiftDiffOp :
    (pascalFourierMap ⟨shiftDiffOp R, shiftDiffOp_mem_leftFourierSubalgebra R⟩).1 =
      adjShiftDiffOp R + 1 :=
  coe_pascalFourierMap_eq_iff.mpr (by rw [add_comm, actLeftKernel_shiftDiffOp_pascalKernel])

/-- Evaluation `b_ψ(x δ_x^*) = (y + 1) δ_y` of the generalized Fourier map. -/
@[simp] theorem pascalFourierMap_coordDiffOp_mul_adjShiftDiffOp :
    (pascalFourierMap
      ⟨coordDiffOp R * adjShiftDiffOp R,
        coordDiffOp_mul_adjShiftDiffOp_mem_leftFourierSubalgebra R⟩).1 =
      (coordDiffOp R + 1) * shiftDiffOp R :=
  coe_pascalFourierMap_eq_iff.mpr (actLeftKernel_coordDiffOp_mul_adjShiftDiffOp_pascalKernel R)

/-- Membership `y ∈ 𝓕_y(ψ)` for the Pascal kernel. -/
theorem coordDiffOp_mem_rightFourierSubalgebra :
    coordDiffOp R ∈ rightFourierSubalgebra (pascalKernel R) :=
  ⟨coordDiffOp R - coordDiffOp R * adjShiftDiffOp R, by
    ext x y; rw [actLeftKernel_pascalKernel_eigen]; simp⟩

/-- Membership `δ_y^* ∈ 𝓕_y(ψ)` for the Pascal kernel. -/
theorem adjShiftDiffOp_mem_rightFourierSubalgebra :
    adjShiftDiffOp R ∈ rightFourierSubalgebra (pascalKernel R) := by
  have h1 : adjShiftDiffOp R + 1 ∈ rightFourierSubalgebra (pascalKernel R) :=
    ⟨shiftDiffOp R, by rw [add_comm, actLeftKernel_shiftDiffOp_pascalKernel]⟩
  simpa only [add_sub_cancel_right] using
    (rightFourierSubalgebra (pascalKernel R)).sub_mem h1
      (rightFourierSubalgebra (pascalKernel R)).one_mem

/-- Membership `(y + 1) δ_y ∈ 𝓕_y(ψ)` for the Pascal kernel. -/
theorem add_one_mul_shiftDiffOp_mem_rightFourierSubalgebra :
    (coordDiffOp R + 1) * shiftDiffOp R ∈ rightFourierSubalgebra (pascalKernel R) :=
  ⟨coordDiffOp R * adjShiftDiffOp R, actLeftKernel_coordDiffOp_mul_adjShiftDiffOp_pascalKernel R⟩

/-- The `R`-subalgebra generated by `{x, δ_x, x δ_x^*}` is contained in `𝓕_x(ψ)`. -/
theorem adjoin_le_leftFourierSubalgebra :
    Algebra.adjoin R
        ({coordDiffOp R, shiftDiffOp R, coordDiffOp R * adjShiftDiffOp R} :
          Set (differenceSubalgebra R)) ≤
      leftFourierSubalgebra (pascalKernel R) := by
  rw [Algebra.adjoin_le_iff]
  rintro L (rfl | rfl | rfl)
  · exact coordDiffOp_mem_leftFourierSubalgebra R
  · exact shiftDiffOp_mem_leftFourierSubalgebra R
  · exact coordDiffOp_mul_adjShiftDiffOp_mem_leftFourierSubalgebra R

/-- The `R`-subalgebra generated by `{y, δ_y^*, (y + 1) δ_y}` is contained in `𝓕_y(ψ)`. -/
theorem adjoin_le_rightFourierSubalgebra :
    Algebra.adjoin R
        ({coordDiffOp R, adjShiftDiffOp R, (coordDiffOp R + 1) * shiftDiffOp R} :
          Set (differenceSubalgebra R)) ≤
      rightFourierSubalgebra (pascalKernel R) := by
  rw [Algebra.adjoin_le_iff]
  rintro M (rfl | rfl | rfl)
  · exact coordDiffOp_mem_rightFourierSubalgebra R
  · exact adjShiftDiffOp_mem_rightFourierSubalgebra R
  · exact add_one_mul_shiftDiffOp_mem_rightFourierSubalgebra R

end PascalFourierEquivAndGenerators

end

end Papers.arxiv_2407_21680
