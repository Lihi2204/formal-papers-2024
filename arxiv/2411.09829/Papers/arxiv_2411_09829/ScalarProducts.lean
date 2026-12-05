module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nabil Bennenni and André Leroy,
"Scalar products and Left LCD codes", arXiv:2411.09829 (v1),
https://arxiv.org/abs/2411.09829. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.LCD
public import Papers.arxiv_2411_09829.OrthogonalTransport
public import Papers.arxiv_2411_09829.MatrixProducts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Automorphism-Twisted Scalar Products, Orthogonals, and Left LCD Codes

Over an arbitrary associative ring `R` equipped with a ring automorphism `θ : R ≃+* R`, choosing
the identity additive automorphism on row vectors `R^n = M_{1,n}(R)` and scalars `M_{1,1}(R) ≃+ R`
together with the coordinatewise automorphism twist `Matrix.colAutAddEquiv θ` sending
`(b_0, b_1, …, b_{n-1}) ↦ (b_0, θ(b_1), …, θ^{n-1}(b_{n-1}))` on column vectors `^n R = M_{n,1}(R)`
specializes the general biadditive pairings `Matrix.genCircDot` and `Matrix.genStarDot` to the
automorphism-twisted scalar products `Matrix.autCircDot` (`∘`) and `Matrix.autStarDot` (`*`).

This module establishes the compatibility between `Matrix.colAutAddEquiv θ` and the matrix-level
map `Matrix.rowAutAddEquiv θ`, proves both the `1 × 1` matrix-product bridges to `Matrix.autCircMul`
and `Matrix.autStarMul` and the explicit coordinate-sum formulas, develops the four automorphism
orthogonals (`^{⊥*} C`, `C^{*⊥}`, `^{⊥∘} C`, `C^{∘⊥}`) with their submodule and additive-subgroup
structures, double-orthogonal inclusions, and classical dot-product transport identities (together
with involutive specializations and sharpness counterexamples over `𝔽₄` and `𝔽₈`), and introduces
the twisted LCD predicates (`Submodule.IsLeftStarLCD`, `Submodule.IsRightStarLCD`,
`Submodule.IsLeftCircLCD`, `Submodule.IsRightCircLCD`) and twisted row-generation (`R^k * G` and
`R^k ∘ G`).

## Main declarations

* Column automorphism twist and scalar products (`namespace Matrix`):
  `Matrix.colAutAddEquiv`, `Matrix.colVecAddEquiv_colAutAddEquiv`,
  `Matrix.rowAutAddEquiv_rowVecAddEquiv`, `Matrix.autCircDot`, `Matrix.autStarDot`,
  `Matrix.autCircDot_eq_autCircMul`, `Matrix.autStarDot_eq_autStarMul`,
  `Matrix.autCircDot_eq_sum`, `Matrix.autStarDot_eq_sum`,
  `Matrix.autCircDot_smul_left`, `Matrix.autStarDot_smul_left`.
* Automorphism orthogonals, algebraic structures, and transport formulas (`namespace Matrix`):
  `Matrix.leftStarOrth`, `Matrix.rightStarOrth`, `Matrix.leftCircOrth`, `Matrix.rightCircOrth`,
  `Matrix.leftStarOrthSubmodule`, `Matrix.leftCircOrthSubmodule`,
  `Matrix.rightStarOrthAddSubgroup`, `Matrix.rightCircOrthAddSubgroup`,
  `Matrix.exists_rightStarOrth_not_smul_mem`, `Matrix.exists_rightCircOrth_not_smul_mem`,
  `Matrix.autStarDot_eq_dotProduct`, `Matrix.autCircDot_eq_dotProduct`,
  `Matrix.autStarDot_eq_dotProduct_of_involutive`, `Matrix.prop_2_13_two_counterexample`,
  `Matrix.subset_leftStarOrth_rightStarOrth`, `Matrix.subset_rightStarOrth_leftStarOrth`,
  `Matrix.subset_leftCircOrth_rightCircOrth`, `Matrix.subset_rightCircOrth_leftCircOrth`,
  `Matrix.leftCircOrth_eq_leftDotOrth_image`, `Matrix.rightDotOrth_eq_image_rightCircOrth`,
  `Matrix.leftStarOrth_eq_leftDotOrth_symm_image`,
  `Matrix.rightDotOrth_eq_symm_image_rightStarOrth`,
  `Matrix.leftStarOrth_eq_leftDotOrth_image_of_involutive`,
  `Matrix.rightDotOrth_eq_image_rightStarOrth_of_involutive`,
  `Matrix.prop_2_13_four_counterexample`.
* Twisted LCD codes and twisted generator-matrix row spans (`namespace Submodule` / `Matrix`):
  `Submodule.IsLeftStarLCD`, `Submodule.IsRightStarLCD`, `Submodule.IsLeftCircLCD`,
  `Submodule.IsRightCircLCD`, `Submodule.isLeftStarLCD_refl_iff`,
  `Submodule.isRightStarLCD_refl_iff`, `Matrix.vecStarMul`, `Matrix.vecCircMul`,
  `Matrix.vecStarMul_eq_vecMul`, `Matrix.vecCircMul_eq_vecMul`,
  `Matrix.starRowSpan`, `Matrix.circRowSpan`, `Matrix.starRowSpan_eq_generatedBy`,
  `Matrix.circRowSpan_eq_generatedBy`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2411.09829v1`, Section 2 lines
587–626 and Section 3 lines 627–640, 669):
* Automorphism specialization of `φ_{1,n}`, `φ_{n,1}`, and scalar products (`lines 587–589`):
  `Matrix.colAutAddEquiv`, `Matrix.colVecAddEquiv_colAutAddEquiv`,
  `Matrix.rowAutAddEquiv_rowVecAddEquiv`, `Matrix.autCircDot`, `Matrix.autStarDot`,
  `Matrix.autCircDot_eq_autCircMul`, `Matrix.autStarDot_eq_autStarMul`,
  `Matrix.autCircDot_eq_sum`, `Matrix.autStarDot_eq_sum`.
* Proposition 2.13 (`\label{properties of the scalar product}`, `lines 592–626`):
  * Item (1) (`line 596`): `Matrix.leftStarOrthSubmodule`, `Matrix.leftCircOrthSubmodule`,
    `Matrix.rightStarOrthAddSubgroup`, `Matrix.rightCircOrthAddSubgroup`,
    `Matrix.exists_rightStarOrth_not_smul_mem`, `Matrix.exists_rightCircOrth_not_smul_mem`.
  * Item (2) (`lines 597–598`): `Matrix.autStarDot_eq_dotProduct`,
    `Matrix.autCircDot_eq_dotProduct`, `Matrix.autStarDot_eq_dotProduct_of_involutive`,
    `Matrix.prop_2_13_two_counterexample`.
  * Items (3) and (3') (`lines 599–602`): `Matrix.subset_leftStarOrth_rightStarOrth`,
    `Matrix.subset_rightStarOrth_leftStarOrth`, `Matrix.subset_leftCircOrth_rightCircOrth`,
    `Matrix.subset_rightCircOrth_leftCircOrth`.
  * Items (4) and (4') (`lines 603–604`): `Matrix.leftCircOrth_eq_leftDotOrth_image`,
    `Matrix.rightDotOrth_eq_image_rightCircOrth`, `Matrix.leftStarOrth_eq_leftDotOrth_symm_image`,
    `Matrix.rightDotOrth_eq_symm_image_rightStarOrth`,
    `Matrix.leftStarOrth_eq_leftDotOrth_image_of_involutive`,
    `Matrix.rightDotOrth_eq_image_rightStarOrth_of_involutive`,
    `Matrix.prop_2_13_four_counterexample`.
* Definition 3.1 (`\label{defi:LCD}`, `lines 634–637` and `line 669`):
  `Submodule.IsLeftStarLCD`, `Submodule.IsRightStarLCD`, `Submodule.IsLeftCircLCD`,
  `Submodule.IsRightCircLCD`, `Submodule.isLeftStarLCD_iff_inter_eq_singleton_zero`,
  `Submodule.isLeftCircLCD_iff_inter_eq_singleton_zero`, `Submodule.isLeftStarLCD_refl_iff`,
  `Submodule.isRightStarLCD_refl_iff`.
* Twisted generator-matrix presentation `C = R^k * G` (`lines 639–640`):
  `Matrix.vecStarMul`, `Matrix.vecCircMul`, `Matrix.vecStarMul_eq_vecMul`,
  `Matrix.vecCircMul_eq_vecMul`, `Matrix.starRowSpan`, `Matrix.circRowSpan`,
  `Matrix.starRowSpan_rowAutAddEquiv`, `Matrix.starRowSpan_eq_generatedBy`,
  `Matrix.circRowSpan_eq_generatedBy`.

-/

public section

namespace Papers.arxiv_2411_09829

namespace Matrix

open _root_.Matrix

/-! ### Column automorphism twist and twisted scalar products -/

section ColAutAndScalarProducts

variable {n : ℕ} {R : Type*} [Ring R]

private theorem ringEquiv_zpow_apply_zpow (θ : R ≃+* R) (a b : ℤ) (x : R) :
    (θ ^ a) ((θ ^ b) x) = (θ ^ (a + b)) x := by
  rw [zpow_add]; rfl

private theorem ringEquiv_symm_eq_self_of_involutive {θ : R ≃+* R}
    (hθ : Function.Involutive θ) : θ.symm = θ := by
  ext x; exact θ.symm_apply_eq.mpr (hθ x).symm

/-- Additive equivalence on coordinate vectors `Fin n → R` applying `(θ ^ (r : ℤ))` to coordinate
`r`. Since `Fin n` is `0`-indexed, `(r : ℤ)` matches the `1`-indexed exponent `r - 1` for
`1 ≤ r ≤ n`. -/
def colAutAddEquiv (θ : R ≃+* R) : (Fin n → R) ≃+ (Fin n → R) where
  toFun b r := (θ ^ (r : ℤ)) (b r)
  invFun b r := (θ ^ (-(r : ℤ))) (b r)
  left_inv b := by
    ext r; change (θ ^ (-(r : ℤ))) ((θ ^ (r : ℤ)) (b r)) = b r
    rw [ringEquiv_zpow_apply_zpow, neg_add_cancel, zpow_zero]; rfl
  right_inv b := by
    ext r; change (θ ^ (r : ℤ)) ((θ ^ (-(r : ℤ))) (b r)) = b r
    rw [ringEquiv_zpow_apply_zpow, add_neg_cancel, zpow_zero]; rfl
  map_add' b₁ b₂ := by ext r; exact map_add (θ ^ (r : ℤ)) (b₁ r) (b₂ r)

/-- Definitional unfolding of `Matrix.colAutAddEquiv`. -/
theorem colAutAddEquiv_def (θ : R ≃+* R) (b : Fin n → R) :
    colAutAddEquiv θ b = fun (r : Fin n) ↦ (θ ^ (r : ℤ)) (b r) := by rfl

@[simp, grind =] theorem colAutAddEquiv_apply (θ : R ≃+* R) (b : Fin n → R) (r : Fin n) :
    colAutAddEquiv θ b r = (θ ^ (r : ℤ)) (b r) := by rfl

@[simp, grind =] theorem colAutAddEquiv_symm_apply (θ : R ≃+* R) (b : Fin n → R) (r : Fin n) :
    (colAutAddEquiv θ).symm b r = (θ ^ (-(r : ℤ))) (b r) := by rfl

@[simp] theorem colAutAddEquiv_refl :
    colAutAddEquiv (RingEquiv.refl R) = AddEquiv.refl (Fin n → R) := by
  ext b r; change ((1 : R ≃+* R) ^ (r : ℤ)) (b r) = b r; rw [one_zpow]; rfl

/-- The inverse of `Matrix.colAutAddEquiv θ` is `Matrix.colAutAddEquiv θ.symm`. -/
theorem colAutAddEquiv_symm (θ : R ≃+* R) :
    (colAutAddEquiv θ : (Fin n → R) ≃+ (Fin n → R)).symm = colAutAddEquiv θ.symm := by
  ext b r; simp only [colAutAddEquiv_symm_apply, colAutAddEquiv_apply]
  change (θ ^ (-(r : ℤ))) (b r) = (θ⁻¹ ^ (r : ℤ)) (b r); rw [inv_zpow, zpow_neg]

@[simp] theorem colAutAddEquiv_symm_self (θ : R ≃+* R) (b : Fin n → R) :
    colAutAddEquiv θ.symm (colAutAddEquiv θ b) = b := by
  rw [← colAutAddEquiv_symm]; exact (colAutAddEquiv θ).symm_apply_apply b

@[simp] theorem colAutAddEquiv_self_symm (θ : R ≃+* R) (b : Fin n → R) :
    colAutAddEquiv θ (colAutAddEquiv θ.symm b) = b := by
  rw [← colAutAddEquiv_symm]; exact (colAutAddEquiv θ).apply_symm_apply b

/-- When `θ` is involutive, `Matrix.colAutAddEquiv θ` is self-inverse. -/
theorem colAutAddEquiv_symm_eq_self_of_involutive {θ : R ≃+* R} (hθ : Function.Involutive θ) :
    (colAutAddEquiv θ : (Fin n → R) ≃+ (Fin n → R)).symm = colAutAddEquiv θ := by
  rw [colAutAddEquiv_symm, ringEquiv_symm_eq_self_of_involutive hθ]

/-- Identifying coordinate vectors with `n × 1` column matrices intertwines
`Matrix.colAutAddEquiv θ` with `Matrix.rowAutAddEquiv θ`. -/
theorem colVecAddEquiv_colAutAddEquiv (θ : R ≃+* R) (b : Fin n → R) :
    colVecAddEquiv (colAutAddEquiv θ b) = rowAutAddEquiv θ (colVecAddEquiv b) := by
  ext r j
  rw [colVecAddEquiv_apply, colAutAddEquiv_apply, rowAutAddEquiv_apply, colVecAddEquiv_apply]

/-- Identifying coordinate vectors with `n × 1` column matrices intertwines
`(Matrix.colAutAddEquiv θ).symm` with `(Matrix.rowAutAddEquiv θ).symm`. -/
theorem colVecAddEquiv_colAutAddEquiv_symm (θ : R ≃+* R) (b : Fin n → R) :
    colVecAddEquiv ((colAutAddEquiv θ).symm b) = (rowAutAddEquiv θ).symm (colVecAddEquiv b) := by
  rw [colAutAddEquiv_symm, rowAutAddEquiv_symm, colVecAddEquiv_colAutAddEquiv]

/-- Lifting `Matrix.colAutAddEquiv θ` to `n × 1` column matrices recovers
`Matrix.rowAutAddEquiv θ`. -/
theorem colMatLiftAddEquiv_colAutAddEquiv (θ : R ≃+* R) :
    colMatLiftAddEquiv (colAutAddEquiv (n := n) θ) = rowAutAddEquiv θ := by
  ext M r j; obtain ⟨b, rfl⟩ := colVecAddEquiv.surjective M
  rw [colMatLiftAddEquiv_colVecAddEquiv, colVecAddEquiv_colAutAddEquiv]

/-- On `1 × n` row matrices, `Matrix.rowAutAddEquiv θ` acts as the identity on every
`Matrix.rowVecAddEquiv a` since the unique row has index `0`. -/
theorem rowAutAddEquiv_rowVecAddEquiv (θ : R ≃+* R) (a : Fin n → R) :
    rowAutAddEquiv θ (rowVecAddEquiv a) = rowVecAddEquiv a := by
  ext i j; rw [Fin.eq_zero i, rowAutAddEquiv_apply, Fin.val_zero, Nat.cast_zero, zpow_zero]; rfl

/-- On `1 × n` row matrices, `(Matrix.rowAutAddEquiv θ).symm` acts as the identity on every
`Matrix.rowVecAddEquiv a`. -/
theorem rowAutAddEquiv_symm_rowVecAddEquiv (θ : R ≃+* R) (a : Fin n → R) :
    (rowAutAddEquiv θ).symm (rowVecAddEquiv a) = rowVecAddEquiv a := by
  rw [rowAutAddEquiv_symm]; exact rowAutAddEquiv_rowVecAddEquiv θ.symm a

/-- On `1 × 1` scalar matrices, `Matrix.rowAutAddEquiv θ` acts as the identity. -/
theorem rowAutAddEquiv_scalarMatAddEquiv (θ : R ≃+* R) (r : R) :
    rowAutAddEquiv θ (scalarMatAddEquiv r) = scalarMatAddEquiv r := by
  ext i j; rw [Fin.eq_zero i, rowAutAddEquiv_apply, Fin.val_zero, Nat.cast_zero, zpow_zero]; rfl

/-- On `1 × 1` scalar matrices, `(Matrix.rowAutAddEquiv θ).symm` acts as the identity. -/
theorem rowAutAddEquiv_symm_scalarMatAddEquiv (θ : R ≃+* R) (r : R) :
    (rowAutAddEquiv θ).symm (scalarMatAddEquiv r) = scalarMatAddEquiv r := by
  rw [rowAutAddEquiv_symm]; exact rowAutAddEquiv_scalarMatAddEquiv θ.symm r

/-- Automorphism-twisted `∘`-scalar product on `Fin n → R`, specializing `Matrix.genCircDot` to
`φRow = AddEquiv.refl _`, `φCol = Matrix.colAutAddEquiv θ`, and `φScalar = AddEquiv.refl R`. -/
def autCircDot (θ : R ≃+* R) (a b : Fin n → R) : R :=
  genCircDot (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) a b

/-- Definitional unfolding of `Matrix.autCircDot`. -/
theorem autCircDot_def (θ : R ≃+* R) (a b : Fin n → R) :
    autCircDot θ a b =
      genCircDot (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) a b := by rfl

/-- Automorphism-twisted `*`-scalar product on `Fin n → R`, specializing `Matrix.genStarDot` to
`φRow = AddEquiv.refl _`, `φCol = Matrix.colAutAddEquiv θ`, and `φScalar = AddEquiv.refl R`. -/
def autStarDot (θ : R ≃+* R) (a b : Fin n → R) : R :=
  genStarDot (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) a b

/-- Definitional unfolding of `Matrix.autStarDot`. -/
theorem autStarDot_def (θ : R ≃+* R) (a b : Fin n → R) :
    autStarDot θ a b =
      genStarDot (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) a b := by rfl

/-- Expresses `Matrix.autCircDot θ x y` as the standard dot product `x ⬝ᵥ colAutAddEquiv θ y`. -/
theorem autCircDot_eq_dotProduct (θ : R ≃+* R) (x y : Fin n → R) :
    autCircDot θ x y = x ⬝ᵥ colAutAddEquiv θ y := by
  rw [autCircDot_def, genCircDot_def]; rfl

/-- Expresses `Matrix.autStarDot θ x y` as the standard dot product
`x ⬝ᵥ (colAutAddEquiv θ).symm y`. -/
theorem autStarDot_eq_dotProduct (θ : R ≃+* R) (x y : Fin n → R) :
    autStarDot θ x y = x ⬝ᵥ (colAutAddEquiv θ).symm y := by
  rw [autStarDot_def, genStarDot_def]; rfl

/-- Explicit coordinate-sum formula `∑ r, a r * (θ ^ (r : ℤ)) (b r)` for `Matrix.autCircDot`. -/
theorem autCircDot_eq_sum (θ : R ≃+* R) (a b : Fin n → R) :
    autCircDot θ a b = ∑ r : Fin n, a r * (θ ^ (r : ℤ)) (b r) := by
  rw [autCircDot_eq_dotProduct]; rfl

/-- Explicit coordinate-sum formula `∑ r, a r * (θ ^ (-(r : ℤ))) (b r)` for `Matrix.autStarDot`. -/
theorem autStarDot_eq_sum (θ : R ≃+* R) (a b : Fin n → R) :
    autStarDot θ a b = ∑ r : Fin n, a r * (θ ^ (-(r : ℤ))) (b r) := by
  rw [autStarDot_eq_dotProduct]; rfl

/-- Full `1 × 1` matrix-product bridge between `Matrix.autCircMul` and `Matrix.autCircDot`. -/
theorem autCircMul_rowVecAddEquiv_colVecAddEquiv (θ : R ≃+* R) (a b : Fin n → R) :
    autCircMul θ (rowVecAddEquiv a) (colVecAddEquiv b) =
      scalarMatAddEquiv (autCircDot θ a b) := by
  rw [autCircMul_def, addEquivCircMul_def, rowAutAddEquiv_rowVecAddEquiv,
    ← colVecAddEquiv_colAutAddEquiv, rowVecAddEquiv_mul_colVecAddEquiv,
    rowAutAddEquiv_symm_scalarMatAddEquiv, autCircDot_eq_dotProduct]

/-- Full `1 × 1` matrix-product bridge between `Matrix.autStarMul` and `Matrix.autStarDot`. -/
theorem autStarMul_rowVecAddEquiv_colVecAddEquiv (θ : R ≃+* R) (a b : Fin n → R) :
    autStarMul θ (rowVecAddEquiv a) (colVecAddEquiv b) =
      scalarMatAddEquiv (autStarDot θ a b) := by
  rw [autStarMul_def, addEquivStarMul_def, rowAutAddEquiv_symm_rowVecAddEquiv,
    ← colVecAddEquiv_colAutAddEquiv_symm, rowVecAddEquiv_mul_colVecAddEquiv,
    rowAutAddEquiv_scalarMatAddEquiv, autStarDot_eq_dotProduct]

/-- Entry `(0, 0)` of the `∘`-product of a row vector and a column vector equals
`Matrix.autCircDot`. -/
theorem autCircDot_eq_autCircMul (θ : R ≃+* R) (a b : Fin n → R) :
    (autCircMul θ (rowVecAddEquiv a) (colVecAddEquiv b)) 0 0 = autCircDot θ a b := by
  rw [autCircMul_rowVecAddEquiv_colVecAddEquiv, scalarMatAddEquiv_apply]

/-- Entry `(0, 0)` of the `*`-product of a row vector and a column vector equals
`Matrix.autStarDot`. -/
theorem autStarDot_eq_autStarMul (θ : R ≃+* R) (a b : Fin n → R) :
    (autStarMul θ (rowVecAddEquiv a) (colVecAddEquiv b)) 0 0 = autStarDot θ a b := by
  rw [autStarMul_rowVecAddEquiv_colVecAddEquiv, scalarMatAddEquiv_apply]

@[simp] theorem autCircDot_refl (a b : Fin n → R) :
    autCircDot (RingEquiv.refl R) a b = a ⬝ᵥ b := by
  rw [autCircDot_def, colAutAddEquiv_refl, genCircDot_refl]

@[simp] theorem autStarDot_refl (a b : Fin n → R) :
    autStarDot (RingEquiv.refl R) a b = a ⬝ᵥ b := by
  rw [autStarDot_def, colAutAddEquiv_refl, genStarDot_refl]

@[simp] theorem autCircDot_symm_eq_autStarDot (θ : R ≃+* R) (a b : Fin n → R) :
    autCircDot θ.symm a b = autStarDot θ a b := by
  rw [autCircDot_def, autStarDot_def, ← colAutAddEquiv_symm]
  exact genCircDot_symm_apply (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) a b

@[simp] theorem autStarDot_symm_eq_autCircDot (θ : R ≃+* R) (a b : Fin n → R) :
    autStarDot θ.symm a b = autCircDot θ a b := by
  rw [autStarDot_def, autCircDot_def, ← colAutAddEquiv_symm]
  exact genStarDot_symm_apply (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) a b

@[simp, grind =] theorem autCircDot_add_left (θ : R ≃+* R) (a₁ a₂ b : Fin n → R) :
    autCircDot θ (a₁ + a₂) b = autCircDot θ a₁ b + autCircDot θ a₂ b := by
  rw [autCircDot_def, genCircDot_add_left]; rfl
@[simp, grind =] theorem autCircDot_add_right (θ : R ≃+* R) (a b₁ b₂ : Fin n → R) :
    autCircDot θ a (b₁ + b₂) = autCircDot θ a b₁ + autCircDot θ a b₂ := by
  rw [autCircDot_def, genCircDot_add_right]; rfl
@[simp, grind =] theorem autCircDot_zero_left (θ : R ≃+* R) (b : Fin n → R) :
    autCircDot θ 0 b = 0 := by rw [autCircDot_def, genCircDot_zero_left]
@[simp, grind =] theorem autCircDot_zero_right (θ : R ≃+* R) (a : Fin n → R) :
    autCircDot θ a 0 = 0 := by rw [autCircDot_def, genCircDot_zero_right]
@[simp, grind =] theorem autCircDot_neg_left (θ : R ≃+* R) (a b : Fin n → R) :
    autCircDot θ (-a) b = -autCircDot θ a b := by rw [autCircDot_def, genCircDot_neg_left]; rfl
@[simp, grind =] theorem autCircDot_neg_right (θ : R ≃+* R) (a b : Fin n → R) :
    autCircDot θ a (-b) = -autCircDot θ a b := by rw [autCircDot_def, genCircDot_neg_right]; rfl
@[simp, grind =] theorem autCircDot_sub_left (θ : R ≃+* R) (a₁ a₂ b : Fin n → R) :
    autCircDot θ (a₁ - a₂) b = autCircDot θ a₁ b - autCircDot θ a₂ b := by
  rw [autCircDot_def, genCircDot_sub_left]; rfl
@[simp, grind =] theorem autCircDot_sub_right (θ : R ≃+* R) (a b₁ b₂ : Fin n → R) :
    autCircDot θ a (b₁ - b₂) = autCircDot θ a b₁ - autCircDot θ a b₂ := by
  rw [autCircDot_def, genCircDot_sub_right]; rfl

@[simp, grind =] theorem autStarDot_add_left (θ : R ≃+* R) (a₁ a₂ b : Fin n → R) :
    autStarDot θ (a₁ + a₂) b = autStarDot θ a₁ b + autStarDot θ a₂ b := by
  rw [autStarDot_def, genStarDot_add_left]; rfl
@[simp, grind =] theorem autStarDot_add_right (θ : R ≃+* R) (a b₁ b₂ : Fin n → R) :
    autStarDot θ a (b₁ + b₂) = autStarDot θ a b₁ + autStarDot θ a b₂ := by
  rw [autStarDot_def, genStarDot_add_right]; rfl
@[simp, grind =] theorem autStarDot_zero_left (θ : R ≃+* R) (b : Fin n → R) :
    autStarDot θ 0 b = 0 := by rw [autStarDot_def, genStarDot_zero_left]
@[simp, grind =] theorem autStarDot_zero_right (θ : R ≃+* R) (a : Fin n → R) :
    autStarDot θ a 0 = 0 := by rw [autStarDot_def, genStarDot_zero_right]
@[simp, grind =] theorem autStarDot_neg_left (θ : R ≃+* R) (a b : Fin n → R) :
    autStarDot θ (-a) b = -autStarDot θ a b := by rw [autStarDot_def, genStarDot_neg_left]; rfl
@[simp, grind =] theorem autStarDot_neg_right (θ : R ≃+* R) (a b : Fin n → R) :
    autStarDot θ a (-b) = -autStarDot θ a b := by rw [autStarDot_def, genStarDot_neg_right]; rfl
@[simp, grind =] theorem autStarDot_sub_left (θ : R ≃+* R) (a₁ a₂ b : Fin n → R) :
    autStarDot θ (a₁ - a₂) b = autStarDot θ a₁ b - autStarDot θ a₂ b := by
  rw [autStarDot_def, genStarDot_sub_left]; rfl
@[simp, grind =] theorem autStarDot_sub_right (θ : R ≃+* R) (a b₁ b₂ : Fin n → R) :
    autStarDot θ a (b₁ - b₂) = autStarDot θ a b₁ - autStarDot θ a b₂ := by
  rw [autStarDot_def, genStarDot_sub_right]; rfl

/-- Left `R`-linearity of `Matrix.autCircDot` over any ring `R`. -/
@[simp, grind =] theorem autCircDot_smul_left (θ : R ≃+* R) (r : R) (a b : Fin n → R) :
    autCircDot θ (r • a) b = r * autCircDot θ a b := by
  rw [autCircDot_def, autCircDot_def]; exact genCircDot_smul_left (fun _ _ ↦ rfl) r a b

/-- Left `R`-linearity of `Matrix.autStarDot` over any ring `R`. -/
@[simp, grind =] theorem autStarDot_smul_left (θ : R ≃+* R) (r : R) (a b : Fin n → R) :
    autStarDot θ (r • a) b = r * autStarDot θ a b := by
  rw [autStarDot_def, autStarDot_def]; exact genStarDot_smul_left (fun _ _ ↦ rfl) r a b

/-- When `θ` is involutive, `Matrix.autStarDot θ` agrees with `x ⬝ᵥ colAutAddEquiv θ y`. -/
theorem autStarDot_eq_dotProduct_of_involutive {θ : R ≃+* R} (hθ : Function.Involutive θ)
    (x y : Fin n → R) : autStarDot θ x y = x ⬝ᵥ colAutAddEquiv θ y := by
  rw [autStarDot_eq_dotProduct, colAutAddEquiv_symm_eq_self_of_involutive hθ]

/-- When `θ` is involutive, `Matrix.autStarDot θ` and `Matrix.autCircDot θ` coincide. -/
theorem autStarDot_eq_autCircDot_of_involutive {θ : R ≃+* R} (hθ : Function.Involutive θ)
    (x y : Fin n → R) : autStarDot θ x y = autCircDot θ x y := by
  rw [autStarDot_eq_dotProduct_of_involutive hθ, autCircDot_eq_dotProduct]

end ColAutAndScalarProducts

/-! ### Automorphism orthogonals, algebraic structures, and classical transport -/

section AutOrthogonals

variable {n : ℕ} {R : Type*} [Ring R]

/-- Left `*`-orthogonal `^{⊥*} C = {x | ∀ c ∈ C, autStarDot θ x c = 0}` with respect to `θ`. -/
def leftStarOrth (θ : R ≃+* R) (C : Set (Fin n → R)) : Set (Fin n → R) :=
  genLeftStarOrth (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C

/-- Definitional unfolding of `Matrix.leftStarOrth`. -/
theorem leftStarOrth_def (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftStarOrth θ C =
      genLeftStarOrth (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C := by rfl

@[simp, grind =] theorem mem_leftStarOrth {θ : R ≃+* R} {C : Set (Fin n → R)} {x : Fin n → R} :
    x ∈ leftStarOrth θ C ↔ ∀ c ∈ C, autStarDot θ x c = 0 := by
  rw [leftStarOrth_def, mem_genLeftStarOrth]; simp only [← autStarDot_def]

/-- Right `*`-orthogonal `C^{*⊥} = {x | ∀ c ∈ C, autStarDot θ c x = 0}` with respect to `θ`. -/
def rightStarOrth (θ : R ≃+* R) (C : Set (Fin n → R)) : Set (Fin n → R) :=
  genRightStarOrth (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C

/-- Definitional unfolding of `Matrix.rightStarOrth`. -/
theorem rightStarOrth_def (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightStarOrth θ C =
      genRightStarOrth (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C := by rfl

@[simp, grind =] theorem mem_rightStarOrth {θ : R ≃+* R} {C : Set (Fin n → R)} {x : Fin n → R} :
    x ∈ rightStarOrth θ C ↔ ∀ c ∈ C, autStarDot θ c x = 0 := by
  rw [rightStarOrth_def, mem_genRightStarOrth]; simp only [← autStarDot_def]

/-- Left `∘`-orthogonal `^{⊥∘} C = {x | ∀ c ∈ C, autCircDot θ x c = 0}` with respect to `θ`. -/
def leftCircOrth (θ : R ≃+* R) (C : Set (Fin n → R)) : Set (Fin n → R) :=
  genLeftCircOrth (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C

/-- Definitional unfolding of `Matrix.leftCircOrth`. -/
theorem leftCircOrth_def (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftCircOrth θ C =
      genLeftCircOrth (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C := by rfl

@[simp, grind =] theorem mem_leftCircOrth {θ : R ≃+* R} {C : Set (Fin n → R)} {x : Fin n → R} :
    x ∈ leftCircOrth θ C ↔ ∀ c ∈ C, autCircDot θ x c = 0 := by
  rw [leftCircOrth_def, mem_genLeftCircOrth]; simp only [← autCircDot_def]

/-- Right `∘`-orthogonal `C^{∘⊥} = {x | ∀ c ∈ C, autCircDot θ c x = 0}` with respect to `θ`. -/
def rightCircOrth (θ : R ≃+* R) (C : Set (Fin n → R)) : Set (Fin n → R) :=
  genRightCircOrth (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C

/-- Definitional unfolding of `Matrix.rightCircOrth`. -/
theorem rightCircOrth_def (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightCircOrth θ C =
      genRightCircOrth (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C := by rfl

@[simp, grind =] theorem mem_rightCircOrth {θ : R ≃+* R} {C : Set (Fin n → R)} {x : Fin n → R} :
    x ∈ rightCircOrth θ C ↔ ∀ c ∈ C, autCircDot θ c x = 0 := by
  rw [rightCircOrth_def, mem_genRightCircOrth]; simp only [← autCircDot_def]

@[simp] theorem leftStarOrth_refl (C : Set (Fin n → R)) :
    leftStarOrth (RingEquiv.refl R) C = leftDotOrth C := by
  rw [leftStarOrth_def, colAutAddEquiv_refl, genLeftStarOrth_refl]

@[simp] theorem rightStarOrth_refl (C : Set (Fin n → R)) :
    rightStarOrth (RingEquiv.refl R) C = rightDotOrth C := by
  rw [rightStarOrth_def, colAutAddEquiv_refl, genRightStarOrth_refl]

@[simp] theorem leftCircOrth_refl (C : Set (Fin n → R)) :
    leftCircOrth (RingEquiv.refl R) C = leftDotOrth C := by
  rw [leftCircOrth_def, colAutAddEquiv_refl, genLeftCircOrth_refl]

@[simp] theorem rightCircOrth_refl (C : Set (Fin n → R)) :
    rightCircOrth (RingEquiv.refl R) C = rightDotOrth C := by
  rw [rightCircOrth_def, colAutAddEquiv_refl, genRightCircOrth_refl]

@[simp] theorem leftCircOrth_symm_eq_leftStarOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftCircOrth θ.symm C = leftStarOrth θ C := by
  rw [leftCircOrth_def, leftStarOrth_def, ← colAutAddEquiv_symm]
  exact genLeftCircOrth_symm (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C

@[simp] theorem rightCircOrth_symm_eq_rightStarOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightCircOrth θ.symm C = rightStarOrth θ C := by
  rw [rightCircOrth_def, rightStarOrth_def, ← colAutAddEquiv_symm]
  exact genRightCircOrth_symm (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C

@[simp] theorem leftStarOrth_symm_eq_leftCircOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftStarOrth θ.symm C = leftCircOrth θ C := by
  simpa using (leftCircOrth_symm_eq_leftStarOrth θ.symm C).symm

@[simp] theorem rightStarOrth_symm_eq_rightCircOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightStarOrth θ.symm C = rightCircOrth θ C := by
  simpa using (rightCircOrth_symm_eq_rightStarOrth θ.symm C).symm

/-- Left `R`-submodule structure on `Matrix.leftStarOrth θ C` over any ring `R`. -/
def leftStarOrthSubmodule (θ : R ≃+* R) (C : Set (Fin n → R)) : Submodule R (Fin n → R) :=
  genLeftStarOrthSubmodule (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R)
    (fun _ _ ↦ by simp) C

/-- Definitional unfolding of `Matrix.leftStarOrthSubmodule`. -/
theorem leftStarOrthSubmodule_def (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftStarOrthSubmodule θ C =
      genLeftStarOrthSubmodule (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R)
        (fun _ _ ↦ by simp) C := by rfl

@[simp, grind =] theorem coe_leftStarOrthSubmodule (θ : R ≃+* R) (C : Set (Fin n → R)) :
    (leftStarOrthSubmodule θ C : Set (Fin n → R)) = leftStarOrth θ C := by
  rw [leftStarOrthSubmodule_def, coe_genLeftStarOrthSubmodule, leftStarOrth_def]

@[simp, grind =] theorem mem_leftStarOrthSubmodule {θ : R ≃+* R} {C : Set (Fin n → R)}
    {x : Fin n → R} :
    x ∈ leftStarOrthSubmodule θ C ↔ ∀ c ∈ C, autStarDot θ x c = 0 := by
  rw [← SetLike.mem_coe, coe_leftStarOrthSubmodule, mem_leftStarOrth]

/-- Left `R`-submodule structure on `Matrix.leftCircOrth θ C` over any ring `R`. -/
def leftCircOrthSubmodule (θ : R ≃+* R) (C : Set (Fin n → R)) : Submodule R (Fin n → R) :=
  genLeftCircOrthSubmodule (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R)
    (fun _ _ ↦ by simp) C

/-- Definitional unfolding of `Matrix.leftCircOrthSubmodule`. -/
theorem leftCircOrthSubmodule_def (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftCircOrthSubmodule θ C =
      genLeftCircOrthSubmodule (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R)
        (fun _ _ ↦ by simp) C := by rfl

@[simp, grind =] theorem coe_leftCircOrthSubmodule (θ : R ≃+* R) (C : Set (Fin n → R)) :
    (leftCircOrthSubmodule θ C : Set (Fin n → R)) = leftCircOrth θ C := by
  rw [leftCircOrthSubmodule_def, coe_genLeftCircOrthSubmodule, leftCircOrth_def]

@[simp, grind =] theorem mem_leftCircOrthSubmodule {θ : R ≃+* R} {C : Set (Fin n → R)}
    {x : Fin n → R} :
    x ∈ leftCircOrthSubmodule θ C ↔ ∀ c ∈ C, autCircDot θ x c = 0 := by
  rw [← SetLike.mem_coe, coe_leftCircOrthSubmodule, mem_leftCircOrth]

/-- Additive subgroup structure on `Matrix.rightStarOrth θ C` over any ring `R`. -/
def rightStarOrthAddSubgroup (θ : R ≃+* R) (C : Set (Fin n → R)) : AddSubgroup (Fin n → R) :=
  genRightStarOrthAddSubgroup (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C

/-- Definitional unfolding of `Matrix.rightStarOrthAddSubgroup`. -/
theorem rightStarOrthAddSubgroup_def (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightStarOrthAddSubgroup θ C =
      genRightStarOrthAddSubgroup (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ)
        (AddEquiv.refl R) C := by rfl

@[simp, grind =] theorem coe_rightStarOrthAddSubgroup (θ : R ≃+* R) (C : Set (Fin n → R)) :
    (rightStarOrthAddSubgroup θ C : Set (Fin n → R)) = rightStarOrth θ C := by
  rw [rightStarOrthAddSubgroup_def, coe_genRightStarOrthAddSubgroup, rightStarOrth_def]

@[simp, grind =] theorem mem_rightStarOrthAddSubgroup {θ : R ≃+* R} {C : Set (Fin n → R)}
    {x : Fin n → R} :
    x ∈ rightStarOrthAddSubgroup θ C ↔ ∀ c ∈ C, autStarDot θ c x = 0 := by
  rw [← SetLike.mem_coe, coe_rightStarOrthAddSubgroup, mem_rightStarOrth]

/-- Additive subgroup structure on `Matrix.rightCircOrth θ C` over any ring `R`. -/
def rightCircOrthAddSubgroup (θ : R ≃+* R) (C : Set (Fin n → R)) : AddSubgroup (Fin n → R) :=
  genRightCircOrthAddSubgroup (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ) (AddEquiv.refl R) C

/-- Definitional unfolding of `Matrix.rightCircOrthAddSubgroup`. -/
theorem rightCircOrthAddSubgroup_def (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightCircOrthAddSubgroup θ C =
      genRightCircOrthAddSubgroup (AddEquiv.refl (Fin n → R)) (colAutAddEquiv θ)
        (AddEquiv.refl R) C := by rfl

@[simp, grind =] theorem coe_rightCircOrthAddSubgroup (θ : R ≃+* R) (C : Set (Fin n → R)) :
    (rightCircOrthAddSubgroup θ C : Set (Fin n → R)) = rightCircOrth θ C := by
  rw [rightCircOrthAddSubgroup_def, coe_genRightCircOrthAddSubgroup, rightCircOrth_def]

@[simp, grind =] theorem mem_rightCircOrthAddSubgroup {θ : R ≃+* R} {C : Set (Fin n → R)}
    {x : Fin n → R} :
    x ∈ rightCircOrthAddSubgroup θ C ↔ ∀ c ∈ C, autCircDot θ c x = 0 := by
  rw [← SetLike.mem_coe, coe_rightCircOrthAddSubgroup, mem_rightCircOrth]

/-- Galois connection between `Matrix.leftStarOrth θ` and `Matrix.rightStarOrth θ`. -/
theorem subset_leftStarOrth_iff_subset_rightStarOrth (θ : R ≃+* R) {C D : Set (Fin n → R)} :
    C ⊆ leftStarOrth θ D ↔ D ⊆ rightStarOrth θ C := by
  rw [leftStarOrth_def, rightStarOrth_def]
  exact subset_genLeftStarOrth_iff_subset_genRightStarOrth _ _ _

/-- Galois connection between `Matrix.leftCircOrth θ` and `Matrix.rightCircOrth θ`. -/
theorem subset_leftCircOrth_iff_subset_rightCircOrth (θ : R ≃+* R) {C D : Set (Fin n → R)} :
    C ⊆ leftCircOrth θ D ↔ D ⊆ rightCircOrth θ C := by
  rw [leftCircOrth_def, rightCircOrth_def]
  exact subset_genLeftCircOrth_iff_subset_genRightCircOrth _ _ _

/-- Double-orthogonal inclusion `C ⊆ ^{⊥*}(C^{*⊥})` for `Matrix.autStarDot`. -/
theorem subset_leftStarOrth_rightStarOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    C ⊆ leftStarOrth θ (rightStarOrth θ C) := by
  rw [leftStarOrth_def, rightStarOrth_def]
  exact subset_genLeftStarOrth_genRightStarOrth _ _ _ C

/-- Double-orthogonal inclusion `C ⊆ (^{⊥*} C)^{*⊥}` for `Matrix.autStarDot`. -/
theorem subset_rightStarOrth_leftStarOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    C ⊆ rightStarOrth θ (leftStarOrth θ C) := by
  rw [rightStarOrth_def, leftStarOrth_def]
  exact subset_genRightStarOrth_genLeftStarOrth _ _ _ C

/-- Double-orthogonal inclusion `C ⊆ ^{⊥∘}(C^{∘⊥})` for `Matrix.autCircDot`. -/
theorem subset_leftCircOrth_rightCircOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    C ⊆ leftCircOrth θ (rightCircOrth θ C) := by
  rw [leftCircOrth_def, rightCircOrth_def]
  exact subset_genLeftCircOrth_genRightCircOrth _ _ _ C

/-- Double-orthogonal inclusion `C ⊆ (^{⊥∘} C)^{∘⊥}` for `Matrix.autCircDot`. -/
theorem subset_rightCircOrth_leftCircOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    C ⊆ rightCircOrth θ (leftCircOrth θ C) := by
  rw [rightCircOrth_def, leftCircOrth_def]
  exact subset_genRightCircOrth_genLeftCircOrth _ _ _ C

/-- Classical dot-product transport for `Matrix.leftCircOrth`:
`^{⊥∘} C = leftDotOrth (colAutAddEquiv θ '' C)`. -/
theorem leftCircOrth_eq_leftDotOrth_image (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftCircOrth θ C = leftDotOrth (colAutAddEquiv θ '' C) := by
  rw [leftCircOrth_def, genLeftCircOrth_eq_symm_image_leftDotOrth]; simp

/-- Classical dot-product transport for `Matrix.rightCircOrth`:
`C^{∘⊥} = (colAutAddEquiv θ).symm '' rightDotOrth C`. -/
theorem rightCircOrth_eq_symm_image_rightDotOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightCircOrth θ C = (colAutAddEquiv θ).symm '' rightDotOrth C := by
  rw [rightCircOrth_def, genRightCircOrth_eq_symm_image_rightDotOrth]; simp

/-- Image characterization of the classical right orthogonal via `Matrix.rightCircOrth`:
`rightDotOrth C = colAutAddEquiv θ '' rightCircOrth θ C`. -/
theorem rightDotOrth_eq_image_rightCircOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightDotOrth C = colAutAddEquiv θ '' rightCircOrth θ C := by
  rw [rightCircOrth_eq_symm_image_rightDotOrth, Set.image_image]; simp

/-- Repaired classical dot-product transport for `Matrix.leftStarOrth`:
`^{⊥*} C = leftDotOrth ((colAutAddEquiv θ).symm '' C)`. -/
theorem leftStarOrth_eq_leftDotOrth_symm_image (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftStarOrth θ C = leftDotOrth ((colAutAddEquiv θ).symm '' C) := by
  rw [leftStarOrth_def, genLeftStarOrth_eq_image_leftDotOrth]; simp

/-- Classical dot-product transport for `Matrix.rightStarOrth`:
`C^{*⊥} = colAutAddEquiv θ '' rightDotOrth C`. -/
theorem rightStarOrth_eq_image_rightDotOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightStarOrth θ C = colAutAddEquiv θ '' rightDotOrth C := by
  rw [rightStarOrth_def, genRightStarOrth_eq_image_rightDotOrth]; simp

/-- Repaired image characterization of the classical right orthogonal via `Matrix.rightStarOrth`:
`rightDotOrth C = (colAutAddEquiv θ).symm '' rightStarOrth θ C`. -/
theorem rightDotOrth_eq_symm_image_rightStarOrth (θ : R ≃+* R) (C : Set (Fin n → R)) :
    rightDotOrth C = (colAutAddEquiv θ).symm '' rightStarOrth θ C := by
  rw [rightStarOrth_eq_image_rightDotOrth, Set.image_image]; simp

/-- When `θ` is involutive, `Matrix.leftStarOrth θ C` equals
`leftDotOrth (colAutAddEquiv θ '' C)`. -/
theorem leftStarOrth_eq_leftDotOrth_image_of_involutive {θ : R ≃+* R}
    (hθ : Function.Involutive θ) (C : Set (Fin n → R)) :
    leftStarOrth θ C = leftDotOrth (colAutAddEquiv θ '' C) := by
  rw [leftStarOrth_eq_leftDotOrth_symm_image, colAutAddEquiv_symm_eq_self_of_involutive hθ]

/-- When `θ` is involutive, `rightDotOrth C` equals `colAutAddEquiv θ '' rightStarOrth θ C`. -/
theorem rightDotOrth_eq_image_rightStarOrth_of_involutive {θ : R ≃+* R}
    (hθ : Function.Involutive θ) (C : Set (Fin n → R)) :
    rightDotOrth C = colAutAddEquiv θ '' rightStarOrth θ C := by
  rw [rightDotOrth_eq_symm_image_rightStarOrth, colAutAddEquiv_symm_eq_self_of_involutive hθ]

/-- When `θ` is involutive, `Matrix.leftStarOrth θ C` and `Matrix.leftCircOrth θ C` coincide. -/
theorem leftStarOrth_eq_leftCircOrth_of_involutive {θ : R ≃+* R}
    (hθ : Function.Involutive θ) (C : Set (Fin n → R)) :
    leftStarOrth θ C = leftCircOrth θ C := by
  rw [leftStarOrth_eq_leftDotOrth_image_of_involutive hθ, leftCircOrth_eq_leftDotOrth_image]

/-- When `θ` is involutive, `Matrix.rightStarOrth θ C` and `Matrix.rightCircOrth θ C` coincide. -/
theorem rightStarOrth_eq_rightCircOrth_of_involutive {θ : R ≃+* R}
    (hθ : Function.Involutive θ) (C : Set (Fin n → R)) :
    rightStarOrth θ C = rightCircOrth θ C := by
  rw [rightStarOrth_eq_image_rightDotOrth, rightCircOrth_eq_symm_image_rightDotOrth,
    colAutAddEquiv_symm_eq_self_of_involutive hθ]

private lemma leftDotOrth_univ : leftDotOrth (Set.univ : Set (Fin n → R)) = {0} := by
  ext x
  simp only [mem_leftDotOrth, Set.mem_univ, forall_true_left, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ funext fun i ↦ ?_, by rintro rfl c; exact zero_dotProduct c⟩
  have hi := hx (Pi.single i 1)
  rwa [dotProduct_single, mul_one] at hi

private lemma rightDotOrth_univ : rightDotOrth (Set.univ : Set (Fin n → R)) = {0} := by
  ext x
  simp only [mem_rightDotOrth, Set.mem_univ, forall_true_left, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ funext fun i ↦ ?_, by rintro rfl c; exact dotProduct_zero c⟩
  have hi := hx (Pi.single i 1)
  rwa [single_dotProduct, one_mul] at hi

@[simp] theorem leftStarOrth_empty (θ : R ≃+* R) :
    leftStarOrth θ (∅ : Set (Fin n → R)) = Set.univ := by ext x; simp
@[simp] theorem rightStarOrth_empty (θ : R ≃+* R) :
    rightStarOrth θ (∅ : Set (Fin n → R)) = Set.univ := by ext x; simp
@[simp] theorem leftCircOrth_empty (θ : R ≃+* R) :
    leftCircOrth θ (∅ : Set (Fin n → R)) = Set.univ := by ext x; simp
@[simp] theorem rightCircOrth_empty (θ : R ≃+* R) :
    rightCircOrth θ (∅ : Set (Fin n → R)) = Set.univ := by ext x; simp

@[simp] theorem leftStarOrth_singleton_zero (θ : R ≃+* R) :
    leftStarOrth θ ({0} : Set (Fin n → R)) = Set.univ := by ext x; simp
@[simp] theorem rightStarOrth_singleton_zero (θ : R ≃+* R) :
    rightStarOrth θ ({0} : Set (Fin n → R)) = Set.univ := by ext x; simp
@[simp] theorem leftCircOrth_singleton_zero (θ : R ≃+* R) :
    leftCircOrth θ ({0} : Set (Fin n → R)) = Set.univ := by ext x; simp
@[simp] theorem rightCircOrth_singleton_zero (θ : R ≃+* R) :
    rightCircOrth θ ({0} : Set (Fin n → R)) = Set.univ := by ext x; simp

/-- Over any ring `R`, the left `*`-orthogonal of the ambient space `Set.univ` is `{0}`. -/
@[simp] theorem leftStarOrth_univ (θ : R ≃+* R) :
    leftStarOrth θ (Set.univ : Set (Fin n → R)) = {0} := by
  rw [leftStarOrth_eq_leftDotOrth_symm_image,
    Set.image_univ_of_surjective (colAutAddEquiv θ).symm.surjective, leftDotOrth_univ]

/-- Over any ring `R`, the right `*`-orthogonal of the ambient space `Set.univ` is `{0}`. -/
@[simp] theorem rightStarOrth_univ (θ : R ≃+* R) :
    rightStarOrth θ (Set.univ : Set (Fin n → R)) = {0} := by
  rw [rightStarOrth_eq_image_rightDotOrth, rightDotOrth_univ, Set.image_singleton, map_zero]

/-- Over any ring `R`, the left `∘`-orthogonal of the ambient space `Set.univ` is `{0}`. -/
@[simp] theorem leftCircOrth_univ (θ : R ≃+* R) :
    leftCircOrth θ (Set.univ : Set (Fin n → R)) = {0} := by
  rw [← leftStarOrth_symm_eq_leftCircOrth, leftStarOrth_univ]

/-- Over any ring `R`, the right `∘`-orthogonal of the ambient space `Set.univ` is `{0}`. -/
@[simp] theorem rightCircOrth_univ (θ : R ≃+* R) :
    rightCircOrth θ (Set.univ : Set (Fin n → R)) = {0} := by
  rw [← rightStarOrth_symm_eq_rightCircOrth, rightStarOrth_univ]

@[simp] theorem leftStarOrthSubmodule_singleton_zero (θ : R ≃+* R) :
    leftStarOrthSubmodule θ ({0} : Set (Fin n → R)) = ⊤ := by ext x; simp

@[simp] theorem leftCircOrthSubmodule_singleton_zero (θ : R ≃+* R) :
    leftCircOrthSubmodule θ ({0} : Set (Fin n → R)) = ⊤ := by ext x; simp

@[simp] theorem leftStarOrthSubmodule_univ (θ : R ≃+* R) :
    leftStarOrthSubmodule θ (Set.univ : Set (Fin n → R)) = ⊥ := by
  rw [← SetLike.coe_set_eq, coe_leftStarOrthSubmodule, leftStarOrth_univ, Submodule.bot_coe]

@[simp] theorem leftCircOrthSubmodule_univ (θ : R ≃+* R) :
    leftCircOrthSubmodule θ (Set.univ : Set (Fin n → R)) = ⊥ := by
  rw [← SetLike.coe_set_eq, coe_leftCircOrthSubmodule, leftCircOrth_univ, Submodule.bot_coe]

end AutOrthogonals

section CommEuclideanDualBridges

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Over a commutative ring, `Matrix.leftCircOrthSubmodule θ C` is the Euclidean dual of the
`R`-span of `colAutAddEquiv θ '' C`. -/
theorem leftCircOrthSubmodule_eq_euclideanDual_span (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftCircOrthSubmodule θ C = (Submodule.span R (colAutAddEquiv θ '' C)).euclideanDual := by
  ext x
  rw [← SetLike.mem_coe, coe_leftCircOrthSubmodule, leftCircOrth_eq_leftDotOrth_image,
    mem_leftDotOrth, Submodule.mem_euclideanDual_span]
  exact forall₂_congr fun _ _ ↦ by rw [dotProduct_comm]

/-- Over a commutative ring, `Matrix.leftStarOrthSubmodule θ C` is the Euclidean dual of the
`R`-span of `(colAutAddEquiv θ).symm '' C`. -/
theorem leftStarOrthSubmodule_eq_euclideanDual_span (θ : R ≃+* R) (C : Set (Fin n → R)) :
    leftStarOrthSubmodule θ C =
      (Submodule.span R ((colAutAddEquiv θ).symm '' C)).euclideanDual := by
  ext x
  rw [← SetLike.mem_coe, coe_leftStarOrthSubmodule, leftStarOrth_eq_leftDotOrth_symm_image,
    mem_leftDotOrth, Submodule.mem_euclideanDual_span]
  exact forall₂_congr fun _ _ ↦ by rw [dotProduct_comm]

/-- Over a commutative ring, the Euclidean dual of a submodule `C` satisfies
`(C.euclideanDual : Set _) = colAutAddEquiv θ '' rightCircOrth θ C`. -/
theorem coe_euclideanDual_eq_image_rightCircOrth (θ : R ≃+* R) (C : Submodule R (Fin n → R)) :
    (C.euclideanDual : Set (Fin n → R)) = colAutAddEquiv θ '' rightCircOrth θ (C : Set _) := by
  rw [coe_euclideanDual_eq_rightDotOrth, rightDotOrth_eq_image_rightCircOrth θ]

/-- Over a commutative ring, the Euclidean dual of a submodule `C` satisfies
`(C.euclideanDual : Set _) = (colAutAddEquiv θ).symm '' rightStarOrth θ C`. -/
theorem coe_euclideanDual_eq_symm_image_rightStarOrth (θ : R ≃+* R)
    (C : Submodule R (Fin n → R)) :
    (C.euclideanDual : Set (Fin n → R)) =
      (colAutAddEquiv θ).symm '' rightStarOrth θ (C : Set _) := by
  rw [coe_euclideanDual_eq_rightDotOrth, rightDotOrth_eq_symm_image_rightStarOrth θ]

/-- Over a commutative ring, `Matrix.rightStarOrth θ C` is the image of `C.euclideanDual` under
`Matrix.colAutAddEquiv θ`. -/
theorem rightStarOrth_eq_image_euclideanDual (θ : R ≃+* R) (C : Submodule R (Fin n → R)) :
    rightStarOrth θ (C : Set (Fin n → R)) = colAutAddEquiv θ '' (C.euclideanDual : Set _) := by
  rw [coe_euclideanDual_eq_rightDotOrth, rightStarOrth_eq_image_rightDotOrth]

/-- Over a commutative ring, `Matrix.rightCircOrth θ C` is the image of `C.euclideanDual` under
`(Matrix.colAutAddEquiv θ).symm`. -/
theorem rightCircOrth_eq_symm_image_euclideanDual (θ : R ≃+* R) (C : Submodule R (Fin n → R)) :
    rightCircOrth θ (C : Set (Fin n → R)) =
      (colAutAddEquiv θ).symm '' (C.euclideanDual : Set _) := by
  rw [coe_euclideanDual_eq_rightDotOrth, rightCircOrth_eq_symm_image_rightDotOrth]

@[simp] theorem leftStarOrthSubmodule_refl (C : Submodule R (Fin n → R)) :
    leftStarOrthSubmodule (RingEquiv.refl R) (C : Set (Fin n → R)) = C.euclideanDual := by
  rw [← SetLike.coe_set_eq, coe_leftStarOrthSubmodule, leftStarOrth_refl,
    coe_euclideanDual_eq_leftDotOrth]

@[simp] theorem leftCircOrthSubmodule_refl (C : Submodule R (Fin n → R)) :
    leftCircOrthSubmodule (RingEquiv.refl R) (C : Set (Fin n → R)) = C.euclideanDual := by
  rw [← SetLike.coe_set_eq, coe_leftCircOrthSubmodule, leftCircOrth_refl,
    coe_euclideanDual_eq_leftDotOrth]

end CommEuclideanDualBridges

/-! ### Sharpness witnesses over `𝔽₄` and counterexamples over `𝔽₈` -/

section SharpnessAndCounterexamples

/-- Sharpness witness over `𝔽₄` (`GaloisField 2 2`) with the Frobenius automorphism showing that
even when `C` is a linear code, `Matrix.rightStarOrth θ C` is not closed under scalar
multiplication. -/
theorem exists_rightStarOrth_not_smul_mem :
    ∃ (C : Submodule (GaloisField 2 2) (Fin 2 → GaloisField 2 2))
      (r : GaloisField 2 2) (x : Fin 2 → GaloisField 2 2),
      x ∈ rightStarOrth (frobeniusEquiv (GaloisField 2 2) 2) (C : Set (Fin 2 → GaloisField 2 2)) ∧
        r • x ∉
          rightStarOrth (frobeniusEquiv (GaloisField 2 2) 2) (C : Set (Fin 2 → GaloisField 2 2)) :=
  by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have h2 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
  let θ := frobeniusEquiv (GaloisField 2 2) 2
  have hθsymm : θ.symm ω = ω ^ 2 := by
    apply θ.symm_apply_eq.mpr; rw [frobeniusEquiv_def]; linear_combination -ω * h3
  refine ⟨Submodule.span (GaloisField 2 2) {![1, 1]}, ω, ![1, 1], ?_, ?_⟩
  · rw [mem_rightStarOrth]
    intro c hc
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hc
    obtain ⟨s, rfl⟩ := hc
    rw [autStarDot_smul_left, autStarDot_eq_sum, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, neg_zero, zpow_zero,
      cons_val_zero, cons_val_one, map_one, mul_one]
    linear_combination s * h2
  · rw [mem_rightStarOrth]
    intro hmem
    have hdot := hmem ![1, 1] (Submodule.subset_span (Set.mem_singleton _))
    rw [autStarDot_eq_sum, Fin.sum_univ_two] at hdot
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, neg_zero, zpow_zero,
      zpow_neg, zpow_one, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, mul_one,
      one_mul] at hdot
    change ω + θ.symm ω = 0 at hdot
    rw [hθsymm] at hdot
    exact one_ne_zero (α := GaloisField 2 2) (by linear_combination hω - hdot)

/-- Sharpness witness over `𝔽₄` (`GaloisField 2 2`) with the Frobenius automorphism showing that
even when `C` is a linear code, `Matrix.rightCircOrth θ C` is not closed under scalar
multiplication. -/
theorem exists_rightCircOrth_not_smul_mem :
    ∃ (C : Submodule (GaloisField 2 2) (Fin 2 → GaloisField 2 2))
      (r : GaloisField 2 2) (x : Fin 2 → GaloisField 2 2),
      x ∈ rightCircOrth (frobeniusEquiv (GaloisField 2 2) 2) (C : Set (Fin 2 → GaloisField 2 2)) ∧
        r • x ∉
          rightCircOrth (frobeniusEquiv (GaloisField 2 2) 2) (C : Set (Fin 2 → GaloisField 2 2)) :=
  by
  obtain ⟨C, r, x, hx, hrx⟩ := exists_rightStarOrth_not_smul_mem
  have hinv : Function.Involutive (frobeniusEquiv (GaloisField 2 2) 2) := by
    have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    have hfcard : Fintype.card (GaloisField 2 2) = 4 :=
      Nat.card_eq_fintype_card.symm.trans hcard
    intro z
    rw [frobeniusEquiv_def, frobeniusEquiv_def]
    calc (z ^ 2) ^ 2 = z ^ 4 := by ring
      _ = z := by rw [← hfcard]; exact FiniteField.pow_card z
  rw [rightStarOrth_eq_rightCircOrth_of_involutive hinv] at hx hrx
  exact ⟨C, r, x, hx, hrx⟩

private theorem exists_galoisField_two_three_pow_four_ne :
    ∃ α : GaloisField 2 3, α ^ 4 ≠ α := by
  classical
  have hcard : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by decide)
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hfcard : Fintype.card (GaloisField 2 3) = 8 :=
    Nat.card_eq_fintype_card.symm.trans hcard
  by_contra! hall
  have hmem : ∀ α : GaloisField 2 3, α ∈ ({0, 1} : Finset (GaloisField 2 3)) := by
    intro α
    by_cases h0 : α = 0
    · simp [h0]
    · have hα8 : α ^ 8 = α := by rw [← hfcard]; exact FiniteField.pow_card α
      have hα7 : α ^ 7 = 1 := mul_right_cancel₀ h0 (by rw [← pow_succ, hα8, one_mul])
      have hα3 : α ^ 3 = 1 := mul_right_cancel₀ h0 (by rw [← pow_succ, hall α, one_mul])
      have hα1 : α = 1 := by
        calc α = α * (α ^ 3) ^ 2 := by rw [hα3, one_pow, mul_one]
          _ = α ^ 7 := by ring
          _ = 1 := hα7
      simp [hα1]
  have hle : Fintype.card (GaloisField 2 3) ≤ 2 := by
    calc Fintype.card (GaloisField 2 3)
        = (Finset.univ : Finset (GaloisField 2 3)).card := rfl
      _ ≤ ({0, 1} : Finset (GaloisField 2 3)).card := Finset.card_le_card fun α _ ↦ hmem α
      _ ≤ 2 := Finset.card_insert_le 0 {1}
  omega

private theorem frobeniusEquiv_two_three_zpow_three :
    (frobeniusEquiv (GaloisField 2 3) 2) ^ (3 : ℤ) = 1 := by
  have hcard : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by decide)
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hfcard : Fintype.card (GaloisField 2 3) = 8 := Nat.card_eq_fintype_card.symm.trans hcard
  ext z
  change (frobeniusEquiv (GaloisField 2 3) 2)
    ((frobeniusEquiv (GaloisField 2 3) 2) ((frobeniusEquiv (GaloisField 2 3) 2) z)) = z
  simp only [frobeniusEquiv_def]
  calc ((z ^ 2) ^ 2) ^ 2 = z ^ 8 := by ring
    _ = z := by rw [← hfcard]; exact FiniteField.pow_card z

/-- Counterexample over `𝔽₈` (`GaloisField 2 3`) with the Frobenius automorphism `θ(z) = z²`
showing that `autStarDot θ x y` need not equal `x ⬝ᵥ colAutAddEquiv θ y` when `θ` has order
greater than `2`. -/
theorem prop_2_13_two_counterexample :
    ∃ x y : Fin 2 → GaloisField 2 3,
      autStarDot (frobeniusEquiv (GaloisField 2 3) 2) x y ≠
        x ⬝ᵥ colAutAddEquiv (frobeniusEquiv (GaloisField 2 3) 2) y := by
  obtain ⟨α, hα⟩ := exists_galoisField_two_three_pow_four_ne
  let θ := frobeniusEquiv (GaloisField 2 3) 2
  refine ⟨![0, 1], ![0, α], fun heq ↦ hα ?_⟩
  rw [autStarDot_eq_sum, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two] at heq
  simp only [colAutAddEquiv_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    neg_zero, zpow_zero, zpow_neg, zpow_one, cons_val_zero, cons_val_one, zero_mul, one_mul,
    zero_add] at heq
  change θ.symm α = θ α at heq
  have happly := congrArg θ heq
  rw [θ.apply_symm_apply, frobeniusEquiv_def, frobeniusEquiv_def] at happly
  linear_combination -happly

/-- Counterexample over `𝔽₈` (`GaloisField 2 3`) with the Frobenius automorphism `θ(z) = z²` and a
`1`-dimensional `𝔽₈`-linear code `C` for which both un-inverted transport equalities fail:
`leftStarOrth θ C ≠ leftDotOrth (colAutAddEquiv θ '' C)` and
`rightDotOrth C ≠ colAutAddEquiv θ '' rightStarOrth θ C`. -/
theorem prop_2_13_four_counterexample :
    ∃ C : Submodule (GaloisField 2 3) (Fin 5 → GaloisField 2 3),
      leftStarOrth (frobeniusEquiv (GaloisField 2 3) 2) (C : Set (Fin 5 → GaloisField 2 3)) ≠
        leftDotOrth
          (colAutAddEquiv (frobeniusEquiv (GaloisField 2 3) 2) ''
            (C : Set (Fin 5 → GaloisField 2 3))) ∧
      rightDotOrth (C : Set (Fin 5 → GaloisField 2 3)) ≠
        colAutAddEquiv (frobeniusEquiv (GaloisField 2 3) 2) ''
          rightStarOrth (frobeniusEquiv (GaloisField 2 3) 2)
            (C : Set (Fin 5 → GaloisField 2 3)) := by
  obtain ⟨α, hα⟩ := exists_galoisField_two_three_pow_four_ne
  let θ := frobeniusEquiv (GaloisField 2 3) 2
  have hθ3 : θ ^ (3 : ℤ) = 1 := frobeniusEquiv_two_three_zpow_three
  have hθ4 : θ ^ (4 : ℤ) = θ := by
    calc θ ^ (4 : ℤ) = θ ^ ((3 : ℤ) + 1) := rfl
      _ = θ ^ (3 : ℤ) * θ ^ (1 : ℤ) := zpow_add θ 3 1
      _ = θ := by rw [hθ3, one_mul, zpow_one]
  have hθm4 : θ ^ (-4 : ℤ) = θ⁻¹ := by
    calc θ ^ (-4 : ℤ) = (θ ^ (4 : ℤ))⁻¹ := zpow_neg θ 4
      _ = θ⁻¹ := by rw [hθ4]
  have hθsymm2 : θ.symm (θ.symm α) = θ α := by
    have h := congrArg (fun f : GaloisField 2 3 ≃+* GaloisField 2 3 ↦ f (θ.symm (θ.symm α))) hθ3
    change θ (θ (θ (θ.symm (θ.symm α)))) = θ.symm (θ.symm α) at h
    rw [θ.apply_symm_apply, θ.apply_symm_apply] at h
    exact h.symm
  let _ : CharP (GaloisField 2 3) 2 := by
    have hcard : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by decide)
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    exact charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hcard : _ = 2 ^ 3)
  let g : Fin 5 → GaloisField 2 3 := ![0, 1, 0, 0, α]
  let C : Submodule (GaloisField 2 3) (Fin 5 → GaloisField 2 3) :=
    Submodule.span (GaloisField 2 3) {g}
  refine ⟨C, ?_, ?_⟩
  · intro heq
    let x : Fin 5 → GaloisField 2 3 := ![0, θ.symm α, 0, 0, 1]
    have hx : x ∈ leftStarOrth θ (C : Set (Fin 5 → GaloisField 2 3)) := by
      rw [mem_leftStarOrth]
      intro c hc
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hc
      obtain ⟨s, rfl⟩ := hc
      rw [autStarDot_eq_sum, Fin.sum_univ_five]
      simp only [x, g, Pi.smul_apply, smul_eq_mul, Fin.isValue, cons_val_zero, cons_val_one,
        cons_val, zero_mul, zero_add, add_zero, mul_one, one_mul, Fin.val_one, Nat.cast_one,
        zpow_neg, zpow_one]
      change θ.symm α * (θ⁻¹ s) + (θ ^ (-4 : ℤ)) (s * α) = 0
      rw [hθm4, map_mul]
      change θ.symm α * θ.symm s + θ.symm s * θ.symm α = 0
      rw [mul_comm (θ.symm s) (θ.symm α)]
      exact CharTwo.add_self_eq_zero _
    rw [heq, mem_leftDotOrth] at hx
    have hg_img : colAutAddEquiv θ g ∈ colAutAddEquiv θ '' (C : Set (Fin 5 → GaloisField 2 3)) :=
      ⟨g, Submodule.subset_span (Set.mem_singleton g), rfl⟩
    have hdot := hx (colAutAddEquiv θ g) hg_img
    rw [dotProduct, Fin.sum_univ_five] at hdot
    simp only [x, g, colAutAddEquiv_apply, Fin.isValue, cons_val_zero, cons_val_one, cons_val,
      zero_mul, zero_add, add_zero, map_one, mul_one, one_mul, Fin.val_one, Nat.cast_one,
      zpow_one] at hdot
    change θ.symm α + (θ ^ (4 : ℤ)) α = 0 at hdot
    rw [hθ4] at hdot
    have heq_α : θ.symm α = θ α := CharTwo.add_eq_zero.mp hdot
    have happly := congrArg θ heq_α
    rw [θ.apply_symm_apply, frobeniusEquiv_def, frobeniusEquiv_def] at happly
    exact hα (by linear_combination -happly)
  · intro heq
    let y : Fin 5 → GaloisField 2 3 := ![0, α, 0, 0, 1]
    have hy : y ∈ rightDotOrth (C : Set (Fin 5 → GaloisField 2 3)) := by
      rw [mem_rightDotOrth]
      intro c hc
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hc
      obtain ⟨s, rfl⟩ := hc
      rw [dotProduct, Fin.sum_univ_five]
      simp only [y, g, Pi.smul_apply, smul_eq_mul, Fin.isValue, cons_val_zero, cons_val_one,
        cons_val, mul_zero, add_zero, zero_add, mul_one]
      exact CharTwo.add_self_eq_zero (s * α)
    rw [heq, Set.mem_image] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have hz_eq : z = (colAutAddEquiv θ).symm y := by rw [← hzy, AddEquiv.symm_apply_apply]
    rw [hz_eq, mem_rightStarOrth] at hz
    have hdot := hz g (Submodule.subset_span (Set.mem_singleton g))
    rw [autStarDot_eq_sum, Fin.sum_univ_five] at hdot
    simp only [y, g, colAutAddEquiv_symm_apply, Fin.isValue, cons_val_zero, cons_val_one,
      cons_val, zero_mul, zero_add, add_zero, one_mul, map_one, mul_one, Fin.val_one,
      Nat.cast_one, zpow_neg, zpow_one] at hdot
    change θ.symm (θ.symm α) + α = 0 at hdot
    rw [hθsymm2] at hdot
    have hθ_eq : θ α = α := CharTwo.add_eq_zero.mp hdot
    have h2 : α ^ 2 = α := hθ_eq
    exact hα (by calc α ^ 4 = (α ^ 2) ^ 2 := by ring
      _ = α := by rw [h2, h2])

end SharpnessAndCounterexamples

end Matrix

/-! ### Twisted LCD predicates -/

namespace Submodule

open _root_.Submodule

section Ring

variable {n : ℕ} {R : Type*} [Ring R]

/-- A left linear code `C : Submodule R (Fin n → R)` is *left `θ`-`*`-LCD* when it is disjoint
from its left `*`-orthogonal submodule `Matrix.leftStarOrthSubmodule θ C`
(`C ∩ ^{⊥*} C = {0}`). -/
def IsLeftStarLCD (θ : R ≃+* R) (C : Submodule R (Fin n → R)) : Prop :=
  Disjoint C (Matrix.leftStarOrthSubmodule θ (C : Set (Fin n → R)))

/-- Definitional characterization of `Submodule.IsLeftStarLCD`. -/
theorem isLeftStarLCD_def (θ : R ≃+* R) (C : Submodule R (Fin n → R)) :
    IsLeftStarLCD θ C ↔ Disjoint C (Matrix.leftStarOrthSubmodule θ (C : Set (Fin n → R))) := by
  rfl

/-- A left linear code `C : Submodule R (Fin n → R)` is *right `θ`-`*`-LCD* when
`C ∩ C^{*⊥} = {0}`. -/
def IsRightStarLCD (θ : R ≃+* R) (C : Submodule R (Fin n → R)) : Prop :=
  (C : Set (Fin n → R)) ∩ Matrix.rightStarOrth θ (C : Set (Fin n → R)) = {0}

/-- Definitional characterization of `Submodule.IsRightStarLCD`. -/
theorem isRightStarLCD_def (θ : R ≃+* R) (C : Submodule R (Fin n → R)) :
    IsRightStarLCD θ C ↔
      (C : Set (Fin n → R)) ∩ Matrix.rightStarOrth θ (C : Set (Fin n → R)) = {0} := by rfl

/-- A left linear code `C : Submodule R (Fin n → R)` is *left `θ`-`∘`-LCD* when it is disjoint
from its left `∘`-orthogonal submodule `Matrix.leftCircOrthSubmodule θ C`
(`C ∩ ^{⊥∘} C = {0}`). -/
def IsLeftCircLCD (θ : R ≃+* R) (C : Submodule R (Fin n → R)) : Prop :=
  Disjoint C (Matrix.leftCircOrthSubmodule θ (C : Set (Fin n → R)))

/-- Definitional characterization of `Submodule.IsLeftCircLCD`. -/
theorem isLeftCircLCD_def (θ : R ≃+* R) (C : Submodule R (Fin n → R)) :
    IsLeftCircLCD θ C ↔ Disjoint C (Matrix.leftCircOrthSubmodule θ (C : Set (Fin n → R))) := by
  rfl

/-- A left linear code `C : Submodule R (Fin n → R)` is *right `θ`-`∘`-LCD* when
`C ∩ C^{∘⊥} = {0}`. -/
def IsRightCircLCD (θ : R ≃+* R) (C : Submodule R (Fin n → R)) : Prop :=
  (C : Set (Fin n → R)) ∩ Matrix.rightCircOrth θ (C : Set (Fin n → R)) = {0}

/-- Definitional characterization of `Submodule.IsRightCircLCD`. -/
theorem isRightCircLCD_def (θ : R ≃+* R) (C : Submodule R (Fin n → R)) :
    IsRightCircLCD θ C ↔
      (C : Set (Fin n → R)) ∩ Matrix.rightCircOrth θ (C : Set (Fin n → R)) = {0} := by rfl

/-- Infimum characterization of `Submodule.IsLeftStarLCD`. -/
theorem isLeftStarLCD_iff_inf_eq_bot {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsLeftStarLCD θ C ↔ C ⊓ Matrix.leftStarOrthSubmodule θ (C : Set (Fin n → R)) = ⊥ := by
  rw [isLeftStarLCD_def, disjoint_iff]

/-- Infimum characterization of `Submodule.IsLeftCircLCD`. -/
theorem isLeftCircLCD_iff_inf_eq_bot {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsLeftCircLCD θ C ↔ C ⊓ Matrix.leftCircOrthSubmodule θ (C : Set (Fin n → R)) = ⊥ := by
  rw [isLeftCircLCD_def, disjoint_iff]

/-- Set-intersection characterization `C ∩ ^{⊥*} C = {0}` of `Submodule.IsLeftStarLCD`. -/
theorem isLeftStarLCD_iff_inter_eq_singleton_zero {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsLeftStarLCD θ C ↔
      (C : Set (Fin n → R)) ∩ Matrix.leftStarOrth θ (C : Set (Fin n → R)) = {0} := by
  rw [isLeftStarLCD_iff_inf_eq_bot, ← SetLike.coe_set_eq, Submodule.coe_inf,
    Matrix.coe_leftStarOrthSubmodule, Submodule.bot_coe]

/-- Set-intersection characterization `C ∩ ^{⊥∘} C = {0}` of `Submodule.IsLeftCircLCD`. -/
theorem isLeftCircLCD_iff_inter_eq_singleton_zero {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsLeftCircLCD θ C ↔
      (C : Set (Fin n → R)) ∩ Matrix.leftCircOrth θ (C : Set (Fin n → R)) = {0} := by
  rw [isLeftCircLCD_iff_inf_eq_bot, ← SetLike.coe_set_eq, Submodule.coe_inf,
    Matrix.coe_leftCircOrthSubmodule, Submodule.bot_coe]

/-- Elementwise characterization of `Submodule.IsLeftStarLCD`. -/
theorem isLeftStarLCD_iff_forall {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsLeftStarLCD θ C ↔ ∀ x ∈ C, (∀ c ∈ C, Matrix.autStarDot θ x c = 0) → x = 0 := by
  rw [isLeftStarLCD_iff_inter_eq_singleton_zero, Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hle, _⟩ x hx horth ↦ hle ⟨hx, Matrix.mem_leftStarOrth.mpr horth⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro x ⟨hx, horth⟩; exact h x hx (Matrix.mem_leftStarOrth.mp horth)
  · rintro _ rfl
    exact ⟨zero_mem C, Matrix.mem_leftStarOrth.mpr fun c _ ↦ Matrix.autStarDot_zero_left θ c⟩

/-- Elementwise characterization of `Submodule.IsRightStarLCD`. -/
theorem isRightStarLCD_iff_forall {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsRightStarLCD θ C ↔ ∀ x ∈ C, (∀ c ∈ C, Matrix.autStarDot θ c x = 0) → x = 0 := by
  rw [isRightStarLCD_def, Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hle, _⟩ x hx horth ↦ hle ⟨hx, Matrix.mem_rightStarOrth.mpr horth⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro x ⟨hx, horth⟩; exact h x hx (Matrix.mem_rightStarOrth.mp horth)
  · rintro _ rfl
    exact ⟨zero_mem C, Matrix.mem_rightStarOrth.mpr fun c _ ↦ Matrix.autStarDot_zero_right θ c⟩

/-- Elementwise characterization of `Submodule.IsLeftCircLCD`. -/
theorem isLeftCircLCD_iff_forall {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsLeftCircLCD θ C ↔ ∀ x ∈ C, (∀ c ∈ C, Matrix.autCircDot θ x c = 0) → x = 0 := by
  rw [isLeftCircLCD_iff_inter_eq_singleton_zero, Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hle, _⟩ x hx horth ↦ hle ⟨hx, Matrix.mem_leftCircOrth.mpr horth⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro x ⟨hx, horth⟩; exact h x hx (Matrix.mem_leftCircOrth.mp horth)
  · rintro _ rfl
    exact ⟨zero_mem C, Matrix.mem_leftCircOrth.mpr fun c _ ↦ Matrix.autCircDot_zero_left θ c⟩

/-- Elementwise characterization of `Submodule.IsRightCircLCD`. -/
theorem isRightCircLCD_iff_forall {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsRightCircLCD θ C ↔ ∀ x ∈ C, (∀ c ∈ C, Matrix.autCircDot θ c x = 0) → x = 0 := by
  rw [isRightCircLCD_def, Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hle, _⟩ x hx horth ↦ hle ⟨hx, Matrix.mem_rightCircOrth.mpr horth⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro x ⟨hx, horth⟩; exact h x hx (Matrix.mem_rightCircOrth.mp horth)
  · rintro _ rfl
    exact ⟨zero_mem C, Matrix.mem_rightCircOrth.mpr fun c _ ↦ Matrix.autCircDot_zero_right θ c⟩

@[simp] theorem isLeftCircLCD_symm_iff_isLeftStarLCD {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsLeftCircLCD θ.symm C ↔ IsLeftStarLCD θ C := by
  rw [isLeftCircLCD_iff_inter_eq_singleton_zero, isLeftStarLCD_iff_inter_eq_singleton_zero,
    Matrix.leftCircOrth_symm_eq_leftStarOrth]

@[simp] theorem isRightCircLCD_symm_iff_isRightStarLCD {θ : R ≃+* R}
    {C : Submodule R (Fin n → R)} :
    IsRightCircLCD θ.symm C ↔ IsRightStarLCD θ C := by
  rw [isRightCircLCD_def, isRightStarLCD_def, Matrix.rightCircOrth_symm_eq_rightStarOrth]

@[simp] theorem isLeftStarLCD_symm_iff_isLeftCircLCD {θ : R ≃+* R} {C : Submodule R (Fin n → R)} :
    IsLeftStarLCD θ.symm C ↔ IsLeftCircLCD θ C := by
  rw [isLeftStarLCD_iff_inter_eq_singleton_zero, isLeftCircLCD_iff_inter_eq_singleton_zero,
    Matrix.leftStarOrth_symm_eq_leftCircOrth]

@[simp] theorem isRightStarLCD_symm_iff_isRightCircLCD {θ : R ≃+* R}
    {C : Submodule R (Fin n → R)} :
    IsRightStarLCD θ.symm C ↔ IsRightCircLCD θ C := by
  rw [isRightStarLCD_def, isRightCircLCD_def, Matrix.rightStarOrth_symm_eq_rightCircOrth]

/-- When `θ` is involutive, `Submodule.IsLeftStarLCD θ` and `Submodule.IsLeftCircLCD θ` coincide. -/
theorem isLeftStarLCD_iff_isLeftCircLCD_of_involutive {θ : R ≃+* R}
    (hθ : Function.Involutive θ) {C : Submodule R (Fin n → R)} :
    IsLeftStarLCD θ C ↔ IsLeftCircLCD θ C := by
  rw [isLeftStarLCD_iff_inter_eq_singleton_zero, isLeftCircLCD_iff_inter_eq_singleton_zero,
    Matrix.leftStarOrth_eq_leftCircOrth_of_involutive hθ]

/-- When `θ` is involutive, `Submodule.IsRightStarLCD θ` and `Submodule.IsRightCircLCD θ`
coincide. -/
theorem isRightStarLCD_iff_isRightCircLCD_of_involutive {θ : R ≃+* R}
    (hθ : Function.Involutive θ) {C : Submodule R (Fin n → R)} :
    IsRightStarLCD θ C ↔ IsRightCircLCD θ C := by
  rw [isRightStarLCD_def, isRightCircLCD_def,
    Matrix.rightStarOrth_eq_rightCircOrth_of_involutive hθ]

/-- The zero submodule is left `θ`-`*`-LCD. -/
@[simp] theorem isLeftStarLCD_bot (θ : R ≃+* R) :
    IsLeftStarLCD θ (⊥ : Submodule R (Fin n → R)) := by
  rw [isLeftStarLCD_def]; exact disjoint_bot_left

/-- The zero submodule is right `θ`-`*`-LCD. -/
@[simp] theorem isRightStarLCD_bot (θ : R ≃+* R) :
    IsRightStarLCD θ (⊥ : Submodule R (Fin n → R)) := by
  rw [isRightStarLCD_def, Submodule.bot_coe, Matrix.rightStarOrth_singleton_zero, Set.inter_univ]

/-- The zero submodule is left `θ`-`∘`-LCD. -/
@[simp] theorem isLeftCircLCD_bot (θ : R ≃+* R) :
    IsLeftCircLCD θ (⊥ : Submodule R (Fin n → R)) := by
  rw [isLeftCircLCD_def]; exact disjoint_bot_left

/-- The zero submodule is right `θ`-`∘`-LCD. -/
@[simp] theorem isRightCircLCD_bot (θ : R ≃+* R) :
    IsRightCircLCD θ (⊥ : Submodule R (Fin n → R)) := by
  rw [isRightCircLCD_def, Submodule.bot_coe, Matrix.rightCircOrth_singleton_zero, Set.inter_univ]

/-- The ambient word space `⊤` is left `θ`-`*`-LCD over any ring `R`. -/
@[simp] theorem isLeftStarLCD_top (θ : R ≃+* R) :
    IsLeftStarLCD θ (⊤ : Submodule R (Fin n → R)) := by
  rw [isLeftStarLCD_def, Submodule.top_coe, Matrix.leftStarOrthSubmodule_univ]
  exact disjoint_bot_right

/-- The ambient word space `⊤` is right `θ`-`*`-LCD over any ring `R`. -/
@[simp] theorem isRightStarLCD_top (θ : R ≃+* R) :
    IsRightStarLCD θ (⊤ : Submodule R (Fin n → R)) := by
  rw [isRightStarLCD_def, Submodule.top_coe, Matrix.rightStarOrth_univ, Set.univ_inter]

/-- The ambient word space `⊤` is left `θ`-`∘`-LCD over any ring `R`. -/
@[simp] theorem isLeftCircLCD_top (θ : R ≃+* R) :
    IsLeftCircLCD θ (⊤ : Submodule R (Fin n → R)) := by
  rw [isLeftCircLCD_def, Submodule.top_coe, Matrix.leftCircOrthSubmodule_univ]
  exact disjoint_bot_right

/-- The ambient word space `⊤` is right `θ`-`∘`-LCD over any ring `R`. -/
@[simp] theorem isRightCircLCD_top (θ : R ≃+* R) :
    IsRightCircLCD θ (⊤ : Submodule R (Fin n → R)) := by
  rw [isRightCircLCD_def, Submodule.top_coe, Matrix.rightCircOrth_univ, Set.univ_inter]

end Ring

section CommRing

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Over a commutative ring, `Submodule.IsLeftStarLCD (RingEquiv.refl R)` reduces to Massey's
classical `Submodule.IsLCD`. -/
@[simp] theorem isLeftStarLCD_refl_iff {C : Submodule R (Fin n → R)} :
    IsLeftStarLCD (RingEquiv.refl R) C ↔ C.IsLCD := by
  rw [isLeftStarLCD_def, Matrix.leftStarOrthSubmodule_refl, isLCD_def]

/-- Over a commutative ring, `Submodule.IsRightStarLCD (RingEquiv.refl R)` reduces to Massey's
classical `Submodule.IsLCD`. -/
@[simp] theorem isRightStarLCD_refl_iff {C : Submodule R (Fin n → R)} :
    IsRightStarLCD (RingEquiv.refl R) C ↔ C.IsLCD := by
  rw [isRightStarLCD_def, Matrix.rightStarOrth_refl, ← Matrix.coe_euclideanDual_eq_rightDotOrth,
    ← Submodule.coe_inf, ← Submodule.bot_coe (R := R), SetLike.coe_set_eq, isLCD_iff_inf_eq_bot]

/-- Over a commutative ring, `Submodule.IsLeftCircLCD (RingEquiv.refl R)` reduces to Massey's
classical `Submodule.IsLCD`. -/
@[simp] theorem isLeftCircLCD_refl_iff {C : Submodule R (Fin n → R)} :
    IsLeftCircLCD (RingEquiv.refl R) C ↔ C.IsLCD := by
  rw [isLeftCircLCD_def, Matrix.leftCircOrthSubmodule_refl, isLCD_def]

/-- Over a commutative ring, `Submodule.IsRightCircLCD (RingEquiv.refl R)` reduces to Massey's
classical `Submodule.IsLCD`. -/
@[simp] theorem isRightCircLCD_refl_iff {C : Submodule R (Fin n → R)} :
    IsRightCircLCD (RingEquiv.refl R) C ↔ C.IsLCD := by
  rw [isRightCircLCD_def, Matrix.rightCircOrth_refl, ← Matrix.coe_euclideanDual_eq_rightDotOrth,
    ← Submodule.coe_inf, ← Submodule.bot_coe (R := R), SetLike.coe_set_eq, isLCD_iff_inf_eq_bot]

end CommRing

end Submodule

/-! ### Twisted vector-matrix products and row spans `R^k * G` and `R^k ∘ G` -/

namespace Matrix

open _root_.Matrix

section VecMulAndRowSpan

variable {k n : ℕ} {R : Type*} [Ring R]

/-- Row `*`-multiplication `u * G` of a message vector `u : Fin k → R` by a `k × n` matrix `G`
with respect to `θ : R ≃+* R`. -/
def vecStarMul (θ : R ≃+* R) (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) : Fin n → R :=
  rowVecAddEquiv.symm (autStarMul θ (rowVecAddEquiv u) G)

/-- Definitional unfolding of `Matrix.vecStarMul`. -/
theorem vecStarMul_def (θ : R ≃+* R) (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecStarMul θ u G = rowVecAddEquiv.symm (autStarMul θ (rowVecAddEquiv u) G) := by rfl

/-- Row `∘`-multiplication `u ∘ G` of a message vector `u : Fin k → R` by a `k × n` matrix `G`
with respect to `θ : R ≃+* R`. -/
def vecCircMul (θ : R ≃+* R) (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) : Fin n → R :=
  rowVecAddEquiv.symm (autCircMul θ (rowVecAddEquiv u) G)

/-- Definitional unfolding of `Matrix.vecCircMul`. -/
theorem vecCircMul_def (θ : R ≃+* R) (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecCircMul θ u G = rowVecAddEquiv.symm (autCircMul θ (rowVecAddEquiv u) G) := by rfl

@[simp] theorem rowVecAddEquiv_vecStarMul (θ : R ≃+* R) (u : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) :
    rowVecAddEquiv (vecStarMul θ u G) = autStarMul θ (rowVecAddEquiv u) G := by
  rw [vecStarMul_def, AddEquiv.apply_symm_apply]

@[simp] theorem rowVecAddEquiv_vecCircMul (θ : R ≃+* R) (u : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) :
    rowVecAddEquiv (vecCircMul θ u G) = autCircMul θ (rowVecAddEquiv u) G := by
  rw [vecCircMul_def, AddEquiv.apply_symm_apply]

/-- Explicit coordinate formula `(u * G) j = ∑ r, u r * (θ ^ (-(r : ℤ))) (G r j)` for
`Matrix.vecStarMul`. -/
@[simp, grind =] theorem vecStarMul_apply (θ : R ≃+* R) (u : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) (j : Fin n) :
    vecStarMul θ u G j = ∑ r : Fin k, u r * (θ ^ (-(r : ℤ))) (G r j) := by
  rw [vecStarMul_def, rowVecAddEquiv_symm_apply, autStarMul_apply]
  simp only [rowVecAddEquiv_apply, Fin.val_zero, Nat.cast_zero, zero_sub]

/-- Explicit coordinate formula `(u ∘ G) j = ∑ r, u r * (θ ^ (r : ℤ)) (G r j)` for
`Matrix.vecCircMul`. -/
@[simp, grind =] theorem vecCircMul_apply (θ : R ≃+* R) (u : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) (j : Fin n) :
    vecCircMul θ u G j = ∑ r : Fin k, u r * (θ ^ (r : ℤ)) (G r j) := by
  rw [vecCircMul_def, rowVecAddEquiv_symm_apply, autCircMul_apply]
  simp only [rowVecAddEquiv_apply, Fin.val_zero, Nat.cast_zero, sub_zero]

/-- Expresses `Matrix.vecStarMul θ u G` as the standard vector-matrix product
`u ᵥ* (rowAutAddEquiv θ).symm G`. -/
theorem vecStarMul_eq_vecMul (θ : R ≃+* R) (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecStarMul θ u G = u ᵥ* (rowAutAddEquiv θ).symm G := by
  ext j; rw [vecStarMul_apply]; rfl

/-- Expresses `Matrix.vecCircMul θ u G` as the standard vector-matrix product
`u ᵥ* rowAutAddEquiv θ G`. -/
theorem vecCircMul_eq_vecMul (θ : R ≃+* R) (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecCircMul θ u G = u ᵥ* rowAutAddEquiv θ G := by
  ext j; rw [vecCircMul_apply]; rfl

@[simp] theorem vecStarMul_refl (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecStarMul (RingEquiv.refl R) u G = u ᵥ* G := by
  rw [vecStarMul_eq_vecMul, rowAutAddEquiv_refl]; rfl

@[simp] theorem vecCircMul_refl (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecCircMul (RingEquiv.refl R) u G = u ᵥ* G := by
  rw [vecCircMul_eq_vecMul, rowAutAddEquiv_refl]; rfl

@[simp] theorem vecCircMul_symm_eq_vecStarMul (θ : R ≃+* R) (u : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) : vecCircMul θ.symm u G = vecStarMul θ u G := by
  rw [vecCircMul_def, vecStarMul_def, autCircMul_symm_eq_autStarMul]

@[simp] theorem vecStarMul_symm_eq_vecCircMul (θ : R ≃+* R) (u : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) : vecStarMul θ.symm u G = vecCircMul θ u G := by
  rw [vecStarMul_def, vecCircMul_def, autStarMul_symm_eq_autCircMul]

@[simp] theorem add_vecStarMul (θ : R ≃+* R) (u₁ u₂ : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecStarMul θ (u₁ + u₂) G = vecStarMul θ u₁ G + vecStarMul θ u₂ G := by
  rw [vecStarMul_eq_vecMul, vecStarMul_eq_vecMul, vecStarMul_eq_vecMul, add_vecMul]
@[simp] theorem zero_vecStarMul (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) :
    vecStarMul θ 0 G = 0 := by rw [vecStarMul_eq_vecMul, zero_vecMul]
@[simp] theorem neg_vecStarMul (θ : R ≃+* R) (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecStarMul θ (-u) G = -vecStarMul θ u G := by
  rw [vecStarMul_eq_vecMul, vecStarMul_eq_vecMul, neg_vecMul]
@[simp] theorem smul_vecStarMul (θ : R ≃+* R) (r : R) (u : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) : vecStarMul θ (r • u) G = r • vecStarMul θ u G := by
  rw [vecStarMul_eq_vecMul, vecStarMul_eq_vecMul, smul_vecMul]
@[simp] theorem vecStarMul_add (θ : R ≃+* R) (u : Fin k → R) (G₁ G₂ : Matrix (Fin k) (Fin n) R) :
    vecStarMul θ u (G₁ + G₂) = vecStarMul θ u G₁ + vecStarMul θ u G₂ := by
  rw [vecStarMul_eq_vecMul, vecStarMul_eq_vecMul, vecStarMul_eq_vecMul, map_add, vecMul_add]
@[simp] theorem vecStarMul_zero (θ : R ≃+* R) (u : Fin k → R) :
    vecStarMul θ u (0 : Matrix (Fin k) (Fin n) R) = 0 := by
  rw [vecStarMul_eq_vecMul, map_zero, vecMul_zero]

@[simp] theorem add_vecCircMul (θ : R ≃+* R) (u₁ u₂ : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecCircMul θ (u₁ + u₂) G = vecCircMul θ u₁ G + vecCircMul θ u₂ G := by
  rw [vecCircMul_eq_vecMul, vecCircMul_eq_vecMul, vecCircMul_eq_vecMul, add_vecMul]
@[simp] theorem zero_vecCircMul (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) :
    vecCircMul θ 0 G = 0 := by rw [vecCircMul_eq_vecMul, zero_vecMul]
@[simp] theorem neg_vecCircMul (θ : R ≃+* R) (u : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    vecCircMul θ (-u) G = -vecCircMul θ u G := by
  rw [vecCircMul_eq_vecMul, vecCircMul_eq_vecMul, neg_vecMul]
@[simp] theorem smul_vecCircMul (θ : R ≃+* R) (r : R) (u : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) : vecCircMul θ (r • u) G = r • vecCircMul θ u G := by
  rw [vecCircMul_eq_vecMul, vecCircMul_eq_vecMul, smul_vecMul]
@[simp] theorem vecCircMul_add (θ : R ≃+* R) (u : Fin k → R) (G₁ G₂ : Matrix (Fin k) (Fin n) R) :
    vecCircMul θ u (G₁ + G₂) = vecCircMul θ u G₁ + vecCircMul θ u G₂ := by
  rw [vecCircMul_eq_vecMul, vecCircMul_eq_vecMul, vecCircMul_eq_vecMul, map_add, vecMul_add]
@[simp] theorem vecCircMul_zero (θ : R ≃+* R) (u : Fin k → R) :
    vecCircMul θ u (0 : Matrix (Fin k) (Fin n) R) = 0 := by
  rw [vecCircMul_eq_vecMul, map_zero, vecMul_zero]

/-- The left `R`-submodule `R^k * G = {u * G | u ∈ R^k}` generated by `G` under
`Matrix.vecStarMul θ` over any ring `R`. -/
def starRowSpan (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) : Submodule R (Fin n → R) where
  carrier := {x | ∃ u : Fin k → R, vecStarMul θ u G = x}
  zero_mem' := ⟨0, zero_vecStarMul θ G⟩
  add_mem' := by rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩; exact ⟨u₁ + u₂, add_vecStarMul θ u₁ u₂ G⟩
  smul_mem' := by rintro r _ ⟨u, rfl⟩; exact ⟨r • u, smul_vecStarMul θ r u G⟩

/-- Definitional characterization of the carrier of `Matrix.starRowSpan`. -/
theorem starRowSpan_def (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) :
    (starRowSpan θ G : Set (Fin n → R)) = {x | ∃ u : Fin k → R, vecStarMul θ u G = x} := by rfl

@[simp, grind =] theorem mem_starRowSpan {θ : R ≃+* R} {G : Matrix (Fin k) (Fin n) R}
    {x : Fin n → R} : x ∈ starRowSpan θ G ↔ ∃ u : Fin k → R, vecStarMul θ u G = x := by rfl

/-- The left `R`-submodule `R^k ∘ G = {u ∘ G | u ∈ R^k}` generated by `G` under
`Matrix.vecCircMul θ` over any ring `R`. -/
def circRowSpan (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) : Submodule R (Fin n → R) where
  carrier := {x | ∃ u : Fin k → R, vecCircMul θ u G = x}
  zero_mem' := ⟨0, zero_vecCircMul θ G⟩
  add_mem' := by rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩; exact ⟨u₁ + u₂, add_vecCircMul θ u₁ u₂ G⟩
  smul_mem' := by rintro r _ ⟨u, rfl⟩; exact ⟨r • u, smul_vecCircMul θ r u G⟩

/-- Definitional characterization of the carrier of `Matrix.circRowSpan`. -/
theorem circRowSpan_def (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) :
    (circRowSpan θ G : Set (Fin n → R)) = {x | ∃ u : Fin k → R, vecCircMul θ u G = x} := by rfl

@[simp, grind =] theorem mem_circRowSpan {θ : R ≃+* R} {G : Matrix (Fin k) (Fin n) R}
    {x : Fin n → R} : x ∈ circRowSpan θ G ↔ ∃ u : Fin k → R, vecCircMul θ u G = x := by rfl

@[simp] theorem circRowSpan_symm_eq_starRowSpan (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) :
    circRowSpan θ.symm G = starRowSpan θ G := by ext x; simp

@[simp] theorem starRowSpan_symm_eq_circRowSpan (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) :
    starRowSpan θ.symm G = circRowSpan θ G := by ext x; simp

/-- Over any ring `R`, `Matrix.starRowSpan θ G` equals the left `R`-span of the rows of
`(rowAutAddEquiv θ).symm G`. -/
theorem starRowSpan_eq_span_rows (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) :
    starRowSpan θ G = Submodule.span R (Set.range ((rowAutAddEquiv θ).symm G).row) := by
  apply le_antisymm
  · rintro x ⟨u, rfl⟩
    rw [vecStarMul_eq_vecMul]
    have hsum : u ᵥ* (rowAutAddEquiv θ).symm G =
        ∑ r : Fin k, u r • ((rowAutAddEquiv θ).symm G).row r := by
      ext j; simp [vecMul, dotProduct]
    rw [hsum]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ (u r) (Submodule.subset_span (Set.mem_range_self r))
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro r
    rw [SetLike.mem_coe, mem_starRowSpan]
    refine ⟨Pi.single r 1, ?_⟩
    rw [vecStarMul_eq_vecMul]
    ext j
    change Pi.single r 1 ⬝ᵥ ((rowAutAddEquiv θ).symm G)ᵀ j = ((rowAutAddEquiv θ).symm G).row r j
    rw [single_dotProduct, one_mul]; rfl

/-- Over any ring `R`, `Matrix.circRowSpan θ G` equals the left `R`-span of the rows of
`rowAutAddEquiv θ G`. -/
theorem circRowSpan_eq_span_rows (θ : R ≃+* R) (G : Matrix (Fin k) (Fin n) R) :
    circRowSpan θ G = Submodule.span R (Set.range (rowAutAddEquiv θ G).row) := by
  rw [← starRowSpan_symm_eq_circRowSpan, starRowSpan_eq_span_rows, rowAutAddEquiv_symm,
    RingEquiv.symm_symm]

/-- Any code presented as a standard left row span `R^k H` is equivalently presented as
`R^k * G` for `G = rowAutAddEquiv θ H`. -/
@[simp] theorem starRowSpan_rowAutAddEquiv (θ : R ≃+* R) (H : Matrix (Fin k) (Fin n) R) :
    starRowSpan θ (rowAutAddEquiv θ H) = Submodule.span R (Set.range H.row) := by
  rw [starRowSpan_eq_span_rows, AddEquiv.symm_apply_apply]

/-- Any code presented as a standard left row span `R^k H` is equivalently presented as
`R^k ∘ G` for `G = rowAutAddEquiv θ.symm H`. -/
@[simp] theorem circRowSpan_rowAutAddEquiv_symm (θ : R ≃+* R) (H : Matrix (Fin k) (Fin n) R) :
    circRowSpan θ (rowAutAddEquiv θ.symm H) = Submodule.span R (Set.range H.row) := by
  rw [circRowSpan_eq_span_rows, rowAutAddEquiv_self_symm]

/-- Variant of `Matrix.circRowSpan_rowAutAddEquiv_symm` written with `(rowAutAddEquiv θ).symm H`. -/
theorem circRowSpan_symm_rowAutAddEquiv (θ : R ≃+* R) (H : Matrix (Fin k) (Fin n) R) :
    circRowSpan θ ((rowAutAddEquiv θ).symm H) = Submodule.span R (Set.range H.row) := by
  rw [circRowSpan_eq_span_rows, AddEquiv.apply_symm_apply]

end VecMulAndRowSpan

section FieldRowSpan

variable {k n : ℕ} {F : Type*} [Field F]

/-- Over a field `F`, `Matrix.starRowSpan θ G` equals `((rowAutAddEquiv θ).symm G).generatedBy`. -/
theorem starRowSpan_eq_generatedBy (θ : F ≃+* F) (G : Matrix (Fin k) (Fin n) F) :
    starRowSpan θ G = ((rowAutAddEquiv θ).symm G).generatedBy := by
  ext x; simp [vecStarMul_eq_vecMul]

/-- Over a field `F`, `Matrix.circRowSpan θ G` equals `(rowAutAddEquiv θ G).generatedBy`. -/
theorem circRowSpan_eq_generatedBy (θ : F ≃+* F) (G : Matrix (Fin k) (Fin n) F) :
    circRowSpan θ G = (rowAutAddEquiv θ G).generatedBy := by
  ext x; simp [vecCircMul_eq_vecMul]

@[simp] theorem starRowSpan_refl_eq_generatedBy (G : Matrix (Fin k) (Fin n) F) :
    starRowSpan (RingEquiv.refl F) G = G.generatedBy := by
  rw [starRowSpan_eq_generatedBy, rowAutAddEquiv_refl]; rfl

@[simp] theorem circRowSpan_refl_eq_generatedBy (G : Matrix (Fin k) (Fin n) F) :
    circRowSpan (RingEquiv.refl F) G = G.generatedBy := by
  rw [circRowSpan_eq_generatedBy, rowAutAddEquiv_refl]; rfl

/-- Every linear code `C : TauCeti.LinearCode F (Fin n)` over a field `F` admits a matrix
`G : Matrix (Fin (Module.finrank F C)) (Fin n) F` such that `C = starRowSpan θ G` and the rows of
`(rowAutAddEquiv θ).symm G` form a basis of `C`. -/
theorem exists_starRowSpan_eq_linearCode (θ : F ≃+* F) (C : TauCeti.LinearCode F (Fin n)) :
    ∃ G : Matrix (Fin (Module.finrank F C)) (Fin n) F,
      starRowSpan θ G = C ∧ LinearIndependent F ((rowAutAddEquiv θ).symm G).row := by
  obtain ⟨H, hH, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  refine ⟨rowAutAddEquiv θ H, ?_, ?_⟩
  · rw [starRowSpan_eq_generatedBy, AddEquiv.symm_apply_apply]
    exact (TauCeti.LinearCode.isGeneratorMatrix_def C H).mp hH
  · rwa [AddEquiv.symm_apply_apply]

end FieldRowSpan

end Matrix

end Papers.arxiv_2411_09829
