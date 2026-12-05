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

public import PaperLib.Algebra.NonAssociative.Leibniz.Automorphism

/-!
# The Three-Dimensional Non-Nilpotent Leibniz Algebra `L₂(μ)`

This module formalizes the definition and structural properties of the three-dimensional
non-nilpotent left Leibniz algebra `L₂(μ)` from Section 3 of Leonid A. Kurdachenko,
Oleksandr O. Pypka, and Igor Ya. Subbotin, *Some three-dimensional non-nilpotent Leibniz algebras:
automorphism groups* (`arXiv:2407.14692v1`, <https://arxiv.org/abs/2407.14692>).

In the canonical basis `(e₁, e₂, e₃)`, `L₂(μ)` is defined by the nonzero brackets
`⁅e₁, e₁⁆ = e₃`, `⁅e₁, e₃⁆ = e₃`, and `⁅e₁, e₂⁆ = e₂ + μ • e₃` (`μ ≠ 0`, corresponding to the
parameter `λ` in the source text), with all left multiplications by `e₂` and `e₃` vanishing.

## Main declarations

- `NonNilpotentLeibnizL2`: coordinate carrier `(c₁, c₂, c₃)` of `L₂(μ)` over a commutative ring
  `R`, equipped with `AddCommGroup`, `Module R`, `LeftLeibnizRing`, and `LeftLeibnizAlgebra R`.
- `NonNilpotentLeibnizL2.equivFun`, `NonNilpotentLeibnizL2.basis`,
  `NonNilpotentLeibnizL2.e₁`, `NonNilpotentLeibnizL2.e₂`, `NonNilpotentLeibnizL2.e₃`,
  `NonNilpotentLeibnizL2.finrank_eq_three`: canonical `Fin 3`-indexed basis, basis vectors,
  multiplication table, and dimension formula.
- `NonNilpotentLeibnizL2.exists_lie_self_ne_zero`, `NonNilpotentLeibnizL2.subalgebraA1`,
  `NonNilpotentLeibnizL2.leibnizKernel_eq_span`,
  `NonNilpotentLeibnizL2.derivedIdeal_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL2.leftCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL2.leibnizKernelIdeal_sup_subalgebraA1`,
  `NonNilpotentLeibnizL2.bracketSubmodule_subalgebraA1_leibnizKernel`,
  `NonNilpotentLeibnizL2.rightCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL2.e₁_sub_e₃_mem_rightCenter`,
  `NonNilpotentLeibnizL2.center_eq_bot`,
  `NonNilpotentLeibnizL2.lowerCentralSeries_eq_span_of_two_le`,
  `NonNilpotentLeibnizL2.upperCentralSeries_eq_bot`: structural ideals, subalgebras, centers,
  and non-nilpotency of `L₂(μ)`.

## Source correspondence

- `main.tex`, Section 3 (lines 395–402): `NonNilpotentLeibnizL2`,
  `NonNilpotentLeibnizL2.basis`, `NonNilpotentLeibnizL2.subalgebraA1`,
  `NonNilpotentLeibnizL2.leibnizKernel_eq_span`,
  `NonNilpotentLeibnizL2.derivedIdeal_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL2.leftCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL2.leibnizKernelIdeal_sup_subalgebraA1`,
  `NonNilpotentLeibnizL2.bracketSubmodule_subalgebraA1_leibnizKernel`,
  `NonNilpotentLeibnizL2.rightCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL2.center_eq_bot`,
  `NonNilpotentLeibnizL2.lowerCentralSeries_eq_span_of_two_le`,
  `NonNilpotentLeibnizL2.upperCentralSeries_eq_bot`.

## Formalization Notes

- **Right center of `L₂(μ)` (`main.tex`, Section 3, line 401)**: The introductory structural
  summary writes `ζ^right(L₂) = ζ(L₂) = ⟨0⟩`. While the two-sided center indeed vanishes
  (`NonNilpotentLeibnizL2.center_eq_bot`), for `x = c₁ e₁ + c₂ e₂ + c₃ e₃` and
  `y = d₁ e₁ + d₂ e₂ + d₃ e₃` one has `⁅y, x⁆ = d₁ c₂ e₂ + d₁ (c₁ + μ c₂ + c₃) e₃`, so
  `⁅y, x⁆ = 0` for all `y` holds if and only if `c₂ = 0` and `c₁ + c₃ = 0`. Consequently, the
  right center `ζ^right(L₂(μ))` is the one-dimensional subalgebra `F · (e₁ - e₃)` rather than
  `⟨0⟩` (`NonNilpotentLeibnizL2.rightCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL2.e₁_sub_e₃_mem_rightCenter`,
  `NonNilpotentLeibnizL2.finrank_rightCenter`). Theorem 3.1 and its proof do not use
  `ζ^right(L₂)` and hold verbatim. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14692

universe u

/-! ### Carrier, module structure, and left Leibniz algebra structure -/

/-- Underlying carrier of the three-dimensional non-nilpotent left Leibniz `R`-algebra `L₂(μ)` with
canonical coordinates `(c₁, c₂, c₃)` in the basis `(e₁, e₂, e₃)` and scalar parameter `μ : R`. -/
@[ext]
structure NonNilpotentLeibnizL2 (R : Type u) (μ : R) : Type u where
  /-- First coordinate (coefficient of `e₁`). -/
  c₁ : R
  /-- Second coordinate (coefficient of `e₂`). -/
  c₂ : R
  /-- Third coordinate (coefficient of `e₃`). -/
  c₃ : R
  deriving DecidableEq

namespace NonNilpotentLeibnizL2

section RingAlgebra

variable {R : Type u} [CommRing R] {μ : R}

/-- Zero element `⟨0, 0, 0⟩` of `NonNilpotentLeibnizL2 R μ`. -/
instance instZero : Zero (NonNilpotentLeibnizL2 R μ) := ⟨⟨0, 0, 0⟩⟩
/-- `NonNilpotentLeibnizL2 R μ` is inhabited by `0`. -/
instance instInhabited : Inhabited (NonNilpotentLeibnizL2 R μ) := ⟨0⟩
/-- Coordinatewise addition on `NonNilpotentLeibnizL2 R μ`. -/
instance instAdd : Add (NonNilpotentLeibnizL2 R μ) :=
  ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃⟩⟩
/-- Coordinatewise negation on `NonNilpotentLeibnizL2 R μ`. -/
instance instNeg : Neg (NonNilpotentLeibnizL2 R μ) := ⟨fun x ↦ ⟨-x.c₁, -x.c₂, -x.c₃⟩⟩
/-- Coordinatewise subtraction on `NonNilpotentLeibnizL2 R μ`. -/
instance instSub : Sub (NonNilpotentLeibnizL2 R μ) :=
  ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃⟩⟩
/-- Coordinatewise scalar multiplication by `S` on `NonNilpotentLeibnizL2 R μ`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (NonNilpotentLeibnizL2 R μ) :=
  ⟨fun s x ↦ ⟨s • x.c₁, s • x.c₂, s • x.c₃⟩⟩

/-- Definitional formula for `0 : NonNilpotentLeibnizL2 R μ`. -/
theorem zero_def : (0 : NonNilpotentLeibnizL2 R μ) = ⟨0, 0, 0⟩ := rfl
/-- Definitional formula for addition on `NonNilpotentLeibnizL2 R μ`. -/
theorem add_def (x y : NonNilpotentLeibnizL2 R μ) :
    x + y = ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃⟩ := rfl
/-- Definitional formula for negation on `NonNilpotentLeibnizL2 R μ`. -/
theorem neg_def (x : NonNilpotentLeibnizL2 R μ) : -x = ⟨-x.c₁, -x.c₂, -x.c₃⟩ := rfl
/-- Definitional formula for subtraction on `NonNilpotentLeibnizL2 R μ`. -/
theorem sub_def (x y : NonNilpotentLeibnizL2 R μ) :
    x - y = ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃⟩ := rfl
/-- Definitional formula for `R`-scalar multiplication on `NonNilpotentLeibnizL2 R μ`. -/
theorem smul_def (r : R) (x : NonNilpotentLeibnizL2 R μ) :
    r • x = ⟨r * x.c₁, r * x.c₂, r * x.c₃⟩ := rfl

@[simp, grind =] theorem zero_c₁ : (0 : NonNilpotentLeibnizL2 R μ).c₁ = 0 := rfl
@[simp, grind =] theorem zero_c₂ : (0 : NonNilpotentLeibnizL2 R μ).c₂ = 0 := rfl
@[simp, grind =] theorem zero_c₃ : (0 : NonNilpotentLeibnizL2 R μ).c₃ = 0 := rfl
@[simp, grind =] theorem add_c₁ (x y : NonNilpotentLeibnizL2 R μ) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp, grind =] theorem add_c₂ (x y : NonNilpotentLeibnizL2 R μ) : (x + y).c₂ = x.c₂ + y.c₂ := rfl
@[simp, grind =] theorem add_c₃ (x y : NonNilpotentLeibnizL2 R μ) : (x + y).c₃ = x.c₃ + y.c₃ := rfl
@[simp, grind =] theorem neg_c₁ (x : NonNilpotentLeibnizL2 R μ) : (-x).c₁ = -x.c₁ := rfl
@[simp, grind =] theorem neg_c₂ (x : NonNilpotentLeibnizL2 R μ) : (-x).c₂ = -x.c₂ := rfl
@[simp, grind =] theorem neg_c₃ (x : NonNilpotentLeibnizL2 R μ) : (-x).c₃ = -x.c₃ := rfl
@[simp, grind =] theorem sub_c₁ (x y : NonNilpotentLeibnizL2 R μ) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp, grind =] theorem sub_c₂ (x y : NonNilpotentLeibnizL2 R μ) : (x - y).c₂ = x.c₂ - y.c₂ := rfl
@[simp, grind =] theorem sub_c₃ (x y : NonNilpotentLeibnizL2 R μ) : (x - y).c₃ = x.c₃ - y.c₃ := rfl
@[simp, grind =] theorem smul_c₁ (r : R) (x : NonNilpotentLeibnizL2 R μ) :
    (r • x).c₁ = r * x.c₁ := rfl
@[simp, grind =] theorem smul_c₂ (r : R) (x : NonNilpotentLeibnizL2 R μ) :
    (r • x).c₂ = r * x.c₂ := rfl
@[simp, grind =] theorem smul_c₃ (r : R) (x : NonNilpotentLeibnizL2 R μ) :
    (r • x).c₃ = r * x.c₃ := rfl

/-- Coordinatewise additive commutative group structure on `NonNilpotentLeibnizL2 R μ`. -/
instance instAddCommGroup : AddCommGroup (NonNilpotentLeibnizL2 R μ) where
  nsmul n x := n • x
  zsmul z x := z • x
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Coordinatewise `R`-module structure on `NonNilpotentLeibnizL2 R μ`. -/
instance instModule : Module R (NonNilpotentLeibnizL2 R μ) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

/-- Left Leibniz bracket `⁅x, y⁆ = ⟨0, x.c₁ * y.c₂, x.c₁ * (y.c₁ + μ * y.c₂ + y.c₃)⟩` on
`NonNilpotentLeibnizL2 R μ`. -/
instance instBracket : Bracket (NonNilpotentLeibnizL2 R μ) (NonNilpotentLeibnizL2 R μ) where
  bracket x y := ⟨0, x.c₁ * y.c₂, x.c₁ * (y.c₁ + μ * y.c₂ + y.c₃)⟩

/-- Definitional formula for the bracket on `NonNilpotentLeibnizL2 R μ`. -/
theorem lie_def (x y : NonNilpotentLeibnizL2 R μ) :
    ⁅x, y⁆ = ⟨0, x.c₁ * y.c₂, x.c₁ * (y.c₁ + μ * y.c₂ + y.c₃)⟩ := rfl

@[simp, grind =] theorem lie_c₁ (x y : NonNilpotentLeibnizL2 R μ) : ⁅x, y⁆.c₁ = 0 := rfl
@[simp, grind =] theorem lie_c₂ (x y : NonNilpotentLeibnizL2 R μ) :
    ⁅x, y⁆.c₂ = x.c₁ * y.c₂ := rfl
@[simp, grind =] theorem lie_c₃ (x y : NonNilpotentLeibnizL2 R μ) :
    ⁅x, y⁆.c₃ = x.c₁ * (y.c₁ + μ * y.c₂ + y.c₃) := rfl

/-- `NonNilpotentLeibnizL2 R μ` is a left Leibniz ring. -/
instance instLeftLeibnizRing : LeftLeibnizRing (NonNilpotentLeibnizL2 R μ) where
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  leibniz_lie x y z := by ext <;> simp <;> ring

/-- `NonNilpotentLeibnizL2 R μ` is a left Leibniz `R`-algebra. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (NonNilpotentLeibnizL2 R μ) where
  smul_lie r x y := by ext <;> simp <;> ring
  lie_smul r x y := by ext <;> simp <;> ring

end RingAlgebra

/-! ### Canonical basis, coordinates, dimension, and multiplication table -/

section BasisAndDimension

variable (R : Type u) [CommRing R] (μ : R)

/-- Canonical `R`-linear coordinate equivalence `NonNilpotentLeibnizL2 R μ ≃ₗ[R] (Fin 3 → R)`. -/
def equivFun : NonNilpotentLeibnizL2 R μ ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.c₁, x.c₂, x.c₃]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

/-- Definitional formula for `equivFun R μ x`. -/
theorem equivFun_def (x : NonNilpotentLeibnizL2 R μ) :
    equivFun R μ x = ![x.c₁, x.c₂, x.c₃] := rfl

/-- First canonical basis vector `e₁ = ⟨1, 0, 0⟩` of `NonNilpotentLeibnizL2 R μ`. -/
def e₁ : NonNilpotentLeibnizL2 R μ := ⟨1, 0, 0⟩
/-- Second canonical basis vector `e₂ = ⟨0, 1, 0⟩` of `NonNilpotentLeibnizL2 R μ`. -/
def e₂ : NonNilpotentLeibnizL2 R μ := ⟨0, 1, 0⟩
/-- Third canonical basis vector `e₃ = ⟨0, 0, 1⟩` of `NonNilpotentLeibnizL2 R μ`. -/
def e₃ : NonNilpotentLeibnizL2 R μ := ⟨0, 0, 1⟩

/-- Definitional coordinate formula for `e₁ R μ`. -/
theorem e₁_def : e₁ R μ = NonNilpotentLeibnizL2.mk 1 0 0 := rfl
/-- Definitional coordinate formula for `e₂ R μ`. -/
theorem e₂_def : e₂ R μ = NonNilpotentLeibnizL2.mk 0 1 0 := rfl
/-- Definitional coordinate formula for `e₃ R μ`. -/
theorem e₃_def : e₃ R μ = NonNilpotentLeibnizL2.mk 0 0 1 := rfl

/-- Canonical `R`-basis `(e₁, e₂, e₃)` of `NonNilpotentLeibnizL2 R μ` indexed by `Fin 3`. -/
noncomputable def basis : Module.Basis (Fin 3) R (NonNilpotentLeibnizL2 R μ) :=
  Module.Basis.ofEquivFun (equivFun R μ)

/-- Definitional formula for `basis R μ` via `Module.Basis.ofEquivFun`. -/
theorem basis_def : basis R μ = Module.Basis.ofEquivFun (equivFun R μ) := rfl

/-- `NonNilpotentLeibnizL2 R μ` is a free `R`-module. -/
instance instModuleFree : Module.Free R (NonNilpotentLeibnizL2 R μ) :=
  Module.Free.of_basis (basis R μ)

/-- `NonNilpotentLeibnizL2 R μ` is a finitely generated `R`-module. -/
instance instModuleFinite : Module.Finite R (NonNilpotentLeibnizL2 R μ) :=
  Module.Finite.of_basis (basis R μ)

variable {R μ}

@[simp, grind =] theorem equivFun_apply_zero (x : NonNilpotentLeibnizL2 R μ) :
    equivFun R μ x 0 = x.c₁ := rfl
@[simp, grind =] theorem equivFun_apply_one (x : NonNilpotentLeibnizL2 R μ) :
    equivFun R μ x 1 = x.c₂ := rfl
@[simp, grind =] theorem equivFun_apply_two (x : NonNilpotentLeibnizL2 R μ) :
    equivFun R μ x 2 = x.c₃ := rfl
@[simp, grind =] theorem equivFun_symm_apply (v : Fin 3 → R) :
    (equivFun R μ).symm v = ⟨v 0, v 1, v 2⟩ := rfl

@[simp, grind =] theorem e₁_c₁ : (e₁ R μ).c₁ = 1 := rfl
@[simp, grind =] theorem e₁_c₂ : (e₁ R μ).c₂ = 0 := rfl
@[simp, grind =] theorem e₁_c₃ : (e₁ R μ).c₃ = 0 := rfl
@[simp, grind =] theorem e₂_c₁ : (e₂ R μ).c₁ = 0 := rfl
@[simp, grind =] theorem e₂_c₂ : (e₂ R μ).c₂ = 1 := rfl
@[simp, grind =] theorem e₂_c₃ : (e₂ R μ).c₃ = 0 := rfl
@[simp, grind =] theorem e₃_c₁ : (e₃ R μ).c₁ = 0 := rfl
@[simp, grind =] theorem e₃_c₂ : (e₃ R μ).c₂ = 0 := rfl
@[simp, grind =] theorem e₃_c₃ : (e₃ R μ).c₃ = 1 := rfl

@[simp] theorem basis_zero : basis R μ 0 = e₁ R μ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
@[simp] theorem basis_one : basis R μ 1 = e₂ R μ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
@[simp] theorem basis_two : basis R μ 2 = e₃ R μ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]

@[simp, grind =] theorem repr_basis_zero (x : NonNilpotentLeibnizL2 R μ) :
    (basis R μ).repr x 0 = x.c₁ := by simp [basis]
@[simp, grind =] theorem repr_basis_one (x : NonNilpotentLeibnizL2 R μ) :
    (basis R μ).repr x 1 = x.c₂ := by simp [basis]
@[simp, grind =] theorem repr_basis_two (x : NonNilpotentLeibnizL2 R μ) :
    (basis R μ).repr x 2 = x.c₃ := by simp [basis]

/-- Coordinate expansion `x = x.c₁ • e₁ + x.c₂ • e₂ + x.c₃ • e₃` of an arbitrary element of
`NonNilpotentLeibnizL2 R μ`. -/
theorem eq_sum_basis (x : NonNilpotentLeibnizL2 R μ) :
    x = x.c₁ • e₁ R μ + x.c₂ • e₂ R μ + x.c₃ • e₃ R μ := by ext <;> simp

/-- Basis bracket identity `⁅e₁, e₁⁆ = e₃`. -/
@[simp, grind =] theorem e₁_lie_e₁ : ⁅e₁ R μ, e₁ R μ⁆ = e₃ R μ := by ext <;> simp
/-- Basis bracket identity `⁅e₁, e₂⁆ = e₂ + μ • e₃`. -/
@[simp, grind =] theorem e₁_lie_e₂ : ⁅e₁ R μ, e₂ R μ⁆ = e₂ R μ + μ • e₃ R μ := by ext <;> simp
/-- Basis bracket identity `⁅e₁, e₃⁆ = e₃`. -/
@[simp, grind =] theorem e₁_lie_e₃ : ⁅e₁ R μ, e₃ R μ⁆ = e₃ R μ := by ext <;> simp
/-- Basis bracket identity `⁅e₂, e₁⁆ = 0`. -/
@[simp, grind =] theorem e₂_lie_e₁ : ⁅e₂ R μ, e₁ R μ⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₂, e₂⁆ = 0`. -/
@[simp, grind =] theorem e₂_lie_e₂ : ⁅e₂ R μ, e₂ R μ⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₂, e₃⁆ = 0`. -/
@[simp, grind =] theorem e₂_lie_e₃ : ⁅e₂ R μ, e₃ R μ⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₃, e₁⁆ = 0`. -/
@[simp, grind =] theorem e₃_lie_e₁ : ⁅e₃ R μ, e₁ R μ⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₃, e₂⁆ = 0`. -/
@[simp, grind =] theorem e₃_lie_e₂ : ⁅e₃ R μ, e₂ R μ⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₃, e₃⁆ = 0`. -/
@[simp, grind =] theorem e₃_lie_e₃ : ⁅e₃ R μ, e₃ R μ⁆ = 0 := by ext <;> simp

end BasisAndDimension

section FieldDimension

variable (F : Type u) [Field F] (μ : F)

/-- Over any field `F`, `NonNilpotentLeibnizL2 F μ` is finite-dimensional. -/
instance instFiniteDimensional : FiniteDimensional F (NonNilpotentLeibnizL2 F μ) :=
  inferInstance

/-- Over any field `F`, `NonNilpotentLeibnizL2 F μ` has vector-space dimension `3`. -/
@[simp]
theorem finrank_eq_three : Module.finrank F (NonNilpotentLeibnizL2 F μ) = 3 := by
  rw [Module.finrank_eq_card_basis (basis F μ), Fintype.card_fin]

end FieldDimension

/-! ### Structural ideals, subalgebras, centers, and non-nilpotency -/

section StructuralProperties

variable (R : Type u) [CommRing R] (μ : R)

/-- Over a nontrivial commutative ring `R`, `NonNilpotentLeibnizL2 R μ` is not a Lie ring since
`⁅e₁, e₁⁆ = e₃ ≠ 0`. -/
theorem exists_lie_self_ne_zero [Nontrivial R] :
    ∃ x : NonNilpotentLeibnizL2 R μ, ⁅x, x⁆ ≠ 0 := by
  refine ⟨e₁ R μ, fun h ↦ one_ne_zero (α := R) ?_⟩
  simpa using congrArg c₃ h

/-- The two-dimensional one-generated non-nilpotent left Leibniz subalgebra
`A₁ = R · e₁ ⊕ R · e₃ = {x | x.c₂ = 0}` of `NonNilpotentLeibnizL2 R μ`. -/
def subalgebraA1 : LeftLeibnizSubalgebra R (NonNilpotentLeibnizL2 R μ) where
  carrier := {x | x.c₂ = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change x.c₂ + y.c₂ = 0; rw [hx, hy, add_zero]
  smul_mem' r {x} hx := by change r * x.c₂ = 0; rw [hx, mul_zero]
  lie_mem' {x y} _ hy := by change x.c₁ * y.c₂ = 0; rw [hy, mul_zero]

/-- Definitional carrier formula for `subalgebraA1 R μ`. -/
theorem subalgebraA1_def :
    (subalgebraA1 R μ : Set (NonNilpotentLeibnizL2 R μ)) = {x | x.c₂ = 0} := rfl

variable {R μ}

@[simp, grind =] theorem mem_subalgebraA1_iff {x : NonNilpotentLeibnizL2 R μ} :
    x ∈ subalgebraA1 R μ ↔ x.c₂ = 0 := Iff.rfl

/-- `e₁` belongs to `subalgebraA1 R μ`. -/
theorem e₁_mem_subalgebraA1 : e₁ R μ ∈ subalgebraA1 R μ := rfl
/-- `e₃` belongs to `subalgebraA1 R μ`. -/
theorem e₃_mem_subalgebraA1 : e₃ R μ ∈ subalgebraA1 R μ := rfl

/-- The underlying `R`-submodule of `subalgebraA1 R μ` equals `Submodule.span R {e₁, e₃}`. -/
theorem subalgebraA1_toSubmodule_eq_span :
    (subalgebraA1 R μ).toSubmodule = Submodule.span R {e₁ R μ, e₃ R μ} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LeftLeibnizSubalgebra.mem_toSubmodule, mem_subalgebraA1_iff] at hx
    rw [eq_sum_basis x, hx, zero_smul, add_zero]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl) <;> rfl

/-- Universal generation property of `subalgebraA1 R μ`: a left Leibniz subalgebra `K` contains
`subalgebraA1 R μ` if and only if `e₁ R μ ∈ K`. -/
theorem subalgebraA1_le_iff_e₁_mem
    {K : LeftLeibnizSubalgebra R (NonNilpotentLeibnizL2 R μ)} :
    subalgebraA1 R μ ≤ K ↔ e₁ R μ ∈ K := by
  refine ⟨fun h ↦ h e₁_mem_subalgebraA1, fun he₁ x hx ↦ ?_⟩
  have he₃ : e₃ R μ ∈ K := e₁_lie_e₁ (R := R) (μ := μ) ▸ K.lie_mem he₁ he₁
  rw [mem_subalgebraA1_iff] at hx
  rw [eq_sum_basis x, hx, zero_smul, add_zero]
  exact add_mem (SMulMemClass.smul_mem _ he₁) (SMulMemClass.smul_mem _ he₃)

/-- `subalgebraA1 R μ` is the left Leibniz subalgebra generated by the single element `e₁ R μ`. -/
theorem sInf_e₁_mem_eq_subalgebraA1 :
    sInf {K : LeftLeibnizSubalgebra R (NonNilpotentLeibnizL2 R μ) | e₁ R μ ∈ K} =
      subalgebraA1 R μ :=
  le_antisymm (sInf_le e₁_mem_subalgebraA1)
    (le_sInf fun _ hK ↦ subalgebraA1_le_iff_e₁_mem.mpr hK)

variable (R μ) in
/-- Canonical `R`-linear coordinate equivalence `subalgebraA1 R μ ≃ₗ[R] (Fin 2 → R)`. -/
def subalgebraA1EquivFin2 : subalgebraA1 R μ ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![x.1.c₁, x.1.c₃]
  invFun v := ⟨⟨v 0, 0, v 1⟩, rfl⟩
  left_inv x := Subtype.ext <| by ext; exacts [rfl, x.2.symm, rfl]
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Over any nontrivial commutative ring `R`, every finite term of the lower central series of
`subalgebraA1 R μ` is nonzero, witnessing that `A₁` is non-nilpotent. -/
theorem lowerCentralSeries_subalgebraA1_ne_bot [Nontrivial R] (n : ℕ) :
    LeftLeibnizAlgebra.lowerCentralSeries R (subalgebraA1 R μ) n ≠ ⊥ := by
  let a₁ : subalgebraA1 R μ := ⟨e₁ R μ, e₁_mem_subalgebraA1⟩
  let a₃ : subalgebraA1 R μ := ⟨e₃ R μ, e₃_mem_subalgebraA1⟩
  have hmem : a₃ ∈ LeftLeibnizAlgebra.lowerCentralSeries R (subalgebraA1 R μ) n := by
    induction n with
    | zero => rw [Nat.cast_zero, LeftLeibnizAlgebra.lowerCentralSeries_zero]; trivial
    | succ k ih =>
      rcases k with _ | k
      · rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one]; trivial
      · have h1 : (1 : Ordinal.{u}) ≤ ((k + 1 : ℕ) : Ordinal.{u}) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        rw [Nat.cast_add_one (k + 1), LeftLeibnizAlgebra.lowerCentralSeries_add_one h1]
        have hbr : ⁅a₁, a₃⁆ = a₃ := Subtype.ext e₁_lie_e₃
        rw [← hbr]
        exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top ih
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (α := R) (congrArg (fun z : subalgebraA1 R μ ↦ z.1.c₃) hmem)

private lemma mem_span_e₂_e₃_iff {x : NonNilpotentLeibnizL2 R μ} :
    x ∈ Submodule.span R {e₂ R μ, e₃ R μ} ↔ x.c₁ = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with rfl | rfl <;> rfl
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  · intro hx
    rw [eq_sum_basis x, hx, zero_smul, zero_add]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The Leibniz kernel `Leib(L₂(μ))` equals `Submodule.span R {e₂, e₃}`. -/
theorem leibnizKernel_eq_span :
    LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ) =
      Submodule.span R {e₂ R μ, e₃ R μ} := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact mem_span_e₂_e₃_iff.mpr (lie_c₁ x x)
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · have he₃ : e₃ R μ ∈ LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ) := by
        rw [← e₁_lie_e₁]
        exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (e₁ R μ)
      have h12 : e₂ R μ + (1 + μ) • e₃ R μ ∈
          LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ) := by
        have hsq : ⁅e₁ R μ + e₂ R μ, e₁ R μ + e₂ R μ⁆ = e₂ R μ + (1 + μ) • e₃ R μ := by
          ext <;> simp
        rw [← hsq]
        exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (e₁ R μ + e₂ R μ)
      simpa using Submodule.sub_mem _ h12 (Submodule.smul_mem _ (1 + μ) he₃)
    · rw [← e₁_lie_e₁]
      exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (e₁ R μ)

/-- Membership in `leibnizKernel R (NonNilpotentLeibnizL2 R μ)` is characterized by `x.c₁ = 0`. -/
@[simp, grind =] theorem mem_leibnizKernel_iff {x : NonNilpotentLeibnizL2 R μ} :
    x ∈ LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ) ↔ x.c₁ = 0 := by
  rw [leibnizKernel_eq_span, mem_span_e₂_e₃_iff]

/-- The derived submodule `[L₂(μ), L₂(μ)]` equals `Submodule.span R {e₂, e₃}`. -/
theorem derivedIdeal_toSubmodule_eq_span :
    (LeftLeibnizAlgebra.derivedIdeal R (NonNilpotentLeibnizL2 R μ)).toSubmodule =
      Submodule.span R {e₂ R μ, e₃ R μ} := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.derivedIdeal_toSubmodule, LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x _ y _
    exact mem_span_e₂_e₃_iff.mpr (lie_c₁ x y)
  · rw [← leibnizKernel_eq_span, LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact LeftLeibnizAlgebra.lie_mem_derivedIdeal x x

/-- Membership in `derivedIdeal R (NonNilpotentLeibnizL2 R μ)` is characterized by `x.c₁ = 0`. -/
@[simp, grind =] theorem mem_derivedIdeal_iff {x : NonNilpotentLeibnizL2 R μ} :
    x ∈ LeftLeibnizAlgebra.derivedIdeal R (NonNilpotentLeibnizL2 R μ) ↔ x.c₁ = 0 := by
  rw [← LeftLeibnizIdeal.mem_toSubmodule, derivedIdeal_toSubmodule_eq_span, mem_span_e₂_e₃_iff]

/-- Membership in `leftCenter R (NonNilpotentLeibnizL2 R μ)` is characterized by `x.c₁ = 0`. -/
@[grind =] theorem mem_leftCenter_iff {x : NonNilpotentLeibnizL2 R μ} :
    x ∈ LeftLeibnizAlgebra.leftCenter R (NonNilpotentLeibnizL2 R μ) ↔ x.c₁ = 0 := by
  rw [LeftLeibnizAlgebra.mem_leftCenter_iff]
  refine ⟨fun h ↦ ?_, fun hx y ↦ by ext <;> simp [hx]⟩
  simpa using congrArg c₂ (h (e₂ R μ))

/-- The underlying `R`-submodule of `leftCenter R (NonNilpotentLeibnizL2 R μ)` equals
`Submodule.span R {e₂, e₃}`. -/
theorem leftCenter_toSubmodule_eq_span :
    (LeftLeibnizAlgebra.leftCenter R (NonNilpotentLeibnizL2 R μ)).toSubmodule =
      Submodule.span R {e₂ R μ, e₃ R μ} := by
  ext x
  rw [LeftLeibnizIdeal.mem_toSubmodule, mem_leftCenter_iff, mem_span_e₂_e₃_iff]

/-- In `NonNilpotentLeibnizL2 R μ`, the Leibniz kernel ideal equals the derived ideal. -/
theorem leibnizKernelIdeal_eq_derivedIdeal :
    LeftLeibnizAlgebra.leibnizKernelIdeal R (NonNilpotentLeibnizL2 R μ) =
      LeftLeibnizAlgebra.derivedIdeal R (NonNilpotentLeibnizL2 R μ) :=
  LeftLeibnizIdeal.toSubmodule_injective <| by
    rw [LeftLeibnizAlgebra.leibnizKernelIdeal_toSubmodule, leibnizKernel_eq_span,
      derivedIdeal_toSubmodule_eq_span]

/-- In `NonNilpotentLeibnizL2 R μ`, the derived ideal equals the left center. -/
theorem derivedIdeal_eq_leftCenter :
    LeftLeibnizAlgebra.derivedIdeal R (NonNilpotentLeibnizL2 R μ) =
      LeftLeibnizAlgebra.leftCenter R (NonNilpotentLeibnizL2 R μ) :=
  LeftLeibnizIdeal.toSubmodule_injective <| by
    rw [derivedIdeal_toSubmodule_eq_span, leftCenter_toSubmodule_eq_span]

/-- In `NonNilpotentLeibnizL2 R μ`, the Leibniz kernel ideal equals the left center. -/
theorem leibnizKernelIdeal_eq_leftCenter :
    LeftLeibnizAlgebra.leibnizKernelIdeal R (NonNilpotentLeibnizL2 R μ) =
      LeftLeibnizAlgebra.leftCenter R (NonNilpotentLeibnizL2 R μ) :=
  leibnizKernelIdeal_eq_derivedIdeal.trans derivedIdeal_eq_leftCenter

variable (R μ) in
/-- Canonical `R`-linear coordinate equivalence
`leibnizKernel R (NonNilpotentLeibnizL2 R μ) ≃ₗ[R] (Fin 2 → R)`. -/
def leibnizKernelEquivFin2 :
    LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ) ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![x.1.c₂, x.1.c₃]
  invFun v := ⟨⟨0, v 0, v 1⟩, mem_leibnizKernel_iff.mpr rfl⟩
  left_inv x := Subtype.ext <| by ext; exacts [(mem_leibnizKernel_iff.mp x.2).symm, rfl, rfl]
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Sum decomposition `L₂(μ) = Leib(L₂(μ)) + A₁`. -/
theorem leibnizKernelIdeal_sup_subalgebraA1 :
    (LeftLeibnizAlgebra.leibnizKernelIdeal R (NonNilpotentLeibnizL2 R μ)).toSubmodule ⊔
      (subalgebraA1 R μ).toSubmodule = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hdecomp : x = (⟨0, x.c₂, 0⟩ : NonNilpotentLeibnizL2 R μ) + ⟨x.c₁, 0, x.c₃⟩ := by
    ext <;> simp
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (mem_leibnizKernel_iff.mpr rfl))
    (Submodule.mem_sup_right (mem_subalgebraA1_iff.mpr rfl))

/-- Bracket identity `[A₁, Leib(L₂(μ))] = Leib(L₂(μ))`. -/
theorem bracketSubmodule_subalgebraA1_leibnizKernel :
    LeftLeibnizAlgebra.bracketSubmodule R (NonNilpotentLeibnizL2 R μ)
      (subalgebraA1 R μ).toSubmodule
      (LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ)) =
      LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ) := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x _ y _
    exact mem_leibnizKernel_iff.mpr (lie_c₁ x y)
  · conv_lhs => rw [leibnizKernel_eq_span]
    rw [Submodule.span_le]
    have he₃_leib : e₃ R μ ∈ LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ) :=
      mem_leibnizKernel_iff.mpr rfl
    have he₂_leib : e₂ R μ ∈ LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ) :=
      mem_leibnizKernel_iff.mpr rfl
    have he₃_br : e₃ R μ ∈ LeftLeibnizAlgebra.bracketSubmodule R (NonNilpotentLeibnizL2 R μ)
        (subalgebraA1 R μ).toSubmodule
        (LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ)) := by
      rw [← e₁_lie_e₃]
      exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule e₁_mem_subalgebraA1 he₃_leib
    rintro x (rfl | rfl)
    · have h12 : e₂ R μ + μ • e₃ R μ ∈
          LeftLeibnizAlgebra.bracketSubmodule R (NonNilpotentLeibnizL2 R μ)
            (subalgebraA1 R μ).toSubmodule
            (LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ)) := by
        rw [← e₁_lie_e₂]
        exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule e₁_mem_subalgebraA1 he₂_leib
      simpa using Submodule.sub_mem _ h12 (Submodule.smul_mem _ μ he₃_br)
    · exact he₃_br

/-- Membership in `rightCenter R (NonNilpotentLeibnizL2 R μ)` is characterized by
`x.c₂ = 0 ∧ x.c₁ + x.c₃ = 0`. -/
@[grind =] theorem mem_rightCenter_iff {x : NonNilpotentLeibnizL2 R μ} :
    x ∈ LeftLeibnizAlgebra.rightCenter R (NonNilpotentLeibnizL2 R μ) ↔
      x.c₂ = 0 ∧ x.c₁ + x.c₃ = 0 := by
  rw [LeftLeibnizAlgebra.mem_rightCenter_iff]
  constructor
  · intro h
    have h1 := h (e₁ R μ)
    have hc₂ : x.c₂ = 0 := by simpa using congrArg c₂ h1
    have hc₃ : x.c₁ + x.c₃ = 0 := by simpa [hc₂] using congrArg c₃ h1
    exact ⟨hc₂, hc₃⟩
  · rintro ⟨hc₂, hc₁₃⟩ y
    ext; exacts [rfl, by simp [hc₂], by simp [hc₂, hc₁₃]]

/-- Concrete nonzero element `e₁ - e₃` in `rightCenter R (NonNilpotentLeibnizL2 R μ)`, disproving
the claim `ζ^right(L₂) = ⟨0⟩` in `main.tex` line 401 over any nontrivial commutative ring `R`. -/
theorem e₁_sub_e₃_mem_rightCenter :
    e₁ R μ - e₃ R μ ∈ LeftLeibnizAlgebra.rightCenter R (NonNilpotentLeibnizL2 R μ) :=
  mem_rightCenter_iff.mpr ⟨by simp, by simp⟩

/-- Over a nontrivial commutative ring `R`, `e₁ - e₃ ≠ 0` in `NonNilpotentLeibnizL2 R μ`. -/
theorem e₁_sub_e₃_ne_zero [Nontrivial R] : e₁ R μ - e₃ R μ ≠ 0 := by
  intro h
  have hc := congrArg c₁ h
  simp at hc

/-- The underlying `R`-submodule of the right center `ζ^right(L₂(μ))` equals the cyclic span
`Submodule.span R {e₁ - e₃}`. -/
theorem rightCenter_toSubmodule_eq_span :
    (LeftLeibnizAlgebra.rightCenter R (NonNilpotentLeibnizL2 R μ)).toSubmodule =
      Submodule.span R {e₁ R μ - e₃ R μ} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LeftLeibnizSubalgebra.mem_toSubmodule, mem_rightCenter_iff] at hx
    rcases hx with ⟨hc₂, hc₁₃⟩
    have hdecomp : x = x.c₁ • (e₁ R μ - e₃ R μ) := by
      have hc₃ : x.c₃ = -x.c₁ := eq_neg_of_add_eq_zero_right hc₁₃
      ext <;> simp [hc₂, hc₃]
    rw [hdecomp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, LeftLeibnizSubalgebra.mem_toSubmodule]
    exact e₁_sub_e₃_mem_rightCenter

variable (R μ) in
/-- Canonical `R`-linear coordinate equivalence `rightCenter R (NonNilpotentLeibnizL2 R μ) ≃ₗ[R] R`
sending `c₁ • (e₁ - e₃)` to `c₁`. -/
def rightCenterEquiv : LeftLeibnizAlgebra.rightCenter R (NonNilpotentLeibnizL2 R μ) ≃ₗ[R] R where
  toFun x := x.1.c₁
  invFun r := ⟨⟨r, 0, -r⟩, mem_rightCenter_iff.mpr ⟨rfl, add_neg_cancel r⟩⟩
  left_inv x := Subtype.ext <| by
    rcases mem_rightCenter_iff.mp x.2 with ⟨hc₂, hc₁₃⟩
    have hc₃ : x.1.c₃ = -x.1.c₁ := eq_neg_of_add_eq_zero_right hc₁₃
    ext; exacts [rfl, hc₂.symm, hc₃.symm]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two-sided center `ζ(L₂(μ))` vanishes (`⊥`). -/
@[simp]
theorem center_eq_bot : LeftLeibnizAlgebra.center R (NonNilpotentLeibnizL2 R μ) = ⊥ := by
  ext x
  rw [LeftLeibnizAlgebra.mem_center_iff, LeftLeibnizIdeal.mem_bot]
  constructor
  · rintro ⟨hL, hR⟩
    have hc₁ : x.c₁ = 0 := mem_leftCenter_iff.mp hL
    rcases mem_rightCenter_iff.mp hR with ⟨hc₂, hc₁₃⟩
    rw [hc₁, zero_add] at hc₁₃
    ext <;> simp [hc₁, hc₂, hc₁₃]
  · rintro rfl
    exact ⟨fun _ ↦ LeftLeibnizRing.zero_lie _, fun _ ↦ LeftLeibnizRing.lie_zero _⟩

/-- Every finite term `γₙ(L₂(μ))` of the lower central series with `2 ≤ n` stabilizes at
`Submodule.span R {e₂, e₃}`. -/
theorem lowerCentralSeries_eq_span_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    LeftLeibnizAlgebra.lowerCentralSeries R (NonNilpotentLeibnizL2 R μ) n =
      Submodule.span R {e₂ R μ, e₃ R μ} := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.cast_two, LeftLeibnizAlgebra.lowerCentralSeries_two, derivedIdeal_toSubmodule_eq_span]
  | succ k hk ih =>
    have h1 : (1 : Ordinal.{u}) ≤ (k : Ordinal.{u}) := by exact_mod_cast (by omega : 1 ≤ k)
    rw [Nat.cast_add_one, LeftLeibnizAlgebra.lowerCentralSeries_add_one h1, ih,
      ← leibnizKernel_eq_span]
    refine le_antisymm ?_ ?_
    · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
      intro x _ y _
      exact mem_leibnizKernel_iff.mpr (lie_c₁ x y)
    · calc
        LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ)
            = LeftLeibnizAlgebra.bracketSubmodule R (NonNilpotentLeibnizL2 R μ)
                (subalgebraA1 R μ).toSubmodule
                (LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ)) :=
          bracketSubmodule_subalgebraA1_leibnizKernel.symm
        _ ≤ LeftLeibnizAlgebra.bracketSubmodule R (NonNilpotentLeibnizL2 R μ) ⊤
              (LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL2 R μ)) := by
          rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
          intro u _ v hv
          exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hv

/-- Over a nontrivial commutative ring `R`, no finite term of the lower central series of `L₂(μ)`
vanishes (`L₂(μ)` is non-nilpotent). -/
theorem lowerCentralSeries_ne_bot [Nontrivial R] (n : ℕ) :
    LeftLeibnizAlgebra.lowerCentralSeries R (NonNilpotentLeibnizL2 R μ) n ≠ ⊥ := by
  have he₃ : e₃ R μ ∈ LeftLeibnizAlgebra.lowerCentralSeries R (NonNilpotentLeibnizL2 R μ) n := by
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [Nat.cast_zero, LeftLeibnizAlgebra.lowerCentralSeries_zero]; trivial
      · rw [Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one]; trivial
    · rw [lowerCentralSeries_eq_span_of_two_le hn]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  intro hbot
  rw [hbot, Submodule.mem_bot] at he₃
  exact one_ne_zero (α := R) (congrArg c₃ he₃)

/-- Every ordinal term `ζ_ν(L₂(μ))` of the transfinite upper central series of `L₂(μ)` vanishes. -/
@[simp]
theorem upperCentralSeries_eq_bot (ν : Ordinal.{u}) :
    LeftLeibnizAlgebra.upperCentralSeries R (NonNilpotentLeibnizL2 R μ) ν = ⊥ := by
  induction ν using Ordinal.limitRecOn with
  | zero => exact LeftLeibnizAlgebra.upperCentralSeries_zero
  | add_one o ih =>
    rw [LeftLeibnizAlgebra.upperCentralSeries_add_one, ih, LeftLeibnizAlgebra.upperDCentralStep_bot,
      LeftLeibnizAlgebra.dCenter_adSubalgebra_eq_center, center_eq_bot]
  | limit o ho ih =>
    rw [LeftLeibnizAlgebra.upperCentralSeries_def,
      LeftLeibnizAlgebra.upperDCentralSeries_limit _ _ _ ho, eq_bot_iff]
    exact iSup_le fun α ↦ (ih α.1 α.2).le

end StructuralProperties

section StructuralFieldDimensions

variable (F : Type u) [Field F] (μ : F)

/-- Over a field `F`, `subalgebraA1 F μ` has dimension `2`. -/
@[simp]
theorem finrank_subalgebraA1 : Module.finrank F (subalgebraA1 F μ) = 2 := by
  rw [LinearEquiv.finrank_eq (subalgebraA1EquivFin2 F μ), Module.finrank_fin_fun]

/-- Over a field `F`, `leibnizKernel F (NonNilpotentLeibnizL2 F μ)` has dimension `2`. -/
@[simp]
theorem finrank_leibnizKernel :
    Module.finrank F (LeftLeibnizAlgebra.leibnizKernel F (NonNilpotentLeibnizL2 F μ)) = 2 := by
  rw [LinearEquiv.finrank_eq (leibnizKernelEquivFin2 F μ), Module.finrank_fin_fun]

/-- Over a field `F`, `derivedIdeal F (NonNilpotentLeibnizL2 F μ)` has dimension `2`. -/
theorem finrank_derivedIdeal :
    Module.finrank F
      (LeftLeibnizAlgebra.derivedIdeal F (NonNilpotentLeibnizL2 F μ)).toSubmodule = 2 := by
  rw [← leibnizKernelIdeal_eq_derivedIdeal, LeftLeibnizAlgebra.leibnizKernelIdeal_toSubmodule,
    finrank_leibnizKernel]

/-- Over a field `F`, `leftCenter F (NonNilpotentLeibnizL2 F μ)` has dimension `2`. -/
@[simp]
theorem finrank_leftCenter :
    Module.finrank F
      (LeftLeibnizAlgebra.leftCenter F (NonNilpotentLeibnizL2 F μ)).toSubmodule = 2 := by
  rw [← leibnizKernelIdeal_eq_leftCenter, LeftLeibnizAlgebra.leibnizKernelIdeal_toSubmodule,
    finrank_leibnizKernel]

/-- Over a field `F`, the right center `rightCenter F (NonNilpotentLeibnizL2 F μ)` has dimension
`1`. -/
@[simp]
theorem finrank_rightCenter :
    Module.finrank F (LeftLeibnizAlgebra.rightCenter F (NonNilpotentLeibnizL2 F μ)) = 1 := by
  rw [LinearEquiv.finrank_eq (rightCenterEquiv F μ), Module.finrank_self]

end StructuralFieldDimensions

end NonNilpotentLeibnizL2

end Papers.arxiv_2407_14692
