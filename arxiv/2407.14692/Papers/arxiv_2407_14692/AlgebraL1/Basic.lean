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
# The Three-Dimensional Non-Nilpotent Leibniz Algebra `L₁`

This module formalizes the definition and structural properties of the three-dimensional
non-nilpotent left Leibniz algebra `L₁` from Section 2 of Leonid A. Kurdachenko,
Oleksandr O. Pypka, and Igor Ya. Subbotin, *Some three-dimensional non-nilpotent Leibniz algebras:
automorphism groups* (`arXiv:2407.14692v1`, <https://arxiv.org/abs/2407.14692>).

In the canonical basis `(e₁, e₂, e₃)`, `L₁` is defined by the nonzero brackets
`⁅e₁, e₁⁆ = e₃`, `⁅e₁, e₂⁆ = e₂`, and `⁅e₁, e₃⁆ = e₃`, with all left multiplications by `e₂` and
`e₃` vanishing.

## Main declarations

- `NonNilpotentLeibnizL1`: coordinate carrier `(c₁, c₂, c₃)` of `L₁` over a commutative ring `R`,
  equipped with `AddCommGroup`, `Module R`, `LeftLeibnizRing`, and `LeftLeibnizAlgebra R`.
- `NonNilpotentLeibnizL1.equivFun`, `NonNilpotentLeibnizL1.basis`,
  `NonNilpotentLeibnizL1.e₁`, `NonNilpotentLeibnizL1.e₂`, `NonNilpotentLeibnizL1.e₃`,
  `NonNilpotentLeibnizL1.finrank_eq_three`: canonical `Fin 3`-indexed basis, basis vectors,
  multiplication table, and dimension formula.
- `NonNilpotentLeibnizL1.exists_lie_self_ne_zero`, `NonNilpotentLeibnizL1.subalgebraA1`,
  `NonNilpotentLeibnizL1.idealA2`, `NonNilpotentLeibnizL1.idealA2_sup_subalgebraA1`,
  `NonNilpotentLeibnizL1.bracketSubmodule_subalgebraA1_idealA2`,
  `NonNilpotentLeibnizL1.leibnizKernel_eq_span`,
  `NonNilpotentLeibnizL1.derivedIdeal_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL1.leftCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL1.rightCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL1.e₁_sub_e₃_mem_rightCenter`,
  `NonNilpotentLeibnizL1.center_eq_bot`,
  `NonNilpotentLeibnizL1.lowerCentralSeries_eq_span_of_two_le`,
  `NonNilpotentLeibnizL1.upperCentralSeries_eq_bot`: structural ideals, subalgebras, centers,
  and non-nilpotency of `L₁`.

## Source correspondence

- `main.tex`, Section 2 (lines 59–65): `NonNilpotentLeibnizL1`,
  `NonNilpotentLeibnizL1.basis`, `NonNilpotentLeibnizL1.subalgebraA1`,
  `NonNilpotentLeibnizL1.idealA2`, `NonNilpotentLeibnizL1.idealA2_sup_subalgebraA1`,
  `NonNilpotentLeibnizL1.bracketSubmodule_subalgebraA1_idealA2`,
  `NonNilpotentLeibnizL1.leibnizKernel_eq_span`,
  `NonNilpotentLeibnizL1.derivedIdeal_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL1.leftCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL1.rightCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL1.center_eq_bot`,
  `NonNilpotentLeibnizL1.lowerCentralSeries_eq_span_of_two_le`,
  `NonNilpotentLeibnizL1.upperCentralSeries_eq_bot`.

## Formalization Notes

- **Right center of `L₁` (`main.tex`, Section 2, line 64)**: The introductory structural
  summary states `ζ^right(L₁) = ζ(L₁) = ⟨0⟩`. While the two-sided center indeed vanishes
  (`NonNilpotentLeibnizL1.center_eq_bot`), for `x = c₁ e₁ + c₂ e₂ + c₃ e₃` and
  `y = d₁ e₁ + d₂ e₂ + d₃ e₃` one has `⁅y, x⁆ = d₁ c₂ e₂ + d₁ (c₁ + c₃) e₃`, so
  `⁅y, x⁆ = 0` for all `y` holds if and only if `c₂ = 0` and `c₁ + c₃ = 0`. Consequently,
  `ζ^right(L₁)` is the one-dimensional subalgebra `F · (e₁ - e₃)` rather than `⟨0⟩`
  (`NonNilpotentLeibnizL1.rightCenter_toSubmodule_eq_span`,
  `NonNilpotentLeibnizL1.e₁_sub_e₃_mem_rightCenter`,
  `NonNilpotentLeibnizL1.finrank_rightCenter`). Theorem 2.1 does not depend on `ζ^right(L₁)`
  and holds verbatim. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14692

universe u

/-! ### Carrier, module structure, and left Leibniz algebra structure -/

/-- Underlying carrier of the three-dimensional non-nilpotent left Leibniz `R`-algebra `L₁` with
canonical coordinates `(c₁, c₂, c₃)` in the basis `(e₁, e₂, e₃)`. -/
@[ext]
structure NonNilpotentLeibnizL1 (R : Type u) : Type u where
  /-- First coordinate (coefficient of `e₁`). -/
  c₁ : R
  /-- Second coordinate (coefficient of `e₂`). -/
  c₂ : R
  /-- Third coordinate (coefficient of `e₃`). -/
  c₃ : R
  deriving DecidableEq

namespace NonNilpotentLeibnizL1

section RingAlgebra

variable {R : Type u} [CommRing R]

/-- Zero element `⟨0, 0, 0⟩` of `NonNilpotentLeibnizL1 R`. -/
instance instZero : Zero (NonNilpotentLeibnizL1 R) := ⟨⟨0, 0, 0⟩⟩
/-- `NonNilpotentLeibnizL1 R` is inhabited by `0`. -/
instance instInhabited : Inhabited (NonNilpotentLeibnizL1 R) := ⟨0⟩
/-- Coordinatewise addition on `NonNilpotentLeibnizL1 R`. -/
instance instAdd : Add (NonNilpotentLeibnizL1 R) :=
  ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃⟩⟩
/-- Coordinatewise negation on `NonNilpotentLeibnizL1 R`. -/
instance instNeg : Neg (NonNilpotentLeibnizL1 R) := ⟨fun x ↦ ⟨-x.c₁, -x.c₂, -x.c₃⟩⟩
/-- Coordinatewise subtraction on `NonNilpotentLeibnizL1 R`. -/
instance instSub : Sub (NonNilpotentLeibnizL1 R) :=
  ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃⟩⟩
/-- Coordinatewise scalar multiplication by `S` on `NonNilpotentLeibnizL1 R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (NonNilpotentLeibnizL1 R) :=
  ⟨fun s x ↦ ⟨s • x.c₁, s • x.c₂, s • x.c₃⟩⟩

/-- Definitional formula for `0 : NonNilpotentLeibnizL1 R`. -/
theorem zero_def : (0 : NonNilpotentLeibnizL1 R) = ⟨0, 0, 0⟩ := rfl
/-- Definitional formula for addition on `NonNilpotentLeibnizL1 R`. -/
theorem add_def (x y : NonNilpotentLeibnizL1 R) :
    x + y = ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃⟩ := rfl
/-- Definitional formula for negation on `NonNilpotentLeibnizL1 R`. -/
theorem neg_def (x : NonNilpotentLeibnizL1 R) : -x = ⟨-x.c₁, -x.c₂, -x.c₃⟩ := rfl
/-- Definitional formula for subtraction on `NonNilpotentLeibnizL1 R`. -/
theorem sub_def (x y : NonNilpotentLeibnizL1 R) :
    x - y = ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃⟩ := rfl
/-- Definitional formula for `R`-scalar multiplication on `NonNilpotentLeibnizL1 R`. -/
theorem smul_def (r : R) (x : NonNilpotentLeibnizL1 R) :
    r • x = ⟨r * x.c₁, r * x.c₂, r * x.c₃⟩ := rfl

@[simp, grind =] theorem zero_c₁ : (0 : NonNilpotentLeibnizL1 R).c₁ = 0 := rfl
@[simp, grind =] theorem zero_c₂ : (0 : NonNilpotentLeibnizL1 R).c₂ = 0 := rfl
@[simp, grind =] theorem zero_c₃ : (0 : NonNilpotentLeibnizL1 R).c₃ = 0 := rfl
@[simp, grind =] theorem add_c₁ (x y : NonNilpotentLeibnizL1 R) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp, grind =] theorem add_c₂ (x y : NonNilpotentLeibnizL1 R) : (x + y).c₂ = x.c₂ + y.c₂ := rfl
@[simp, grind =] theorem add_c₃ (x y : NonNilpotentLeibnizL1 R) : (x + y).c₃ = x.c₃ + y.c₃ := rfl
@[simp, grind =] theorem neg_c₁ (x : NonNilpotentLeibnizL1 R) : (-x).c₁ = -x.c₁ := rfl
@[simp, grind =] theorem neg_c₂ (x : NonNilpotentLeibnizL1 R) : (-x).c₂ = -x.c₂ := rfl
@[simp, grind =] theorem neg_c₃ (x : NonNilpotentLeibnizL1 R) : (-x).c₃ = -x.c₃ := rfl
@[simp, grind =] theorem sub_c₁ (x y : NonNilpotentLeibnizL1 R) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp, grind =] theorem sub_c₂ (x y : NonNilpotentLeibnizL1 R) : (x - y).c₂ = x.c₂ - y.c₂ := rfl
@[simp, grind =] theorem sub_c₃ (x y : NonNilpotentLeibnizL1 R) : (x - y).c₃ = x.c₃ - y.c₃ := rfl
@[simp, grind =] theorem smul_c₁ (r : R) (x : NonNilpotentLeibnizL1 R) :
    (r • x).c₁ = r * x.c₁ := rfl
@[simp, grind =] theorem smul_c₂ (r : R) (x : NonNilpotentLeibnizL1 R) :
    (r • x).c₂ = r * x.c₂ := rfl
@[simp, grind =] theorem smul_c₃ (r : R) (x : NonNilpotentLeibnizL1 R) :
    (r • x).c₃ = r * x.c₃ := rfl

/-- Coordinatewise additive commutative group structure on `NonNilpotentLeibnizL1 R`. -/
instance instAddCommGroup : AddCommGroup (NonNilpotentLeibnizL1 R) where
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

/-- Coordinatewise `R`-module structure on `NonNilpotentLeibnizL1 R`. -/
instance instModule : Module R (NonNilpotentLeibnizL1 R) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

/-- Left Leibniz bracket `⁅x, y⁆ = ⟨0, x.c₁ * y.c₂, x.c₁ * (y.c₁ + y.c₃)⟩` on
`NonNilpotentLeibnizL1 R`. -/
instance instBracket : Bracket (NonNilpotentLeibnizL1 R) (NonNilpotentLeibnizL1 R) where
  bracket x y := ⟨0, x.c₁ * y.c₂, x.c₁ * (y.c₁ + y.c₃)⟩

/-- Definitional formula for the bracket on `NonNilpotentLeibnizL1 R`. -/
theorem lie_def (x y : NonNilpotentLeibnizL1 R) :
    ⁅x, y⁆ = ⟨0, x.c₁ * y.c₂, x.c₁ * (y.c₁ + y.c₃)⟩ := rfl

@[simp, grind =] theorem lie_c₁ (x y : NonNilpotentLeibnizL1 R) : ⁅x, y⁆.c₁ = 0 := rfl
@[simp, grind =] theorem lie_c₂ (x y : NonNilpotentLeibnizL1 R) :
    ⁅x, y⁆.c₂ = x.c₁ * y.c₂ := rfl
@[simp, grind =] theorem lie_c₃ (x y : NonNilpotentLeibnizL1 R) :
    ⁅x, y⁆.c₃ = x.c₁ * (y.c₁ + y.c₃) := rfl

/-- `NonNilpotentLeibnizL1 R` is a left Leibniz ring. -/
instance instLeftLeibnizRing : LeftLeibnizRing (NonNilpotentLeibnizL1 R) where
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  leibniz_lie x y z := by ext <;> simp <;> ring

/-- `NonNilpotentLeibnizL1 R` is a left Leibniz `R`-algebra. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (NonNilpotentLeibnizL1 R) where
  smul_lie r x y := by ext <;> simp <;> ring
  lie_smul r x y := by ext <;> simp <;> ring

end RingAlgebra

/-! ### Canonical basis, coordinates, dimension, and multiplication table -/

section BasisAndDimension

variable (R : Type u) [CommRing R]

/-- Canonical `R`-linear coordinate equivalence `NonNilpotentLeibnizL1 R ≃ₗ[R] (Fin 3 → R)`. -/
def equivFun : NonNilpotentLeibnizL1 R ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.c₁, x.c₂, x.c₃]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

/-- Definitional formula for `equivFun R x`. -/
theorem equivFun_def (x : NonNilpotentLeibnizL1 R) :
    equivFun R x = ![x.c₁, x.c₂, x.c₃] := rfl

/-- First canonical basis vector `e₁ = ⟨1, 0, 0⟩` of `NonNilpotentLeibnizL1 R`. -/
def e₁ : NonNilpotentLeibnizL1 R := ⟨1, 0, 0⟩
/-- Second canonical basis vector `e₂ = ⟨0, 1, 0⟩` of `NonNilpotentLeibnizL1 R`. -/
def e₂ : NonNilpotentLeibnizL1 R := ⟨0, 1, 0⟩
/-- Third canonical basis vector `e₃ = ⟨0, 0, 1⟩` of `NonNilpotentLeibnizL1 R`. -/
def e₃ : NonNilpotentLeibnizL1 R := ⟨0, 0, 1⟩

/-- Definitional coordinate formula for `e₁ R`. -/
theorem e₁_def : e₁ R = NonNilpotentLeibnizL1.mk 1 0 0 := rfl
/-- Definitional coordinate formula for `e₂ R`. -/
theorem e₂_def : e₂ R = NonNilpotentLeibnizL1.mk 0 1 0 := rfl
/-- Definitional coordinate formula for `e₃ R`. -/
theorem e₃_def : e₃ R = NonNilpotentLeibnizL1.mk 0 0 1 := rfl

/-- Canonical `R`-basis `(e₁, e₂, e₃)` of `NonNilpotentLeibnizL1 R` indexed by `Fin 3`. -/
noncomputable def basis : Module.Basis (Fin 3) R (NonNilpotentLeibnizL1 R) :=
  Module.Basis.ofEquivFun (equivFun R)

/-- Definitional formula for `basis R` via `Module.Basis.ofEquivFun`. -/
theorem basis_def : basis R = Module.Basis.ofEquivFun (equivFun R) := rfl

/-- `NonNilpotentLeibnizL1 R` is a free `R`-module. -/
instance instModuleFree : Module.Free R (NonNilpotentLeibnizL1 R) :=
  Module.Free.of_basis (basis R)

/-- `NonNilpotentLeibnizL1 R` is a finitely generated `R`-module. -/
instance instModuleFinite : Module.Finite R (NonNilpotentLeibnizL1 R) :=
  Module.Finite.of_basis (basis R)

variable {R}

@[simp, grind =] theorem equivFun_apply_zero (x : NonNilpotentLeibnizL1 R) :
    equivFun R x 0 = x.c₁ := rfl
@[simp, grind =] theorem equivFun_apply_one (x : NonNilpotentLeibnizL1 R) :
    equivFun R x 1 = x.c₂ := rfl
@[simp, grind =] theorem equivFun_apply_two (x : NonNilpotentLeibnizL1 R) :
    equivFun R x 2 = x.c₃ := rfl
@[simp, grind =] theorem equivFun_symm_apply (v : Fin 3 → R) :
    (equivFun R).symm v = ⟨v 0, v 1, v 2⟩ := rfl

@[simp, grind =] theorem e₁_c₁ : (e₁ R).c₁ = 1 := rfl
@[simp, grind =] theorem e₁_c₂ : (e₁ R).c₂ = 0 := rfl
@[simp, grind =] theorem e₁_c₃ : (e₁ R).c₃ = 0 := rfl
@[simp, grind =] theorem e₂_c₁ : (e₂ R).c₁ = 0 := rfl
@[simp, grind =] theorem e₂_c₂ : (e₂ R).c₂ = 1 := rfl
@[simp, grind =] theorem e₂_c₃ : (e₂ R).c₃ = 0 := rfl
@[simp, grind =] theorem e₃_c₁ : (e₃ R).c₁ = 0 := rfl
@[simp, grind =] theorem e₃_c₂ : (e₃ R).c₂ = 0 := rfl
@[simp, grind =] theorem e₃_c₃ : (e₃ R).c₃ = 1 := rfl

@[simp] theorem basis_zero : basis R 0 = e₁ R := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
@[simp] theorem basis_one : basis R 1 = e₂ R := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
@[simp] theorem basis_two : basis R 2 = e₃ R := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]

@[simp, grind =] theorem repr_basis_zero (x : NonNilpotentLeibnizL1 R) :
    (basis R).repr x 0 = x.c₁ := by simp [basis]
@[simp, grind =] theorem repr_basis_one (x : NonNilpotentLeibnizL1 R) :
    (basis R).repr x 1 = x.c₂ := by simp [basis]
@[simp, grind =] theorem repr_basis_two (x : NonNilpotentLeibnizL1 R) :
    (basis R).repr x 2 = x.c₃ := by simp [basis]

/-- Coordinate expansion `x = x.c₁ • e₁ + x.c₂ • e₂ + x.c₃ • e₃` of an arbitrary element of
`NonNilpotentLeibnizL1 R`. -/
theorem eq_sum_basis (x : NonNilpotentLeibnizL1 R) :
    x = x.c₁ • e₁ R + x.c₂ • e₂ R + x.c₃ • e₃ R := by ext <;> simp

/-- Basis bracket identity `⁅e₁, e₁⁆ = e₃`. -/
@[simp, grind =] theorem e₁_lie_e₁ : ⁅e₁ R, e₁ R⁆ = e₃ R := by ext <;> simp
/-- Basis bracket identity `⁅e₁, e₂⁆ = e₂`. -/
@[simp, grind =] theorem e₁_lie_e₂ : ⁅e₁ R, e₂ R⁆ = e₂ R := by ext <;> simp
/-- Basis bracket identity `⁅e₁, e₃⁆ = e₃`. -/
@[simp, grind =] theorem e₁_lie_e₃ : ⁅e₁ R, e₃ R⁆ = e₃ R := by ext <;> simp
/-- Basis bracket identity `⁅e₂, e₁⁆ = 0`. -/
@[simp, grind =] theorem e₂_lie_e₁ : ⁅e₂ R, e₁ R⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₂, e₂⁆ = 0`. -/
@[simp, grind =] theorem e₂_lie_e₂ : ⁅e₂ R, e₂ R⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₂, e₃⁆ = 0`. -/
@[simp, grind =] theorem e₂_lie_e₃ : ⁅e₂ R, e₃ R⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₃, e₁⁆ = 0`. -/
@[simp, grind =] theorem e₃_lie_e₁ : ⁅e₃ R, e₁ R⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₃, e₂⁆ = 0`. -/
@[simp, grind =] theorem e₃_lie_e₂ : ⁅e₃ R, e₂ R⁆ = 0 := by ext <;> simp
/-- Basis bracket identity `⁅e₃, e₃⁆ = 0`. -/
@[simp, grind =] theorem e₃_lie_e₃ : ⁅e₃ R, e₃ R⁆ = 0 := by ext <;> simp

end BasisAndDimension

section FieldDimension

variable (F : Type u) [Field F]

/-- Over any field `F`, `NonNilpotentLeibnizL1 F` is finite-dimensional. -/
instance instFiniteDimensional : FiniteDimensional F (NonNilpotentLeibnizL1 F) :=
  inferInstance

/-- Over any field `F`, `NonNilpotentLeibnizL1 F` has vector-space dimension `3`. -/
@[simp]
theorem finrank_eq_three : Module.finrank F (NonNilpotentLeibnizL1 F) = 3 := by
  rw [Module.finrank_eq_card_basis (basis F), Fintype.card_fin]

end FieldDimension

/-! ### Structural ideals, subalgebras, centers, and non-nilpotency -/

section StructuralProperties

variable (R : Type u) [CommRing R]

/-- Over a nontrivial commutative ring `R`, `NonNilpotentLeibnizL1 R` is not a Lie ring since
`⁅e₁, e₁⁆ = e₃ ≠ 0`. -/
theorem exists_lie_self_ne_zero [Nontrivial R] :
    ∃ x : NonNilpotentLeibnizL1 R, ⁅x, x⁆ ≠ 0 := by
  refine ⟨e₁ R, fun h ↦ one_ne_zero (α := R) ?_⟩
  simpa using congrArg c₃ h

/-- The two-dimensional one-generated non-nilpotent left Leibniz subalgebra
`A₁ = R · e₁ ⊕ R · e₃ = {x | x.c₂ = 0}` of `NonNilpotentLeibnizL1 R`. -/
def subalgebraA1 : LeftLeibnizSubalgebra R (NonNilpotentLeibnizL1 R) where
  carrier := {x | x.c₂ = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change x.c₂ + y.c₂ = 0; rw [hx, hy, add_zero]
  smul_mem' r {x} hx := by change r * x.c₂ = 0; rw [hx, mul_zero]
  lie_mem' {x y} _ hy := by change x.c₁ * y.c₂ = 0; rw [hy, mul_zero]

/-- The one-dimensional two-sided ideal `A₂ = R · e₂ = {x | x.c₁ = 0 ∧ x.c₃ = 0}` of
`NonNilpotentLeibnizL1 R`. -/
def idealA2 : LeftLeibnizIdeal R (NonNilpotentLeibnizL1 R) where
  carrier := {x | x.c₁ = 0 ∧ x.c₃ = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {x y} hx hy :=
    ⟨by change x.c₁ + y.c₁ = 0; rw [hx.1, hy.1, add_zero],
     by change x.c₃ + y.c₃ = 0; rw [hx.2, hy.2, add_zero]⟩
  smul_mem' r {x} hx :=
    ⟨by change r * x.c₁ = 0; rw [hx.1, mul_zero],
     by change r * x.c₃ = 0; rw [hx.2, mul_zero]⟩
  lie_mem_left' {x y} hx :=
    ⟨rfl, by change x.c₁ * (y.c₁ + y.c₃) = 0; rw [hx.1, zero_mul]⟩
  lie_mem_right' {x y} hy :=
    ⟨rfl, by change x.c₁ * (y.c₁ + y.c₃) = 0; rw [hy.1, hy.2, add_zero, mul_zero]⟩

variable {R}

@[simp, grind =] theorem mem_subalgebraA1_iff {x : NonNilpotentLeibnizL1 R} :
    x ∈ subalgebraA1 R ↔ x.c₂ = 0 := Iff.rfl

@[simp, grind =] theorem mem_idealA2_iff {x : NonNilpotentLeibnizL1 R} :
    x ∈ idealA2 R ↔ x.c₁ = 0 ∧ x.c₃ = 0 := Iff.rfl

/-- `e₁` belongs to `subalgebraA1 R`. -/
theorem e₁_mem_subalgebraA1 : e₁ R ∈ subalgebraA1 R := rfl
/-- `e₃` belongs to `subalgebraA1 R`. -/
theorem e₃_mem_subalgebraA1 : e₃ R ∈ subalgebraA1 R := rfl
/-- `e₂` belongs to `idealA2 R`. -/
theorem e₂_mem_idealA2 : e₂ R ∈ idealA2 R := ⟨rfl, rfl⟩

/-- `L₁` decomposes as the sum `A₂ + A₁`. -/
theorem idealA2_sup_subalgebraA1 :
    (idealA2 R).toSubmodule ⊔ (subalgebraA1 R).toSubmodule = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hdecomp : x = (⟨0, x.c₂, 0⟩ : NonNilpotentLeibnizL1 R) + ⟨x.c₁, 0, x.c₃⟩ := by
    ext <;> simp
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left ⟨rfl, rfl⟩)
    (Submodule.mem_sup_right rfl)

/-- The intersection `A₂ ⊓ A₁` is trivial (`⊥`). -/
theorem idealA2_inf_subalgebraA1 :
    (idealA2 R).toSubmodule ⊓ (subalgebraA1 R).toSubmodule = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases Submodule.mem_inf.mp hx with ⟨⟨hc₁, hc₃⟩, hc₂⟩
  rw [Submodule.mem_bot]
  ext <;> assumption

/-- Bracket identity `[A₁, A₂] = A₂`. -/
theorem bracketSubmodule_subalgebraA1_idealA2 :
    LeftLeibnizAlgebra.bracketSubmodule R (NonNilpotentLeibnizL1 R)
      (subalgebraA1 R).toSubmodule (idealA2 R).toSubmodule =
      (idealA2 R).toSubmodule := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x _ y hy
    exact ⟨rfl, by change x.c₁ * (y.c₁ + y.c₃) = 0; rw [hy.1, hy.2, add_zero, mul_zero]⟩
  · intro x hx
    rcases hx with ⟨hc₁, hc₃⟩
    have hdecomp : x = ⁅x.c₂ • e₁ R, e₂ R⁆ := by
      ext <;> simp [hc₁, hc₃]
    rw [hdecomp]
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule
      (Submodule.smul_mem _ _ e₁_mem_subalgebraA1) e₂_mem_idealA2

private lemma mem_span_e₂_e₃_iff {x : NonNilpotentLeibnizL1 R} :
    x ∈ Submodule.span R {e₂ R, e₃ R} ↔ x.c₁ = 0 := by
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

/-- The Leibniz kernel `Leib(L₁)` equals `Submodule.span R {e₂, e₃}`. -/
theorem leibnizKernel_eq_span :
    LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL1 R) =
      Submodule.span R {e₂ R, e₃ R} := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact mem_span_e₂_e₃_iff.mpr (lie_c₁ x x)
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · have he₃ : e₃ R ∈ LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL1 R) := by
        rw [← e₁_lie_e₁]
        exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (e₁ R)
      have h12 : e₂ R + e₃ R ∈
          LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL1 R) := by
        have hsq : ⁅e₁ R + e₂ R, e₁ R + e₂ R⁆ = e₂ R + e₃ R := by ext <;> simp
        rw [← hsq]
        exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (e₁ R + e₂ R)
      simpa using Submodule.sub_mem _ h12 he₃
    · rw [← e₁_lie_e₁]
      exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (e₁ R)

/-- Membership in `leibnizKernel R (NonNilpotentLeibnizL1 R)` is characterized by `x.c₁ = 0`. -/
@[simp, grind =] theorem mem_leibnizKernel_iff {x : NonNilpotentLeibnizL1 R} :
    x ∈ LeftLeibnizAlgebra.leibnizKernel R (NonNilpotentLeibnizL1 R) ↔ x.c₁ = 0 := by
  rw [leibnizKernel_eq_span, mem_span_e₂_e₃_iff]

/-- The derived submodule `[L₁, L₁]` equals `Submodule.span R {e₂, e₃}`. -/
theorem derivedIdeal_toSubmodule_eq_span :
    (LeftLeibnizAlgebra.derivedIdeal R (NonNilpotentLeibnizL1 R)).toSubmodule =
      Submodule.span R {e₂ R, e₃ R} := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.derivedIdeal_toSubmodule, LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x _ y _
    exact mem_span_e₂_e₃_iff.mpr (lie_c₁ x y)
  · rw [← leibnizKernel_eq_span, LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact LeftLeibnizAlgebra.lie_mem_derivedIdeal x x

/-- Membership in `derivedIdeal R (NonNilpotentLeibnizL1 R)` is characterized by `x.c₁ = 0`. -/
@[simp, grind =] theorem mem_derivedIdeal_iff {x : NonNilpotentLeibnizL1 R} :
    x ∈ LeftLeibnizAlgebra.derivedIdeal R (NonNilpotentLeibnizL1 R) ↔ x.c₁ = 0 := by
  rw [← LeftLeibnizIdeal.mem_toSubmodule, derivedIdeal_toSubmodule_eq_span, mem_span_e₂_e₃_iff]

/-- Membership in `leftCenter R (NonNilpotentLeibnizL1 R)` is characterized by `x.c₁ = 0`. -/
@[grind =] theorem mem_leftCenter_iff {x : NonNilpotentLeibnizL1 R} :
    x ∈ LeftLeibnizAlgebra.leftCenter R (NonNilpotentLeibnizL1 R) ↔ x.c₁ = 0 := by
  rw [LeftLeibnizAlgebra.mem_leftCenter_iff]
  refine ⟨fun h ↦ ?_, fun hx y ↦ by ext <;> simp [hx]⟩
  simpa using congrArg c₂ (h (e₂ R))

/-- The underlying `R`-submodule of `leftCenter R (NonNilpotentLeibnizL1 R)` equals
`Submodule.span R {e₂, e₃}`. -/
theorem leftCenter_toSubmodule_eq_span :
    (LeftLeibnizAlgebra.leftCenter R (NonNilpotentLeibnizL1 R)).toSubmodule =
      Submodule.span R {e₂ R, e₃ R} := by
  ext x
  rw [LeftLeibnizIdeal.mem_toSubmodule, mem_leftCenter_iff, mem_span_e₂_e₃_iff]

/-- In `NonNilpotentLeibnizL1 R`, the Leibniz kernel ideal equals the derived ideal. -/
theorem leibnizKernelIdeal_eq_derivedIdeal :
    LeftLeibnizAlgebra.leibnizKernelIdeal R (NonNilpotentLeibnizL1 R) =
      LeftLeibnizAlgebra.derivedIdeal R (NonNilpotentLeibnizL1 R) :=
  LeftLeibnizIdeal.toSubmodule_injective <| by
    rw [LeftLeibnizAlgebra.leibnizKernelIdeal_toSubmodule, leibnizKernel_eq_span,
      derivedIdeal_toSubmodule_eq_span]

/-- In `NonNilpotentLeibnizL1 R`, the derived ideal equals the left center. -/
theorem derivedIdeal_eq_leftCenter :
    LeftLeibnizAlgebra.derivedIdeal R (NonNilpotentLeibnizL1 R) =
      LeftLeibnizAlgebra.leftCenter R (NonNilpotentLeibnizL1 R) :=
  LeftLeibnizIdeal.toSubmodule_injective <| by
    rw [derivedIdeal_toSubmodule_eq_span, leftCenter_toSubmodule_eq_span]

/-- Membership in `rightCenter R (NonNilpotentLeibnizL1 R)` is characterized by
`x.c₂ = 0 ∧ x.c₁ + x.c₃ = 0`. -/
@[grind =] theorem mem_rightCenter_iff {x : NonNilpotentLeibnizL1 R} :
    x ∈ LeftLeibnizAlgebra.rightCenter R (NonNilpotentLeibnizL1 R) ↔
      x.c₂ = 0 ∧ x.c₁ + x.c₃ = 0 := by
  rw [LeftLeibnizAlgebra.mem_rightCenter_iff]
  constructor
  · intro h
    have h1 := h (e₁ R)
    have hc₂ : x.c₂ = 0 := by simpa using congrArg c₂ h1
    have hc₃ : x.c₁ + x.c₃ = 0 := by simpa using congrArg c₃ h1
    exact ⟨hc₂, hc₃⟩
  · rintro ⟨hc₂, hc₁₃⟩ y
    ext; exacts [rfl, by simp [hc₂], by simp [hc₁₃]]

/-- Concrete nonzero element `e₁ - e₃` in `rightCenter R (NonNilpotentLeibnizL1 R)`, disproving
the claim `ζ^right(L₁) = ⟨0⟩` in `main.tex` line 64 over any nontrivial commutative ring `R`. -/
theorem e₁_sub_e₃_mem_rightCenter :
    e₁ R - e₃ R ∈ LeftLeibnizAlgebra.rightCenter R (NonNilpotentLeibnizL1 R) :=
  mem_rightCenter_iff.mpr ⟨by simp, by simp⟩

/-- Over a nontrivial commutative ring `R`, `e₁ - e₃ ≠ 0` in `NonNilpotentLeibnizL1 R`. -/
theorem e₁_sub_e₃_ne_zero [Nontrivial R] : e₁ R - e₃ R ≠ 0 := by
  intro h
  have hc := congrArg c₁ h
  simp at hc

/-- The underlying `R`-submodule of the right center `ζ^right(L₁)` equals the cyclic span
`Submodule.span R {e₁ - e₃}`. -/
theorem rightCenter_toSubmodule_eq_span :
    (LeftLeibnizAlgebra.rightCenter R (NonNilpotentLeibnizL1 R)).toSubmodule =
      Submodule.span R {e₁ R - e₃ R} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LeftLeibnizSubalgebra.mem_toSubmodule, mem_rightCenter_iff] at hx
    rcases hx with ⟨hc₂, hc₁₃⟩
    have hdecomp : x = x.c₁ • (e₁ R - e₃ R) := by
      have hc₃ : x.c₃ = -x.c₁ := eq_neg_of_add_eq_zero_right hc₁₃
      ext <;> simp [hc₂, hc₃]
    rw [hdecomp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, LeftLeibnizSubalgebra.mem_toSubmodule]
    exact e₁_sub_e₃_mem_rightCenter

variable (R) in
/-- Canonical `R`-linear coordinate equivalence `rightCenter R (NonNilpotentLeibnizL1 R) ≃ₗ[R] R`
sending `c₁ • (e₁ - e₃)` to `c₁`. -/
def rightCenterEquiv : LeftLeibnizAlgebra.rightCenter R (NonNilpotentLeibnizL1 R) ≃ₗ[R] R where
  toFun x := x.1.c₁
  invFun r := ⟨⟨r, 0, -r⟩, mem_rightCenter_iff.mpr ⟨rfl, add_neg_cancel r⟩⟩
  left_inv x := Subtype.ext <| by
    rcases mem_rightCenter_iff.mp x.2 with ⟨hc₂, hc₁₃⟩
    have hc₃ : x.1.c₃ = -x.1.c₁ := eq_neg_of_add_eq_zero_right hc₁₃
    ext; exacts [rfl, hc₂.symm, hc₃.symm]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two-sided center `ζ(L₁)` vanishes (`⊥`). -/
@[simp]
theorem center_eq_bot : LeftLeibnizAlgebra.center R (NonNilpotentLeibnizL1 R) = ⊥ := by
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

/-- Every finite term `γₙ(L₁)` of the lower central series with `2 ≤ n` stabilizes at
`Submodule.span R {e₂, e₃}`. -/
theorem lowerCentralSeries_eq_span_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    LeftLeibnizAlgebra.lowerCentralSeries R (NonNilpotentLeibnizL1 R) n =
      Submodule.span R {e₂ R, e₃ R} := by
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
    · rw [leibnizKernel_eq_span, Submodule.span_le]
      have he₂ : e₂ R ∈ Submodule.span R {e₂ R, e₃ R} :=
        Submodule.subset_span (Set.mem_insert _ _)
      have he₃ : e₃ R ∈ Submodule.span R {e₂ R, e₃ R} :=
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      have htop1 : e₁ R ∈ (⊤ : Submodule R (NonNilpotentLeibnizL1 R)) := Submodule.mem_top
      rintro x (rfl | rfl)
      · simpa using LeftLeibnizAlgebra.lie_mem_bracketSubmodule htop1 he₂
      · simpa using LeftLeibnizAlgebra.lie_mem_bracketSubmodule htop1 he₃

/-- Over a nontrivial commutative ring `R`, no finite term of the lower central series of `L₁`
vanishes (`L₁` is non-nilpotent). -/
theorem lowerCentralSeries_ne_bot [Nontrivial R] (n : ℕ) :
    LeftLeibnizAlgebra.lowerCentralSeries R (NonNilpotentLeibnizL1 R) n ≠ ⊥ := by
  have he₃ : e₃ R ∈ LeftLeibnizAlgebra.lowerCentralSeries R (NonNilpotentLeibnizL1 R) n := by
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [Nat.cast_zero, LeftLeibnizAlgebra.lowerCentralSeries_zero]; trivial
      · rw [Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one]; trivial
    · rw [lowerCentralSeries_eq_span_of_two_le hn]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  intro hbot
  rw [hbot, Submodule.mem_bot] at he₃
  exact one_ne_zero (α := R) (congrArg c₃ he₃)

/-- Every ordinal term `ζ_ν(L₁)` of the transfinite upper central series of `L₁` vanishes. -/
@[simp]
theorem upperCentralSeries_eq_bot (ν : Ordinal.{u}) :
    LeftLeibnizAlgebra.upperCentralSeries R (NonNilpotentLeibnizL1 R) ν = ⊥ := by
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

variable (F : Type u) [Field F]

/-- Over a field `F`, the right center `rightCenter F (NonNilpotentLeibnizL1 F)` has dimension
`1`. -/
@[simp]
theorem finrank_rightCenter :
    Module.finrank F (LeftLeibnizAlgebra.rightCenter F (NonNilpotentLeibnizL1 F)) = 1 := by
  rw [LinearEquiv.finrank_eq (rightCenterEquiv F), Module.finrank_self]

end StructuralFieldDimensions

end NonNilpotentLeibnizL1

end Papers.arxiv_2407_14692
