module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.DirectSum.GradedMultilinear
public import PaperLib.Algebra.Superalgebra.CommutationFactor

import Mathlib.Tactic.NormNum

/-!
# BiHom-Associative Color Algebras, Morphisms, and Twisting

Formalization of the core BiHom-associative color algebra definitions, specialization remarks,
morphisms, and twisting constructions from Section 2 of Othmen Ncib and Sergei Silvestrov,
*Kupershmidt operators on 3-BiHom-Poisson color algebras and 3-BiHom-pre-Poisson color algebras
structures* (`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.additiveIntUnitsToZMod2`,
  `Papers.arxiv_2411_01413.additiveIntUnitsToZMod2_apply`,
  `Papers.arxiv_2411_01413.parityAdditiveIntUnits`,
  `Papers.arxiv_2411_01413.parityAdditiveIntUnits_apply`,
  `Papers.arxiv_2411_01413.isSymmetric_parityAdditiveIntUnits`,
  `Papers.arxiv_2411_01413.paritySumIntProd`,
  `Papers.arxiv_2411_01413.paritySumIntProd_apply`,
  `Papers.arxiv_2411_01413.isSymmetric_paritySumIntProd`,
  `Papers.arxiv_2411_01413.symplecticZMod2_apply_sub`.
- `Papers.arxiv_2411_01413.BiHomAssocColorAlg`: possibly non-multiplicative BiHom-associative
  color algebra over a commutative ring `R` and grading group `Γ` with commutation factor `ε`.
- `Papers.arxiv_2411_01413.BiHomAssocColorAlg.associator`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.associator_eq_zero`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.associator_eq_zero_of_decomposition`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.IsMultiplicative`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.IsBiHomCommutative`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.IsHomAssocColor`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.IsAssocColor`.
- `Papers.arxiv_2411_01413.IsBiHomAssocColorHom`,
  `Papers.arxiv_2411_01413.IsBiHomAssocColorHom.comp`,
  `Papers.arxiv_2411_01413.isBiHomAssocColorHom_id`.
- `Papers.arxiv_2411_01413.twistMul`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.ofAssocTwist`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.ofAssocTwist_isMultiplicative`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.ofAssocTwist_isBiHomCommutative`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.twist`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 2, lines 224–264):
  - Standard bicharacter examples (lines 224–234): `ColorAlgebra.CommutationFactor.koszulZMod2`,
    `koszulFinZMod2`, `symplecticZMod2` (with `symplecticZMod2_apply_sub`), `parityInt`,
    `paritySumIntProd`, and `parityAdditiveIntUnits`.
  - `\label{dfn-BiHomasscoloralg}`, `\label{BiHom-ass-color-identity}`:
    `BiHomAssocColorAlg`, `IsMultiplicative`, `associator`, `associator_eq_zero`.
  - `\label{nonmultBiHomasscolalg}`, `\label{bihom-comm-color-ass-alg}`: `IsBiHomAssocColorHom`,
    `IsBiHomCommutative`, `IsHomAssocColor`, `IsAssocColor` (and specialization Remark at
    lines 256–258).
  - `\label{pro-twist-assoc-color}`, `\label{twist-bihom-ass}`: `twistMul`, `ofAssocTwist`,
    `ofAssocTwist_isMultiplicative`, `ofAssocTwist_isBiHomCommutative`, `twist`.

## Formalization notes

None for the declarations in this module (see `Papers/arxiv_2411_01413/README.md`,
`## Formalization Notes`, for Section 2–4 notes).
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_2411_01413

/-! ### 0. Paper-specific standard bicharacter forms (`main.tex` lines 224–234) -/

section BicharacterExamples

/-- The sum-parity commutation factor on `ℤ × ℤ` over a commutative ring `R`, given by
`ε((i₁, i₂), (j₁, j₂)) = (-1) ^ ((i₁ + i₂) * (j₁ + j₂))` (`main.tex` line 231, item 5). -/
def paritySumIntProd (R : Type*) [CommRing R] : ColorAlgebra.CommutationFactor (ℤ × ℤ) R :=
  (ColorAlgebra.CommutationFactor.parityInt R).comapAddMonoidHom
    (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)

/-- Evaluation of `paritySumIntProd R` at `(a, b)`. -/
@[simp, grind =]
theorem paritySumIntProd_apply {R : Type*} [CommRing R] (a b : ℤ × ℤ) :
    paritySumIntProd R a b = (-1 : Rˣ) ^ ((a.1 + a.2) * (b.1 + b.2)) := by
  rw [paritySumIntProd, ColorAlgebra.CommutationFactor.comapAddMonoidHom_apply,
    ColorAlgebra.CommutationFactor.parityInt_apply]
  rfl

/-- The sum-parity commutation factor `paritySumIntProd R` is symmetric. -/
theorem isSymmetric_paritySumIntProd (R : Type*) [CommRing R] :
    (paritySumIntProd R).IsSymmetric := by
  intro a b
  rw [paritySumIntProd_apply, paritySumIntProd_apply, mul_comm]

/-- Equivalence of `ColorAlgebra.CommutationFactor.symplecticZMod2 R` with the subtraction formula
`(-1) ^ (i₁ j₂ - i₂ j₁)` from `main.tex` line 229, item 3 (since `-x = x` in `ZMod 2`). -/
theorem symplecticZMod2_apply_sub {R : Type*} [CommRing R] (a b : ZMod 2 × ZMod 2) :
    ColorAlgebra.CommutationFactor.symplecticZMod2 R a b =
      (-1 : Rˣ) ^ (a.1 * b.2 - a.2 * b.1).val := by
  rw [ColorAlgebra.CommutationFactor.symplecticZMod2_apply]
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> rfl

/-- The group homomorphism `Additive ℤˣ →+ ZMod 2` identifying `{-1, +1}` with `ZMod 2`. -/
def additiveIntUnitsToZMod2 : Additive ℤˣ →+ ZMod 2 where
  toFun a := if Additive.toMul a = 1 then 0 else 1
  map_zero' := by simp
  map_add' a b := by
    rcases Int.units_eq_one_or (Additive.toMul a) with ha | ha <;>
      rcases Int.units_eq_one_or (Additive.toMul b) with hb | hb <;>
      simp only [toMul_add, ha, hb] <;>
      decide

/-- Evaluation of `additiveIntUnitsToZMod2` on an element `a : Additive ℤˣ`. -/
@[simp]
theorem additiveIntUnitsToZMod2_apply (a : Additive ℤˣ) :
    additiveIntUnitsToZMod2 a = if Additive.toMul a = 1 then 0 else 1 := rfl

/-- The parity commutation factor on `Additive ℤˣ` (modeling the multiplicative sign group
`{-1, +1}` written additively) over a commutative ring `R`. -/
def parityAdditiveIntUnits (R : Type*) [CommRing R] :
    ColorAlgebra.CommutationFactor (Additive ℤˣ) R :=
  (ColorAlgebra.CommutationFactor.koszulZMod2 R).comapAddMonoidHom additiveIntUnitsToZMod2

/-- Evaluation of `parityAdditiveIntUnits R` at `(a, b)`. -/
@[simp, grind =]
theorem parityAdditiveIntUnits_apply {R : Type*} [CommRing R] (a b : Additive ℤˣ) :
    parityAdditiveIntUnits R a b =
      (-1 : Rˣ) ^ (((((Additive.toMul a : ℤˣ) : ℤ) - 1) *
        (((Additive.toMul b : ℤˣ) : ℤ) - 1)) / 4) := by
  rw [parityAdditiveIntUnits, ColorAlgebra.CommutationFactor.comapAddMonoidHom_apply,
    ColorAlgebra.CommutationFactor.koszulZMod2_apply,
    additiveIntUnitsToZMod2_apply, additiveIntUnitsToZMod2_apply]
  rcases Int.units_eq_one_or (Additive.toMul a) with ha | ha <;>
    rcases Int.units_eq_one_or (Additive.toMul b) with hb | hb <;>
    simp [ha, hb, ZMod.val_one]

/-- The parity commutation factor on `Additive ℤˣ` is symmetric. -/
theorem isSymmetric_parityAdditiveIntUnits (R : Type*) [CommRing R] :
    (parityAdditiveIntUnits R).IsSymmetric := by
  intro a b
  rw [parityAdditiveIntUnits_apply, parityAdditiveIntUnits_apply]
  congr 2
  ring

end BicharacterExamples

/-! ### 1. BiHom-associative color algebras and basic API -/

/-- A (possibly non-multiplicative) BiHom-associative color algebra over a commutative ring `R`,
graded by an additive abelian group `Γ` with commutation factor `ε`. -/
structure BiHomAssocColorAlg (R Γ g : Type*) [CommRing R] [AddCommGroup Γ]
    [AddCommGroup g] [Module R g] (𝒢 : Γ → Submodule R g)
    (ε : ColorAlgebra.CommutationFactor Γ R) where
  /-- The underlying `R`-bilinear multiplication `μ : g →ₗ[R] g →ₗ[R] g`. -/
  mul : g →ₗ[R] g →ₗ[R] g
  /-- The first twisting `R`-linear endomorphism `α : g →ₗ[R] g`. -/
  alpha : g →ₗ[R] g
  /-- The second twisting `R`-linear endomorphism `β : g →ₗ[R] g`. -/
  beta : g →ₗ[R] g
  /-- Degree-zero homogeneity of the multiplication `mul`. -/
  mul_even : ColorAlgebra.IsEvenBilinear 𝒢 𝒢 𝒢 mul
  /-- Degree-zero homogeneity of the first twisting map `alpha`. -/
  alpha_even : ColorAlgebra.IsEvenLinear 𝒢 𝒢 alpha
  /-- Degree-zero homogeneity of the second twisting map `beta`. -/
  beta_even : ColorAlgebra.IsEvenLinear 𝒢 𝒢 beta
  /-- Commutativity of the twisting maps: `α(β(x)) = β(α(x))`. -/
  alpha_beta_comm : ∀ x : g, alpha (beta x) = beta (alpha x)
  /-- BiHom-associativity on homogeneous elements: `μ(α(x), μ(y, z)) = μ(μ(x, y), β(z))`. -/
  bihom_assoc : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → mul (alpha x) (mul y z) = mul (mul x y) (beta z)

namespace BiHomAssocColorAlg

section Basic

variable {R Γ g : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup g] [Module R g]
  {𝒢 : Γ → Submodule R g} {ε : ColorAlgebra.CommutationFactor Γ R}

/-- Two BiHom-associative color algebras are equal iff their operations and twisting maps agree. -/
@[ext]
theorem ext {A₁ A₂ : BiHomAssocColorAlg R Γ g 𝒢 ε}
    (hmul : A₁.mul = A₂.mul) (hα : A₁.alpha = A₂.alpha) (hβ : A₁.beta = A₂.beta) : A₁ = A₂ := by
  cases A₁; cases A₂; cases hmul; cases hα; cases hβ; rfl

/-- Composition form of `alpha_beta_comm`: `A.alpha.comp A.beta = A.beta.comp A.alpha`. -/
theorem alpha_comp_beta (A : BiHomAssocColorAlg R Γ g 𝒢 ε) :
    A.alpha.comp A.beta = A.beta.comp A.alpha := LinearMap.ext A.alpha_beta_comm

/-- The BiHom-associator `ass_{α,β}(x, y, z) = μ(α(x), μ(y, z)) - μ(μ(x, y), β(z))`. -/
def associator (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (x y z : g) : g :=
  A.mul (A.alpha x) (A.mul y z) - A.mul (A.mul x y) (A.beta z)

/-- Definitional unfolding of `BiHomAssocColorAlg.associator`. -/
theorem associator_def (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (x y z : g) :
    A.associator x y z = A.mul (A.alpha x) (A.mul y z) - A.mul (A.mul x y) (A.beta z) := rfl

/-- The BiHom-associator vanishes on all homogeneous triples `x ∈ 𝒢 a`, `y ∈ 𝒢 b`, `z ∈ 𝒢 c`. -/
theorem associator_eq_zero (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.associator x y z = 0 := sub_eq_zero.mpr (A.bihom_assoc hx hy hz)

/-- `A` is multiplicative iff both `alpha` and `beta` preserve `mul` on homogeneous elements. -/
def IsMultiplicative (A : BiHomAssocColorAlg R Γ g 𝒢 ε) : Prop :=
  (∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (A.alpha x) (A.alpha y) = A.alpha (A.mul x y)) ∧
    (∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (A.beta x) (A.beta y) = A.beta (A.mul x y))

/-- Definitional unfolding of `BiHomAssocColorAlg.IsMultiplicative`. -/
theorem isMultiplicative_def (A : BiHomAssocColorAlg R Γ g 𝒢 ε) :
    A.IsMultiplicative =
      ((∀ ⦃a b : Γ⦄ ⦃x y : g⦄,
          x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (A.alpha x) (A.alpha y) = A.alpha (A.mul x y)) ∧
        (∀ ⦃a b : Γ⦄ ⦃x y : g⦄,
          x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (A.beta x) (A.beta y) = A.beta (A.mul x y))) := rfl

/-- Characterization of `BiHomAssocColorAlg.IsMultiplicative` with explicit quantifiers. -/
@[simp, grind =]
theorem isMultiplicative_iff {A : BiHomAssocColorAlg R Γ g 𝒢 ε} :
    A.IsMultiplicative ↔
      (∀ (a b : Γ) (x y : g),
          x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (A.alpha x) (A.alpha y) = A.alpha (A.mul x y)) ∧
        (∀ (a b : Γ) (x y : g),
          x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (A.beta x) (A.beta y) = A.beta (A.mul x y)) :=
  ⟨fun ⟨hα, hβ⟩ ↦ ⟨fun _ _ _ _ hx hy ↦ hα hx hy, fun _ _ _ _ hx hy ↦ hβ hx hy⟩,
    fun ⟨hα, hβ⟩ ↦ ⟨fun _ _ _ _ hx hy ↦ hα _ _ _ _ hx hy, fun _ _ _ _ hx hy ↦ hβ _ _ _ _ hx hy⟩⟩

/-- Multiplicativity of `A.alpha` on homogeneous elements. -/
theorem IsMultiplicative.mul_alpha {A : BiHomAssocColorAlg R Γ g 𝒢 ε} (hA : A.IsMultiplicative)
    {a b : Γ} {x y : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) :
    A.mul (A.alpha x) (A.alpha y) = A.alpha (A.mul x y) := hA.1 hx hy

/-- Multiplicativity of `A.beta` on homogeneous elements. -/
theorem IsMultiplicative.mul_beta {A : BiHomAssocColorAlg R Γ g 𝒢 ε} (hA : A.IsMultiplicative)
    {a b : Γ} {x y : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) :
    A.mul (A.beta x) (A.beta y) = A.beta (A.mul x y) := hA.2 hx hy

/-- `A` is BiHom-commutative iff `μ(β(x), α(y)) = ε(a, b) • μ(β(y), α(x))` on homogeneous args. -/
def IsBiHomCommutative (A : BiHomAssocColorAlg R Γ g 𝒢 ε) : Prop :=
  ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
    A.mul (A.beta x) (A.alpha y) = ε a b • A.mul (A.beta y) (A.alpha x)

/-- Definitional unfolding of `BiHomAssocColorAlg.IsBiHomCommutative`. -/
theorem isBiHomCommutative_def (A : BiHomAssocColorAlg R Γ g 𝒢 ε) :
    A.IsBiHomCommutative =
      (∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
        A.mul (A.beta x) (A.alpha y) = ε a b • A.mul (A.beta y) (A.alpha x)) := rfl

/-- Characterization of `BiHomAssocColorAlg.IsBiHomCommutative` with explicit quantifiers. -/
@[simp, grind =]
theorem isBiHomCommutative_iff {A : BiHomAssocColorAlg R Γ g 𝒢 ε} :
    A.IsBiHomCommutative ↔
      ∀ (a b : Γ) (x y : g), x ∈ 𝒢 a → y ∈ 𝒢 b →
        A.mul (A.beta x) (A.alpha y) = ε a b • A.mul (A.beta y) (A.alpha x) :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

/-- Apply BiHom-commutativity on homogeneous elements `x ∈ 𝒢 a` and `y ∈ 𝒢 b`. -/
theorem IsBiHomCommutative.mul_beta_alpha {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    (hA : A.IsBiHomCommutative) {a b : Γ} {x y : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) :
    A.mul (A.beta x) (A.alpha y) = ε a b • A.mul (A.beta y) (A.alpha x) := hA hx hy

/-- Reduction to Hom-associative color algebras (`α = β`). -/
def IsHomAssocColor (A : BiHomAssocColorAlg R Γ g 𝒢 ε) : Prop :=
  A.alpha = A.beta

/-- Definitional unfolding of `BiHomAssocColorAlg.IsHomAssocColor`. -/
theorem isHomAssocColor_def (A : BiHomAssocColorAlg R Γ g 𝒢 ε) :
    A.IsHomAssocColor = (A.alpha = A.beta) := rfl

/-- Characterization of `BiHomAssocColorAlg.IsHomAssocColor`. -/
@[simp, grind =]
theorem isHomAssocColor_iff {A : BiHomAssocColorAlg R Γ g 𝒢 ε} :
    A.IsHomAssocColor ↔ A.alpha = A.beta := Iff.rfl

/-- When `α = β`, BiHom-associativity reduces to Hom-associativity
`μ(α(x), μ(y, z)) = μ(μ(x, y), α(z))`. -/
theorem IsHomAssocColor.hom_assoc {A : BiHomAssocColorAlg R Γ g 𝒢 ε} (hA : A.IsHomAssocColor)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.mul (A.alpha x) (A.mul y z) = A.mul (A.mul x y) (A.alpha z) := by
  have heq : A.alpha = A.beta := hA
  simpa only [← heq] using A.bihom_assoc hx hy hz

/-- When `α = β` and `α` is multiplicative on homogeneous arguments, `A` is multiplicative. -/
theorem IsHomAssocColor.isMultiplicative_of_mul_alpha {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    (hA : A.IsHomAssocColor)
    (hα : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (A.alpha x) (A.alpha y) = A.alpha (A.mul x y)) :
    A.IsMultiplicative := by
  have heq : A.alpha = A.beta := hA
  exact ⟨hα, fun _ _ _ _ hx hy ↦ by rw [← heq]; exact hα hx hy⟩

/-- Untwisted associative color algebra condition: `α = id` and `β = id`. -/
def IsAssocColor (A : BiHomAssocColorAlg R Γ g 𝒢 ε) : Prop :=
  A.alpha = LinearMap.id ∧ A.beta = LinearMap.id

/-- Definitional unfolding of `BiHomAssocColorAlg.IsAssocColor`. -/
theorem isAssocColor_def (A : BiHomAssocColorAlg R Γ g 𝒢 ε) :
    A.IsAssocColor = (A.alpha = LinearMap.id ∧ A.beta = LinearMap.id) := rfl

/-- Characterization of `BiHomAssocColorAlg.IsAssocColor`. -/
@[simp, grind =]
theorem isAssocColor_iff {A : BiHomAssocColorAlg R Γ g 𝒢 ε} :
    A.IsAssocColor ↔ A.alpha = LinearMap.id ∧ A.beta = LinearMap.id := Iff.rfl

/-- Every untwisted associative color algebra (`α = id`, `β = id`) is Hom-associative. -/
theorem IsAssocColor.isHomAssocColor {A : BiHomAssocColorAlg R Γ g 𝒢 ε} (hA : A.IsAssocColor) :
    A.IsHomAssocColor := hA.1.trans hA.2.symm

/-- Every untwisted associative color algebra (`α = id`, `β = id`) is multiplicative. -/
theorem IsAssocColor.isMultiplicative {A : BiHomAssocColorAlg R Γ g 𝒢 ε} (hA : A.IsAssocColor) :
    A.IsMultiplicative := by
  rcases hA with ⟨hα, hβ⟩
  refine ⟨fun _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ ↦ ?_⟩ <;> simp [hα, hβ]

/-- An untwisted associative color algebra satisfies ordinary associativity
`μ(x, μ(y, z)) = μ(μ(x, y), z)`. -/
theorem IsAssocColor.mul_assoc {A : BiHomAssocColorAlg R Γ g 𝒢 ε} (hA : A.IsAssocColor)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.mul x (A.mul y z) = A.mul (A.mul x y) z := by
  have hα : A.alpha = LinearMap.id := hA.1
  have hβ : A.beta = LinearMap.id := hA.2
  simpa only [hα, hβ, LinearMap.id_apply] using A.bihom_assoc hx hy hz

/-- On an internally decomposed graded module, the BiHom-associator vanishes on all triples. -/
@[simp, grind =]
theorem associator_eq_zero_of_decomposition [DecidableEq Γ] [DirectSum.Decomposition 𝒢]
    (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (x y z : g) : A.associator x y z = 0 := by
  rw [associator_def, sub_eq_zero]
  induction x using DirectSum.Decomposition.inductionOn 𝒢 with
  | zero => simp
  | @homogeneous a m =>
    induction y using DirectSum.Decomposition.inductionOn 𝒢 with
    | zero => simp
    | @homogeneous b n =>
      induction z using DirectSum.Decomposition.inductionOn 𝒢 with
      | zero => simp
      | @homogeneous c p => exact A.bihom_assoc m.2 n.2 p.2
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

end Basic

end BiHomAssocColorAlg

/-! ### 2. Morphisms of BiHom-associative color algebras -/

section Hom

variable {R Γ g₁ g₂ g₃ : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g₁] [Module R g₁] [AddCommGroup g₂] [Module R g₂]
  [AddCommGroup g₃] [Module R g₃]
  {𝒢₁ : Γ → Submodule R g₁} {𝒢₂ : Γ → Submodule R g₂} {𝒢₃ : Γ → Submodule R g₃}
  {ε : ColorAlgebra.CommutationFactor Γ R}

/-- A morphism of BiHom-associative color algebras is an even linear map intertwining `alpha`,
`beta`, and `mul` on homogeneous elements. -/
def IsBiHomAssocColorHom (A₁ : BiHomAssocColorAlg R Γ g₁ 𝒢₁ ε)
    (A₂ : BiHomAssocColorAlg R Γ g₂ 𝒢₂ ε) (f : g₁ →ₗ[R] g₂) : Prop :=
  ColorAlgebra.IsEvenLinear 𝒢₁ 𝒢₂ f ∧ A₂.alpha.comp f = f.comp A₁.alpha ∧
    A₂.beta.comp f = f.comp A₁.beta ∧
    ∀ ⦃a b : Γ⦄ ⦃x y : g₁⦄, x ∈ 𝒢₁ a → y ∈ 𝒢₁ b → f (A₁.mul x y) = A₂.mul (f x) (f y)

/-- Definitional unfolding of `IsBiHomAssocColorHom`. -/
theorem isBiHomAssocColorHom_def (A₁ : BiHomAssocColorAlg R Γ g₁ 𝒢₁ ε)
    (A₂ : BiHomAssocColorAlg R Γ g₂ 𝒢₂ ε) (f : g₁ →ₗ[R] g₂) :
    IsBiHomAssocColorHom A₁ A₂ f =
      (ColorAlgebra.IsEvenLinear 𝒢₁ 𝒢₂ f ∧ A₂.alpha.comp f = f.comp A₁.alpha ∧
        A₂.beta.comp f = f.comp A₁.beta ∧
        ∀ ⦃a b : Γ⦄ ⦃x y : g₁⦄, x ∈ 𝒢₁ a → y ∈ 𝒢₁ b → f (A₁.mul x y) = A₂.mul (f x) (f y)) := rfl

section HomAPI

variable {A₁ : BiHomAssocColorAlg R Γ g₁ 𝒢₁ ε} {A₂ : BiHomAssocColorAlg R Γ g₂ 𝒢₂ ε}
  {f : g₁ →ₗ[R] g₂}

/-- Characterization of `IsBiHomAssocColorHom` with explicit quantifiers. -/
@[simp, grind =]
theorem isBiHomAssocColorHom_iff :
    IsBiHomAssocColorHom A₁ A₂ f ↔
      ColorAlgebra.IsEvenLinear 𝒢₁ 𝒢₂ f ∧ A₂.alpha.comp f = f.comp A₁.alpha ∧
        A₂.beta.comp f = f.comp A₁.beta ∧
        ∀ (a b : Γ) (x y : g₁), x ∈ 𝒢₁ a → y ∈ 𝒢₁ b → f (A₁.mul x y) = A₂.mul (f x) (f y) :=
  ⟨fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun _ _ _ _ hx hy ↦ hm hx hy⟩,
    fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun _ _ _ _ hx hy ↦ hm _ _ _ _ hx hy⟩⟩

/-- Evenness of a BiHom-associative color algebra morphism. -/
theorem IsBiHomAssocColorHom.even (hf : IsBiHomAssocColorHom A₁ A₂ f) :
    ColorAlgebra.IsEvenLinear 𝒢₁ 𝒢₂ f := hf.1

/-- Pointwise intertwining of `alpha` by a BiHom-associative color algebra morphism. -/
theorem IsBiHomAssocColorHom.map_alpha (hf : IsBiHomAssocColorHom A₁ A₂ f) (x : g₁) :
    f (A₁.alpha x) = A₂.alpha (f x) := (LinearMap.congr_fun hf.2.1 x).symm

/-- Pointwise intertwining of `beta` by a BiHom-associative color algebra morphism. -/
theorem IsBiHomAssocColorHom.map_beta (hf : IsBiHomAssocColorHom A₁ A₂ f) (x : g₁) :
    f (A₁.beta x) = A₂.beta (f x) := (LinearMap.congr_fun hf.2.2.1 x).symm

/-- Multiplicativity of a BiHom-associative color algebra morphism on homogeneous elements. -/
theorem IsBiHomAssocColorHom.map_mul (hf : IsBiHomAssocColorHom A₁ A₂ f)
    {a b : Γ} {x y : g₁} (hx : x ∈ 𝒢₁ a) (hy : y ∈ 𝒢₁ b) :
    f (A₁.mul x y) = A₂.mul (f x) (f y) := hf.2.2.2 hx hy

/-- The composition of two BiHom-associative color algebra morphisms is a morphism. -/
theorem IsBiHomAssocColorHom.comp {A₃ : BiHomAssocColorAlg R Γ g₃ 𝒢₃ ε} {g : g₂ →ₗ[R] g₃}
    (hg : IsBiHomAssocColorHom A₂ A₃ g) (hf : IsBiHomAssocColorHom A₁ A₂ f) :
    IsBiHomAssocColorHom A₁ A₃ (g.comp f) := by
  refine ⟨hg.even.comp hf.even, ?_, ?_, fun a b x y hx hy ↦ ?_⟩
  · ext x; simp only [LinearMap.comp_apply, hf.map_alpha, hg.map_alpha]
  · ext x; simp only [LinearMap.comp_apply, hf.map_beta, hg.map_beta]
  · simp only [LinearMap.comp_apply, hf.map_mul hx hy,
      hg.map_mul (hf.even.map_mem hx) (hf.even.map_mem hy)]

end HomAPI

/-- The identity linear map is a morphism of BiHom-associative color algebras. -/
theorem isBiHomAssocColorHom_id (A : BiHomAssocColorAlg R Γ g₁ 𝒢₁ ε) :
    IsBiHomAssocColorHom A A LinearMap.id :=
  ⟨ColorAlgebra.isEvenLinear_id 𝒢₁, rfl, rfl, fun _ _ _ _ _ _ ↦ rfl⟩

end Hom

/-! ### 3. Twisting construction from associative color algebras -/

section Twist

variable {R Γ g : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup g] [Module R g]

/-- The twisted bilinear multiplication `μ_{α,β}(x, y) = μ(α(x), β(y))`. -/
def twistMul (μ : g →ₗ[R] g →ₗ[R] g) (α β : g →ₗ[R] g) : g →ₗ[R] g →ₗ[R] g :=
  (μ.comp α).compl₂ β

/-- Definitional unfolding of `twistMul`. -/
theorem twistMul_def (μ : g →ₗ[R] g →ₗ[R] g) (α β : g →ₗ[R] g) :
    twistMul μ α β = (μ.comp α).compl₂ β := rfl

/-- Pointwise evaluation of `twistMul μ α β` at `(x, y)`. -/
@[simp, grind =]
theorem twistMul_apply (μ : g →ₗ[R] g →ₗ[R] g) (α β : g →ₗ[R] g) (x y : g) :
    twistMul μ α β x y = μ (α x) (β y) := rfl

/-- Twisting an even bilinear map by two even linear endomorphisms preserves evenness. -/
theorem twistMul_isEvenBilinear {𝒢 : Γ → Submodule R g} {μ : g →ₗ[R] g →ₗ[R] g}
    {α β : g →ₗ[R] g} (hμ : ColorAlgebra.IsEvenBilinear 𝒢 𝒢 𝒢 μ)
    (hα : ColorAlgebra.IsEvenLinear 𝒢 𝒢 α) (hβ : ColorAlgebra.IsEvenLinear 𝒢 𝒢 β) :
    ColorAlgebra.IsEvenBilinear 𝒢 𝒢 𝒢 (twistMul μ α β) :=
  fun _ _ _ _ hx hy ↦ hμ.map_mem (hα.map_mem hx) (hβ.map_mem hy)

section OfAssocTwist

variable {𝒢 : Γ → Submodule R g} (ε : ColorAlgebra.CommutationFactor Γ R)
  (μ : g →ₗ[R] g →ₗ[R] g) (α β : g →ₗ[R] g) (hμ : ColorAlgebra.IsEvenBilinear 𝒢 𝒢 𝒢 μ)
  (hassoc : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → μ x (μ y z) = μ (μ x y) z)
  (hα : ColorAlgebra.IsEvenLinear 𝒢 𝒢 α) (hβ : ColorAlgebra.IsEvenLinear 𝒢 𝒢 β)
  (hcomm : ∀ x : g, α (β x) = β (α x))
  (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → μ (α x) (α y) = α (μ x y))
  (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → μ (β x) (β y) = β (μ x y))

/-- Twisting an associative color multiplication `μ` by commuting even endomorphisms `α, β`. -/
def BiHomAssocColorAlg.ofAssocTwist : BiHomAssocColorAlg R Γ g 𝒢 ε where
  mul := twistMul μ α β
  alpha := α
  beta := β
  mul_even := twistMul_isEvenBilinear hμ hα hβ
  alpha_even := hα
  beta_even := hβ
  alpha_beta_comm := hcomm
  bihom_assoc := fun _ _ _ x y z hx hy hz ↦ by
    change μ (α (α x)) (β (μ (α y) (β z))) = μ (α (μ (α x) (β y))) (β (β z))
    rw [← hβ_mul (hα.map_mem hy) (hβ.map_mem hz), ← hcomm y,
      hassoc (hα.map_mem (hα.map_mem hx)) (hα.map_mem (hβ.map_mem hy)) (hβ.map_mem (hβ.map_mem hz)),
      hα_mul (hα.map_mem hx) (hβ.map_mem hy)]

/-- Multiplication of `BiHomAssocColorAlg.ofAssocTwist`. -/
@[simp]
theorem BiHomAssocColorAlg.ofAssocTwist_mul :
    (BiHomAssocColorAlg.ofAssocTwist ε μ α β hμ hassoc hα hβ hcomm hα_mul hβ_mul).mul =
      twistMul μ α β := rfl

/-- First twisting map of `BiHomAssocColorAlg.ofAssocTwist`. -/
@[simp]
theorem BiHomAssocColorAlg.ofAssocTwist_alpha :
    (BiHomAssocColorAlg.ofAssocTwist ε μ α β hμ hassoc hα hβ hcomm hα_mul hβ_mul).alpha = α := rfl

/-- Second twisting map of `BiHomAssocColorAlg.ofAssocTwist`. -/
@[simp]
theorem BiHomAssocColorAlg.ofAssocTwist_beta :
    (BiHomAssocColorAlg.ofAssocTwist ε μ α β hμ hassoc hα hβ hcomm hα_mul hβ_mul).beta = β := rfl

/-- `BiHomAssocColorAlg.ofAssocTwist` is always multiplicative. -/
theorem BiHomAssocColorAlg.ofAssocTwist_isMultiplicative :
    (BiHomAssocColorAlg.ofAssocTwist ε μ α β
      hμ hassoc hα hβ hcomm hα_mul hβ_mul).IsMultiplicative := by
  refine ⟨fun _ _ x y hx hy ↦ ?_, fun _ _ x y hx hy ↦ ?_⟩
  · change μ (α (α x)) (β (α y)) = α (μ (α x) (β y))
    rw [← hcomm y, hα_mul (hα.map_mem hx) (hβ.map_mem hy)]
  · change μ (α (β x)) (β (β y)) = β (μ (α x) (β y))
    rw [hcomm x, hβ_mul (hα.map_mem hx) (hβ.map_mem hy)]

/-- If `μ` is `ε`-commutative on homogeneous elements, `ofAssocTwist` is BiHom-commutative. -/
theorem BiHomAssocColorAlg.ofAssocTwist_isBiHomCommutative
    (hεcomm : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → μ x y = ε a b • μ y x) :
    (BiHomAssocColorAlg.ofAssocTwist ε μ α β
      hμ hassoc hα hβ hcomm hα_mul hβ_mul).IsBiHomCommutative := by
  intro a b x y hx hy
  change μ (α (β x)) (β (α y)) = ε a b • μ (α (β y)) (β (α x))
  rw [hεcomm (hα.map_mem (hβ.map_mem hx)) (hβ.map_mem (hα.map_mem hy)), hcomm x, hcomm y]

end OfAssocTwist

/-- Twisting an untwisted associative color algebra `A` along commuting even endomorphisms. -/
def BiHomAssocColorAlg.twist {𝒢 : Γ → Submodule R g} {ε : ColorAlgebra.CommutationFactor Γ R}
    (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (hA : A.IsAssocColor) (α β : g →ₗ[R] g)
    (hα : ColorAlgebra.IsEvenLinear 𝒢 𝒢 α) (hβ : ColorAlgebra.IsEvenLinear 𝒢 𝒢 β)
    (hcomm : ∀ x : g, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (α x) (α y) = α (A.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (β x) (β y) = β (A.mul x y)) :
    BiHomAssocColorAlg R Γ g 𝒢 ε :=
  BiHomAssocColorAlg.ofAssocTwist ε A.mul α β A.mul_even
    (fun _ _ _ _ _ _ hx hy hz ↦ hA.mul_assoc hx hy hz)
    hα hβ hcomm hα_mul hβ_mul

/-- Multiplication of `BiHomAssocColorAlg.twist`. -/
@[simp]
theorem BiHomAssocColorAlg.twist_mul {𝒢 : Γ → Submodule R g}
    {ε : ColorAlgebra.CommutationFactor Γ R} (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hA : A.IsAssocColor) (α β : g →ₗ[R] g)
    (hα : ColorAlgebra.IsEvenLinear 𝒢 𝒢 α) (hβ : ColorAlgebra.IsEvenLinear 𝒢 𝒢 β)
    (hcomm : ∀ x : g, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (α x) (α y) = α (A.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (β x) (β y) = β (A.mul x y)) :
    (A.twist hA α β hα hβ hcomm hα_mul hβ_mul).mul = twistMul A.mul α β := rfl

/-- First twisting map of `BiHomAssocColorAlg.twist`. -/
@[simp]
theorem BiHomAssocColorAlg.twist_alpha {𝒢 : Γ → Submodule R g}
    {ε : ColorAlgebra.CommutationFactor Γ R} (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hA : A.IsAssocColor) (α β : g →ₗ[R] g)
    (hα : ColorAlgebra.IsEvenLinear 𝒢 𝒢 α) (hβ : ColorAlgebra.IsEvenLinear 𝒢 𝒢 β)
    (hcomm : ∀ x : g, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (α x) (α y) = α (A.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (β x) (β y) = β (A.mul x y)) :
    (A.twist hA α β hα hβ hcomm hα_mul hβ_mul).alpha = α := rfl

/-- Second twisting map of `BiHomAssocColorAlg.twist`. -/
@[simp]
theorem BiHomAssocColorAlg.twist_beta {𝒢 : Γ → Submodule R g}
    {ε : ColorAlgebra.CommutationFactor Γ R} (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hA : A.IsAssocColor) (α β : g →ₗ[R] g)
    (hα : ColorAlgebra.IsEvenLinear 𝒢 𝒢 α) (hβ : ColorAlgebra.IsEvenLinear 𝒢 𝒢 β)
    (hcomm : ∀ x : g, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (α x) (α y) = α (A.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → A.mul (β x) (β y) = β (A.mul x y)) :
    (A.twist hA α β hα hβ hcomm hα_mul hβ_mul).beta = β := rfl

end Twist

end Papers.arxiv_2411_01413
