module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal, "A convenient
   category to study asymptotic primes and related questions", arXiv:2401.02751,
   https://arxiv.org/abs/2401.02751, DOI: https://doi.org/10.1016/j.jpaa.2025.108071. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Core Definitions for Standard Graded Rings and the Category `𝔄(ℛ)`

This module defines the fundamental graded algebraic objects for Tony J. Puthenpurakal's paper
*A convenient category to study asymptotic primes and related questions* (`arXiv:2401.02751`),
together with their unfolding and membership API lemmas.

## Main declarations

- `IsStandardGraded`: standard `ℕ`-graded `A`-algebras generated in degree `1` by a finitely
  generated `A`-module `ℛ 1` with `ℛ 0 ≃+* A`.
- `IsGradedMod`: internally `ℤ`-graded `R`-modules over an `ℕ`-graded `A`-algebra `ℛ`.
- `IsGradedHom`, `IsGradedEquiv`, `IsHomogeneousSubmodule`: degree-`0` graded linear maps, graded
  equivalences, and homogeneous submodules.
- `submoduleGrade`, `quotientGrade`, `prodGrade`: induced `ℤ`-gradings on submodules, quotients,
  and direct products.
- `InGMod`, `InCatA1`, `InCatA2`, `InCatA`, `InLModF`: the categories `gmod(ℛ) = 𝔄(ℛ)(0)`,
  `𝔄(ℛ)(1)`, `𝔄(ℛ)(2) = 𝔄(ℛ)`, and `^*Mod_f(ℛ)`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{cat}`, lines 146–158): `IsStandardGraded`, `InGMod`, `InCatA1`, `InCatA2`,
    `InCatA`.
  - Section 4 (lines 427–428): `InLModF`.
-/

public section

namespace Papers.arxiv_2401_02751

open DirectSum

universe u

section StandardGraded

/-- An internally `ℕ`-graded commutative `A`-algebra `R = ⨁_{n ≥ 0} ℛ n` is *standard graded* if
`ℛ 0` coincides with the image of `A`, `algebraMap A R` is injective (identifying `ℛ 0 ≃+* A`),
`R` is generated as an `A`-algebra by `ℛ 1`, and `ℛ 1` is a finitely generated `A`-module. -/
class IsStandardGraded (A : Type u) {R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] : Prop where
  grade_zero_le : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra A R)
  injective_algebraMap : Function.Injective (algebraMap A R)
  adjoin_grade_one : Algebra.adjoin A (ℛ 1 : Set R) = ⊤
  finite_grade_one : Module.Finite A (ℛ 1)

/-- Definitional unfolding of `IsStandardGraded`. -/
theorem isStandardGraded_def {A : Type u} {R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] :
    IsStandardGraded A ℛ ↔
      (∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra A R)) ∧
        Function.Injective (algebraMap A R) ∧
        Algebra.adjoin A (ℛ 1 : Set R) = ⊤ ∧
        Module.Finite A (ℛ 1) :=
  ⟨fun h ↦ ⟨h.grade_zero_le, h.injective_algebraMap, h.adjoin_grade_one, h.finite_grade_one⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Characterization of `IsStandardGraded`. -/
theorem isStandardGraded_iff {A : Type u} {R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] :
    IsStandardGraded A ℛ ↔
      (∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra A R)) ∧
        Function.Injective (algebraMap A R) ∧
        Algebra.adjoin A (ℛ 1 : Set R) = ⊤ ∧
        Module.Finite A (ℛ 1) :=
  isStandardGraded_def ℛ

end StandardGraded

section GradedModules

/-- Scoped additive action of `ℕ` on `ℤ` via coercion. -/
scoped instance instVAddNatInt : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

/-- Evaluation of `n +ᵥ z` for `n : ℕ` and `z : ℤ`. -/
@[scoped simp]
theorem nat_vadd_int (n : ℕ) (z : ℤ) : n +ᵥ z = (n : ℤ) + z :=
  rfl

/-- An internally `ℤ`-graded `R`-module `X = ⨁_{n ∈ ℤ} 𝒳 n` over an `ℕ`-graded `A`-algebra
`ℛ` consists of an internal direct sum decomposition of `X` into `A`-submodules `𝒳 n` such that
`ℛ m • 𝒳 n ⊆ 𝒳 (m + n)`. -/
class IsGradedMod {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [AddCommGroup X] [Module R X]
    [Module A X] [IsScalarTower A R X] (𝒳 : ℤ → Submodule A X) : Prop where
  isInternal : DirectSum.IsInternal 𝒳
  graded_smul : SetLike.GradedSMul ℛ 𝒳

/-- Extract the internal direct sum decomposition of a `ℤ`-graded module. -/
@[instance_reducible]
noncomputable def IsGradedMod.decomposition {A R X : Type u} [CommRing A] [CommRing R]
    [Algebra A R] {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (h : IsGradedMod ℛ 𝒳) :
    DirectSum.Decomposition 𝒳 :=
  h.isInternal.chooseDecomposition

/-- Definitional unfolding of `IsGradedMod`. -/
theorem isGradedMod_def {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [AddCommGroup X] [Module R X]
    [Module A X] [IsScalarTower A R X] (𝒳 : ℤ → Submodule A X) :
    IsGradedMod ℛ 𝒳 ↔ DirectSum.IsInternal 𝒳 ∧ SetLike.GradedSMul ℛ 𝒳 :=
  ⟨fun h ↦ ⟨h.isInternal, h.graded_smul⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Characterization of `IsGradedMod`. -/
theorem isGradedMod_iff {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [AddCommGroup X] [Module R X]
    [Module A X] [IsScalarTower A R X] (𝒳 : ℤ → Submodule A X) :
    IsGradedMod ℛ 𝒳 ↔ DirectSum.IsInternal 𝒳 ∧ SetLike.GradedSMul ℛ 𝒳 :=
  isGradedMod_def ℛ 𝒳

/-- An `R`-linear map `f : X →ₗ[R] Y` between `ℤ`-graded modules is graded (of degree `0`) if
`f (𝒳 n) ⊆ 𝒴 n` for all `n : ℤ`. -/
def IsGradedHom {A R X Y : Type u} [CommSemiring A] [Semiring R]
    [AddCommMonoid X] [Module R X] [Module A X]
    [AddCommMonoid Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) (f : X →ₗ[R] Y) : Prop :=
  ∀ n : ℤ, ∀ x ∈ 𝒳 n, f x ∈ 𝒴 n

/-- Definitional unfolding of `IsGradedHom`. -/
theorem isGradedHom_def {A R X Y : Type u} [CommSemiring A] [Semiring R]
    [AddCommMonoid X] [Module R X] [Module A X]
    [AddCommMonoid Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) (f : X →ₗ[R] Y) :
    IsGradedHom 𝒳 𝒴 f = (∀ n : ℤ, ∀ x ∈ 𝒳 n, f x ∈ 𝒴 n) := by
  rfl

/-- Characterization of `IsGradedHom`. -/
@[simp]
theorem isGradedHom_iff {A R X Y : Type u} [CommSemiring A] [Semiring R]
    [AddCommMonoid X] [Module R X] [Module A X]
    [AddCommMonoid Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) (f : X →ₗ[R] Y) :
    IsGradedHom 𝒳 𝒴 f ↔ ∀ n : ℤ, ∀ x ∈ 𝒳 n, f x ∈ 𝒴 n := by
  rfl

/-- An `R`-linear equivalence `e : X ≃ₗ[R] Y` between `ℤ`-graded modules is graded if it identifies
`𝒳 n` with `𝒴 n` for every `n : ℤ`. -/
def IsGradedEquiv {A R X Y : Type u} [CommSemiring A] [Semiring R]
    [AddCommMonoid X] [Module R X] [Module A X]
    [AddCommMonoid Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) (e : X ≃ₗ[R] Y) : Prop :=
  ∀ n : ℤ, ∀ x : X, x ∈ 𝒳 n ↔ e x ∈ 𝒴 n

/-- Definitional unfolding of `IsGradedEquiv`. -/
theorem isGradedEquiv_def {A R X Y : Type u} [CommSemiring A] [Semiring R]
    [AddCommMonoid X] [Module R X] [Module A X]
    [AddCommMonoid Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) (e : X ≃ₗ[R] Y) :
    IsGradedEquiv 𝒳 𝒴 e = (∀ n : ℤ, ∀ x : X, x ∈ 𝒳 n ↔ e x ∈ 𝒴 n) := by
  rfl

/-- Characterization of `IsGradedEquiv`. -/
@[simp]
theorem isGradedEquiv_iff {A R X Y : Type u} [CommSemiring A] [Semiring R]
    [AddCommMonoid X] [Module R X] [Module A X]
    [AddCommMonoid Y] [Module R Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) (e : X ≃ₗ[R] Y) :
    IsGradedEquiv 𝒳 𝒴 e ↔ ∀ n : ℤ, ∀ x : X, x ∈ 𝒳 n ↔ e x ∈ 𝒴 n := by
  rfl

/-- An `R`-submodule `K ≤ X` is *homogeneous* if it contains all homogeneous components of its
elements. -/
def IsHomogeneousSubmodule {A X : Type u} [CommSemiring A] [AddCommMonoid X] [Module A X]
    (𝒳 : ℤ → Submodule A X) [DirectSum.Decomposition 𝒳] {R : Type u} [Semiring R] [Module R X]
    (K : Submodule R X) : Prop :=
  ∀ x ∈ K, ∀ n : ℤ, (DirectSum.decompose 𝒳 x n : X) ∈ K

/-- Definitional unfolding of `IsHomogeneousSubmodule`. -/
theorem isHomogeneousSubmodule_def {A X : Type u} [CommSemiring A] [AddCommMonoid X] [Module A X]
    (𝒳 : ℤ → Submodule A X) [DirectSum.Decomposition 𝒳] {R : Type u} [Semiring R] [Module R X]
    (K : Submodule R X) :
    IsHomogeneousSubmodule 𝒳 K = (∀ x ∈ K, ∀ n : ℤ, (DirectSum.decompose 𝒳 x n : X) ∈ K) := by
  rfl

/-- Characterization of `IsHomogeneousSubmodule`. -/
@[simp]
theorem isHomogeneousSubmodule_iff {A X : Type u} [CommSemiring A] [AddCommMonoid X] [Module A X]
    (𝒳 : ℤ → Submodule A X) [DirectSum.Decomposition 𝒳] {R : Type u} [Semiring R] [Module R X]
    (K : Submodule R X) :
    IsHomogeneousSubmodule 𝒳 K ↔ ∀ x ∈ K, ∀ n : ℤ, (DirectSum.decompose 𝒳 x n : X) ∈ K := by
  rfl

/-- The induced `ℤ`-grading on an `R`-submodule `K ≤ X`. -/
def submoduleGrade {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) (K : Submodule R X) : ℤ → Submodule A K :=
  fun n ↦ (𝒳 n).comap (K.subtype.restrictScalars A)

/-- Definitional unfolding of `submoduleGrade`. -/
theorem submoduleGrade_def {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) (K : Submodule R X) (n : ℤ) :
    submoduleGrade 𝒳 K n = (𝒳 n).comap (K.subtype.restrictScalars A) := by
  rfl

/-- Membership in the degree-`n` piece of `submoduleGrade`. -/
@[simp]
theorem mem_submoduleGrade {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} {K : Submodule R X} {n : ℤ} {x : K} :
    x ∈ submoduleGrade 𝒳 K n ↔ (x : X) ∈ 𝒳 n := by
  rfl

/-- The induced `ℤ`-grading on a quotient `X ⧸ K` by an `R`-submodule `K ≤ X`. -/
def quotientGrade {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) (K : Submodule R X) : ℤ → Submodule A (X ⧸ K) :=
  fun n ↦ (𝒳 n).map (K.mkQ.restrictScalars A)

/-- Definitional unfolding of `quotientGrade`. -/
theorem quotientGrade_def {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) (K : Submodule R X) (n : ℤ) :
    quotientGrade 𝒳 K n = (𝒳 n).map (K.mkQ.restrictScalars A) := by
  rfl

/-- Membership in the degree-`n` piece of `quotientGrade`. -/
@[simp]
theorem mem_quotientGrade {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} {K : Submodule R X} {n : ℤ} {q : X ⧸ K} :
    q ∈ quotientGrade 𝒳 K n ↔ ∃ x ∈ 𝒳 n, K.mkQ x = q :=
  Submodule.mem_map

/-- The product `ℤ`-grading `(𝒳 n) × (𝒴 n)` on `X × Y`. -/
def prodGrade {A X Y : Type u} [CommSemiring A]
    [AddCommMonoid X] [Module A X] [AddCommMonoid Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) : ℤ → Submodule A (X × Y) :=
  fun n ↦ (𝒳 n).prod (𝒴 n)

/-- Definitional unfolding of `prodGrade`. -/
theorem prodGrade_def {A X Y : Type u} [CommSemiring A]
    [AddCommMonoid X] [Module A X] [AddCommMonoid Y] [Module A Y]
    (𝒳 : ℤ → Submodule A X) (𝒴 : ℤ → Submodule A Y) (n : ℤ) :
    prodGrade 𝒳 𝒴 n = (𝒳 n).prod (𝒴 n) := by
  rfl

/-- Membership in the degree-`n` piece of `prodGrade`. -/
@[simp]
theorem mem_prodGrade {A X Y : Type u} [CommSemiring A]
    [AddCommMonoid X] [Module A X] [AddCommMonoid Y] [Module A Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y} {n : ℤ} {p : X × Y} :
    p ∈ prodGrade 𝒳 𝒴 n ↔ p.1 ∈ 𝒳 n ∧ p.2 ∈ 𝒴 n := by
  rfl

end GradedModules

section CategoryA

/-- Scalar tower compatibility for an `R`-module obtained by restriction along `φ : R →ₐ[A] S`. -/
theorem scalarTower_of_algHom {A R S N : Type u} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (φ : R →ₐ[A] S) [AddCommGroup N] [Module A N] [Module S N]
    [IsScalarTower A S N] :
    let _ : Module R N := Module.compHom N φ.toRingHom
    IsScalarTower A R N := by
  let _ : Module R N := Module.compHom N φ.toRingHom
  exact ⟨fun a r n ↦ by
    change φ (a • r) • n = a • (φ r • n)
    rw [map_smul, smul_assoc]⟩

/-- The category `gmod(ℛ) = 𝔄(ℛ)(0)` of finitely generated `ℤ`-graded `R`-modules. -/
def InGMod {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) : Prop :=
  IsGradedMod ℛ 𝒳 ∧ Module.Finite R X

/-- Definitional unfolding of `InGMod`. -/
theorem inGMod_def {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) :
    InGMod ℛ 𝒳 = (IsGradedMod ℛ 𝒳 ∧ Module.Finite R X) := by
  rfl

/-- Characterization of `InGMod`. -/
@[simp]
theorem inGMod_iff {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} :
    InGMod ℛ 𝒳 ↔ IsGradedMod ℛ 𝒳 ∧ Module.Finite R X := by
  rfl

/-- Extract the underlying `IsGradedMod` assumption from `InGMod`. -/
theorem InGMod.isGradedMod {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (h : InGMod ℛ 𝒳) : IsGradedMod ℛ 𝒳 :=
  (inGMod_iff.mp h).1

/-- Extract the finite generation assumption from `InGMod`. -/
theorem InGMod.finite {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (h : InGMod ℛ 𝒳) : Module.Finite R X :=
  (inGMod_iff.mp h).2

/-- Construct `InGMod` from `IsGradedMod` and `Module.Finite`. -/
theorem InGMod.mk {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (h1 : IsGradedMod ℛ 𝒳) (h2 : Module.Finite R X) :
    InGMod ℛ 𝒳 :=
  inGMod_iff.mpr ⟨h1, h2⟩

/-- The subcategory `^*Mod_f(ℛ)` of `ℤ`-graded `R`-modules `X` whose homogeneous pieces `𝒳 n` are
finitely generated over `A` and vanish for `n ≪ 0`. -/
def InLModF {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) : Prop :=
  IsGradedMod ℛ 𝒳 ∧ (∀ n : ℤ, Module.Finite A (𝒳 n)) ∧ ∃ n₀ : ℤ, ∀ n < n₀, 𝒳 n = ⊥

/-- Definitional unfolding of `InLModF`. -/
theorem inLModF_def {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) :
    InLModF ℛ 𝒳 =
      (IsGradedMod ℛ 𝒳 ∧ (∀ n : ℤ, Module.Finite A (𝒳 n)) ∧ ∃ n₀ : ℤ, ∀ n < n₀, 𝒳 n = ⊥) := by
  rfl

/-- Characterization of `InLModF`. -/
@[simp]
theorem inLModF_iff {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} :
    InLModF ℛ 𝒳 ↔
      IsGradedMod ℛ 𝒳 ∧ (∀ n : ℤ, Module.Finite A (𝒳 n)) ∧ ∃ n₀ : ℤ, ∀ n < n₀, 𝒳 n = ⊥ := by
  rfl

/-- Extract `IsGradedMod` from `InLModF`. -/
theorem InLModF.isGradedMod {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (h : InLModF ℛ 𝒳) : IsGradedMod ℛ 𝒳 :=
  (inLModF_iff.mp h).1

/-- Extract degree-wise finite `A`-generation from `InLModF`. -/
theorem InLModF.finite_grade {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (h : InLModF ℛ 𝒳) (n : ℤ) : Module.Finite A (𝒳 n) :=
  (inLModF_iff.mp h).2.1 n

/-- Extract eventual vanishing in negative degrees from `InLModF`. -/
theorem InLModF.eventually_bot_neg {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (h : InLModF ℛ 𝒳) : ∃ n₀ : ℤ, ∀ n < n₀, 𝒳 n = ⊥ :=
  (inLModF_iff.mp h).2.2

/-- The subcategory `𝔄(ℛ)(1)` of `ℤ`-graded `R`-modules isomorphic to `N ⧸ M` for a standard
graded extension `ℛ ⊆ 𝒮` with `𝒮 0 = A`, `M ∈ gmod(ℛ)`, and `N ∈ gmod(𝒮)`. -/
def InCatA1 {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) : Prop :=
  IsGradedMod ℛ 𝒳 ∧
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra A S) (𝒮 : ℕ → Submodule A S)
      (_ : GradedAlgebra 𝒮) (_ : IsStandardGraded A 𝒮) (φ : R →ₐ[A] S),
      Function.Injective φ ∧ (∀ n : ℕ, ∀ r ∈ ℛ n, φ r ∈ 𝒮 n) ∧
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M)
        (_ : Module A M) (_ : IsScalarTower A R M) (ℳ : ℤ → Submodule A M)
        (N : Type u) (_ : AddCommGroup N) (_ : Module S N)
        (_ : Module A N) (_ : IsScalarTower A S N) (𝒩 : ℤ → Submodule A N),
        let _ : Module R N := Module.compHom N φ.toRingHom
        let _ : IsScalarTower A R N := scalarTower_of_algHom φ
        InGMod ℛ ℳ ∧ InGMod 𝒮 𝒩 ∧
        ∃ (ι : M →ₗ[R] N), Function.Injective ι ∧ IsGradedHom ℳ 𝒩 ι ∧
          ∃ (e : (N ⧸ LinearMap.range ι) ≃ₗ[R] X),
            IsGradedEquiv (quotientGrade 𝒩 (LinearMap.range ι)) 𝒳 e

/-- Characterization of `InCatA1`. -/
theorem inCatA1_iff {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} :
    InCatA1 ℛ 𝒳 ↔
      IsGradedMod ℛ 𝒳 ∧
      ∃ (S : Type u) (_ : CommRing S) (_ : Algebra A S) (𝒮 : ℕ → Submodule A S)
        (_ : GradedAlgebra 𝒮) (_ : IsStandardGraded A 𝒮) (φ : R →ₐ[A] S),
        Function.Injective φ ∧ (∀ n : ℕ, ∀ r ∈ ℛ n, φ r ∈ 𝒮 n) ∧
        ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M)
          (_ : Module A M) (_ : IsScalarTower A R M) (ℳ : ℤ → Submodule A M)
          (N : Type u) (_ : AddCommGroup N) (_ : Module S N)
          (_ : Module A N) (_ : IsScalarTower A S N) (𝒩 : ℤ → Submodule A N),
          let _ : Module R N := Module.compHom N φ.toRingHom
          let _ : IsScalarTower A R N := scalarTower_of_algHom φ
          InGMod ℛ ℳ ∧ InGMod 𝒮 𝒩 ∧
          ∃ (ι : M →ₗ[R] N), Function.Injective ι ∧ IsGradedHom ℳ 𝒩 ι ∧
            ∃ (e : (N ⧸ LinearMap.range ι) ≃ₗ[R] X),
              IsGradedEquiv (quotientGrade 𝒩 (LinearMap.range ι)) 𝒳 e := by
  rfl

/-- Extract the underlying `IsGradedMod` instance from `InCatA1`. -/
theorem InCatA1.isGradedMod {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (h : InCatA1 ℛ 𝒳) : IsGradedMod ℛ 𝒳 :=
  (inCatA1_iff.mp h).1

/-- The subcategory `𝔄(ℛ)(2)` of `ℤ`-graded `R`-modules fitting into a graded short exact
sequence `0 → Y → X → D → 0` with `Y ∈ 𝔄(ℛ)(1)` and `D ∈ gmod(ℛ)`. -/
def InCatA2 {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) : Prop :=
  IsGradedMod ℛ 𝒳 ∧
    ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module R Y)
      (_ : Module A Y) (_ : IsScalarTower A R Y) (𝒴 : ℤ → Submodule A Y)
      (D : Type u) (_ : AddCommGroup D) (_ : Module R D)
      (_ : Module A D) (_ : IsScalarTower A R D) (𝒟 : ℤ → Submodule A D),
      InCatA1 ℛ 𝒴 ∧ InGMod ℛ 𝒟 ∧
      ∃ (f : Y →ₗ[R] X) (g : X →ₗ[R] D),
        IsGradedHom 𝒴 𝒳 f ∧ IsGradedHom 𝒳 𝒟 g ∧
        Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g

/-- Characterization of `InCatA2`. -/
theorem inCatA2_iff {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} :
    InCatA2 ℛ 𝒳 ↔
      IsGradedMod ℛ 𝒳 ∧
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module R Y)
        (_ : Module A Y) (_ : IsScalarTower A R Y) (𝒴 : ℤ → Submodule A Y)
        (D : Type u) (_ : AddCommGroup D) (_ : Module R D)
        (_ : Module A D) (_ : IsScalarTower A R D) (𝒟 : ℤ → Submodule A D),
        InCatA1 ℛ 𝒴 ∧ InGMod ℛ 𝒟 ∧
        ∃ (f : Y →ₗ[R] X) (g : X →ₗ[R] D),
          IsGradedHom 𝒴 𝒳 f ∧ IsGradedHom 𝒳 𝒟 g ∧
          Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  rfl

/-- The category `𝔄(ℛ) = 𝔄(ℛ)(2)` studied in `arXiv:2401.02751`. -/
abbrev InCatA {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) : Prop :=
  InCatA2 ℛ 𝒳

/-- Characterization of `InCatA`. -/
theorem inCatA_iff {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} :
    InCatA ℛ 𝒳 ↔ InCatA2 ℛ 𝒳 := by
  rfl

/-- Extract the underlying `IsGradedMod` instance from `InCatA`. -/
theorem InCatA.isGradedMod {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (h : InCatA ℛ 𝒳) : IsGradedMod ℛ 𝒳 :=
  (inCatA2_iff.mp h).1

end CategoryA

end Papers.arxiv_2401_02751
