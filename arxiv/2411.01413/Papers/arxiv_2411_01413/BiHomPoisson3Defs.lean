module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomAssocDefs
public import Papers.arxiv_2411_01413.BiHomLie3Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# Noncommutative 3-BiHom-Poisson Color Algebras, Examples, and Yau Twisting

Formalization of noncommutative and commutative `3`-BiHom-Poisson color algebras, specialization
predicates (`IsPoisson3Color`, `IsHomPoisson3Color`, `IsRegular`, `IsMultiplicative`), morphisms,
the two-dimensional `ℤ₂`-graded `3`-BiHom-Poisson superalgebra example, Yau twisting of
noncommutative `3`-Poisson color algebras by commuting even endomorphisms, and a non-degenerate
`(ℤ × ℤ)`-graded characteristic-zero field witness with non-symmetric commutation factor from
Section 3.1 of Othmen Ncib and Sergei Silvestrov (`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.NoncommBiHomPoisson3ColorAlg` (`ext`, `toBiHomAssoc`, `toBiHomLie3`,
  `IsBiHomCommutative`, `IsMultiplicative`, `IsRegular`, `IsPoisson3Color`, `IsHomPoisson3Color`).
- `Papers.arxiv_2411_01413.IsNoncommBiHomPoisson3ColorHom` (`isNoncommBiHomPoisson3ColorHom_id`,
  `comp`).
- `Papers.arxiv_2411_01413.examplePoissonGrading`,
  `Papers.arxiv_2411_01413.exampleBiHomPoisson3`,
  `Papers.arxiv_2411_01413.exampleBiHomPoisson3_isBiHomCommutative`,
  `Papers.arxiv_2411_01413.exampleBiHomPoisson3_isMultiplicative`,
  `Papers.arxiv_2411_01413.not_isRegular_exampleBiHomPoisson3`.
- `Papers.arxiv_2411_01413.NoncommPoisson3ColorAlg`,
  `Papers.arxiv_2411_01413.NoncommBiHomPoisson3ColorAlg.ofPoissonTwist` (`_mul`, `_bracket`,
  `_alpha`, `_beta`, `_isMultiplicative`, `_isBiHomCommutative`).
- `Papers.arxiv_2411_01413.exists_nontrivial_noncommBiHomPoisson3_witness`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 3.1, lines 691–743):
  - `\label{BiHom-Leibniz-role}` and specialization Remark (lines 700–718):
    `NoncommBiHomPoisson3ColorAlg` and predicates.
  - Example (lines 719–725): `exampleBiHomPoisson3`.
  - Yau Twisting Theorem (lines 727–743): `NoncommBiHomPoisson3ColorAlg.ofPoissonTwist`.

## Formalization notes

- In the Yau Twisting Theorem (`main.tex` line 729), the cross-reference for the twisted
  multiplication `μ_{α,β}` cites `\eqref{bihom-comm-color-ass-alg}` (`(2.6)`, BiHom-commutativity)
  instead of `\eqref{twist-bihom-ass}` (`(2.8)`, `μ_{α,β}(x, y) = μ(α(x), β(y))`), while the proof
  (lines 735–740) uses `μ_{α,β}(x, y) = μ(α(x), β(y))` from `\eqref{twist-bihom-ass}`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

/-! ### 1. Noncommutative and commutative 3-BiHom-Poisson color algebras -/

section Definitions

variable {R Γ g g' g'' : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup g'] [Module R g'] [AddCommGroup g''] [Module R g'']

/-- A (possibly non-multiplicative) noncommutative `3`-BiHom-Poisson color algebra
`(g, {·,·,·}, μ, ε, α, β)` over a commutative ring `R`, combining a BiHom-associative color algebra
and a `3`-BiHom-Lie color algebra with the same twisting maps `(α, β)` satisfying the BiHom-Leibniz
rule. -/
structure NoncommBiHomPoisson3ColorAlg (𝒢 : Γ → Submodule R g) (ε : CommutationFactor Γ R) where
  /-- The underlying `R`-bilinear associative multiplication `μ`. -/
  mul : g →ₗ[R] g →ₗ[R] g
  /-- The underlying `R`-trilinear `3`-BiHom-Lie bracket `{·, ·, ·}`. -/
  bracket : g →ₗ[R] g →ₗ[R] g →ₗ[R] g
  /-- The first even twisting endomorphism `α`. -/
  alpha : g →ₗ[R] g
  /-- The second even twisting endomorphism `β`. -/
  beta : g →ₗ[R] g
  /-- Degree-zero homogeneity of `mul`. -/
  mul_even : IsEvenBilinear 𝒢 𝒢 𝒢 mul
  /-- Degree-zero homogeneity of `bracket`. -/
  bracket_even : IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 bracket
  /-- Degree-zero homogeneity of `alpha`. -/
  alpha_even : IsEvenLinear 𝒢 𝒢 alpha
  /-- Degree-zero homogeneity of `beta`. -/
  beta_even : IsEvenLinear 𝒢 𝒢 beta
  /-- Commutativity of `alpha` and `beta`. -/
  alpha_beta_comm : ∀ x : g, alpha (beta x) = beta (alpha x)
  /-- BiHom-associativity of `mul` on homogeneous elements. -/
  bihom_assoc : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → mul (alpha x) (mul y z) = mul (mul x y) (beta z)
  /-- BiHom-`ε`-skew-symmetry of `bracket` in the first two arguments. -/
  skew_12 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    bracket (beta x) (beta y) (alpha z) = -(ε a b • bracket (beta y) (beta x) (alpha z))
  /-- BiHom-`ε`-skew-symmetry of `bracket` in the last two arguments. -/
  skew_23 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    bracket (beta x) (beta y) (alpha z) = -(ε b c • bracket (beta x) (beta z) (alpha y))
  /-- The `ε`-BiHom-Filippov (fundamental) identity on homogeneous elements. -/
  bihom_jacobi : ∀ ⦃a b c d e : Γ⦄ ⦃x y z t u : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d → u ∈ 𝒢 e →
    bracket (beta (beta x)) (beta (beta y)) (bracket (beta z) (beta t) (alpha u)) =
      ε (a + b + c) (d + e) •
          bracket (beta (beta t)) (beta (beta u)) (bracket (beta x) (beta y) (alpha z)) -
        (ε (a + b) (c + e) * ε d e) •
          bracket (beta (beta z)) (beta (beta u)) (bracket (beta x) (beta y) (alpha t)) +
        ε (a + b) (c + d) •
          bracket (beta (beta z)) (beta (beta t)) (bracket (beta x) (beta y) (alpha u))
  /-- The BiHom-Leibniz rule `\eqref{BiHom-Leibniz-role}` on homogeneous elements:
  `{αβ(x), αβ(y), μ(z, t)} = μ({β(x), β(y), z}, β(t)) + ε(a + b, c) • μ(β(z), {α(x), α(y), t})`. -/
  bihom_leibniz : ∀ ⦃a b c d : Γ⦄ ⦃x y z t : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d →
    bracket (alpha (beta x)) (alpha (beta y)) (mul z t) =
      mul (bracket (beta x) (beta y) z) (beta t) +
        ε (a + b) c • mul (beta z) (bracket (alpha x) (alpha y) t)

namespace NoncommBiHomPoisson3ColorAlg

variable {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}

/-- Extensionality for `NoncommBiHomPoisson3ColorAlg`. -/
@[ext]
theorem ext {P₁ P₂ : NoncommBiHomPoisson3ColorAlg 𝒢 ε}
    (hmul : P₁.mul = P₂.mul) (hbr : P₁.bracket = P₂.bracket)
    (hα : P₁.alpha = P₂.alpha) (hβ : P₁.beta = P₂.beta) : P₁ = P₂ := by
  cases P₁; cases P₂; cases hmul; cases hbr; cases hα; cases hβ; rfl

/-- Underlying `BiHomAssocColorAlg` of `P`. -/
def toBiHomAssoc (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) : BiHomAssocColorAlg R Γ g 𝒢 ε where
  mul := P.mul
  alpha := P.alpha
  beta := P.beta
  mul_even := P.mul_even
  alpha_even := P.alpha_even
  beta_even := P.beta_even
  alpha_beta_comm := P.alpha_beta_comm
  bihom_assoc := P.bihom_assoc

/-- Underlying `BiHomLie3ColorAlg` of `P`. -/
def toBiHomLie3 (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) : BiHomLie3ColorAlg 𝒢 ε where
  bracket := P.bracket
  alpha := P.alpha
  beta := P.beta
  bracket_even := P.bracket_even
  alpha_even := P.alpha_even
  beta_even := P.beta_even
  skew_12 := P.skew_12
  skew_23 := P.skew_23
  bihom_jacobi := P.bihom_jacobi

/-- Construct a `NoncommBiHomPoisson3ColorAlg` from a `BiHomAssocColorAlg` and a `BiHomLie3ColorAlg`
sharing the same twisting maps `(α, β)` and satisfying the BiHom-Leibniz rule. -/
def ofAssocAndLie3 (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (L : BiHomLie3ColorAlg 𝒢 ε)
    (hα : L.alpha = A.alpha) (hβ : L.beta = A.beta)
    (hleib : ∀ ⦃a b c d : Γ⦄ ⦃x y z t : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d →
      L.bracket (A.alpha (A.beta x)) (A.alpha (A.beta y)) (A.mul z t) =
        A.mul (L.bracket (A.beta x) (A.beta y) z) (A.beta t) +
          ε (a + b) c • A.mul (A.beta z) (L.bracket (A.alpha x) (A.alpha y) t)) :
    NoncommBiHomPoisson3ColorAlg 𝒢 ε where
  mul := A.mul
  bracket := L.bracket
  alpha := A.alpha
  beta := A.beta
  mul_even := A.mul_even
  bracket_even := L.bracket_even
  alpha_even := A.alpha_even
  beta_even := A.beta_even
  alpha_beta_comm := A.alpha_beta_comm
  bihom_assoc := A.bihom_assoc
  skew_12 _ _ _ _ _ _ hx hy hz := by simpa only [hα, hβ] using L.skew_12 hx hy hz
  skew_23 _ _ _ _ _ _ hx hy hz := by simpa only [hα, hβ] using L.skew_23 hx hy hz
  bihom_jacobi _ _ _ _ _ _ _ _ _ _ hx hy hz ht hu := by
    simpa only [hα, hβ] using L.bihom_jacobi hx hy hz ht hu
  bihom_leibniz := hleib

@[simp]
theorem toBiHomAssoc_mul (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) : P.toBiHomAssoc.mul = P.mul := rfl

@[simp]
theorem toBiHomAssoc_alpha (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.toBiHomAssoc.alpha = P.alpha := rfl

@[simp]
theorem toBiHomAssoc_beta (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.toBiHomAssoc.beta = P.beta := rfl

@[simp]
theorem toBiHomLie3_bracket (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.toBiHomLie3.bracket = P.bracket := rfl

@[simp]
theorem toBiHomLie3_alpha (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.toBiHomLie3.alpha = P.alpha := rfl

@[simp]
theorem toBiHomLie3_beta (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.toBiHomLie3.beta = P.beta := rfl

/-- `P` is a (commutative) `3`-BiHom-Poisson color algebra iff its underlying `BiHomAssocColorAlg`
is BiHom-commutative (`main.tex` line 711). -/
def IsBiHomCommutative (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) : Prop :=
  P.toBiHomAssoc.IsBiHomCommutative

/-- Definitional unfolding of `IsBiHomCommutative`. -/
theorem isBiHomCommutative_def (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.IsBiHomCommutative = P.toBiHomAssoc.IsBiHomCommutative := rfl

/-- Explicit characterization of `IsBiHomCommutative`. -/
@[simp, grind =]
theorem isBiHomCommutative_iff (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.IsBiHomCommutative ↔
      ∀ (a b : Γ) (x y : g), x ∈ 𝒢 a → y ∈ 𝒢 b →
        P.mul (P.beta x) (P.alpha y) = ε a b • P.mul (P.beta y) (P.alpha x) :=
  BiHomAssocColorAlg.isBiHomCommutative_iff

/-- `P` is multiplicative iff both `alpha` and `beta` preserve `mul` and `bracket` on homogeneous
elements. -/
def IsMultiplicative (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) : Prop :=
  P.toBiHomAssoc.IsMultiplicative ∧ P.toBiHomLie3.IsMultiplicative

/-- Explicit characterization of `IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.IsMultiplicative ↔ P.toBiHomAssoc.IsMultiplicative ∧ P.toBiHomLie3.IsMultiplicative :=
  Iff.rfl

/-- `P` is regular iff `P` is multiplicative and both `alpha` and `beta` are bijective (`main.tex`
line 716). -/
def IsRegular (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) : Prop :=
  P.IsMultiplicative ∧ Function.Bijective P.alpha ∧ Function.Bijective P.beta

/-- Explicit characterization of `IsRegular`. -/
@[simp, grind =]
theorem isRegular_iff (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.IsRegular ↔ P.IsMultiplicative ∧ Function.Bijective P.alpha ∧ Function.Bijective P.beta :=
  Iff.rfl

/-- `P` recovers a noncommutative `3`-Poisson color algebra when `α = β = id` (`main.tex`
line 714). -/
def IsPoisson3Color (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) : Prop :=
  P.alpha = LinearMap.id ∧ P.beta = LinearMap.id

/-- Explicit characterization of `IsPoisson3Color`. -/
@[simp, grind =]
theorem isPoisson3Color_iff (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.IsPoisson3Color ↔ P.alpha = LinearMap.id ∧ P.beta = LinearMap.id := Iff.rfl

/-- `P` recovers a regular noncommutative `3`-Hom-Poisson color algebra when `α = β` and `α` is
surjective (`main.tex` line 715). -/
def IsHomPoisson3Color (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) : Prop :=
  P.alpha = P.beta ∧ Function.Surjective P.alpha

/-- Explicit characterization of `IsHomPoisson3Color`. -/
@[simp, grind =]
theorem isHomPoisson3Color_iff (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    P.IsHomPoisson3Color ↔ P.alpha = P.beta ∧ Function.Surjective P.alpha := Iff.rfl

end NoncommBiHomPoisson3ColorAlg

/-- Predicate that `f : g →ₗ[R] g'` is a morphism of noncommutative `3`-BiHom-Poisson color
algebras `P → Q`. -/
structure IsNoncommBiHomPoisson3ColorHom {𝒢 : Γ → Submodule R g} {𝒢' : Γ → Submodule R g'}
    {ε : CommutationFactor Γ R}
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (Q : NoncommBiHomPoisson3ColorAlg 𝒢' ε)
    (f : g →ₗ[R] g') : Prop where
  /-- Morphism of underlying BiHom-associative color algebras. -/
  toAssocHom : IsBiHomAssocColorHom P.toBiHomAssoc Q.toBiHomAssoc f
  /-- Morphism of underlying `3`-BiHom-Lie color algebras. -/
  toLie3Hom : IsBiHomLie3ColorHom P.toBiHomLie3 Q.toBiHomLie3 f

/-- The identity map is a morphism of noncommutative `3`-BiHom-Poisson color algebras. -/
theorem isNoncommBiHomPoisson3ColorHom_id {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) :
    IsNoncommBiHomPoisson3ColorHom P P LinearMap.id :=
  ⟨isBiHomAssocColorHom_id P.toBiHomAssoc, isBiHomLie3ColorHom_id P.toBiHomLie3⟩

/-- Composition of morphisms of noncommutative `3`-BiHom-Poisson color algebras. -/
theorem IsNoncommBiHomPoisson3ColorHom.comp {𝒢 : Γ → Submodule R g} {𝒢' : Γ → Submodule R g'}
    {𝒢'' : Γ → Submodule R g''} {ε : CommutationFactor Γ R}
    {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} {Q : NoncommBiHomPoisson3ColorAlg 𝒢' ε}
    {S : NoncommBiHomPoisson3ColorAlg 𝒢'' ε} {f : g →ₗ[R] g'} {h : g' →ₗ[R] g''}
    (hh : IsNoncommBiHomPoisson3ColorHom Q S h) (hf : IsNoncommBiHomPoisson3ColorHom P Q f) :
    IsNoncommBiHomPoisson3ColorHom P S (h.comp f) :=
  ⟨hh.toAssocHom.comp hf.toAssocHom, hh.toLie3Hom.comp hf.toLie3Hom⟩

end Definitions

/-! ### 2. Two-dimensional `ℤ₂`-graded `3`-BiHom-Poisson superalgebra example (lines 719–725) -/

section Example719

/-- Standard `ZMod 2`-grading on `Fin 2 → R` with `e₀ ∈ g₀` and `e₁ ∈ g₁`. -/
def examplePoissonGrading (R : Type*) [CommRing R] (a : ZMod 2) : Submodule R (Fin 2 → R) :=
  if a = 0 then LinearMap.range (LinearMap.single R (fun _ : Fin 2 ↦ R) 0)
  else LinearMap.range (LinearMap.single R (fun _ : Fin 2 ↦ R) 1)

private lemma mem_examplePoissonGrading_zero {R : Type*} [CommRing R] {x : Fin 2 → R}
    (hx : x ∈ examplePoissonGrading R 0) : x 1 = 0 := by
  change x ∈ LinearMap.range (LinearMap.single R (fun _ : Fin 2 ↦ R) 0) at hx
  rcases hx with ⟨r, rfl⟩; simp

private lemma mem_examplePoissonGrading_one {R : Type*} [CommRing R] {x : Fin 2 → R}
    (hx : x ∈ examplePoissonGrading R 1) : x 0 = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [examplePoissonGrading, h10, ↓reduceIte] at hx
  rcases hx with ⟨r, rfl⟩; simp

private lemma mem_examplePoissonGrading_zero_of_coord {R : Type*} [CommRing R] {x : Fin 2 → R}
    (h1 : x 1 = 0) : x ∈ examplePoissonGrading R 0 := by
  change x ∈ LinearMap.range (LinearMap.single R (fun _ : Fin 2 ↦ R) 0)
  refine ⟨x 0, ?_⟩; funext i; fin_cases i <;> simp [h1]

private lemma mem_examplePoissonGrading_one_of_coord {R : Type*} [CommRing R] {x : Fin 2 → R}
    (h0 : x 0 = 0) : x ∈ examplePoissonGrading R 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [examplePoissonGrading, h10, ↓reduceIte]
  refine ⟨x 1, ?_⟩; funext i; fin_cases i <;> simp [h0]

variable (R : Type*) [CommRing R]

/-- First twisting map `α(e₀) = e₀`, `α(e₁) = 0` of Example (lines 719–725). -/
def examplePoissonAlpha : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x i := match i with | 0 => x 0 | 1 => 0
  map_add' _ _ := by funext i; fin_cases i <;> simp
  map_smul' _ _ := by funext i; fin_cases i <;> simp

/-- Second twisting map `β(e₀) = e₀`, `β(e₁) = -e₁` of Example (lines 719–725). -/
def examplePoissonBeta : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x i := match i with | 0 => x 0 | 1 => -x 1
  map_add' _ _ := by funext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by funext i; fin_cases i <;> simp

/-- Associative multiplication `μ(e₀, e₀) = e₀` (all other basis products zero) of Example
(lines 719–725). -/
def examplePoissonMul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.mk₂ R
    (fun x y i ↦ match i with | 0 => x 0 * y 0 | 1 => 0)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp [mul_left_comm])

/-- Ternary bracket `{e₀, e₀, e₁} = e₁` (with all other basis brackets zero, literally as stated in
`main.tex` line 721; BiHom-skew-symmetry holds literally because `α(e₁) = 0`) of Example
(lines 719–725). -/
def examplePoissonBracket :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 * z 1
        map_add' := fun _ _ ↦ by funext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> simp; ring })
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp; ring)

/-- The two-dimensional `ZMod 2`-graded `3`-BiHom-Poisson superalgebra from Example
(`main.tex` lines 719–725). -/
def exampleBiHomPoisson3 :
    NoncommBiHomPoisson3ColorAlg (examplePoissonGrading R) (CommutationFactor.koszulZMod2 R) where
  mul := examplePoissonMul R
  bracket := examplePoissonBracket R
  alpha := examplePoissonAlpha R
  beta := examplePoissonBeta R
  mul_even a b x y hx hy := by
    fin_cases a <;> fin_cases b
    · exact mem_examplePoissonGrading_zero_of_coord rfl
    · change examplePoissonMul R x y ∈ examplePoissonGrading R 1
      have hy0 := mem_examplePoissonGrading_one hy
      exact mem_examplePoissonGrading_one_of_coord (by simp [examplePoissonMul, hy0])
    · change examplePoissonMul R x y ∈ examplePoissonGrading R 1
      have hx0 := mem_examplePoissonGrading_one hx
      exact mem_examplePoissonGrading_one_of_coord (by simp [examplePoissonMul, hx0])
    · change examplePoissonMul R x y ∈ examplePoissonGrading R 0
      exact mem_examplePoissonGrading_zero_of_coord rfl
  bracket_even a b c x y z hx hy hz := by
    fin_cases a <;> fin_cases b <;> fin_cases c
    · change examplePoissonBracket R x y z ∈ examplePoissonGrading R 0
      have hz1 := mem_examplePoissonGrading_zero hz
      exact mem_examplePoissonGrading_zero_of_coord (by simp [examplePoissonBracket, hz1])
    · change examplePoissonBracket R x y z ∈ examplePoissonGrading R 1
      exact mem_examplePoissonGrading_one_of_coord rfl
    · change examplePoissonBracket R x y z ∈ examplePoissonGrading R 1
      exact mem_examplePoissonGrading_one_of_coord rfl
    · change examplePoissonBracket R x y z ∈ examplePoissonGrading R 0
      have hy0 := mem_examplePoissonGrading_one hy
      exact mem_examplePoissonGrading_zero_of_coord (by simp [examplePoissonBracket, hy0])
    · change examplePoissonBracket R x y z ∈ examplePoissonGrading R 1
      exact mem_examplePoissonGrading_one_of_coord rfl
    · change examplePoissonBracket R x y z ∈ examplePoissonGrading R 0
      have hx0 := mem_examplePoissonGrading_one hx
      exact mem_examplePoissonGrading_zero_of_coord (by simp [examplePoissonBracket, hx0])
    · change examplePoissonBracket R x y z ∈ examplePoissonGrading R 0
      have hx0 := mem_examplePoissonGrading_one hx
      exact mem_examplePoissonGrading_zero_of_coord (by simp [examplePoissonBracket, hx0])
    · change examplePoissonBracket R x y z ∈ examplePoissonGrading R 1
      exact mem_examplePoissonGrading_one_of_coord rfl
  alpha_even a x hx := by
    fin_cases a
    · exact mem_examplePoissonGrading_zero_of_coord rfl
    · have hx0 := mem_examplePoissonGrading_one hx
      exact mem_examplePoissonGrading_one_of_coord (by simp [examplePoissonAlpha, hx0])
  beta_even a x hx := by
    fin_cases a
    · have hx1 := mem_examplePoissonGrading_zero hx
      exact mem_examplePoissonGrading_zero_of_coord (by simp [examplePoissonBeta, hx1])
    · have hx0 := mem_examplePoissonGrading_one hx
      exact mem_examplePoissonGrading_one_of_coord (by simp [examplePoissonBeta, hx0])
  alpha_beta_comm x := by funext i; fin_cases i <;> simp [examplePoissonAlpha, examplePoissonBeta]
  bihom_assoc _ _ _ x y z _ _ _ := by
    funext i; fin_cases i <;>
      simp [examplePoissonMul, examplePoissonAlpha, examplePoissonBeta, mul_assoc]
  skew_12 a b c x y z _ _ _ := by
    rw [Units.smul_def]
    funext i; fin_cases i <;>
      simp [examplePoissonBracket, examplePoissonAlpha, examplePoissonBeta]
  skew_23 a b c x y z _ _ _ := by
    rw [Units.smul_def]
    funext i; fin_cases i <;>
      simp [examplePoissonBracket, examplePoissonAlpha, examplePoissonBeta]
  bihom_jacobi _ _ _ _ _ x y z t u _ _ _ _ _ := by
    simp only [Units.smul_def]
    funext i; fin_cases i <;>
      simp [examplePoissonBracket, examplePoissonAlpha, examplePoissonBeta]
  bihom_leibniz _ _ _ _ x y z t _ _ _ _ := by
    rw [Units.smul_def]
    funext i; fin_cases i <;>
      simp [examplePoissonBracket, examplePoissonMul, examplePoissonAlpha, examplePoissonBeta]

/-- `exampleBiHomPoisson3 R` is BiHom-commutative, i.e. a `3`-BiHom-Poisson superalgebra. -/
theorem exampleBiHomPoisson3_isBiHomCommutative :
    (exampleBiHomPoisson3 R).IsBiHomCommutative := by
  intro a b x y hx hy
  fin_cases a <;> fin_cases b
  · change examplePoissonMul R (examplePoissonBeta R x) (examplePoissonAlpha R y) =
      (CommutationFactor.koszulZMod2 R 0 0) •
        examplePoissonMul R (examplePoissonBeta R y) (examplePoissonAlpha R x)
    rw [CommutationFactor.map_zero_left, one_smul]
    funext i; fin_cases i <;>
      simp [examplePoissonMul, examplePoissonAlpha, examplePoissonBeta, mul_comm]
  · rw [Units.smul_def]
    have hy0 := mem_examplePoissonGrading_one hy
    funext i; fin_cases i <;>
      simp [exampleBiHomPoisson3, examplePoissonMul, examplePoissonAlpha, examplePoissonBeta, hy0]
  · rw [Units.smul_def]
    have hx0 := mem_examplePoissonGrading_one hx
    funext i; fin_cases i <;>
      simp [exampleBiHomPoisson3, examplePoissonMul, examplePoissonAlpha, examplePoissonBeta, hx0]
  · rw [Units.smul_def]
    have hx0 := mem_examplePoissonGrading_one hx
    funext i; fin_cases i <;>
      simp [exampleBiHomPoisson3, examplePoissonMul, examplePoissonAlpha, examplePoissonBeta, hx0]

/-- `exampleBiHomPoisson3 R` is multiplicative. -/
theorem exampleBiHomPoisson3_isMultiplicative :
    (exampleBiHomPoisson3 R).IsMultiplicative := by
  refine ⟨⟨fun _ _ x y _ _ ↦ ?_, fun _ _ x y _ _ ↦ ?_⟩,
    ⟨LinearMap.ext (exampleBiHomPoisson3 R).alpha_beta_comm,
      fun _ _ _ x y z _ _ _ ↦ ?_, fun _ _ _ x y z _ _ _ ↦ ?_⟩⟩
  · funext i; fin_cases i <;> simp [exampleBiHomPoisson3, examplePoissonMul, examplePoissonAlpha]
  · funext i; fin_cases i <;> simp [exampleBiHomPoisson3, examplePoissonMul, examplePoissonBeta]
  · funext i; fin_cases i <;>
      simp [exampleBiHomPoisson3, examplePoissonBracket, examplePoissonAlpha]
  · funext i; fin_cases i <;>
      simp [exampleBiHomPoisson3, examplePoissonBracket, examplePoissonBeta]

/-- Over a nontrivial ring `R`, `exampleBiHomPoisson3 R` is not regular (`α(e₁) = 0`). -/
theorem not_isRegular_exampleBiHomPoisson3 [Nontrivial R] :
    ¬ (exampleBiHomPoisson3 R).IsRegular := by
  rintro ⟨_, hα, _⟩
  have hinj := hα.1 (a₁ := LinearMap.single R (fun _ : Fin 2 ↦ R) 1 1) (a₂ := 0)
    (by funext i; fin_cases i <;> simp [exampleBiHomPoisson3, examplePoissonAlpha])
  have h1 : (LinearMap.single R (fun _ : Fin 2 ↦ R) 1 (1 : R)) 1 = (0 : Fin 2 → R) 1 :=
    congrArg (· 1) hinj
  simp at h1

end Example719

/-! ### 3. Untwisted noncommutative 3-Poisson color algebras and Yau twisting (lines 727–743) -/

section YauTwisting

variable {R Γ g : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup g] [Module R g]

/-- An untwisted noncommutative `3`-Poisson color algebra `(g, {·,·,·}, μ, ε)`, combining an
associative `Γ`-graded algebra and a `3`-Lie color algebra via the color Leibniz rule. -/
structure NoncommPoisson3ColorAlg (𝒢 : Γ → Submodule R g) (ε : CommutationFactor Γ R) where
  /-- Associative multiplication `μ`. -/
  mul : g →ₗ[R] g →ₗ[R] g
  /-- Underlying `3`-Lie color algebra structure. -/
  toLie3 : Lie3ColorAlg 𝒢 ε
  /-- Degree-zero homogeneity of `mul`. -/
  mul_even : IsEvenBilinear 𝒢 𝒢 𝒢 mul
  /-- Associativity of `mul` on homogeneous elements. -/
  mul_assoc : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → mul x (mul y z) = mul (mul x y) z
  /-- Untwisted `3`-Poisson Leibniz rule on homogeneous elements:
  `{x, y, μ(z, t)} = μ({x, y, z}, t) + ε(a + b, c) • μ(z, {x, y, t})`. -/
  leibniz : ∀ ⦃a b c d : Γ⦄ ⦃x y z t : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d →
    toLie3.bracket x y (mul z t) =
      mul (toLie3.bracket x y z) t + ε (a + b) c • mul z (toLie3.bracket x y t)

/-- Twisting a noncommutative `3`-Poisson color algebra `P` by two commuting even algebra
morphisms `(α, β)` produces a multiplicative noncommutative `3`-BiHom-Poisson color algebra with
`μ_{α,β}(x, y) = μ(α x, β y)` and `{x, y, z}_{α,β} = {α x, α y, β z}` (`main.tex` Theorem at
lines 727–743). -/
def NoncommBiHomPoisson3ColorAlg.ofPoissonTwist {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (P : NoncommPoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : ∀ x, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (α x) (α y) = α (P.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (β x) (β y) = β (P.mul x y))
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toLie3.bracket x y z) = P.toLie3.bracket (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toLie3.bracket x y z) = P.toLie3.bracket (β x) (β y) (β z)) :
    NoncommBiHomPoisson3ColorAlg 𝒢 ε :=
  NoncommBiHomPoisson3ColorAlg.ofAssocAndLie3
    (BiHomAssocColorAlg.ofAssocTwist ε P.mul α β P.mul_even P.mul_assoc hα hβ hcomm hα_mul hβ_mul)
    (BiHomLie3ColorAlg.ofLie3Twist P.toLie3 α β hα hβ (LinearMap.ext hcomm) hβ_br)
    rfl rfl
    (fun a b c d x y z t hx hy hz ht ↦ by
      simp only [BiHomAssocColorAlg.ofAssocTwist_mul, BiHomAssocColorAlg.ofAssocTwist_alpha,
        BiHomAssocColorAlg.ofAssocTwist_beta, BiHomLie3ColorAlg.ofLie3Twist_bracket,
        twistMul_apply, twistBracket_apply]
      rw [← hβ_mul (hα hz) (hβ ht),
        P.leibniz (hα (hα (hβ hx))) (hα (hα (hβ hy))) (hβ (hα hz)) (hβ (hβ ht)),
        show β (α z) = α (β z) from (hcomm z).symm,
        ← hα_br (hα (hβ hx)) (hα (hβ hy)) (hβ hz),
        show α (α (β x)) = β (α (α x)) by rw [hcomm x, hcomm (α x)],
        show α (α (β y)) = β (α (α y)) by rw [hcomm y, hcomm (α y)],
        ← hβ_br (hα (hα hx)) (hα (hα hy)) (hβ ht)])

@[simp]
theorem NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_mul {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (P : NoncommPoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β) (hcomm : ∀ x, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (α x) (α y) = α (P.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (β x) (β y) = β (P.mul x y))
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toLie3.bracket x y z) = P.toLie3.bracket (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toLie3.bracket x y z) = P.toLie3.bracket (β x) (β y) (β z)) :
    (NoncommBiHomPoisson3ColorAlg.ofPoissonTwist P α β hα hβ hcomm hα_mul hβ_mul hα_br hβ_br).mul =
      twistMul P.mul α β := rfl

@[simp]
theorem NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_bracket {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (P : NoncommPoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β) (hcomm : ∀ x, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (α x) (α y) = α (P.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (β x) (β y) = β (P.mul x y))
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toLie3.bracket x y z) = P.toLie3.bracket (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toLie3.bracket x y z) = P.toLie3.bracket (β x) (β y) (β z)) :
    (NoncommBiHomPoisson3ColorAlg.ofPoissonTwist P α β hα hβ hcomm hα_mul hβ_mul
      hα_br hβ_br).bracket = twistBracket P.toLie3 α β := rfl

@[simp]
theorem NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_alpha {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (P : NoncommPoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β) (hcomm : ∀ x, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (α x) (α y) = α (P.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (β x) (β y) = β (P.mul x y))
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toLie3.bracket x y z) = P.toLie3.bracket (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toLie3.bracket x y z) = P.toLie3.bracket (β x) (β y) (β z)) :
    (NoncommBiHomPoisson3ColorAlg.ofPoissonTwist P α β hα hβ hcomm hα_mul hβ_mul
      hα_br hβ_br).alpha = α := rfl

@[simp]
theorem NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_beta {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (P : NoncommPoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β) (hcomm : ∀ x, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (α x) (α y) = α (P.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (β x) (β y) = β (P.mul x y))
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toLie3.bracket x y z) = P.toLie3.bracket (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toLie3.bracket x y z) = P.toLie3.bracket (β x) (β y) (β z)) :
    (NoncommBiHomPoisson3ColorAlg.ofPoissonTwist P α β hα hβ hcomm hα_mul hβ_mul
      hα_br hβ_br).beta = β := rfl

/-- `NoncommBiHomPoisson3ColorAlg.ofPoissonTwist` is multiplicative. -/
theorem NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_isMultiplicative {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (P : NoncommPoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β) (hcomm : ∀ x, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (α x) (α y) = α (P.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (β x) (β y) = β (P.mul x y))
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toLie3.bracket x y z) = P.toLie3.bracket (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toLie3.bracket x y z) = P.toLie3.bracket (β x) (β y) (β z)) :
    (NoncommBiHomPoisson3ColorAlg.ofPoissonTwist P α β hα hβ hcomm hα_mul hβ_mul
      hα_br hβ_br).IsMultiplicative :=
  ⟨BiHomAssocColorAlg.ofAssocTwist_isMultiplicative ε P.mul α β P.mul_even P.mul_assoc hα hβ hcomm
      hα_mul hβ_mul,
    BiHomLie3ColorAlg.ofLie3Twist_isMultiplicative P.toLie3 α β hα hβ (LinearMap.ext hcomm)
      hα_br hβ_br⟩

/-- If `P.mul` is `ε`-commutative, then `ofPoissonTwist` is BiHom-commutative, hence a
`3`-BiHom-Poisson color algebra. -/
theorem NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_isBiHomCommutative {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (P : NoncommPoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β) (hcomm : ∀ x, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (α x) (α y) = α (P.mul x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul (β x) (β y) = β (P.mul x y))
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toLie3.bracket x y z) = P.toLie3.bracket (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toLie3.bracket x y z) = P.toLie3.bracket (β x) (β y) (β z))
    (hεcomm : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → P.mul x y = ε a b • P.mul y x) :
    (NoncommBiHomPoisson3ColorAlg.ofPoissonTwist P α β hα hβ hcomm hα_mul hβ_mul
      hα_br hβ_br).IsBiHomCommutative :=
  BiHomAssocColorAlg.ofAssocTwist_isBiHomCommutative ε P.mul α β P.mul_even P.mul_assoc hα hβ
    hcomm hα_mul hβ_mul hεcomm

end YauTwisting

/-! ### 4. Non-degenerate twisted `(ℤ × ℤ)`-graded `K`-witness -/

section Witness

private def stdVecP (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : Fin n → R :=
  LinearMap.single R (fun _ : Fin n ↦ R) i 1

private def finSpanGradingP (R : Type*) [CommRing R] {Γ : Type*} {n : ℕ}
    (d : Fin n → Γ) (a : Γ) : Submodule R (Fin n → R) :=
  Submodule.span R (stdVecP R '' {i | d i = a})

private lemma stdVecP_mem_finSpanGradingP {R : Type*} [CommRing R] {Γ : Type*} {n : ℕ}
    (d : Fin n → Γ) (i : Fin n) : stdVecP R i ∈ finSpanGradingP R d (d i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

private lemma smul_units_commP {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (u : Rˣ) (m : M) : r • u • m = u • r • m := by
  rw [Units.smul_def, Units.smul_def, smul_comm]

@[instance_reducible]
private noncomputable def decompositionFinSpanGradingP (R : Type*) [CommRing R] {Γ : Type*}
    [DecidableEq Γ] {n : ℕ} (d : Fin n → Γ) : DirectSum.Decomposition (finSpanGradingP R d) := by
  have h := (_root_.Pi.basisFun R (Fin n)).isInternal_span_image_fiber d
  have hfam : (fun a : Γ ↦ Submodule.span R (_root_.Pi.basisFun R (Fin n) '' {i | d i = a})) =
      finSpanGradingP R d := by funext a; congr 1; ext v; simp [_root_.Pi.basisFun_apply, stdVecP]
  rw [hfam] at h; exact h.chooseDecomposition

private lemma isEvenBilinear_finSpanGradingP {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    {n : ℕ} (d : Fin n → Γ) {B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (hcoord : ∀ (i j k : Fin n), d k ≠ d i + d j → B (stdVecP R i) (stdVecP R j) k = 0) :
    IsEvenBilinear (finSpanGradingP R d) (finSpanGradingP R d) (finSpanGradingP R d) B := by
  intro a b x y hx hy
  refine Submodule.span_induction (p := fun u _ ↦ B u y ∈ finSpanGradingP R d (a + b))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction (p := fun v _ ↦ B (stdVecP R i) v ∈ finSpanGradingP R d (d i + b))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hy
  rintro _ ⟨j, rfl, rfl⟩
  have hbasis : B (stdVecP R i) (stdVecP R j) =
      ∑ k : Fin n, B (stdVecP R i) (stdVecP R j) k • stdVecP R k := by
    funext t; simp [stdVecP, Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hdk : d k = d i + d j
  · rw [← hdk]; exact Submodule.smul_mem _ _ (stdVecP_mem_finSpanGradingP d k)
  · rw [hcoord i j k hdk, zero_smul]; exact Submodule.zero_mem _

private lemma isEvenTrilinear_finSpanGradingP {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    {n : ℕ} (d : Fin n → Γ) {B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (hcoord : ∀ (i j k l : Fin n), d l ≠ d i + d j + d k →
      B (stdVecP R i) (stdVecP R j) (stdVecP R k) l = 0) :
    IsEvenTrilinear (finSpanGradingP R d) (finSpanGradingP R d)
      (finSpanGradingP R d) (finSpanGradingP R d) B := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction (p := fun u _ ↦ B u y z ∈ finSpanGradingP R d (a + b + c))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ B (stdVecP R i) v z ∈ finSpanGradingP R d (d i + b + c))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun w _ ↦ B (stdVecP R i) (stdVecP R j) w ∈ finSpanGradingP R d (d i + d j + c))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hz
  rintro _ ⟨k, rfl, rfl⟩
  have hbasis : B (stdVecP R i) (stdVecP R j) (stdVecP R k) =
      ∑ l : Fin n, B (stdVecP R i) (stdVecP R j) (stdVecP R k) l • stdVecP R l := by
    funext t; simp [stdVecP, Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases hdl : d l = d i + d j + d k
  · rw [← hdl]; exact Submodule.smul_mem _ _ (stdVecP_mem_finSpanGradingP d l)
  · rw [hcoord i j k l hdl, zero_smul]; exact Submodule.zero_mem _

private lemma trilinear_skew12_finSpanGradingP {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    {n : ℕ} (d : Fin n → Γ) (ε : CommutationFactor Γ R)
    {B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (hgen : ∀ i j k : Fin n, B (stdVecP R i) (stdVecP R j) (stdVecP R k) =
      -(ε (d i) (d j) • B (stdVecP R j) (stdVecP R i) (stdVecP R k))) :
    ∀ ⦃a b c : Γ⦄ ⦃x y z : Fin n → R⦄, x ∈ finSpanGradingP R d a →
      y ∈ finSpanGradingP R d b → z ∈ finSpanGradingP R d c →
      B x y z = -(ε a b • B y x z) := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction (p := fun x' _ ↦ B x' y z = -(ε a b • B y x' z))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commP]) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ B (stdVecP R i) y' z = -(ε (d i) b • B y' (stdVecP R i) z))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commP]) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z' _ ↦
      B (stdVecP R i) (stdVecP R j) z' = -(ε (d i) (d j) • B (stdVecP R j) (stdVecP R i) z'))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp only [map_add, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by simp only [map_smul]; rw [h1, smul_neg, smul_units_commP]) hz
  rintro _ ⟨k, rfl, rfl⟩; exact hgen i j k

private lemma trilinear_skew23_finSpanGradingP {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    {n : ℕ} (d : Fin n → Γ) (ε : CommutationFactor Γ R)
    {B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (hgen : ∀ i j k : Fin n, B (stdVecP R i) (stdVecP R j) (stdVecP R k) =
      -(ε (d j) (d k) • B (stdVecP R i) (stdVecP R k) (stdVecP R j))) :
    ∀ ⦃a b c : Γ⦄ ⦃x y z : Fin n → R⦄, x ∈ finSpanGradingP R d a →
      y ∈ finSpanGradingP R d b → z ∈ finSpanGradingP R d c →
      B x y z = -(ε b c • B x z y) := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction (p := fun x' _ ↦ B x' y z = -(ε b c • B x' z y))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commP]) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ B (stdVecP R i) y' z = -(ε b c • B (stdVecP R i) z y'))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commP]) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z' _ ↦
      B (stdVecP R i) (stdVecP R j) z' = -(ε (d j) c • B (stdVecP R i) z' (stdVecP R j)))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commP]) hz
  rintro _ ⟨k, rfl, rfl⟩; exact hgen i j k

private def witPoisDeg : Fin 5 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (2, 1) | 4 => (2, 0)

private def witPoisMul (K : Type*) [Field K] :
    (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
  LinearMap.mk₂ K
    (fun x y i ↦ match i with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => x 0 * y 0)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)

private def witPoisTerm {K : Type*} [Field K] (x y z : Fin 5 → K) : K :=
  4 * (x 0 * y 1 - y 0 * x 1) * z 2 + 2 * (z 0 * x 1 - x 0 * z 1) * y 2 +
    (y 0 * z 1 - z 0 * y 1) * x 2

private lemma witPoisTerm_stdVecP (K : Type*) [Field K] (i j k : Fin 5) :
    witPoisTerm (stdVecP K i) (stdVecP K j) (stdVecP K k) =
      match i, j, k with
      | 0, 1, 2 => 4
      | 1, 0, 2 => -4
      | 1, 2, 0 => 2
      | 0, 2, 1 => -2
      | 2, 0, 1 => 1
      | 2, 1, 0 => -1
      | _, _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [witPoisTerm, stdVecP]

private lemma witPoisTerm_stdVecP_skew12 (K : Type*) [Field K] [CharZero K] (i j k : Fin 5) :
    witPoisTerm (stdVecP K i) (stdVecP K j) (stdVecP K k) =
      -((2 : K) ^ ((witPoisDeg i).1 * (witPoisDeg j).2 - (witPoisDeg i).2 * (witPoisDeg j).1) *
        witPoisTerm (stdVecP K j) (stdVecP K i) (stdVecP K k)) := by
  rw [witPoisTerm_stdVecP, witPoisTerm_stdVecP]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [witPoisDeg]

private lemma witPoisTerm_stdVecP_skew23 (K : Type*) [Field K] [CharZero K] (i j k : Fin 5) :
    witPoisTerm (stdVecP K i) (stdVecP K j) (stdVecP K k) =
      -((2 : K) ^ ((witPoisDeg j).1 * (witPoisDeg k).2 - (witPoisDeg j).2 * (witPoisDeg k).1) *
        witPoisTerm (stdVecP K i) (stdVecP K k) (stdVecP K j)) := by
  rw [witPoisTerm_stdVecP, witPoisTerm_stdVecP]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [witPoisDeg]

private lemma witPoisMul_stdVecP_comm (K : Type*) [Field K] [CharZero K] (i j : Fin 5) :
    witPoisMul K (stdVecP K i) (stdVecP K j) =
      (2 : K) ^ ((witPoisDeg i).1 * (witPoisDeg j).2 - (witPoisDeg i).2 * (witPoisDeg j).1) •
        witPoisMul K (stdVecP K j) (stdVecP K i) := by
  funext l; fin_cases l
  · simp [witPoisMul]
  · simp [witPoisMul]
  · simp [witPoisMul]
  · simp [witPoisMul]
  · fin_cases i <;> fin_cases j <;> norm_num [witPoisMul, stdVecP, witPoisDeg]

private def witPoisBracket (K : Type*) [Field K] :
    (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := fun z l ↦ match l with
          | 0 => 0 | 1 => 0 | 2 => 0 | 3 => witPoisTerm x y z | 4 => 0
        map_add' := fun _ _ ↦ by funext l; fin_cases l <;> simp [witPoisTerm]; ring
        map_smul' := fun _ _ ↦ by funext l; fin_cases l <;> simp [witPoisTerm]; ring })
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [witPoisTerm]; ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [witPoisTerm]; ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [witPoisTerm]; ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [witPoisTerm]; ring)

private def diagLinPois5 {K : Type*} [Field K] (c : Fin 5 → K) :
    (Fin 5 → K) →ₗ[K] (Fin 5 → K) where
  toFun x i := c i * x i
  map_add' _ _ := by funext i; simp [mul_add]
  map_smul' _ _ := by funext i; simp; ring

private lemma diagLinPois5_bijective {K : Type*} [Field K] {c d : Fin 5 → K}
    (hcd : ∀ i, c i * d i = 1) : Function.Bijective (diagLinPois5 c) :=
  ⟨fun x y h ↦ by
      funext i
      have hi := congrArg (· i) h
      dsimp [diagLinPois5] at hi
      calc x i = (c i * d i) * x i := by rw [hcd i, one_mul]
        _ = d i * (c i * x i) := by ring
        _ = d i * (c i * y i) := by rw [hi]
        _ = (c i * d i) * y i := by ring
        _ = y i := by rw [hcd i, one_mul],
    fun y ↦ ⟨diagLinPois5 d y, by
      funext i; dsimp [diagLinPois5]
      calc c i * (d i * y i) = (c i * d i) * y i := by ring
        _ = y i := by rw [hcd i, one_mul]⟩⟩

private lemma diagLinPois5_isEven {K : Type*} [Field K] (c : Fin 5 → K) :
    IsEvenLinear (finSpanGradingP K witPoisDeg)
      (finSpanGradingP K witPoisDeg) (diagLinPois5 c) := by
  intro a x hx
  refine Submodule.span_induction
    (p := fun u _ ↦ diagLinPois5 c u ∈ finSpanGradingP K witPoisDeg a)
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hx
  rintro _ ⟨i, rfl, rfl⟩
  have hdiag : diagLinPois5 c (stdVecP K i) = c i • stdVecP K i := by
    funext k; by_cases hki : k = i
    · subst hki; simp [diagLinPois5, stdVecP]
    · simp [diagLinPois5, stdVecP, hki]
  rw [hdiag]; exact Submodule.smul_mem _ _ (stdVecP_mem_finSpanGradingP witPoisDeg i)

private lemma witPoisMul_isEven (K : Type*) [Field K] :
    IsEvenBilinear (finSpanGradingP K witPoisDeg) (finSpanGradingP K witPoisDeg)
      (finSpanGradingP K witPoisDeg) (witPoisMul K) := by
  refine isEvenBilinear_finSpanGradingP witPoisDeg fun i j k hdeg ↦ ?_
  fin_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases hij : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hij; exact False.elim (hdeg (by decide))
    · fin_cases i <;> fin_cases j <;> simp_all [stdVecP, witPoisMul]

private lemma witPoisBracket_isEven (K : Type*) [Field K] :
    IsEvenTrilinear (finSpanGradingP K witPoisDeg) (finSpanGradingP K witPoisDeg)
      (finSpanGradingP K witPoisDeg) (finSpanGradingP K witPoisDeg) (witPoisBracket K) := by
  refine isEvenTrilinear_finSpanGradingP witPoisDeg fun i j k l hdeg ↦ ?_
  fin_cases l
  · rfl
  · rfl
  · rfl
  · change witPoisTerm (stdVecP K i) (stdVecP K j) (stdVecP K k) = 0
    rw [witPoisTerm_stdVecP]
    revert hdeg
    fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only <;>
      (intro h; first | rfl | exact False.elim (h (by decide)))
  · rfl

private lemma witPoisBracket_comp_bracket {K : Type*} [Field K]
    (a b c u v : Fin 5 → K) :
    witPoisBracket K (witPoisBracket K a b c) u v = 0 ∧
      witPoisBracket K u (witPoisBracket K a b c) v = 0 ∧
      witPoisBracket K u v (witPoisBracket K a b c) = 0 := by
  have h0 : witPoisBracket K a b c 0 = 0 := rfl
  have h1 : witPoisBracket K a b c 1 = 0 := rfl
  have h2 : witPoisBracket K a b c 2 = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · funext l; fin_cases l
    · rfl
    · rfl
    · rfl
    · change witPoisTerm (witPoisBracket K a b c) u v = 0
      simp [witPoisTerm, h0, h1, h2]
    · rfl
  · funext l; fin_cases l
    · rfl
    · rfl
    · rfl
    · change witPoisTerm u (witPoisBracket K a b c) v = 0
      simp [witPoisTerm, h0, h1, h2]
    · rfl
  · funext l; fin_cases l
    · rfl
    · rfl
    · rfl
    · change witPoisTerm u v (witPoisBracket K a b c) = 0
      simp [witPoisTerm, h0, h1, h2]
    · rfl

private lemma witPoisBracket_witPoisMul_eq_zero {K : Type*} [Field K]
    (x y z w : Fin 5 → K) :
    witPoisBracket K x y (witPoisMul K z w) = 0 ∧
      witPoisMul K (witPoisBracket K x y z) w = 0 ∧
      witPoisMul K z (witPoisBracket K x y w) = 0 := by
  have hm0 : witPoisMul K z w 0 = 0 := rfl
  have hm1 : witPoisMul K z w 1 = 0 := rfl
  have hm2 : witPoisMul K z w 2 = 0 := rfl
  have hb1 : witPoisBracket K x y z 0 = 0 := rfl
  have hb2 : witPoisBracket K x y w 0 = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · funext l; fin_cases l
    · rfl
    · rfl
    · rfl
    · change witPoisTerm x y (witPoisMul K z w) = 0
      simp [witPoisTerm, hm0, hm1, hm2]
    · rfl
  · funext l; fin_cases l
    · rfl
    · rfl
    · rfl
    · rfl
    · change witPoisBracket K x y z 0 * w 0 = 0
      simp [hb1]
  · funext l; fin_cases l
    · rfl
    · rfl
    · rfl
    · rfl
    · change z 0 * witPoisBracket K x y w 0 = 0
      simp [hb2]

private def witUntwistedPoisson3 (K : Type*) [Field K] [CharZero K] :
    NoncommPoisson3ColorAlg (finSpanGradingP K witPoisDeg)
      (CommutationFactor.skewExpIntProd (Units.mk0 (2 : K) two_ne_zero)) where
  mul := witPoisMul K
  toLie3 :=
    { bracket := witPoisBracket K
      bracket_even := witPoisBracket_isEven K
      skew_12 := trilinear_skew12_finSpanGradingP witPoisDeg _ fun i j k ↦ by
        rw [Units.smul_def, CommutationFactor.skewExpIntProd_apply]
        funext l; fin_cases l
        · simp [witPoisBracket]
        · simp [witPoisBracket]
        · simp [witPoisBracket]
        · change witPoisTerm (stdVecP K i) (stdVecP K j) (stdVecP K k) =
            -(((Units.mk0 (2 : K) two_ne_zero) ^ ((witPoisDeg i).1 * (witPoisDeg j).2 -
              (witPoisDeg i).2 * (witPoisDeg j).1) : Kˣ) *
              witPoisTerm (stdVecP K j) (stdVecP K i) (stdVecP K k))
          rw [Units.val_zpow_eq_zpow_val]
          exact witPoisTerm_stdVecP_skew12 K i j k
        · simp [witPoisBracket]
      skew_23 := trilinear_skew23_finSpanGradingP witPoisDeg _ fun i j k ↦ by
        rw [Units.smul_def, CommutationFactor.skewExpIntProd_apply]
        funext l; fin_cases l
        · simp [witPoisBracket]
        · simp [witPoisBracket]
        · simp [witPoisBracket]
        · change witPoisTerm (stdVecP K i) (stdVecP K j) (stdVecP K k) =
            -(((Units.mk0 (2 : K) two_ne_zero) ^ ((witPoisDeg j).1 * (witPoisDeg k).2 -
              (witPoisDeg j).2 * (witPoisDeg k).1) : Kˣ) *
              witPoisTerm (stdVecP K i) (stdVecP K k) (stdVecP K j))
          rw [Units.val_zpow_eq_zpow_val]
          exact witPoisTerm_stdVecP_skew23 K i j k
        · simp [witPoisBracket]
      fundamental := fun _ _ _ _ _ x y z u v _ _ _ _ _ ↦ by
        have h1 := (witPoisBracket_comp_bracket z u v x y).2.2
        have h2 := (witPoisBracket_comp_bracket x y z u v).1
        have h3 := (witPoisBracket_comp_bracket x y u z v).2.1
        have h4 := (witPoisBracket_comp_bracket x y v z u).2.2
        rw [h1, h2, h3, h4, smul_zero, smul_zero, add_zero, add_zero] }
  mul_even := witPoisMul_isEven K
  mul_assoc := fun _ _ _ _ _ _ _ _ _ ↦ by funext l; fin_cases l <;> simp [witPoisMul]
  leibniz := fun _ _ _ _ x y z w _ _ _ _ ↦ by
    dsimp only
    have h := witPoisBracket_witPoisMul_eq_zero x y z w
    rw [h.1, h.2.1, h.2.2, smul_zero, add_zero]

private lemma diagLinPois5_comm {K : Type*} [Field K]
    (c d : Fin 5 → K) (x : Fin 5 → K) :
    diagLinPois5 c (diagLinPois5 d x) = diagLinPois5 d (diagLinPois5 c x) := by
  funext l; dsimp [diagLinPois5]; ring

private lemma witPoisMul_diag {K : Type*} [Field K] (c : Fin 5 → K)
    (hc : c 0 * c 0 = c 4) (x y : Fin 5 → K) :
    witPoisMul K (diagLinPois5 c x) (diagLinPois5 c y) = diagLinPois5 c (witPoisMul K x y) := by
  funext l; fin_cases l
  · simp [witPoisMul, diagLinPois5]
  · simp [witPoisMul, diagLinPois5]
  · simp [witPoisMul, diagLinPois5]
  · simp [witPoisMul, diagLinPois5]
  · dsimp [witPoisMul, diagLinPois5]
    calc c 0 * x 0 * (c 0 * y 0) = (c 0 * c 0) * (x 0 * y 0) := by ring
      _ = c 4 * (x 0 * y 0) := by rw [hc]

private lemma witPoisBracket_diag {K : Type*} [Field K] (c : Fin 5 → K)
    (hc : c 0 * c 1 * c 2 = c 3) (x y z : Fin 5 → K) :
    diagLinPois5 c (witPoisBracket K x y z) =
      witPoisBracket K (diagLinPois5 c x) (diagLinPois5 c y) (diagLinPois5 c z) := by
  funext l; fin_cases l
  · simp [witPoisBracket, diagLinPois5]
  · simp [witPoisBracket, diagLinPois5]
  · simp [witPoisBracket, diagLinPois5]
  · simp only [witPoisBracket, diagLinPois5, witPoisTerm, LinearMap.mk₂_apply, LinearMap.coe_mk,
      AddHom.coe_mk, show (⟨3, by omega⟩ : Fin 5) = 3 from rfl]
    rw [← hc]; ring
  · simp [witPoisBracket, diagLinPois5]

private lemma witUntwistedPoisson3_comm {K : Type*} [Field K] [CharZero K]
    {a b : ℤ × ℤ} {x y : Fin 5 → K}
    (hx : x ∈ finSpanGradingP K witPoisDeg a) (hy : y ∈ finSpanGradingP K witPoisDeg b) :
    (witUntwistedPoisson3 K).mul x y =
      CommutationFactor.skewExpIntProd (Units.mk0 (2 : K) two_ne_zero) a b •
        (witUntwistedPoisson3 K).mul y x := by
  refine Submodule.span_induction
    (p := fun x' _ ↦ (witUntwistedPoisson3 K).mul x' y =
      CommutationFactor.skewExpIntProd (Units.mk0 (2 : K) two_ne_zero) a b •
        (witUntwistedPoisson3 K).mul y x')
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_units_commP]) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ (witUntwistedPoisson3 K).mul (stdVecP K i) y' =
      CommutationFactor.skewExpIntProd (Units.mk0 (2 : K) two_ne_zero) (witPoisDeg i) b •
        (witUntwistedPoisson3 K).mul y' (stdVecP K i))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_units_commP]) hy
  rintro _ ⟨j, rfl, rfl⟩
  rw [Units.smul_def, CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val]
  exact witPoisMul_stdVecP_comm K i j

/-- Non-degenerate `(ℤ × ℤ)`-graded `K`-witness over any characteristic-zero field `K` with
non-symmetric commutation factor `skewExpIntProd 2`: there exists a regular, BiHom-commutative,
genuinely twisted (`α ≠ β`, `¬ P.IsPoisson3Color`) `3`-BiHom-Poisson color algebra `P` with both
`P.mul ≠ 0` and `P.bracket ≠ 0`. -/
theorem exists_nontrivial_noncommBiHomPoisson3_witness {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 5 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : CommutationFactor (ℤ × ℤ) K) (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε),
      let _ := h𝒢
      ¬ ε.IsSymmetric ∧ P.IsRegular ∧ P.IsBiHomCommutative ∧
        P.alpha ≠ P.beta ∧ ¬ P.IsPoisson3Color ∧
        (∃ x y, P.mul x y ≠ 0) ∧ (∃ x y z, P.bracket x y z ≠ 0) := by
  let u : Kˣ := Units.mk0 (2 : K) two_ne_zero
  let ε := CommutationFactor.skewExpIntProd u
  let 𝒢 := finSpanGradingP K witPoisDeg
  let h𝒢 : DirectSum.Decomposition 𝒢 := decompositionFinSpanGradingP K witPoisDeg
  let α : (Fin 5 → K) →ₗ[K] (Fin 5 → K) := diagLinPois5 ![2, 2, 3, 12, 4]
  let β : (Fin 5 → K) →ₗ[K] (Fin 5 → K) := diagLinPois5 ![5, 5, 7, 175, 25]
  have hcomm : ∀ x, α (β x) = β (α x) := diagLinPois5_comm _ _
  have hα_mul : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 5 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      (witUntwistedPoisson3 K).mul (α x) (α y) = α ((witUntwistedPoisson3 K).mul x y) :=
    fun _ _ _ _ _ _ ↦ witPoisMul_diag _ (by norm_num) _ _
  have hβ_mul : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 5 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      (witUntwistedPoisson3 K).mul (β x) (β y) = β ((witUntwistedPoisson3 K).mul x y) :=
    fun _ _ _ _ _ _ ↦ witPoisMul_diag _ (by norm_num) _ _
  have hα_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 5 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α ((witUntwistedPoisson3 K).toLie3.bracket x y z) =
        (witUntwistedPoisson3 K).toLie3.bracket (α x) (α y) (α z) :=
    fun _ _ _ _ _ _ _ _ _ ↦ witPoisBracket_diag _ (by norm_num) _ _ _
  have hβ_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 5 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β ((witUntwistedPoisson3 K).toLie3.bracket x y z) =
        (witUntwistedPoisson3 K).toLie3.bracket (β x) (β y) (β z) :=
    fun _ _ _ _ _ _ _ _ _ ↦ witPoisBracket_diag _ (by norm_num) _ _ _
  let P := NoncommBiHomPoisson3ColorAlg.ofPoissonTwist (witUntwistedPoisson3 K) α β
    (diagLinPois5_isEven _) (diagLinPois5_isEven _) hcomm hα_mul hβ_mul hα_br hβ_br
  have hα_bij : Function.Bijective α :=
    diagLinPois5_bijective (d := ![2⁻¹, 2⁻¹, 3⁻¹, 12⁻¹, 4⁻¹])
      (fun i ↦ by fin_cases i <;> norm_num)
  have hβ_bij : Function.Bijective β :=
    diagLinPois5_bijective (d := ![5⁻¹, 5⁻¹, 7⁻¹, 175⁻¹, 25⁻¹])
      (fun i ↦ by fin_cases i <;> norm_num)
  have hu : u ^ 2 ≠ 1 := fun h ↦ by
    have hval : ((u ^ 2 : Kˣ) : K) = 1 := congrArg Units.val h; norm_num [u] at hval
  refine ⟨𝒢, h𝒢, ε, P, CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    ⟨NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_isMultiplicative (witUntwistedPoisson3 K) α β
      (diagLinPois5_isEven _) (diagLinPois5_isEven _) hcomm hα_mul hβ_mul hα_br hβ_br,
      hα_bij, hβ_bij⟩,
    NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_isBiHomCommutative (witUntwistedPoisson3 K) α β
      (diagLinPois5_isEven _) (diagLinPois5_isEven _) hcomm hα_mul hβ_mul hα_br hβ_br
      (fun _ _ _ _ hx hy ↦ witUntwistedPoisson3_comm hx hy),
    fun hαβ ↦ by
      have h0 := congrArg (· (stdVecP K 0) 0) hαβ; norm_num [P, α, β, diagLinPois5, stdVecP] at h0,
    fun ⟨hαid, _⟩ ↦ by
      have h0 := congrArg (· (stdVecP K 0) 0) hαid; norm_num [P, α, diagLinPois5, stdVecP] at h0,
    ⟨stdVecP K 0, stdVecP K 0, fun h0 ↦ by
      have h4 := congrArg (· 4) h0
      norm_num [P, NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_mul,
        NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_alpha,
        NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_beta, twistMul_apply, witUntwistedPoisson3,
        α, β, diagLinPois5, witPoisMul, stdVecP] at h4⟩,
    ⟨stdVecP K 0, stdVecP K 1, stdVecP K 2, fun h0 ↦ by
      have h3 := congrArg (· 3) h0
      norm_num [P, NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_bracket,
        NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_alpha,
        NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_beta, twistBracket_apply, witUntwistedPoisson3,
        α, β, diagLinPois5, witPoisBracket, witPoisTerm, stdVecP] at h3⟩⟩

end Witness

end Papers.arxiv_2411_01413
