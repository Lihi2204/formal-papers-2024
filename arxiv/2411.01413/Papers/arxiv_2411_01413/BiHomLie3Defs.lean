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

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3-Lie, 3-Hom-Lie, and 3-BiHom-Lie Color Algebras, Morphisms, and Twisting

Formalization of the core definitions, specialization remarks, morphisms, the 3-dimensional
non-multiplicative example, and the twisting theorem from Section 2 of Othmen Ncib and
Sergei Silvestrov (`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.Lie3ColorAlg`,
  `Papers.arxiv_2411_01413.Lie3ColorAlg.jacobi_bihom_form`,
  `Papers.arxiv_2411_01413.Lie3ColorAlg.ofBiHom`.
- `Papers.arxiv_2411_01413.HomLie3ColorAlg`,
  `Papers.arxiv_2411_01413.HomLie3ColorAlg.IsMultiplicative`,
  `Papers.arxiv_2411_01413.HomLie3ColorAlg.IsRegular`,
  `Papers.arxiv_2411_01413.HomLie3ColorAlg.IsLie3Color`,
  `Papers.arxiv_2411_01413.HomLie3ColorAlg.ofLie3Color`,
  `Papers.arxiv_2411_01413.HomLie3ColorAlg.ofBiHom`.
- `Papers.arxiv_2411_01413.BiHomLie3ColorAlg`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.IsMultiplicative`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.IsRegular`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.IsHomLie3Color`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.IsLie3Color`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofLie3Color`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofLie3Color_isRegular`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofHomLie3Color`,
  `Papers.arxiv_2411_01413.IsBiHomLie3ColorHom`,
  `Papers.arxiv_2411_01413.IsBiHomLie3ColorHom.comp`,
  `Papers.arxiv_2411_01413.isBiHomLie3ColorHom_id`.
- `Papers.arxiv_2411_01413.exampleGrading`, `Papers.arxiv_2411_01413.exampleAlpha`,
  `Papers.arxiv_2411_01413.exampleBeta`, `Papers.arxiv_2411_01413.exampleBracket`,
  `Papers.arxiv_2411_01413.exampleNonMultBiHomLie3`,
  `Papers.arxiv_2411_01413.not_isMultiplicative_exampleNonMultBiHomLie3`.
- `Papers.arxiv_2411_01413.twistBracket`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofLie3Twist`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofLie3Twist_isMultiplicative`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 2, lines 352–452):
  - `\label{cond-hom}`, `\label{color-Jacobi-identity}`: `Lie3ColorAlg`,
    `Lie3ColorAlg.jacobi_bihom_form`.
  - `\label{Color-3-HomLieAlg}`, and
    Remark at lines 380–382: `HomLie3ColorAlg`, `HomLie3ColorAlg.ofLie3Color`, `IsLie3Color`.
  - `\label{Color-3-BiHomLieAlg}`, and Remark at lines 400–407:
    `BiHomLie3ColorAlg`, `IsHomLie3Color`, `HomLie3ColorAlg.ofBiHom`, `Lie3ColorAlg.ofBiHom`,
    `ofLie3Color`, `ofHomLie3Color`, `IsBiHomLie3ColorHom`.
  - Example at lines 415–430: `exampleNonMultBiHomLie3`.
  - `\label{thm-twist-assoc-color}`, `\label{twist-3-BiHom-Lie}`: `twistBracket`, `ofLie3Twist`.

## Formalization notes

1. `\label{Color-3-HomLieAlg}` omits `[x, y, z] = -ε(y, z) [x, z, y]` (required when passing from
   3-Hom-Lie to 3-BiHom-Lie color algebras in `ofHomLie3Color`).
2. The 3-dimensional example (lines 415–430) defines only `[e₁, e₂, e₃] = 2 e₃` with remaining
   brackets zero, which fails `\eqref{Bihom-epsilon-symm1}` (proved in
   `BiHomLie3Counterexamples.lean`). Extending via the `3 × 3` determinant yields
   `exampleNonMultBiHomLie3`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

/-! ### 1. 3-Lie, 3-Hom-Lie, and 3-BiHom-Lie color algebras -/

section CoreAlgebras

variable {R Γ g g' g'' : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup g'] [Module R g'] [AddCommGroup g''] [Module R g'']

/-- A $3$-Lie color algebra over `R` on a `Γ`-graded module `𝒢`. -/
structure Lie3ColorAlg (𝒢 : Γ → Submodule R g) (ε : CommutationFactor Γ R) where
  /-- The ternary bracket. -/
  bracket : g →ₗ[R] g →ₗ[R] g →ₗ[R] g
  /-- Evenness of `bracket`. -/
  bracket_even : IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 bracket
  /-- Skew-symmetry in the first two arguments. -/
  skew_12 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → bracket x y z = -(ε a b • bracket y x z)
  /-- Skew-symmetry in the last two arguments. -/
  skew_23 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → bracket x y z = -(ε b c • bracket x z y)
  /-- The `ε`-fundamental identity. -/
  fundamental : ∀ ⦃a b c d e : Γ⦄ ⦃x y z t u : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d → u ∈ 𝒢 e →
      bracket x y (bracket z t u) = bracket (bracket x y z) t u +
        ε (a + b) c • bracket z (bracket x y t) u + ε (a + b) (c + d) • bracket z t (bracket x y u)

/-- Extensionality for $3$-Lie color algebras. -/
@[ext]
theorem Lie3ColorAlg.ext {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    {L₁ L₂ : Lie3ColorAlg 𝒢 ε} (hb : L₁.bracket = L₂.bracket) : L₁ = L₂ := by
  cases L₁; cases L₂; cases hb; rfl

/-- A possibly non-multiplicative $3$-Hom-Lie color algebra. -/
structure HomLie3ColorAlg (𝒢 : Γ → Submodule R g) (ε : CommutationFactor Γ R) where
  /-- The ternary bracket. -/
  bracket : g →ₗ[R] g →ₗ[R] g →ₗ[R] g
  /-- The even twisting endomorphism `alpha`. -/
  alpha : g →ₗ[R] g
  /-- Evenness of `bracket`. -/
  bracket_even : IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 bracket
  /-- Evenness of `alpha`. -/
  alpha_even : IsEvenLinear 𝒢 𝒢 alpha
  /-- Skew-symmetry in the first two arguments. -/
  skew_12 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → bracket x y z = -(ε a b • bracket y x z)
  /-- The `ε`-$3$-Hom-Jacobi identity. -/
  hom_jacobi : ∀ ⦃a b c d e : Γ⦄ ⦃x y z u v : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → u ∈ 𝒢 d → v ∈ 𝒢 e →
      bracket (alpha x) (alpha y) (bracket z u v) =
        ε (a + b + c) (d + e) • bracket (alpha u) (alpha v) (bracket x y z) -
          (ε (a + b) (c + e) * ε d e) • bracket (alpha z) (alpha v) (bracket x y u) +
          ε (a + b) (c + d) • bracket (alpha z) (alpha u) (bracket x y v)

/-- Extensionality for $3$-Hom-Lie color algebras. -/
@[ext]
theorem HomLie3ColorAlg.ext {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    {H₁ H₂ : HomLie3ColorAlg 𝒢 ε} (hb : H₁.bracket = H₂.bracket) (hα : H₁.alpha = H₂.alpha) :
    H₁ = H₂ := by
  cases H₁; cases H₂; cases hb; cases hα; rfl

/-- Multiplicativity of a $3$-Hom-Lie color algebra. -/
def HomLie3ColorAlg.IsMultiplicative {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (H : HomLie3ColorAlg 𝒢 ε) : Prop :=
  ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    H.alpha (H.bracket x y z) = H.bracket (H.alpha x) (H.alpha y) (H.alpha z)

/-- Definitional unfolding of `HomLie3ColorAlg.IsMultiplicative`. -/
theorem HomLie3ColorAlg.isMultiplicative_def {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (H : HomLie3ColorAlg 𝒢 ε) :
    H.IsMultiplicative = (∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      H.alpha (H.bracket x y z) = H.bracket (H.alpha x) (H.alpha y) (H.alpha z)) := rfl

/-- Characterization of `HomLie3ColorAlg.IsMultiplicative` with explicit quantifiers. -/
@[simp, grind =]
theorem HomLie3ColorAlg.isMultiplicative_iff {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} {H : HomLie3ColorAlg 𝒢 ε} :
    H.IsMultiplicative ↔ ∀ (a b c : Γ) (x y z : g), x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      H.alpha (H.bracket x y z) = H.bracket (H.alpha x) (H.alpha y) (H.alpha z) :=
  ⟨fun h _ _ _ _ _ _ hx hy hz ↦ h hx hy hz, fun h _ _ _ _ _ _ hx hy hz ↦ h _ _ _ _ _ _ hx hy hz⟩

/-- Regularity of a $3$-Hom-Lie color algebra: multiplicativity and bijective `alpha`. -/
def HomLie3ColorAlg.IsRegular {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (H : HomLie3ColorAlg 𝒢 ε) : Prop := H.IsMultiplicative ∧ Function.Bijective H.alpha

/-- Definitional unfolding of `HomLie3ColorAlg.IsRegular`. -/
theorem HomLie3ColorAlg.isRegular_def {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (H : HomLie3ColorAlg 𝒢 ε) :
    H.IsRegular = (H.IsMultiplicative ∧ Function.Bijective H.alpha) := rfl

/-- Untwisted $3$-Lie color condition on a $3$-Hom-Lie color algebra: `α = id`. -/
def HomLie3ColorAlg.IsLie3Color {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (H : HomLie3ColorAlg 𝒢 ε) : Prop := H.alpha = LinearMap.id

/-- Definitional unfolding of `HomLie3ColorAlg.IsLie3Color`. -/
theorem HomLie3ColorAlg.isLie3Color_def {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (H : HomLie3ColorAlg 𝒢 ε) : H.IsLie3Color = (H.alpha = LinearMap.id) := rfl

/-- Characterization of `HomLie3ColorAlg.IsLie3Color`. -/
@[simp, grind =]
theorem HomLie3ColorAlg.isLie3Color_iff {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    {H : HomLie3ColorAlg 𝒢 ε} : H.IsLie3Color ↔ H.alpha = LinearMap.id := Iff.rfl

/-- A possibly non-multiplicative $3$-BiHom-Lie color algebra. -/
structure BiHomLie3ColorAlg (𝒢 : Γ → Submodule R g) (ε : CommutationFactor Γ R) where
  /-- The ternary bracket. -/
  bracket : g →ₗ[R] g →ₗ[R] g →ₗ[R] g
  /-- The first even twisting endomorphism `alpha`. -/
  alpha : g →ₗ[R] g
  /-- The second even twisting endomorphism `beta`. -/
  beta : g →ₗ[R] g
  /-- Evenness of `bracket`. -/
  bracket_even : IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 bracket
  /-- Evenness of `alpha`. -/
  alpha_even : IsEvenLinear 𝒢 𝒢 alpha
  /-- Evenness of `beta`. -/
  beta_even : IsEvenLinear 𝒢 𝒢 beta
  /-- BiHom-skew-symmetry in the first two arguments. -/
  skew_12 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    bracket (beta x) (beta y) (alpha z) = -(ε a b • bracket (beta y) (beta x) (alpha z))
  /-- BiHom-skew-symmetry in the last two arguments. -/
  skew_23 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    bracket (beta x) (beta y) (alpha z) = -(ε b c • bracket (beta x) (beta z) (alpha y))
  /-- The `ε`-$3$-BiHom-Jacobi identity. -/
  bihom_jacobi : ∀ ⦃a b c d e : Γ⦄ ⦃x y z u v : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → u ∈ 𝒢 d → v ∈ 𝒢 e →
      bracket (beta (beta x)) (beta (beta y)) (bracket (beta z) (beta u) (alpha v)) =
        ε (a + b + c) (d + e) •
            bracket (beta (beta u)) (beta (beta v)) (bracket (beta x) (beta y) (alpha z)) -
          (ε (a + b) (c + e) * ε d e) •
            bracket (beta (beta z)) (beta (beta v)) (bracket (beta x) (beta y) (alpha u)) +
          ε (a + b) (c + d) •
            bracket (beta (beta z)) (beta (beta u)) (bracket (beta x) (beta y) (alpha v))

/-- Extensionality for $3$-BiHom-Lie color algebras. -/
@[ext]
theorem BiHomLie3ColorAlg.ext {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    {A₁ A₂ : BiHomLie3ColorAlg 𝒢 ε}
    (hb : A₁.bracket = A₂.bracket) (hα : A₁.alpha = A₂.alpha) (hβ : A₁.beta = A₂.beta) :
    A₁ = A₂ := by
  cases A₁; cases A₂; cases hb; cases hα; cases hβ; rfl

/-- Multiplicativity of a $3$-BiHom-Lie color algebra. -/
structure BiHomLie3ColorAlg.IsMultiplicative {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) : Prop where
  /-- Commutation of `alpha` and `beta`. -/
  comm : A.alpha.comp A.beta = A.beta.comp A.alpha
  /-- `alpha` preserves the bracket on homogeneous elements. -/
  alpha_bracket : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    A.alpha (A.bracket x y z) = A.bracket (A.alpha x) (A.alpha y) (A.alpha z)
  /-- `beta` preserves the bracket on homogeneous elements. -/
  beta_bracket : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    A.beta (A.bracket x y z) = A.bracket (A.beta x) (A.beta y) (A.beta z)

/-- Regularity of a $3$-BiHom-Lie color algebra: multiplicativity and bijective `alpha, beta`. -/
structure BiHomLie3ColorAlg.IsRegular {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) : Prop extends A.IsMultiplicative where
  /-- Bijectivity of `alpha`. -/
  alpha_bijective : Function.Bijective A.alpha
  /-- Bijectivity of `beta`. -/
  beta_bijective : Function.Bijective A.beta

/-- Reduction to $3$-Hom-Lie color algebras (`α = β`). -/
def BiHomLie3ColorAlg.IsHomLie3Color {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) : Prop := A.alpha = A.beta

/-- Definitional unfolding of `BiHomLie3ColorAlg.IsHomLie3Color`. -/
theorem BiHomLie3ColorAlg.isHomLie3Color_def {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) :
    A.IsHomLie3Color = (A.alpha = A.beta) := rfl

/-- Characterization of `BiHomLie3ColorAlg.IsHomLie3Color`. -/
@[simp, grind =]
theorem BiHomLie3ColorAlg.isHomLie3Color_iff {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε} :
    A.IsHomLie3Color ↔ A.alpha = A.beta := Iff.rfl

/-- Untwisted $3$-Lie color algebra condition: `α = id` and `β = id`. -/
def BiHomLie3ColorAlg.IsLie3Color {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) : Prop := A.alpha = LinearMap.id ∧ A.beta = LinearMap.id

/-- Definitional unfolding of `BiHomLie3ColorAlg.IsLie3Color`. -/
theorem BiHomLie3ColorAlg.isLie3Color_def {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) :
    A.IsLie3Color = (A.alpha = LinearMap.id ∧ A.beta = LinearMap.id) := rfl

/-- Characterization of `BiHomLie3ColorAlg.IsLie3Color`. -/
@[simp, grind =]
theorem BiHomLie3ColorAlg.isLie3Color_iff {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε} :
    A.IsLie3Color ↔ A.alpha = LinearMap.id ∧ A.beta = LinearMap.id := Iff.rfl

/-- An untwisted $3$-BiHom-Lie color algebra (`α = id`, `β = id`) is regular. -/
theorem BiHomLie3ColorAlg.IsLie3Color.isRegular {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε} (hA : A.IsLie3Color) :
    A.IsRegular where
  comm := by rw [hA.1, hA.2]
  alpha_bracket _ _ _ _ _ _ _ _ _ := by simp [hA.1]
  beta_bracket _ _ _ _ _ _ _ _ _ := by simp [hA.2]
  alpha_bijective := by rw [hA.1]; exact Function.bijective_id
  beta_bijective := by rw [hA.2]; exact Function.bijective_id

/-- An untwisted $3$-BiHom-Lie color algebra (`α = id`, `β = id`) recovers a `Lie3ColorAlg`. -/
def Lie3ColorAlg.ofBiHom {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (hA : A.IsLie3Color) : Lie3ColorAlg 𝒢 ε where
  bracket := A.bracket
  bracket_even := A.bracket_even
  skew_12 _ _ _ x y z hx hy hz := by
    have hα : A.alpha = LinearMap.id := hA.1; have hβ : A.beta = LinearMap.id := hA.2
    simpa only [hα, hβ, LinearMap.id_apply] using A.skew_12 hx hy hz
  skew_23 _ _ _ x y z hx hy hz := by
    have hα : A.alpha = LinearMap.id := hA.1; have hβ : A.beta = LinearMap.id := hA.2
    simpa only [hα, hβ, LinearMap.id_apply] using A.skew_23 hx hy hz
  fundamental a b c d e x y z t u hx hy hz ht hu := by
    have hα : A.alpha = LinearMap.id := hA.1; have hβ : A.beta = LinearMap.id := hA.2
    have hj := A.bihom_jacobi hx hy hz ht hu
    simp only [hα, hβ, LinearMap.id_apply] at hj
    have hxyz := A.bracket_even hx hy hz
    have hxyt := A.bracket_even hx hy ht
    have h1 : ε (a + b + c) (d + e) • A.bracket t u (A.bracket x y z) =
        A.bracket (A.bracket x y z) t u := by
      have hs1 := A.skew_23 ht hu hxyz
      have hs2 := A.skew_12 ht hxyz hu
      simp only [hα, hβ, LinearMap.id_apply] at hs1 hs2
      rw [hs1, hs2]
      simp only [smul_neg, neg_neg, smul_smul]
      rw [← ε.map_add_left, add_comm e d, ε.mul_swap, one_smul]
    have h2 : (ε (a + b) (c + e) * ε d e) • A.bracket z u (A.bracket x y t) =
        -(ε (a + b) c • A.bracket z (A.bracket x y t) u) := by
      have hs2 := A.skew_23 hz hu hxyt
      simp only [hα, hβ, LinearMap.id_apply] at hs2
      rw [hs2, smul_neg, smul_smul]
      congr 2
      simp only [ε.map_add_left, ε.map_add_right]
      have hde : ε d e * ε e d = 1 := ε.mul_swap d e
      have hea : ε (a + b) e * ε e (a + b) = 1 := ε.mul_swap (a + b) e
      rw [ε.map_add_left, ε.map_add_right] at hea
      calc ε a c * ε a e * (ε b c * ε b e) * ε d e * (ε e a * ε e b * ε e d)
          = (ε a c * ε b c) * ((ε a e * ε b e) * (ε e a * ε e b)) * (ε d e * ε e d) := by
            simp only [mul_assoc, mul_left_comm]
        _ = ε a c * ε b c := by
            have hea' : (ε a e * ε b e) * (ε e a * ε e b) = 1 := by
              simpa only [mul_assoc, mul_left_comm, mul_comm] using hea
            rw [hea', hde, mul_one, mul_one]
    rw [hj, h1, h2, sub_neg_eq_add]

/-- Underlying bracket of `Lie3ColorAlg.ofBiHom`. -/
@[simp]
theorem Lie3ColorAlg.ofBiHom_bracket {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (hA : A.IsLie3Color) :
    (Lie3ColorAlg.ofBiHom A hA).bracket = A.bracket := rfl

/-- Predicate that `f : g →ₗ[R] g'` is a morphism of $3$-BiHom-Lie color algebras `A → B`. -/
structure IsBiHomLie3ColorHom {𝒢 : Γ → Submodule R g} {𝒢' : Γ → Submodule R g'}
    {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (B : BiHomLie3ColorAlg 𝒢' ε) (f : g →ₗ[R] g') : Prop where
  /-- Evenness of `f`. -/
  even : IsEvenLinear 𝒢 𝒢' f
  /-- Intertwining with `alpha`. -/
  map_alpha : f.comp A.alpha = B.alpha.comp f
  /-- Intertwining with `beta`. -/
  map_beta : f.comp A.beta = B.beta.comp f
  /-- Preservation of the ternary bracket on homogeneous elements. -/
  map_bracket : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    f (A.bracket x y z) = B.bracket (f x) (f y) (f z)

/-- Identity morphism of $3$-BiHom-Lie color algebras. -/
theorem isBiHomLie3ColorHom_id {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) : IsBiHomLie3ColorHom A A LinearMap.id :=
  ⟨isEvenLinear_id 𝒢, rfl, rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩

/-- Composition of morphisms of $3$-BiHom-Lie color algebras. -/
theorem IsBiHomLie3ColorHom.comp {𝒢 : Γ → Submodule R g} {𝒢' : Γ → Submodule R g'}
    {𝒢'' : Γ → Submodule R g''} {ε : CommutationFactor Γ R}
    {A : BiHomLie3ColorAlg 𝒢 ε} {B : BiHomLie3ColorAlg 𝒢' ε} {C : BiHomLie3ColorAlg 𝒢'' ε}
    {h : g' →ₗ[R] g''} {f : g →ₗ[R] g'}
    (hh : IsBiHomLie3ColorHom B C h) (hf : IsBiHomLie3ColorHom A B f) :
    IsBiHomLie3ColorHom A C (h.comp f) where
  even := hh.even.comp hf.even
  map_alpha := by
    ext x
    have hfα := LinearMap.congr_fun hf.map_alpha x
    have hhα := LinearMap.congr_fun hh.map_alpha (f x)
    simp only [LinearMap.comp_apply] at hfα hhα ⊢
    rw [hfα, hhα]
  map_beta := by
    ext x
    have hfβ := LinearMap.congr_fun hf.map_beta x
    have hhβ := LinearMap.congr_fun hh.map_beta (f x)
    simp only [LinearMap.comp_apply] at hfβ hhβ ⊢
    rw [hfβ, hhβ]
  map_bracket _ _ _ x y z hx hy hz := by
    simp only [LinearMap.comp_apply, hf.map_bracket hx hy hz,
      hh.map_bracket (hf.even hx) (hf.even hy) (hf.even hz)]

/-- Rewriting the `ε`-fundamental identity of a $3$-Lie color algebra into $3$-BiHom-Jacobi form. -/
theorem Lie3ColorAlg.jacobi_bihom_form {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (L : Lie3ColorAlg 𝒢 ε) {a b c d e : Γ} {x y z u v : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) (hu : u ∈ 𝒢 d) (hv : v ∈ 𝒢 e) :
    L.bracket x y (L.bracket z u v) =
      ε (a + b + c) (d + e) • L.bracket u v (L.bracket x y z) -
        (ε (a + b) (c + e) * ε d e) • L.bracket z v (L.bracket x y u) +
        ε (a + b) (c + d) • L.bracket z u (L.bracket x y v) := by
  have h1 : L.bracket (L.bracket x y z) u v =
      ε (a + b + c) (d + e) • L.bracket u v (L.bracket x y z) := by
    have hxyz := L.bracket_even hx hy hz
    rw [L.skew_12 hxyz hu hv, L.skew_23 hu hxyz hv, smul_neg, neg_neg, smul_smul, ← ε.map_add_right]
  have h2 : ε (a + b) c • L.bracket z (L.bracket x y u) v =
      -((ε (a + b) (c + e) * ε d e) • L.bracket z v (L.bracket x y u)) := by
    rw [L.skew_23 hz (L.bracket_even hx hy hu) hv, smul_neg, smul_smul]; congr 2
    simp only [ε.map_add_left, ε.map_add_right]; simp [mul_assoc, mul_left_comm]
  rw [L.fundamental hx hy hz hu hv, h1, h2, ← sub_eq_add_neg]

/-- Every $3$-Lie color algebra defines a $3$-Hom-Lie color algebra with identity twisting map. -/
def HomLie3ColorAlg.ofLie3Color {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (L : Lie3ColorAlg 𝒢 ε) : HomLie3ColorAlg 𝒢 ε where
  bracket := L.bracket; alpha := LinearMap.id; bracket_even := L.bracket_even
  alpha_even := isEvenLinear_id 𝒢; skew_12 := L.skew_12
  hom_jacobi _ _ _ _ _ _ _ _ _ _ hx hy hz hu hv := L.jacobi_bihom_form hx hy hz hu hv

/-- Bracket of `HomLie3ColorAlg.ofLie3Color`. -/
@[simp]
theorem HomLie3ColorAlg.ofLie3Color_bracket {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (L : Lie3ColorAlg 𝒢 ε) : (HomLie3ColorAlg.ofLie3Color L).bracket = L.bracket := rfl

/-- Twisting map of `HomLie3ColorAlg.ofLie3Color`. -/
@[simp]
theorem HomLie3ColorAlg.ofLie3Color_alpha {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (L : Lie3ColorAlg 𝒢 ε) : (HomLie3ColorAlg.ofLie3Color L).alpha = LinearMap.id := rfl

/-- Every $3$-Lie color algebra defines a $3$-BiHom-Lie color algebra with identity twisting
maps. -/
def BiHomLie3ColorAlg.ofLie3Color {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (L : Lie3ColorAlg 𝒢 ε) : BiHomLie3ColorAlg 𝒢 ε where
  bracket := L.bracket; alpha := LinearMap.id; beta := LinearMap.id
  bracket_even := L.bracket_even; alpha_even := isEvenLinear_id 𝒢
  beta_even := isEvenLinear_id 𝒢; skew_12 := L.skew_12; skew_23 := L.skew_23
  bihom_jacobi _ _ _ _ _ _ _ _ _ _ hx hy hz hu hv := L.jacobi_bihom_form hx hy hz hu hv

/-- Bracket of `BiHomLie3ColorAlg.ofLie3Color`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofLie3Color_bracket {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (L : Lie3ColorAlg 𝒢 ε) : (BiHomLie3ColorAlg.ofLie3Color L).bracket = L.bracket := rfl

/-- First twisting map of `BiHomLie3ColorAlg.ofLie3Color`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofLie3Color_alpha {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (L : Lie3ColorAlg 𝒢 ε) : (BiHomLie3ColorAlg.ofLie3Color L).alpha = LinearMap.id := rfl

/-- Second twisting map of `BiHomLie3ColorAlg.ofLie3Color`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofLie3Color_beta {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (L : Lie3ColorAlg 𝒢 ε) : (BiHomLie3ColorAlg.ofLie3Color L).beta = LinearMap.id := rfl

/-- The $3$-BiHom-Lie color algebra associated to a $3$-Lie color algebra is regular. -/
theorem BiHomLie3ColorAlg.ofLie3Color_isRegular {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (L : Lie3ColorAlg 𝒢 ε) :
    (BiHomLie3ColorAlg.ofLie3Color L).IsRegular :=
  (BiHomLie3ColorAlg.IsLie3Color.isRegular ⟨rfl, rfl⟩)

/-- A $3$-Hom-Lie color algebra satisfying `skew_23` defines a $3$-BiHom-Lie color algebra with
`beta = alpha`. -/
def BiHomLie3ColorAlg.ofHomLie3Color {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (H : HomLie3ColorAlg 𝒢 ε) (hskew23 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → H.bracket x y z = -(ε b c • H.bracket x z y)) :
    BiHomLie3ColorAlg 𝒢 ε where
  bracket := H.bracket; alpha := H.alpha; beta := H.alpha
  bracket_even := H.bracket_even; alpha_even := H.alpha_even; beta_even := H.alpha_even
  skew_12 _ _ _ _ _ _ hx hy hz := H.skew_12 (H.alpha_even hx) (H.alpha_even hy) (H.alpha_even hz)
  skew_23 _ _ _ _ _ _ hx hy hz := hskew23 (H.alpha_even hx) (H.alpha_even hy) (H.alpha_even hz)
  bihom_jacobi _ _ _ _ _ _ _ _ _ _ hx hy hz hu hv := H.hom_jacobi (H.alpha_even hx)
    (H.alpha_even hy) (H.alpha_even hz) (H.alpha_even hu) (H.alpha_even hv)

/-- Bracket of `BiHomLie3ColorAlg.ofHomLie3Color`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofHomLie3Color_bracket {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (H : HomLie3ColorAlg 𝒢 ε)
    (hskew23 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → H.bracket x y z = -(ε b c • H.bracket x z y)) :
    (BiHomLie3ColorAlg.ofHomLie3Color H hskew23).bracket = H.bracket := rfl

/-- First twisting map of `BiHomLie3ColorAlg.ofHomLie3Color`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofHomLie3Color_alpha {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (H : HomLie3ColorAlg 𝒢 ε)
    (hskew23 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → H.bracket x y z = -(ε b c • H.bracket x z y)) :
    (BiHomLie3ColorAlg.ofHomLie3Color H hskew23).alpha = H.alpha := rfl

/-- Second twisting map of `BiHomLie3ColorAlg.ofHomLie3Color`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofHomLie3Color_beta {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (H : HomLie3ColorAlg 𝒢 ε)
    (hskew23 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → H.bracket x y z = -(ε b c • H.bracket x z y)) :
    (BiHomLie3ColorAlg.ofHomLie3Color H hskew23).beta = H.alpha := rfl

/-- A $3$-BiHom-Lie color algebra with `alpha = beta` and surjective `alpha` recovers a
$3$-Hom-Lie color algebra. -/
def HomLie3ColorAlg.ofBiHom [DecidableEq Γ] {𝒢 : Γ → Submodule R g} [DirectSum.Decomposition 𝒢]
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (heq : A.alpha = A.beta)
    (hsurj : Function.Surjective A.alpha) : HomLie3ColorAlg 𝒢 ε where
  bracket := A.bracket; alpha := A.alpha
  bracket_even := A.bracket_even; alpha_even := A.alpha_even
  skew_12 _ _ _ _ _ _ hx hy hz := by
    obtain ⟨x', hx', rfl⟩ := A.alpha_even.surjective_on_piece hsurj _ _ hx
    obtain ⟨y', hy', rfl⟩ := A.alpha_even.surjective_on_piece hsurj _ _ hy
    obtain ⟨z', hz', rfl⟩ := A.alpha_even.surjective_on_piece hsurj _ _ hz
    simpa only [heq] using A.skew_12 hx' hy' hz'
  hom_jacobi _ _ _ _ _ _ _ _ _ _ hx hy hz hu hv := by
    obtain ⟨x', hx', rfl⟩ := A.alpha_even.surjective_on_piece hsurj _ _ hx
    obtain ⟨y', hy', rfl⟩ := A.alpha_even.surjective_on_piece hsurj _ _ hy
    obtain ⟨z', hz', rfl⟩ := A.alpha_even.surjective_on_piece hsurj _ _ hz
    obtain ⟨u', hu', rfl⟩ := A.alpha_even.surjective_on_piece hsurj _ _ hu
    obtain ⟨v', hv', rfl⟩ := A.alpha_even.surjective_on_piece hsurj _ _ hv
    simpa only [heq] using A.bihom_jacobi hx' hy' hz' hu' hv'

/-- Bracket of `HomLie3ColorAlg.ofBiHom`. -/
@[simp]
theorem HomLie3ColorAlg.ofBiHom_bracket [DecidableEq Γ] {𝒢 : Γ → Submodule R g}
    [DirectSum.Decomposition 𝒢] {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (heq : A.alpha = A.beta)
    (hsurj : Function.Surjective A.alpha) :
    (HomLie3ColorAlg.ofBiHom A heq hsurj).bracket = A.bracket := rfl

/-- Twisting map of `HomLie3ColorAlg.ofBiHom`. -/
@[simp]
theorem HomLie3ColorAlg.ofBiHom_alpha [DecidableEq Γ] {𝒢 : Γ → Submodule R g}
    [DirectSum.Decomposition 𝒢] {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (heq : A.alpha = A.beta)
    (hsurj : Function.Surjective A.alpha) :
    (HomLie3ColorAlg.ofBiHom A heq hsurj).alpha = A.alpha := rfl

end CoreAlgebras

/-! ### 2. Three-dimensional non-multiplicative example -/

section NonMultiplicativeExample

/-- The `ZMod 2`-grading on `Fin 3 → ℚ` with `g₀ = ⟨e₁, e₂⟩` and `g₁ = ⟨e₃⟩`. -/
def exampleGrading (a : ZMod 2) : Submodule ℚ (Fin 3 → ℚ) :=
  if a = 0 then
    { carrier := {v | v 2 = 0}, zero_mem' := rfl
      add_mem' := fun {x y} hx hy ↦ by change x 2 + y 2 = 0; simp_all
      smul_mem' := fun c {x} hx ↦ by change c * x 2 = 0; simp_all }
  else
    { carrier := {v | v 0 = 0 ∧ v 1 = 0}, zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {x y} hx hy ↦
        ⟨by change x 0 + y 0 = 0; simp_all, by change x 1 + y 1 = 0; simp_all⟩
      smul_mem' := fun c {x} hx ↦
        ⟨by change c * x 0 = 0; simp_all, by change c * x 1 = 0; simp_all⟩ }

/-- Membership characterization for the degree-`0` piece of `exampleGrading`. -/
@[simp]
theorem mem_exampleGrading_zero {v : Fin 3 → ℚ} : v ∈ exampleGrading 0 ↔ v 2 = 0 := by
  simp [exampleGrading]

/-- Membership characterization for the degree-`1` piece of `exampleGrading`. -/
@[simp]
theorem mem_exampleGrading_one {v : Fin 3 → ℚ} : v ∈ exampleGrading 1 ↔ v 0 = 0 ∧ v 1 = 0 := by
  simp [exampleGrading]

/-- The linear twisting map `α` of the $3$-dimensional non-multiplicative example. -/
def exampleAlpha : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![v 1, v 1, v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Pointwise evaluation of `exampleAlpha`. -/
@[simp]
theorem exampleAlpha_apply (v : Fin 3 → ℚ) : exampleAlpha v = ![v 1, v 1, v 2] := rfl

/-- The linear twisting map `β` of the $3$-dimensional non-multiplicative example. -/
def exampleBeta : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![-v 1, -v 1, v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Pointwise evaluation of `exampleBeta`. -/
@[simp]
theorem exampleBeta_apply (v : Fin 3 → ℚ) : exampleBeta v = ![-v 1, -v 1, v 2] := rfl

/-- The skew-symmetric determinant-type ternary bracket of the $3$-dimensional example. -/
def exampleBracket : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y ↦
      { toFun := fun z ↦ ![0, 0, 2 * (x 0 * (y 1 * z 2 - y 2 * z 1) -
          x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0))]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring })
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp; ring)

private lemma exampleBracket_beta_beta_alpha (x y z : Fin 3 → ℚ) :
    exampleBracket (exampleBeta x) (exampleBeta y) (exampleAlpha z) = 0 := by
  ext i; fin_cases i <;> simp [exampleBracket, exampleAlpha, exampleBeta]

/-- A $3$-dimensional `ZMod 2`-graded non-multiplicative $3$-BiHom-Lie color algebra over `ℚ`
extending `[e₁, e₂, e₃] = 2 e₃` skew-symmetrically via the $3 \times 3$ determinant. -/
def exampleNonMultBiHomLie3 :
    BiHomLie3ColorAlg exampleGrading (CommutationFactor.koszulZMod2 ℚ) where
  bracket := exampleBracket; alpha := exampleAlpha; beta := exampleBeta
  bracket_even a b c x y z hx hy hz := by
    have h0 : ∀ v, v ∈ exampleGrading 0 ↔ v 2 = 0 := fun _ ↦ by simp [exampleGrading]
    have h1 : ∀ v, v ∈ exampleGrading 1 ↔ v 0 = 0 ∧ v 1 = 0 := fun _ ↦ by simp [exampleGrading]
    fin_cases a <;> fin_cases b <;> fin_cases c
    · change x ∈ exampleGrading 0 at hx; change y ∈ exampleGrading 0 at hy
      change z ∈ exampleGrading 0 at hz; change exampleBracket x y z ∈ exampleGrading 0
      rw [h0] at hx hy hz ⊢; simp [exampleBracket, hx, hy, hz]
    · change exampleBracket x y z ∈ exampleGrading 1; rw [h1]; exact ⟨rfl, rfl⟩
    · change exampleBracket x y z ∈ exampleGrading 1; rw [h1]; exact ⟨rfl, rfl⟩
    · change x ∈ exampleGrading 0 at hx; change y ∈ exampleGrading 1 at hy
      change z ∈ exampleGrading 1 at hz; change exampleBracket x y z ∈ exampleGrading 0
      rw [h0] at hx ⊢; rw [h1] at hy hz; simp [exampleBracket, hx, hy.1, hy.2, hz.1, hz.2]
    · change exampleBracket x y z ∈ exampleGrading 1; rw [h1]; exact ⟨rfl, rfl⟩
    · change x ∈ exampleGrading 1 at hx; change y ∈ exampleGrading 0 at hy
      change z ∈ exampleGrading 1 at hz; change exampleBracket x y z ∈ exampleGrading 0
      rw [h1] at hx hz; rw [h0] at hy ⊢; simp [exampleBracket, hx.1, hx.2, hy, hz.1, hz.2]
    · change x ∈ exampleGrading 1 at hx; change y ∈ exampleGrading 1 at hy
      change z ∈ exampleGrading 0 at hz; change exampleBracket x y z ∈ exampleGrading 0
      rw [h1] at hx hy; rw [h0] at hz ⊢; simp [exampleBracket, hx.1, hx.2, hy.1, hy.2]
    · change exampleBracket x y z ∈ exampleGrading 1; rw [h1]; exact ⟨rfl, rfl⟩
  alpha_even a x hx := by
    have h0 : ∀ v, v ∈ exampleGrading 0 ↔ v 2 = 0 := fun _ ↦ by simp [exampleGrading]
    have h1 : ∀ v, v ∈ exampleGrading 1 ↔ v 0 = 0 ∧ v 1 = 0 := fun _ ↦ by simp [exampleGrading]
    fin_cases a
    · change x ∈ exampleGrading 0 at hx; change exampleAlpha x ∈ exampleGrading 0
      rw [h0] at hx ⊢; simpa [exampleAlpha] using hx
    · change x ∈ exampleGrading 1 at hx; change exampleAlpha x ∈ exampleGrading 1
      rw [h1] at hx ⊢; simp [exampleAlpha, hx.2]
  beta_even a x hx := by
    have h0 : ∀ v, v ∈ exampleGrading 0 ↔ v 2 = 0 := fun _ ↦ by simp [exampleGrading]
    have h1 : ∀ v, v ∈ exampleGrading 1 ↔ v 0 = 0 ∧ v 1 = 0 := fun _ ↦ by simp [exampleGrading]
    fin_cases a
    · change x ∈ exampleGrading 0 at hx; change exampleBeta x ∈ exampleGrading 0
      rw [h0] at hx ⊢; simpa [exampleBeta] using hx
    · change x ∈ exampleGrading 1 at hx; change exampleBeta x ∈ exampleGrading 1
      rw [h1] at hx ⊢; simp [exampleBeta, hx.2]
  skew_12 _ _ _ x y z _ _ _ := by simp only [exampleBracket_beta_beta_alpha, smul_zero, neg_zero]
  skew_23 _ _ _ x y z _ _ _ := by simp only [exampleBracket_beta_beta_alpha, smul_zero, neg_zero]
  bihom_jacobi _ _ _ _ _ x y z u v _ _ _ _ _ := by
    simp only [exampleBracket_beta_beta_alpha, map_zero, smul_zero, sub_self, add_zero]

/-- On the standard basis, `exampleNonMultBiHomLie3` satisfies `[e₁, e₂, e₃] = 2 e₃`. -/
theorem exampleNonMultBiHomLie3_bracket_basis :
    exampleNonMultBiHomLie3.bracket (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) =
      (2 : ℚ) • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp [exampleNonMultBiHomLie3, exampleBracket]

/-- The $3$-dimensional example `exampleNonMultBiHomLie3` is non-multiplicative. -/
theorem not_isMultiplicative_exampleNonMultBiHomLie3 :
    ¬ exampleNonMultBiHomLie3.IsMultiplicative := by
  intro hmult
  have he1 : (Pi.single 0 (1 : ℚ) : Fin 3 → ℚ) ∈ exampleGrading 0 := by simp [exampleGrading]
  have he2 : (Pi.single 1 (1 : ℚ) : Fin 3 → ℚ) ∈ exampleGrading 0 := by simp [exampleGrading]
  have he3 : (Pi.single 2 (1 : ℚ) : Fin 3 → ℚ) ∈ exampleGrading 1 := by simp [exampleGrading]
  have h2 := congrFun (hmult.alpha_bracket he1 he2 he3) 2
  change exampleAlpha (exampleBracket (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)) 2 =
    exampleBracket (exampleAlpha (Pi.single 0 1)) (exampleAlpha (Pi.single 1 1))
      (exampleAlpha (Pi.single 2 1)) 2 at h2
  norm_num [exampleBracket, exampleAlpha] at h2

end NonMultiplicativeExample

/-! ### 3. Twisting construction from a 3-Lie color algebra -/

section TwistConstruction

variable {R Γ g : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup g] [Module R g]
  {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}

/-- The twisted ternary bracket `[x, y, z]_{α, β} = [α x, α y, β z]`. -/
def twistBracket (L : Lie3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g) : g →ₗ[R] g →ₗ[R] g →ₗ[R] g :=
  LinearMap.mk₂ R (fun x y ↦ (L.bracket (α x) (α y)).comp β)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

/-- Evaluation of `twistBracket` at `x, y, z`. -/
@[simp, grind =]
theorem twistBracket_apply (L : Lie3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g) (x y z : g) :
    twistBracket L α β x y z = L.bracket (α x) (α y) (β z) := rfl

/-- Twisting a $3$-Lie color algebra `L` by two commuting even endomorphisms `α, β` (with `β` a
morphism of `L`) produces a $3$-BiHom-Lie color algebra `(g, [·,·,·]_{α,β}, ε, α, β)`. -/
def BiHomLie3ColorAlg.ofLie3Twist (L : Lie3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα_even : IsEvenLinear 𝒢 𝒢 α) (hβ_even : IsEvenLinear 𝒢 𝒢 β) (hcomm : α.comp β = β.comp α)
    (hβ_hom : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (L.bracket x y z) = L.bracket (β x) (β y) (β z)) : BiHomLie3ColorAlg 𝒢 ε where
  bracket := twistBracket L α β; alpha := α; beta := β
  bracket_even _ _ _ _ _ _ hx hy hz := L.bracket_even (hα_even hx) (hα_even hy) (hβ_even hz)
  alpha_even := hα_even; beta_even := hβ_even
  skew_12 _ _ _ _ _ _ hx hy hz :=
    L.skew_12 (hα_even (hβ_even hx)) (hα_even (hβ_even hy)) (hβ_even (hα_even hz))
  skew_23 _ _ _ x y z hx hy hz := by
    have hc : ∀ w, α (β w) = β (α w) := fun w ↦ LinearMap.congr_fun hcomm w
    simp only [twistBracket_apply]
    rw [L.skew_23 (hα_even (hβ_even hx)) (hα_even (hβ_even hy)) (hβ_even (hα_even hz)),
      ← hc z, hc y]
  bihom_jacobi _ _ _ _ _ x y z u v hx hy hz hu hv := by
    have hc : ∀ w, α (β w) = β (α w) := fun w ↦ LinearMap.congr_fun hcomm w
    have hs : ∀ ⦃p q r s t : Γ⦄ ⦃x₁ y₁ z₁ u₁ v₁ : g⦄,
        x₁ ∈ 𝒢 p → y₁ ∈ 𝒢 q → z₁ ∈ 𝒢 r → u₁ ∈ 𝒢 s → v₁ ∈ 𝒢 t →
          twistBracket L α β (β (β x₁)) (β (β y₁)) (twistBracket L α β (β z₁) (β u₁) (α v₁)) =
            L.bracket (α (β (β x₁))) (α (β (β y₁)))
              (L.bracket (α (β (β z₁))) (α (β (β u₁))) (α (β (β v₁)))) := by
      intro _ _ _ _ _ _ _ z₁ u₁ v₁ _ _ hz₁ hu₁ hv₁; simp only [twistBracket_apply]
      rw [hβ_hom (hα_even (hβ_even hz₁)) (hα_even (hβ_even hu₁)) (hβ_even (hα_even hv₁)),
        ← hc (β z₁), ← hc (β u₁), ← hc v₁, ← hc (β v₁)]
    rw [hs hx hy hz hu hv, hs hu hv hx hy hz, hs hz hv hx hy hu, hs hz hu hx hy hv]
    exact L.jacobi_bihom_form (hα_even (hβ_even (hβ_even hx))) (hα_even (hβ_even (hβ_even hy)))
      (hα_even (hβ_even (hβ_even hz))) (hα_even (hβ_even (hβ_even hu)))
      (hα_even (hβ_even (hβ_even hv)))

/-- Bracket of `BiHomLie3ColorAlg.ofLie3Twist`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofLie3Twist_bracket (L : Lie3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα_even : IsEvenLinear 𝒢 𝒢 α) (hβ_even : IsEvenLinear 𝒢 𝒢 β) (hcomm : α.comp β = β.comp α)
    (hβ_hom : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (L.bracket x y z) = L.bracket (β x) (β y) (β z)) :
    (BiHomLie3ColorAlg.ofLie3Twist L α β hα_even hβ_even hcomm hβ_hom).bracket =
      twistBracket L α β := rfl

/-- First twisting map of `BiHomLie3ColorAlg.ofLie3Twist`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofLie3Twist_alpha (L : Lie3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα_even : IsEvenLinear 𝒢 𝒢 α) (hβ_even : IsEvenLinear 𝒢 𝒢 β) (hcomm : α.comp β = β.comp α)
    (hβ_hom : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (L.bracket x y z) = L.bracket (β x) (β y) (β z)) :
    (BiHomLie3ColorAlg.ofLie3Twist L α β hα_even hβ_even hcomm hβ_hom).alpha = α := rfl

/-- Second twisting map of `BiHomLie3ColorAlg.ofLie3Twist`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofLie3Twist_beta (L : Lie3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα_even : IsEvenLinear 𝒢 𝒢 α) (hβ_even : IsEvenLinear 𝒢 𝒢 β) (hcomm : α.comp β = β.comp α)
    (hβ_hom : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (L.bracket x y z) = L.bracket (β x) (β y) (β z)) :
    (BiHomLie3ColorAlg.ofLie3Twist L α β hα_even hβ_even hcomm hβ_hom).beta = β := rfl

/-- When both `α` and `β` are even commuting morphisms of `L`, `BiHomLie3ColorAlg.ofLie3Twist` is
multiplicative. -/
theorem BiHomLie3ColorAlg.ofLie3Twist_isMultiplicative (L : Lie3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα_even : IsEvenLinear 𝒢 𝒢 α) (hβ_even : IsEvenLinear 𝒢 𝒢 β) (hcomm : α.comp β = β.comp α)
    (hα_hom : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (L.bracket x y z) = L.bracket (α x) (α y) (α z))
    (hβ_hom : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (L.bracket x y z) = L.bracket (β x) (β y) (β z)) :
    (BiHomLie3ColorAlg.ofLie3Twist L α β hα_even hβ_even hcomm hβ_hom).IsMultiplicative where
  comm := hcomm
  alpha_bracket _ _ _ x y z hx hy hz := by
    have hc : ∀ w, α (β w) = β (α w) := fun w ↦ LinearMap.congr_fun hcomm w
    change α (L.bracket (α x) (α y) (β z)) = L.bracket (α (α x)) (α (α y)) (β (α z))
    rw [hα_hom (hα_even hx) (hα_even hy) (hβ_even hz), hc z]
  beta_bracket _ _ _ x y z hx hy hz := by
    have hc : ∀ w, α (β w) = β (α w) := fun w ↦ LinearMap.congr_fun hcomm w
    change β (L.bracket (α x) (α y) (β z)) = L.bracket (α (β x)) (α (β y)) (β (β z))
    rw [hβ_hom (hα_even hx) (hα_even hy) (hβ_even hz), ← hc x, ← hc y]

end TwistConstruction

end Papers.arxiv_2411_01413
