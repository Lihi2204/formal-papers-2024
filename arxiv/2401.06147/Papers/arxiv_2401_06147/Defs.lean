module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine subtraction law on semigroups", arXiv:2401.06147 (v1),
   https://arxiv.org/abs/2401.06147. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.SemigroupSineSubtraction

/-!
# Definitions for the Kannappan-Sine Subtraction Law on Semigroups

Core functional equations and solution-family predicates for Ahmed Jafar, Omar Ajebbar, and
Elhoucien Elqorachi, *A Kannappan-sine subtraction law on semigroups* (`arXiv:2401.06147v1`):

1. Kannappan's multiplicative functional equation with involutive automorphism:
   $$f(x\,\sigma(y)\,z_0) = f(x)\,f(y) \qquad (x, y \in S).$$
2. The Kannappan-sine subtraction law on semigroups:
   $$f(x\,\sigma(y)\,z_0) = f(x)\,g(y) - f(y)\,g(x) \qquad (x, y \in S).$$
3. Its $\lambda$-shifted variant ($\lambda \in \mathbb{C}^*$):
   $$f(x\,\sigma(y)\,z_0) = f(x)\,g(y) - f(y)\,g(x) + \lambda\,g(x\,\sigma(y)\,z_0)
   \qquad (x, y \in S).$$

## Main declarations

* `Papers.arxiv_2401_06147.shiftMulSq`: the shifted product square
  $T^2 z_0 = \{x y z_0 \mid x, y \in T\}$.
* `Papers.arxiv_2401_06147.IsKannappanMulEq`: Kannappan's multiplicative equation (3.1).
* `Papers.arxiv_2401_06147.IsKannappanSineSubEq`: the Kannappan-sine subtraction law (1.3).
* `Papers.arxiv_2401_06147.IsKannappanSineSubVariantEq`: the $\lambda$-shifted variant
  (1.5).
* `Papers.arxiv_2401_06147.KannappanSineSubSol1` .. `KannappanSineSubSol7`: the seven solution
  families of Theorem 5.1.
* `Papers.arxiv_2401_06147.KannappanSineSubVariantSol1` .. `KannappanSineSubVariantSol8`: the
  eight solution families of Theorem 6.1.

## Source correspondence

* `kannappan_sine_sub.tex`, Sections 1–2, 5–6.

## Formalization notes

* In Theorem 5.1(7) and Theorem 6.1(8) (`kannappan_sine_sub.tex:390,606`), the theorem statements
  require $A \neq 0$ on $S \setminus I_\chi$, whereas the authors' own Subcase 2.1(ii)
  (`kannappan_sine_sub.tex:480-492`) produces valid solutions with $\alpha = 0$, $A = 0$, and
  $\rho \neq 0$ (i.e., $\Psi_{A\chi,\rho} \neq 0$). `KannappanSineSubSol7` and
  `KannappanSineSubVariantSol8` state the sharp condition `ebanksPsi χ A ρ ≠ 0`.
* In Theorem 6.1(6) (`kannappan_sine_sub.tex:595`), the printed coefficient `2bβ` is corrected to
  `2bδ` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_06147

open SemigroupFunctionalEquation

section FunctionalEquations

variable {S : Type*} [Semigroup S]

/-- The shifted product square `T² z₀ = {x * y * z₀ | x ∈ T, y ∈ T}` for a subset `T : Set S`
and fixed element `z₀ : S`. -/
@[expose] def shiftMulSq (z₀ : S) (T : Set S) : Set S :=
  {w : S | ∃ x ∈ T, ∃ y ∈ T, w = x * y * z₀}

/-- Membership in `shiftMulSq z₀ T`. -/
@[simp]
theorem mem_shiftMulSq_iff (z₀ : S) (T : Set S) (w : S) :
    w ∈ shiftMulSq z₀ T ↔ ∃ x ∈ T, ∃ y ∈ T, w = x * y * z₀ := Iff.rfl

/-- Every element of the form `x * σ y * z₀` lies in `S² z₀ = shiftMulSq z₀ Set.univ`. -/
theorem mul_apply_mul_mem_shiftMulSq_univ (σ : S ≃* S) (z₀ x y : S) :
    x * σ y * z₀ ∈ shiftMulSq z₀ Set.univ :=
  ⟨x, Set.mem_univ x, σ y, Set.mem_univ (σ y), rfl⟩

/-- Kannappan's multiplicative functional equation with involutive automorphism `σ` and shift `z₀`:
`f(x * σ(y) * z₀) = f(x) * f(y)` for all `x, y ∈ S`. -/
@[expose] def IsKannappanMulEq (σ : S ≃* S) (z₀ : S) (f : S → ℂ) : Prop :=
  ∀ x y : S, f (x * σ y * z₀) = f x * f y

/-- Characterization of `IsKannappanMulEq`. -/
@[simp]
theorem isKannappanMulEq_iff (σ : S ≃* S) (z₀ : S) (f : S → ℂ) :
    IsKannappanMulEq σ z₀ f ↔ ∀ x y : S, f (x * σ y * z₀) = f x * f y := Iff.rfl

/-- The Kannappan-sine subtraction law on a semigroup `S` with involutive automorphism `σ` and
fixed element `z₀`: `f(x * σ(y) * z₀) = f(x) * g(y) - f(y) * g(x)` for all `x, y ∈ S`. -/
@[expose] def IsKannappanSineSubEq (σ : S ≃* S) (z₀ : S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * σ y * z₀) = f x * g y - f y * g x

/-- Characterization of `IsKannappanSineSubEq`. -/
@[simp]
theorem isKannappanSineSubEq_iff (σ : S ≃* S) (z₀ : S) (f g : S → ℂ) :
    IsKannappanSineSubEq σ z₀ f g ↔ ∀ x y : S, f (x * σ y * z₀) = f x * g y - f y * g x := Iff.rfl

/-- The `λ`-shifted variant of the Kannappan-sine subtraction law on a semigroup `S`:
`f(x * σ(y) * z₀) = f(x) * g(y) - f(y) * g(x) + lam * g(x * σ(y) * z₀)` for all `x, y ∈ S`. -/
@[expose] def IsKannappanSineSubVariantEq (σ : S ≃* S) (z₀ : S) (lam : ℂ) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * σ y * z₀) = f x * g y - f y * g x + lam * g (x * σ y * z₀)

/-- Characterization of `IsKannappanSineSubVariantEq`. -/
@[simp]
theorem isKannappanSineSubVariantEq_iff (σ : S ≃* S) (z₀ : S) (lam : ℂ) (f g : S → ℂ) :
    IsKannappanSineSubVariantEq σ z₀ lam f g ↔
      ∀ x y : S, f (x * σ y * z₀) = f x * g y - f y * g x + lam * g (x * σ y * z₀) := Iff.rfl

end FunctionalEquations

section SolutionFamiliesTheorem51

variable {S : Type*} [Semigroup S]

/-- Solution family (1) of Theorem 5.1: `f = 0` and `g` arbitrary. -/
@[expose] def KannappanSineSubSol1 (f _g : S → ℂ) : Prop :=
  f = 0

/-- Solution family (2) of Theorem 5.1: `S ≠ S² z₀`, `f ≠ 0` vanishes on `S² z₀`, and
`g = κ * f` for some `κ ∈ ℂ`. -/
@[expose] def KannappanSineSubSol2 (z₀ : S) (f g : S → ℂ) : Prop :=
  Set.univ ≠ shiftMulSq z₀ Set.univ ∧ f ≠ 0 ∧
    (∀ w ∈ shiftMulSq z₀ Set.univ, f w = 0) ∧
    ∃ κ : ℂ, ∀ x : S, g x = κ * f x

/-- Solution family (3) of Theorem 5.1: exponential pair `(χ, χ ∘ σ)` with `χ ≠ χ ∘ σ`,
`γ, b ∈ ℂ*`, `c ∈ ℂ \ {±1}`, `χ(z₀) = -2b/(1+c)`, and `χ(σ(z₀)) = 2b/(1-c)`. -/
@[expose] def KannappanSineSubSol3 (σ : S ≃* S) (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (γ b c : ℂ) (χ : S →ₙ* ℂ),
    γ ≠ 0 ∧ b ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
    IsExponential χ ∧ (∃ x : S, χ (σ x) ≠ χ x) ∧
    χ z₀ = -2 * b / (1 + c) ∧ χ (σ z₀) = 2 * b / (1 - c) ∧
    (∀ x : S, f x = (χ x + χ (σ x)) / (2 * γ) + c * (χ x - χ (σ x)) / (2 * γ)) ∧
    (∀ x : S, g x = b * (χ x - χ (σ x)))

/-- Solution family (4) of Theorem 5.1: exponential pair `(χ, χ ∘ σ)` with `χ ≠ χ ∘ σ`,
`β, b ∈ ℂ*`, `c ∈ ℂ`, and `χ(z₀) = χ(σ(z₀)) = 1/β`. -/
@[expose] def KannappanSineSubSol4 (σ : S ≃* S) (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (β b c : ℂ) (χ : S →ₙ* ℂ),
    β ≠ 0 ∧ b ≠ 0 ∧
    IsExponential χ ∧ (∃ x : S, χ (σ x) ≠ χ x) ∧
    χ z₀ = 1 / β ∧ χ (σ z₀) = 1 / β ∧
    (∀ x : S, f x = b * (χ x - χ (σ x))) ∧
    (∀ x : S, g x = (χ x + χ (σ x)) / (2 * β) + c * (χ x - χ (σ x)) / (2 * β))

/-- Solution family (5) of Theorem 5.1: exponential pair `(χ, χ ∘ σ)` with `χ ≠ χ ∘ σ`,
`α, δ, b ∈ ℂ*`, `c ∈ ℂ`, `α ≠ ±(2bδ + αc)`, `χ(z₀) = 2b/(α(1+c) + 2bδ)`, and
`χ(σ(z₀)) = 2b/(α(c-1) + 2bδ)`. -/
@[expose] def KannappanSineSubSol5 (σ : S ≃* S) (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (α δ b c : ℂ) (χ : S →ₙ* ℂ),
    α ≠ 0 ∧ δ ≠ 0 ∧ b ≠ 0 ∧
    α ≠ 2 * b * δ + α * c ∧ α ≠ -(2 * b * δ + α * c) ∧
    IsExponential χ ∧ (∃ x : S, χ (σ x) ≠ χ x) ∧
    χ z₀ = 2 * b / (α * (1 + c) + 2 * b * δ) ∧
    χ (σ z₀) = 2 * b / (α * (c - 1) + 2 * b * δ) ∧
    (∀ x : S, f x = α * (χ x + χ (σ x)) / (2 * δ) +
      (α * c + 2 * b * δ) * (χ x - χ (σ x)) / (2 * δ)) ∧
    (∀ x : S, g x = (χ x + χ (σ x)) / (2 * δ) + c * (χ x - χ (σ x)) / (2 * δ))

/-- Solution family (6) of Theorem 5.1: Ebanks sine-addition extension `Ψ_{Aχ, ρ}` with
`γ, c ∈ ℂ*`, `χ ∘ σ = χ`, `A ∘ σ = -A`, `ρ ∘ σ = -ρ`, and `χ(z₀) = A(z₀) = -1/c`. -/
@[expose] def KannappanSineSubSol6 (σ : S ≃* S) (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (γ c : ℂ) (χ : S →ₙ* ℂ) (A ρ : S → ℂ),
    γ ≠ 0 ∧ c ≠ 0 ∧
    IsEbanksExtension χ A ρ ∧ (∃ x ∈ (nullSpace χ)ᶜ, A x ≠ 0) ∧
    (∀ x : S, χ (σ x) = χ x) ∧
    (∀ x ∈ (nullSpace χ)ᶜ, A (σ x) = -A x) ∧
    (∀ x ∈ ebanksPrimeSet χ, ρ (σ x) = -ρ x) ∧
    χ z₀ = -1 / c ∧ A z₀ = -1 / c ∧
    (∀ x : S, f x = γ * (χ x + c * ebanksPsi χ A ρ x)) ∧
    (∀ x : S, g x = ebanksPsi χ A ρ x)

/-- Solution family (7) of Theorem 5.1 (sharp form): Ebanks sine-addition extension
`Ψ_{Aχ, ρ} ≠ 0` with `α, c ∈ ℂ`, `δ ∈ ℂ*`, `α c + δ ≠ 0`, `χ ∘ σ = χ`, `A ∘ σ = -A`,
`ρ ∘ σ = -ρ`, `χ(z₀) = 1/(αc + δ)`, and `A(z₀) = -α/(αc + δ)`. -/
@[expose] def KannappanSineSubSol7 (σ : S ≃* S) (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (α c δ : ℂ) (χ : S →ₙ* ℂ) (A ρ : S → ℂ),
    δ ≠ 0 ∧ α * c + δ ≠ 0 ∧
    IsEbanksExtension χ A ρ ∧ ebanksPsi χ A ρ ≠ 0 ∧
    (∀ x : S, χ (σ x) = χ x) ∧
    (∀ x ∈ (nullSpace χ)ᶜ, A (σ x) = -A x) ∧
    (∀ x ∈ ebanksPrimeSet χ, ρ (σ x) = -ρ x) ∧
    χ z₀ = 1 / (α * c + δ) ∧ A z₀ = -α / (α * c + δ) ∧
    (∀ x : S, f x = (α * χ x + (α * c + δ) * ebanksPsi χ A ρ x) / δ) ∧
    (∀ x : S, g x = (χ x + c * ebanksPsi χ A ρ x) / δ)

end SolutionFamiliesTheorem51

section SolutionFamiliesTheorem61

variable {S : Type*} [Semigroup S]

/-- Solution family (1) of Theorem 6.1: `f = lam * g` and `g` arbitrary. -/
@[expose] def KannappanSineSubVariantSol1 (lam : ℂ) (f g : S → ℂ) : Prop :=
  ∀ x : S, f x = lam * g x

/-- Solution family (2) of Theorem 6.1: `S ≠ S² z₀`, `f ≠ 0` vanishes on `S² z₀`, and `g = 0`. -/
@[expose] def KannappanSineSubVariantSol2 (z₀ : S) (f g : S → ℂ) : Prop :=
  Set.univ ≠ shiftMulSq z₀ Set.univ ∧ f ≠ 0 ∧
    (∀ w ∈ shiftMulSq z₀ Set.univ, f w = 0) ∧ g = 0

/-- Solution family (3) of Theorem 6.1: `S ≠ S² z₀`, `g ≠ 0` vanishes on `S² z₀`, and
`f = ((1 + κ * lam) / κ) * g` for some `κ ∈ ℂ*`. -/
@[expose] def KannappanSineSubVariantSol3 (z₀ : S) (lam : ℂ) (f g : S → ℂ) : Prop :=
  Set.univ ≠ shiftMulSq z₀ Set.univ ∧ g ≠ 0 ∧
    (∀ w ∈ shiftMulSq z₀ Set.univ, g w = 0) ∧
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x : S, f x = (1 + κ * lam) / κ * g x

/-- Solution family (4) of Theorem 6.1: exponential pair `(χ, χ ∘ σ)` with `χ ≠ χ ∘ σ`. -/
@[expose] def KannappanSineSubVariantSol4 (σ : S ≃* S) (z₀ : S) (lam : ℂ) (f g : S → ℂ) : Prop :=
  ∃ (γ b c : ℂ) (χ : S →ₙ* ℂ),
    γ ≠ 0 ∧ b ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
    IsExponential χ ∧ (∃ x : S, χ (σ x) ≠ χ x) ∧
    χ z₀ = -2 * b / (1 + c) ∧ χ (σ z₀) = 2 * b / (1 - c) ∧
    (∀ x : S, f x = (χ x + χ (σ x)) / (2 * γ) +
      (2 * γ * lam * b + c) * (χ x - χ (σ x)) / (2 * γ)) ∧
    (∀ x : S, g x = b * (χ x - χ (σ x)))

/-- Solution family (5) of Theorem 6.1: exponential pair `(χ, χ ∘ σ)` with `χ ≠ χ ∘ σ` and
`χ(z₀) = χ(σ(z₀)) = 1/β`. -/
@[expose] def KannappanSineSubVariantSol5 (σ : S ≃* S) (z₀ : S) (lam : ℂ) (f g : S → ℂ) : Prop :=
  ∃ (β b c : ℂ) (χ : S →ₙ* ℂ),
    β ≠ 0 ∧ b ≠ 0 ∧
    IsExponential χ ∧ (∃ x : S, χ (σ x) ≠ χ x) ∧
    χ z₀ = 1 / β ∧ χ (σ z₀) = 1 / β ∧
    (∀ x : S, f x = lam * (χ x + χ (σ x)) / (2 * β) +
      (2 * β * b + lam * c) * (χ x - χ (σ x)) / (2 * β)) ∧
    (∀ x : S, g x = (χ x + χ (σ x)) / (2 * β) + c * (χ x - χ (σ x)) / (2 * β))

/-- Solution family (6) of Theorem 6.1 (repaired coefficient `2 * b * δ`): exponential pair
`(χ, χ ∘ σ)` with `χ ≠ χ ∘ σ`. -/
@[expose] def KannappanSineSubVariantSol6 (σ : S ≃* S) (z₀ : S) (lam : ℂ) (f g : S → ℂ) : Prop :=
  ∃ (α δ b c : ℂ) (χ : S →ₙ* ℂ),
    α ≠ 0 ∧ δ ≠ 0 ∧ b ≠ 0 ∧
    α ≠ 2 * b * δ + α * c ∧ α ≠ -(2 * b * δ + α * c) ∧
    IsExponential χ ∧ (∃ x : S, χ (σ x) ≠ χ x) ∧
    χ z₀ = 2 * b / (α * (1 + c) + 2 * b * δ) ∧
    χ (σ z₀) = 2 * b / (α * (c - 1) + 2 * b * δ) ∧
    (∀ x : S, f x = (α + lam) * (χ x + χ (σ x)) / (2 * δ) +
      (c * (α + lam) + 2 * b * δ) * (χ x - χ (σ x)) / (2 * δ)) ∧
    (∀ x : S, g x = (χ x + χ (σ x)) / (2 * δ) + c * (χ x - χ (σ x)) / (2 * δ))

/-- Solution family (7) of Theorem 6.1: Ebanks extension `Ψ_{Aχ, ρ}` with `γ, c ∈ ℂ*` and
`χ(z₀) = A(z₀) = -1/c`. -/
@[expose] def KannappanSineSubVariantSol7 (σ : S ≃* S) (z₀ : S) (lam : ℂ) (f g : S → ℂ) : Prop :=
  ∃ (γ c : ℂ) (χ : S →ₙ* ℂ) (A ρ : S → ℂ),
    γ ≠ 0 ∧ c ≠ 0 ∧
    IsEbanksExtension χ A ρ ∧ (∃ x ∈ (nullSpace χ)ᶜ, A x ≠ 0) ∧
    (∀ x : S, χ (σ x) = χ x) ∧
    (∀ x ∈ (nullSpace χ)ᶜ, A (σ x) = -A x) ∧
    (∀ x ∈ ebanksPrimeSet χ, ρ (σ x) = -ρ x) ∧
    χ z₀ = -1 / c ∧ A z₀ = -1 / c ∧
    (∀ x : S, f x = γ * χ x + (γ * c + lam) * ebanksPsi χ A ρ x) ∧
    (∀ x : S, g x = ebanksPsi χ A ρ x)

/-- Solution family (8) of Theorem 6.1 (sharp form): Ebanks extension `Ψ_{Aχ, ρ} ≠ 0` with
`α, c ∈ ℂ`, `δ ∈ ℂ*`, `α c + δ ≠ 0`, `χ(z₀) = 1/(αc + δ)`, and `A(z₀) = -α/(αc + δ)`. -/
@[expose] def KannappanSineSubVariantSol8 (σ : S ≃* S) (z₀ : S) (lam : ℂ) (f g : S → ℂ) : Prop :=
  ∃ (α c δ : ℂ) (χ : S →ₙ* ℂ) (A ρ : S → ℂ),
    δ ≠ 0 ∧ α * c + δ ≠ 0 ∧
    IsEbanksExtension χ A ρ ∧ ebanksPsi χ A ρ ≠ 0 ∧
    (∀ x : S, χ (σ x) = χ x) ∧
    (∀ x ∈ (nullSpace χ)ᶜ, A (σ x) = -A x) ∧
    (∀ x ∈ ebanksPrimeSet χ, ρ (σ x) = -ρ x) ∧
    χ z₀ = 1 / (α * c + δ) ∧ A z₀ = -α / (α * c + δ) ∧
    (∀ x : S, f x = ((α + lam) / δ) * χ x +
      ((c * (lam + α) + δ) / δ) * ebanksPsi χ A ρ x) ∧
    (∀ x : S, g x = (χ x + c * ebanksPsi χ A ρ x) / δ)

end SolutionFamiliesTheorem61

end Papers.arxiv_2401_06147
