module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles, Mahmood Kamil Shihab,
   "Cauchy--Schwarz-type inequalities for additive functions", arXiv:2402.08587 (v1),
   https://arxiv.org/abs/2402.08587v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2402_08587.ReverseInequality

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Systems of Levi–Civita-Type Functional Equations

This module formalizes the general Levi–Civita system inequalities and trigonometric, hyperbolic,
and complex-homomorphism corollaries of Section 4 of Zsolt Páles and Mahmood Kamil Shihab,
*Cauchy--Schwarz-type inequalities for additive functions* (`arXiv:2402.08587`), in Lean with
standard axioms.

Given a magma `(G, *)` (termed a groupoid in the source paper), two coupled systems of
two-component Levi–Civita-type functional equations for `A, B : G → ℝ` are analyzed:

1. **Elliptic system**: if `A (x * y) = f x * f y - g x * g y` and
   `B (x * y) = f x * g y + g x * f y` for all `x, y : G`, then
   `-B (x * y) ^ 2 ≤ A (x * x) * A (y * y) ≤ A (x * y) ^ 2`,
   `-A (x * y) ^ 2 ≤ B (x * x) * B (y * y) ≤ B (x * y) ^ 2`, and
   `0 ≤ A (x * x) * A (y * y) + B (x * y) ^ 2 = B (x * x) * B (y * y) + A (x * y) ^ 2 ≤
   A (x * y) ^ 2 + B (x * y) ^ 2`. Specializations yield double-angle trigonometric bounds for
   `Real.cos` and `Real.sin`, real- and imaginary-part bounds for multiplicative homomorphisms
   `φ : G →ₙ* ℂ`, and additive real- and imaginary-part bounds for field automorphisms
   `φ : ℂ ≃+* ℂ` (instantiated non-vacuously on complex conjugation).
2. **Hyperbolic system**: if `A (x * y) = f x * f y + g x * g y` and
   `B (x * y) = f x * g y + g x * f y` for all `x, y : G`, then
   `B (x * x) * B (y * y) ≤ A (x * y) ^ 2 ≤ A (x * x) * A (y * y)`,
   `B (x * x) * B (y * y) ≤ B (x * y) ^ 2 ≤ A (x * x) * A (y * y)`, and
   `B (x * x) * B (y * y) + A (x * x) * A (y * y) = A (x * y) ^ 2 + B (x * y) ^ 2`.
   Specializing to `(ℝ, +)` with `Real.cosh` and `Real.sinh` yields the two-variable hyperbolic
   inequality chain `sinh (2 * x) * sinh (2 * y) ≤ sinh (x + y) ^ 2 < cosh (x + y) ^ 2 ≤
   cosh (2 * x) * cosh (2 * y)`.

## Main declarations

- `Papers.arxiv_2402_08587.elliptic_leviCivita_bounds` and
  `Papers.arxiv_2402_08587.elliptic_leviCivita_bounds_of_exists`: two-sided Cauchy–Schwarz-type
  bounds for the elliptic Levi–Civita system.
- `Papers.arxiv_2402_08587.elliptic_leviCivita_identity_and_chain` and
  `Papers.arxiv_2402_08587.elliptic_leviCivita_identity_and_chain_of_exists`: quadratic identity
  and nonnegativity/upper-bound chain for the elliptic Levi–Civita system.
- `Papers.arxiv_2402_08587.cos_sin_double_bounds`: trigonometric double-angle inequalities for
  `Real.cos` and `Real.sin`.
- `Papers.arxiv_2402_08587.mulHom_complex_re_im_bounds`: real- and imaginary-part bounds for any
  multiplicative homomorphism `φ : G →ₙ* ℂ` on `[Mul G]`.
- `Papers.arxiv_2402_08587.complex_ringEquiv_re_im_isAdditive_and_bounds` and
  `Papers.arxiv_2402_08587.exists_nonrefl_complex_ringEquiv_re_im_bounds`: Cauchy-additivity and
  quadratic bounds for `φ : ℂ ≃+* ℂ`, together with a concrete non-identity instantiation via
  complex conjugation.
- `Papers.arxiv_2402_08587.hyperbolic_leviCivita_bounds` and
  `Papers.arxiv_2402_08587.hyperbolic_leviCivita_bounds_of_exists`: two-sided Cauchy–Schwarz-type
  bounds for the hyperbolic Levi–Civita system.
- `Papers.arxiv_2402_08587.hyperbolic_leviCivita_identity` and
  `Papers.arxiv_2402_08587.hyperbolic_leviCivita_identity_of_exists`: quadratic identity for the
  hyperbolic Levi–Civita system.
- `Papers.arxiv_2402_08587.sinh_cosh_double_bounds`: strict-middle hyperbolic double-argument
  inequality chain for `Real.sinh` and `Real.cosh`.

## Source correspondence

- Section 4, Theorem 4.1 (`\label{T5}`, equations `\label{E2=}`, and
  `\label{Exy2}`, lines 419–457): `elliptic_leviCivita_bounds` and
  `elliptic_leviCivita_bounds_of_exists`.
- Section 4, inline identity and inequality chain following Theorem 4.1 (lines 459–468):
  `elliptic_leviCivita_identity_and_chain` and
  `elliptic_leviCivita_identity_and_chain_of_exists`.
- Section 4, Corollary 4.2 (`\label{C5}`, lines 470–484): `cos_sin_double_bounds`.
- Section 4, Corollary 4.3 (`\label{CA1}`, lines 487–503): `mulHom_complex_re_im_bounds`.
- Section 4, Corollary 4.4 (`\label{CA2}`, equation `\label{Exy+}`, lines 505–526):
  `complex_ringEquiv_re_im_isAdditive_and_bounds` and
  `exists_nonrefl_complex_ringEquiv_re_im_bounds`.
- Section 4, Theorem 4.5 (`\label{T6}`, equations `\label{E6=}`, and
  `\label{E6xy2}`, lines 536–569): `hyperbolic_leviCivita_bounds` and
  `hyperbolic_leviCivita_bounds_of_exists`.
- Section 4, inline identity following Theorem 4.5 (lines 571–574):
  `hyperbolic_leviCivita_identity` and `hyperbolic_leviCivita_identity_of_exists`.
- Section 4, Corollary 4.6 (`\label{C6}`, equation `\label{EC6}`, lines 576–594):
  `sinh_cosh_double_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08587

/-! ### Elliptic Levi–Civita system and trigonometric / complex consequences -/

/-- Explicit component form of the elliptic Levi–Civita system inequalities on a magma: if
`A (x * y) = f x * f y - g x * g y` and `B (x * y) = f x * g y + g x * f y` for all `x, y : G`,
then `-B (x * y) ^ 2 ≤ A (x * x) * A (y * y) ≤ A (x * y) ^ 2` and
`-A (x * y) ^ 2 ≤ B (x * x) * B (y * y) ≤ B (x * y) ^ 2` hold for all `x, y : G`. -/
theorem elliptic_leviCivita_bounds {G : Type*} [Mul G] {A B : G → ℝ}
    (f g : G → ℝ)
    (hA : ∀ x y : G, A (x * y) = f x * f y - g x * g y)
    (hB : ∀ x y : G, B (x * y) = f x * g y + g x * f y)
    (x y : G) :
    (-B (x * y) ^ 2 ≤ A (x * x) * A (y * y) ∧ A (x * x) * A (y * y) ≤ A (x * y) ^ 2) ∧
      (-A (x * y) ^ 2 ≤ B (x * x) * B (y * y) ∧ B (x * x) * B (y * y) ≤ B (x * y) ^ 2) := by
  have hsq : 0 ≤ (f x * f y + g x * g y) ^ 2 := sq_nonneg _
  refine ⟨⟨?_, mul_apply_sq_le_of_eq_sub_mul_self f g hA x y⟩,
    ⟨?_, mul_apply_sq_le_of_eq_symm_mul f g hB x y⟩⟩
  · have hid : B (x * y) ^ 2 + A (x * x) * A (y * y) = (f x * f y + g x * g y) ^ 2 := by
      rw [hB x y, hA x x, hA y y]
      ring
    linarith
  · have hid : A (x * y) ^ 2 + B (x * x) * B (y * y) = (f x * f y + g x * g y) ^ 2 := by
      rw [hA x y, hB x x, hB y y]
      ring
    linarith

/-- Existential form of the elliptic Levi–Civita system inequalities on a magma: if there exist
`f, g : G → ℝ` such that `A (x * y) = f x * f y - g x * g y` and
`B (x * y) = f x * g y + g x * f y` for all `x, y : G`, then both two-sided quadratic bounds hold
for all `x, y : G`. -/
theorem elliptic_leviCivita_bounds_of_exists {G : Type*} [Mul G] {A B : G → ℝ}
    (h : ∃ f g : G → ℝ,
      (∀ x y : G, A (x * y) = f x * f y - g x * g y) ∧
        ∀ x y : G, B (x * y) = f x * g y + g x * f y)
    (x y : G) :
    (-B (x * y) ^ 2 ≤ A (x * x) * A (y * y) ∧ A (x * x) * A (y * y) ≤ A (x * y) ^ 2) ∧
      (-A (x * y) ^ 2 ≤ B (x * x) * B (y * y) ∧ B (x * x) * B (y * y) ≤ B (x * y) ^ 2) := by
  obtain ⟨f, g, hA, hB⟩ := h
  exact elliptic_leviCivita_bounds f g hA hB x y

/-- Explicit component form of the quadratic identity and inequality chain for the elliptic
Levi–Civita system: `B (x * y) ^ 2 + A (x * x) * A (y * y) = A (x * y) ^ 2 + B (x * x) * B (y * y)`
and `0 ≤ A (x * x) * A (y * y) + B (x * y) ^ 2` with
`B (x * x) * B (y * y) + A (x * y) ^ 2 ≤ A (x * y) ^ 2 + B (x * y) ^ 2`. -/
theorem elliptic_leviCivita_identity_and_chain {G : Type*} [Mul G] {A B : G → ℝ}
    (f g : G → ℝ)
    (hA : ∀ x y : G, A (x * y) = f x * f y - g x * g y)
    (hB : ∀ x y : G, B (x * y) = f x * g y + g x * f y)
    (x y : G) :
    B (x * y) ^ 2 + A (x * x) * A (y * y) = A (x * y) ^ 2 + B (x * x) * B (y * y) ∧
      0 ≤ A (x * x) * A (y * y) + B (x * y) ^ 2 ∧
      B (x * x) * B (y * y) + A (x * y) ^ 2 ≤ A (x * y) ^ 2 + B (x * y) ^ 2 := by
  obtain ⟨⟨hA_low, _⟩, ⟨_, hB_high⟩⟩ := elliptic_leviCivita_bounds f g hA hB x y
  refine ⟨?_, by linarith, by linarith⟩
  rw [hA x y, hA x x, hA y y, hB x y, hB x x, hB y y]
  ring

/-- Existential form of the quadratic identity and inequality chain for the elliptic Levi–Civita
system on a magma. -/
theorem elliptic_leviCivita_identity_and_chain_of_exists {G : Type*} [Mul G] {A B : G → ℝ}
    (h : ∃ f g : G → ℝ,
      (∀ x y : G, A (x * y) = f x * f y - g x * g y) ∧
        ∀ x y : G, B (x * y) = f x * g y + g x * f y)
    (x y : G) :
    B (x * y) ^ 2 + A (x * x) * A (y * y) = A (x * y) ^ 2 + B (x * x) * B (y * y) ∧
      0 ≤ A (x * x) * A (y * y) + B (x * y) ^ 2 ∧
      B (x * x) * B (y * y) + A (x * y) ^ 2 ≤ A (x * y) ^ 2 + B (x * y) ^ 2 := by
  obtain ⟨f, g, hA, hB⟩ := h
  exact elliptic_leviCivita_identity_and_chain f g hA hB x y

/-- Two-variable trigonometric inequalities deduced from the elliptic Levi–Civita system on the
additive group `(ℝ, +)` via `Multiplicative ℝ`: for all `x, y : ℝ`,
`-sin (x + y) ^ 2 ≤ cos (2 * x) * cos (2 * y) ≤ cos (x + y) ^ 2` and
`-cos (x + y) ^ 2 ≤ sin (2 * x) * sin (2 * y) ≤ sin (x + y) ^ 2`. -/
theorem cos_sin_double_bounds (x y : ℝ) :
    (-Real.sin (x + y) ^ 2 ≤ Real.cos (2 * x) * Real.cos (2 * y) ∧
        Real.cos (2 * x) * Real.cos (2 * y) ≤ Real.cos (x + y) ^ 2) ∧
      (-Real.cos (x + y) ^ 2 ≤ Real.sin (2 * x) * Real.sin (2 * y) ∧
        Real.sin (2 * x) * Real.sin (2 * y) ≤ Real.sin (x + y) ^ 2) := by
  let A : Multiplicative ℝ → ℝ := fun u ↦ Real.cos (Multiplicative.toAdd u)
  let B : Multiplicative ℝ → ℝ := fun u ↦ Real.sin (Multiplicative.toAdd u)
  have hA : ∀ u v : Multiplicative ℝ, A (u * v) = A u * A v - B u * B v := by
    intro u v
    dsimp [A, B]
    exact Real.cos_add _ _
  have hB : ∀ u v : Multiplicative ℝ, B (u * v) = A u * B v + B u * A v := by
    intro u v
    dsimp [A, B]
    rw [Real.sin_add]
    ring
  have hbounds :=
    elliptic_leviCivita_bounds (A := A) (B := B) A B hA hB
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  simpa only [A, B, ← ofAdd_add, toAdd_ofAdd, ← two_mul] using hbounds

/-- For any magma `G` and any multiplicative homomorphism `φ : G →ₙ* ℂ`, the real and imaginary
components `z ↦ (φ z).re` and `z ↦ (φ z).im` satisfy the elliptic Levi–Civita two-sided quadratic
inequalities for all `x, y : G`. -/
theorem mulHom_complex_re_im_bounds {G : Type*} [Mul G] (φ : G →ₙ* ℂ) (x y : G) :
    (-(Complex.im (φ (x * y))) ^ 2 ≤ Complex.re (φ (x * x)) * Complex.re (φ (y * y)) ∧
        Complex.re (φ (x * x)) * Complex.re (φ (y * y)) ≤ (Complex.re (φ (x * y))) ^ 2) ∧
      (-(Complex.re (φ (x * y))) ^ 2 ≤ Complex.im (φ (x * x)) * Complex.im (φ (y * y)) ∧
        Complex.im (φ (x * x)) * Complex.im (φ (y * y)) ≤ (Complex.im (φ (x * y))) ^ 2) := by
  let A : G → ℝ := fun z ↦ Complex.re (φ z)
  let B : G → ℝ := fun z ↦ Complex.im (φ z)
  have hA : ∀ u v : G, A (u * v) = A u * A v - B u * B v := by
    intro u v
    dsimp [A, B]
    rw [map_mul, Complex.mul_re]
  have hB : ∀ u v : G, B (u * v) = A u * B v + B u * A v := by
    intro u v
    dsimp [A, B]
    rw [map_mul, Complex.mul_im]
  exact elliptic_leviCivita_bounds (A := A) (B := B) A B hA hB x y

/-- For every field automorphism `φ : ℂ ≃+* ℂ`, the real and imaginary parts `z ↦ (φ z).re` and
`z ↦ (φ z).im` are Cauchy-additive mappings `ℂ → ℝ` satisfying both two-sided multiplicative
quadratic inequalities for all `x, y : ℂ`. -/
theorem complex_ringEquiv_re_im_isAdditive_and_bounds (φ : ℂ ≃+* ℂ) :
    IsAdditive (fun z : ℂ ↦ (φ z).re) ∧
      IsAdditive (fun z : ℂ ↦ (φ z).im) ∧
      ∀ x y : ℂ,
        (-((φ (x * y)).im) ^ 2 ≤ (φ (x ^ 2)).re * (φ (y ^ 2)).re ∧
          (φ (x ^ 2)).re * (φ (y ^ 2)).re ≤ ((φ (x * y)).re) ^ 2) ∧
        (-((φ (x * y)).re) ^ 2 ≤ (φ (x ^ 2)).im * (φ (y ^ 2)).im ∧
          (φ (x ^ 2)).im * (φ (y ^ 2)).im ≤ ((φ (x * y)).im) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isAdditive_iff]
    intro x y
    rw [map_add, Complex.add_re]
  · rw [isAdditive_iff]
    intro x y
    rw [map_add, Complex.add_im]
  · intro x y
    simpa [sq] using mulHom_complex_re_im_bounds φ.toRingHom.toMulHom x y

/-- Non-vacuity witness for field automorphisms of `ℂ`: complex conjugation
`Complex.conjAe.toRingEquiv : ℂ ≃+* ℂ` is a non-identity field automorphism whose real and
imaginary parts are Cauchy-additive and satisfy the elliptic quadratic inequalities globally. -/
theorem exists_nonrefl_complex_ringEquiv_re_im_bounds :
    ∃ φ : ℂ ≃+* ℂ,
      φ ≠ RingEquiv.refl ℂ ∧
      IsAdditive (fun z : ℂ ↦ (φ z).re) ∧
      IsAdditive (fun z : ℂ ↦ (φ z).im) ∧
      ∀ x y : ℂ,
        (-((φ (x * y)).im) ^ 2 ≤ (φ (x ^ 2)).re * (φ (y ^ 2)).re ∧
          (φ (x ^ 2)).re * (φ (y ^ 2)).re ≤ ((φ (x * y)).re) ^ 2) ∧
        (-((φ (x * y)).re) ^ 2 ≤ (φ (x ^ 2)).im * (φ (y ^ 2)).im ∧
          (φ (x ^ 2)).im * (φ (y ^ 2)).im ≤ ((φ (x * y)).im) ^ 2) := by
  let φ : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv
  have hne : φ ≠ RingEquiv.refl ℂ := by
    intro heq
    have hI : φ Complex.I = (RingEquiv.refl ℂ) Complex.I :=
      congrArg (fun ψ : ℂ ≃+* ℂ ↦ ψ Complex.I) heq
    have hval : Complex.im (-Complex.I) = Complex.im Complex.I := by
      simpa [φ] using congrArg Complex.im hI
    norm_num at hval
  obtain ⟨hRe, hIm, hBounds⟩ := complex_ringEquiv_re_im_isAdditive_and_bounds φ
  exact ⟨φ, hne, hRe, hIm, hBounds⟩

/-! ### Hyperbolic Levi–Civita system and hyperbolic trigonometric consequence -/

/-- Explicit component form of the hyperbolic Levi–Civita system inequalities on a magma: if
`A (x * y) = f x * f y + g x * g y` and `B (x * y) = f x * g y + g x * f y` for all `x, y : G`,
then `B (x * x) * B (y * y) ≤ A (x * y) ^ 2 ≤ A (x * x) * A (y * y)` and
`B (x * x) * B (y * y) ≤ B (x * y) ^ 2 ≤ A (x * x) * A (y * y)` hold for all `x, y : G`. -/
theorem hyperbolic_leviCivita_bounds {G : Type*} [Mul G] {A B : G → ℝ}
    (f g : G → ℝ)
    (hA : ∀ x y : G, A (x * y) = f x * f y + g x * g y)
    (hB : ∀ x y : G, B (x * y) = f x * g y + g x * f y)
    (x y : G) :
    (B (x * x) * B (y * y) ≤ A (x * y) ^ 2 ∧ A (x * y) ^ 2 ≤ A (x * x) * A (y * y)) ∧
      (B (x * x) * B (y * y) ≤ B (x * y) ^ 2 ∧ B (x * y) ^ 2 ≤ A (x * x) * A (y * y)) := by
  have hsq : 0 ≤ (f x * f y - g x * g y) ^ 2 := sq_nonneg _
  have hA_sum : ∀ u v : G, A (u * v) = ∑ i : Fin 2, (![f, g] i u) * (![f, g] i v) := by
    intro u v
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hA u v]
  refine ⟨⟨?_, sq_apply_mul_le_of_eq_sum_mul_self ![f, g] hA_sum x y⟩,
    ⟨mul_apply_sq_le_of_eq_symm_mul f g hB x y, ?_⟩⟩
  · have hid : A (x * y) ^ 2 - B (x * x) * B (y * y) = (f x * f y - g x * g y) ^ 2 := by
      rw [hA x y, hB x x, hB y y]
      ring
    linarith
  · have hid : A (x * x) * A (y * y) - B (x * y) ^ 2 = (f x * f y - g x * g y) ^ 2 := by
      rw [hA x x, hA y y, hB x y]
      ring
    linarith

/-- Existential form of the hyperbolic Levi–Civita system inequalities on a magma: if there exist
`f, g : G → ℝ` such that `A (x * y) = f x * f y + g x * g y` and
`B (x * y) = f x * g y + g x * f y` for all `x, y : G`, then both two-sided quadratic bounds hold
for all `x, y : G`. -/
theorem hyperbolic_leviCivita_bounds_of_exists {G : Type*} [Mul G] {A B : G → ℝ}
    (h : ∃ f g : G → ℝ,
      (∀ x y : G, A (x * y) = f x * f y + g x * g y) ∧
        ∀ x y : G, B (x * y) = f x * g y + g x * f y)
    (x y : G) :
    (B (x * x) * B (y * y) ≤ A (x * y) ^ 2 ∧ A (x * y) ^ 2 ≤ A (x * x) * A (y * y)) ∧
      (B (x * x) * B (y * y) ≤ B (x * y) ^ 2 ∧ B (x * y) ^ 2 ≤ A (x * x) * A (y * y)) := by
  obtain ⟨f, g, hA, hB⟩ := h
  exact hyperbolic_leviCivita_bounds f g hA hB x y

/-- Explicit component form of the quadratic identity for the hyperbolic Levi–Civita system:
`B (x * x) * B (y * y) + A (x * x) * A (y * y) = A (x * y) ^ 2 + B (x * y) ^ 2`. -/
theorem hyperbolic_leviCivita_identity {G : Type*} [Mul G] {A B : G → ℝ}
    (f g : G → ℝ)
    (hA : ∀ x y : G, A (x * y) = f x * f y + g x * g y)
    (hB : ∀ x y : G, B (x * y) = f x * g y + g x * f y)
    (x y : G) :
    B (x * x) * B (y * y) + A (x * x) * A (y * y) = A (x * y) ^ 2 + B (x * y) ^ 2 := by
  rw [hA x y, hA x x, hA y y, hB x y, hB x x, hB y y]
  ring

/-- Existential form of the quadratic identity for the hyperbolic Levi–Civita system on a magma. -/
theorem hyperbolic_leviCivita_identity_of_exists {G : Type*} [Mul G] {A B : G → ℝ}
    (h : ∃ f g : G → ℝ,
      (∀ x y : G, A (x * y) = f x * f y + g x * g y) ∧
        ∀ x y : G, B (x * y) = f x * g y + g x * f y)
    (x y : G) :
    B (x * x) * B (y * y) + A (x * x) * A (y * y) = A (x * y) ^ 2 + B (x * y) ^ 2 := by
  obtain ⟨f, g, hA, hB⟩ := h
  exact hyperbolic_leviCivita_identity f g hA hB x y

/-- Two-variable hyperbolic inequality chain deduced from the hyperbolic Levi–Civita system on the
additive group `(ℝ, +)` via `Multiplicative ℝ` together with `cosh ^ 2 - sinh ^ 2 = 1`: for all
`x, y : ℝ`, `sinh (2 * x) * sinh (2 * y) ≤ sinh (x + y) ^ 2 < cosh (x + y) ^ 2 ≤
cosh (2 * x) * cosh (2 * y)`. -/
theorem sinh_cosh_double_bounds (x y : ℝ) :
    Real.sinh (2 * x) * Real.sinh (2 * y) ≤ Real.sinh (x + y) ^ 2 ∧
      Real.sinh (x + y) ^ 2 < Real.cosh (x + y) ^ 2 ∧
      Real.cosh (x + y) ^ 2 ≤ Real.cosh (2 * x) * Real.cosh (2 * y) := by
  let A : Multiplicative ℝ → ℝ := fun u ↦ Real.cosh (Multiplicative.toAdd u)
  let B : Multiplicative ℝ → ℝ := fun u ↦ Real.sinh (Multiplicative.toAdd u)
  have hA : ∀ u v : Multiplicative ℝ, A (u * v) = A u * A v + B u * B v := by
    intro u v
    dsimp [A, B]
    exact Real.cosh_add _ _
  have hB : ∀ u v : Multiplicative ℝ, B (u * v) = A u * B v + B u * A v := by
    intro u v
    dsimp [A, B]
    rw [Real.sinh_add]
    ring
  have hbounds :=
    hyperbolic_leviCivita_bounds (A := A) (B := B) A B hA hB
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  have hA_le : Real.cosh (x + y) ^ 2 ≤ Real.cosh (2 * x) * Real.cosh (2 * y) := by
    simpa only [A, B, ← ofAdd_add, toAdd_ofAdd, ← two_mul] using hbounds.1.2
  have hB_le : Real.sinh (2 * x) * Real.sinh (2 * y) ≤ Real.sinh (x + y) ^ 2 := by
    simpa only [A, B, ← ofAdd_add, toAdd_ofAdd, ← two_mul] using hbounds.2.1
  have hstrict : Real.sinh (x + y) ^ 2 < Real.cosh (x + y) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (x + y)]
  exact ⟨hB_le, hstrict, hA_le⟩

end Papers.arxiv_2402_08587
