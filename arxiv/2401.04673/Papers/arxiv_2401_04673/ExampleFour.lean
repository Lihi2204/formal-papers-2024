module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v2),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.ExampleThree

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two-Block Bi-Hamiltonian Stäckel Example (Example 4)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
explicit two-block bi-Hamiltonian Stäckel example in Section 5 of Błaszak–Marciniak
(`arXiv:2401.04673v2`), covering Example 4. Formalized errata counterexamples and
block-curve identifications live in `Papers/arxiv_2401_04673/ErrataCounterexamples.lean`, and
Poisson compatibility and pencil Jacobi identities live in
`Papers/arxiv_2401_04673/ExamplesPoissonPencil.lean`.

## Main declarations

- **Two-block bi-Hamiltonian Stäckel system**:
  `ex4Curve0`, `ex4Curve1`, `ex4_miura1_curve`, `ex4Casimir1`, `ex4Casimir2`,
  `ex4Ham1`, `ex4Ham2`, `ex4Vec1`, `ex4Vec2`, `ex4Pi0`, `ex4Pi1`,
  `ex4Pi0_isSkewSymmetric`, `ex4Pi0_isPoissonOperatorField`, `ex4Pi1_isSkewSymmetric`,
  `noncanonicalHamiltonianVec_ex4Pi0_ex4Ham1`, `noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2`,
  `ex4_bihamiltonian_chain_1`, `ex4_bihamiltonian_chain_2`, `ex4_involution`.

## Source correspondence

From `main.tex` (`arXiv:2401.04673v2`):
- `\label{E3}`, `\label{ela2}`:
  two-block ($n = 2, m = 2, n_1 = n_2 = 1, \alpha = 1$) algebraic curves, $s = 1$ Miura map,
  conformally flat Hamiltonians $(h_1, h_2)$, Poisson operators $(\pi_0, \pi_1)$,
  Hamiltonian vector fields $(X_1, X_2)$, and both bi-Hamiltonian chains.

## Formalization notes

See `Papers/arxiv_2401_04673/ErrataCounterexamples.lean` and `Papers/arxiv_2401_04673/README.md`
(`## Formalization Notes`) for formalized counterexamples addressing the omitted $-c_2/x_1^2$ and
$4x_1^2$ vs $4x_1$ discrepancies in `\label{E3}`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics

/-! ### Private polynomial partial-derivative helpers on `Fin n → ℝ` -/

section PolyDerivHelpers

private lemma partialDeriv_coord_eq_ite {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, partialDeriv_coord_self]
  · simp only [hij, ↓reduceIte, partialDeriv_coord_of_ne hij]

private lemma partialDeriv_coord_sq {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ (y j) ^ 2) x = if i = j then 2 * x j else 0 := by
  have hfn : (fun y : Fin n → ℝ ↦ (y j) ^ 2) = fun y ↦ y j * y j := funext fun y ↦ sq (y j)
  rw [hfn, partialDeriv_mul i (by fun_prop) (by fun_prop), partialDeriv_coord_eq_ite]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma partialDeriv_coord_cube {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ (y j) ^ 3) x =
      if i = j then 3 * (x j) ^ 2 else 0 := by
  have hfn : (fun y : Fin n → ℝ ↦ (y j) ^ 3) = fun y ↦ y j * (y j) ^ 2 :=
    funext fun y ↦ by ring
  rw [hfn, partialDeriv_mul i (by fun_prop) (by fun_prop), partialDeriv_coord_eq_ite,
    partialDeriv_coord_sq]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma partialDeriv_coord_pow4 {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ (y j) ^ 4) x =
      if i = j then 4 * (x j) ^ 3 else 0 := by
  have hfn : (fun y : Fin n → ℝ ↦ (y j) ^ 4) = fun y ↦ y j * (y j) ^ 3 :=
    funext fun y ↦ by ring
  rw [hfn, partialDeriv_mul i (by fun_prop) (by fun_prop), partialDeriv_coord_eq_ite,
    partialDeriv_coord_cube]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma partialDeriv_div_coord0 {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (i : Fin n) (hf : DifferentiableAt ℝ f x) (hx₀ : x 0 ≠ 0) :
    partialDeriv i (fun y : Fin n → ℝ ↦ f y / y 0) x =
      (partialDeriv i f x * x 0 - f x * if i = 0 then 1 else 0) / (x 0) ^ 2 := by
  rw [partialDeriv_div i hf (by fun_prop) hx₀, partialDeriv_coord_eq_ite]

private lemma differentiableAt_div_coord0 {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (hx₀ : x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ f y / y 0) x := by
  have h0 : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y 0) x := by fun_prop
  have hinv : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ (y 0)⁻¹) x :=
    (differentiableAt_inv_iff.mpr hx₀).comp x h0
  simpa only [div_eq_mul_inv] using (by fun_prop : DifferentiableAt ℝ (fun y ↦ f y * (y 0)⁻¹) x)

end PolyDerivHelpers

/-! ### 2. Two-block bi-Hamiltonian Stäckel system -/

section Example4

/-- Separation curve for the two-block ($n = 2, m = 2, n_1 = n_2 = 1, \alpha = 1$) Stäckel
system in the $s = 0$ representation:
$\lambda^2(c_1\lambda + h_1) + c_2\lambda + h_2 = \frac{1}{2}\lambda\mu^2 + \lambda^4$. -/
@[expose] def ex4Curve0 (h₁ h₂ c₁ c₂ lam mu : ℝ) : Prop :=
  lam ^ 2 * (c₁ * lam + h₁) + c₂ * lam + h₂ = 1 / 2 * lam * mu ^ 2 + lam ^ 4

theorem ex4Curve0_def (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex4Curve0 h₁ h₂ c₁ c₂ lam mu =
      (lam ^ 2 * (c₁ * lam + h₁) + c₂ * lam + h₂ = 1 / 2 * lam * mu ^ 2 + lam ^ 4) := rfl

@[simp, grind =] theorem ex4Curve0_iff (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex4Curve0 h₁ h₂ c₁ c₂ lam mu ↔
      lam ^ 2 * (c₁ * lam + h₁) + c₂ * lam + h₂ = 1 / 2 * lam * mu ^ 2 + lam ^ 4 := Iff.rfl

/-- Separation curve for the two-block Stäckel system in the $s = 1$ Miura representation:
$\bar{\lambda}^2(\bar{h}_1 + \bar{c}_1\bar{\lambda}^{-1}) + \bar{h}_2 + \bar{c}_2\bar{\lambda}^{-1}
= \frac{1}{2}\bar{\lambda}^2\bar{\mu}^2 + \bar{\lambda}^3$. -/
@[expose] def ex4Curve1 (h₁ h₂ c₁ c₂ lam mu : ℝ) : Prop :=
  lam ^ 2 * (h₁ + c₁ * lam⁻¹) + h₂ + c₂ * lam⁻¹ = 1 / 2 * lam ^ 2 * mu ^ 2 + lam ^ 3

theorem ex4Curve1_def (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex4Curve1 h₁ h₂ c₁ c₂ lam mu =
      (lam ^ 2 * (h₁ + c₁ * lam⁻¹) + h₂ + c₂ * lam⁻¹ =
        1 / 2 * lam ^ 2 * mu ^ 2 + lam ^ 3) := rfl

@[simp, grind =] theorem ex4Curve1_iff (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex4Curve1 h₁ h₂ c₁ c₂ lam mu ↔
      lam ^ 2 * (h₁ + c₁ * lam⁻¹) + h₂ + c₂ * lam⁻¹ =
        1 / 2 * lam ^ 2 * mu ^ 2 + lam ^ 3 := Iff.rfl

/-- Algebraic invariance of the two-block curve under the $s = 1$ Miura map
$(\bar{\lambda}, \bar{\mu}) = (\lambda, \lambda^{-1}\mu)$,
$(\bar{c}_1, \bar{c}_2, \bar{h}_1, \bar{h}_2) = (h_1, h_2, c_1, c_2)$ for $\lambda \neq 0$. -/
theorem ex4_miura1_curve {lam : ℝ} (hlam : lam ≠ 0) (h₁ h₂ c₁ c₂ mu : ℝ) :
    ex4Curve0 h₁ h₂ c₁ c₂ lam mu ↔ ex4Curve1 c₁ c₂ h₁ h₂ lam (lam⁻¹ * mu) := by
  rw [ex4Curve0_iff, ex4Curve1_iff]
  constructor
  · intro h
    calc
      lam ^ 2 * (c₁ + h₁ * lam⁻¹) + c₂ + h₂ * lam⁻¹
          = (lam ^ 2 * (c₁ * lam + h₁) + c₂ * lam + h₂) * lam⁻¹ := by field_simp [hlam]
      _ = (1 / 2 * lam * mu ^ 2 + lam ^ 4) * lam⁻¹ := by rw [h]
      _ = 1 / 2 * lam ^ 2 * (lam⁻¹ * mu) ^ 2 + lam ^ 3 := by field_simp [hlam]
  · intro h
    calc
      lam ^ 2 * (c₁ * lam + h₁) + c₂ * lam + h₂
          = (lam ^ 2 * (c₁ + h₁ * lam⁻¹) + c₂ + h₂ * lam⁻¹) * lam := by field_simp [hlam]
      _ = (1 / 2 * lam ^ 2 * (lam⁻¹ * mu) ^ 2 + lam ^ 3) * lam := by rw [h]
      _ = 1 / 2 * lam * mu ^ 2 + lam ^ 4 := by field_simp [hlam]

/-- First Casimir coordinate $c_1$ in the two-block Stäckel example. -/
@[expose] def ex4Casimir1 (ξ : Fin 6 → ℝ) : ℝ := ξ 4

theorem ex4Casimir1_def : ex4Casimir1 = fun ξ ↦ ξ 4 := rfl

@[simp, grind =] theorem ex4Casimir1_apply (ξ : Fin 6 → ℝ) : ex4Casimir1 ξ = ξ 4 := rfl

/-- Second Casimir coordinate $c_2$ in the two-block Stäckel example. -/
@[expose] def ex4Casimir2 (ξ : Fin 6 → ℝ) : ℝ := ξ 5

theorem ex4Casimir2_def : ex4Casimir2 = fun ξ ↦ ξ 5 := rfl

@[simp, grind =] theorem ex4Casimir2_apply (ξ : Fin 6 → ℝ) : ex4Casimir2 ξ = ξ 5 := rfl

/-- First Stäckel Hamiltonian $h_1$ in conformally flat coordinates
$(x_1, x_2, y_1, y_2, c_1, c_2)$:
$\frac{1}{2x_1}y_1^2 + \frac{1}{2x_1}y_2^2 + x_1^2 + \frac{1}{2}x_2^2
- c_1\left(x_1 + \frac{x_2^2}{4x_1}\right) - \frac{c_2}{x_1}$. -/
@[expose] noncomputable def ex4Ham1 (ξ : Fin 6 → ℝ) : ℝ :=
  (1 / 2 * (ξ 2) ^ 2) / ξ 0 + (1 / 2 * (ξ 3) ^ 2) / ξ 0 + (ξ 0) ^ 2 + 1 / 2 * (ξ 1) ^ 2 -
    ξ 4 * ξ 0 - (1 / 4 * (ξ 4 * (ξ 1) ^ 2)) / ξ 0 - ξ 5 / ξ 0

theorem ex4Ham1_def :
    ex4Ham1 = fun ξ ↦
      (1 / 2 * (ξ 2) ^ 2) / ξ 0 + (1 / 2 * (ξ 3) ^ 2) / ξ 0 + (ξ 0) ^ 2 + 1 / 2 * (ξ 1) ^ 2 -
        ξ 4 * ξ 0 - (1 / 4 * (ξ 4 * (ξ 1) ^ 2)) / ξ 0 - ξ 5 / ξ 0 := rfl

@[simp, grind =] theorem ex4Ham1_apply (ξ : Fin 6 → ℝ) :
    ex4Ham1 ξ =
      (1 / 2 * (ξ 2) ^ 2) / ξ 0 + (1 / 2 * (ξ 3) ^ 2) / ξ 0 + (ξ 0) ^ 2 + 1 / 2 * (ξ 1) ^ 2 -
        ξ 4 * ξ 0 - (1 / 4 * (ξ 4 * (ξ 1) ^ 2)) / ξ 0 - ξ 5 / ξ 0 := rfl

/-- Second Stäckel Hamiltonian $h_2$ in conformally flat coordinates
$(x_1, x_2, y_1, y_2, c_1, c_2)$:
$-\frac{x_2^2}{8x_1}y_1^2 + \left(-\frac{1}{2}x_1 - \frac{x_2^2}{8x_1}\right)y_2^2
+ \frac{1}{2}x_2 y_1 y_2 - \frac{1}{16}x_2^4 + \frac{c_1 x_2^4}{16 x_1}
+ \frac{c_2 x_2^2}{4 x_1}$. -/
@[expose] noncomputable def ex4Ham2 (ξ : Fin 6 → ℝ) : ℝ :=
  -(1 / 8 * ((ξ 1) ^ 2 * (ξ 2) ^ 2)) / ξ 0 - 1 / 2 * (ξ 0 * (ξ 3) ^ 2) -
    (1 / 8 * ((ξ 1) ^ 2 * (ξ 3) ^ 2)) / ξ 0 + 1 / 2 * (ξ 1 * ξ 2 * ξ 3) -
    1 / 16 * (ξ 1) ^ 4 + (1 / 16 * (ξ 4 * (ξ 1) ^ 4)) / ξ 0 + (1 / 4 * (ξ 5 * (ξ 1) ^ 2)) / ξ 0

theorem ex4Ham2_def :
    ex4Ham2 = fun ξ ↦
      -(1 / 8 * ((ξ 1) ^ 2 * (ξ 2) ^ 2)) / ξ 0 - 1 / 2 * (ξ 0 * (ξ 3) ^ 2) -
        (1 / 8 * ((ξ 1) ^ 2 * (ξ 3) ^ 2)) / ξ 0 + 1 / 2 * (ξ 1 * ξ 2 * ξ 3) -
        1 / 16 * (ξ 1) ^ 4 + (1 / 16 * (ξ 4 * (ξ 1) ^ 4)) / ξ 0 +
        (1 / 4 * (ξ 5 * (ξ 1) ^ 2)) / ξ 0 := rfl

@[simp, grind =] theorem ex4Ham2_apply (ξ : Fin 6 → ℝ) :
    ex4Ham2 ξ =
      -(1 / 8 * ((ξ 1) ^ 2 * (ξ 2) ^ 2)) / ξ 0 - 1 / 2 * (ξ 0 * (ξ 3) ^ 2) -
        (1 / 8 * ((ξ 1) ^ 2 * (ξ 3) ^ 2)) / ξ 0 + 1 / 2 * (ξ 1 * ξ 2 * ξ 3) -
        1 / 16 * (ξ 1) ^ 4 + (1 / 16 * (ξ 4 * (ξ 1) ^ 4)) / ξ 0 +
        (1 / 4 * (ξ 5 * (ξ 1) ^ 2)) / ξ 0 := rfl

/-- First Hamiltonian vector field $X_1 = \pi_0 d h_1$ in conformally flat coordinates
$(x_1, x_2, y_1, y_2, c_1, c_2)$, including the $-c_2/x_1^2$ term from $-\partial_{x_1} h_1$. -/
@[expose] noncomputable def ex4Vec1 (ξ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![ξ 2 / ξ 0, ξ 3 / ξ 0,
    1 / (2 * (ξ 0) ^ 2) * (ξ 2) ^ 2 + 1 / (2 * (ξ 0) ^ 2) * (ξ 3) ^ 2 - 2 * ξ 0 +
      ξ 4 * (1 - (ξ 1) ^ 2 / (4 * (ξ 0) ^ 2)) - ξ 5 / (ξ 0) ^ 2,
    -ξ 1 + 1 / 2 * ξ 4 * (ξ 1 / ξ 0), 0, 0]

theorem ex4Vec1_def :
    ex4Vec1 = fun ξ ↦
      ![ξ 2 / ξ 0, ξ 3 / ξ 0,
        1 / (2 * (ξ 0) ^ 2) * (ξ 2) ^ 2 + 1 / (2 * (ξ 0) ^ 2) * (ξ 3) ^ 2 - 2 * ξ 0 +
          ξ 4 * (1 - (ξ 1) ^ 2 / (4 * (ξ 0) ^ 2)) - ξ 5 / (ξ 0) ^ 2,
        -ξ 1 + 1 / 2 * ξ 4 * (ξ 1 / ξ 0), 0, 0] := rfl

@[simp, grind =] theorem ex4Vec1_apply (ξ : Fin 6 → ℝ) (i : Fin 6) :
    ex4Vec1 ξ i =
      (![ξ 2 / ξ 0, ξ 3 / ξ 0,
        1 / (2 * (ξ 0) ^ 2) * (ξ 2) ^ 2 + 1 / (2 * (ξ 0) ^ 2) * (ξ 3) ^ 2 - 2 * ξ 0 +
          ξ 4 * (1 - (ξ 1) ^ 2 / (4 * (ξ 0) ^ 2)) - ξ 5 / (ξ 0) ^ 2,
        -ξ 1 + 1 / 2 * ξ 4 * (ξ 1 / ξ 0), 0, 0] : Fin 6 → ℝ) i := rfl

/-- Second Hamiltonian vector field $X_2 = \pi_0 d h_2$ in conformally flat coordinates
$(x_1, x_2, y_1, y_2, c_1, c_2)$, with the exact derivative denominator $4 x_1$ in its second
component. -/
@[expose] noncomputable def ex4Vec2 (ξ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-1 / 4 * ((ξ 1) ^ 2 / ξ 0) * ξ 2 + 1 / 2 * ξ 1 * ξ 3,
    -(ξ 0 + 1 / 4 * ((ξ 1) ^ 2 / ξ 0)) * ξ 3 + 1 / 2 * ξ 1 * ξ 2,
    -1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) * (ξ 2) ^ 2 -
      (-1 / 2 + 1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)) * (ξ 3) ^ 2 +
      1 / 16 * ξ 4 * ((ξ 1) ^ 4 / (ξ 0) ^ 2) + 1 / 4 * ξ 5 * ((ξ 1) ^ 2 / (ξ 0) ^ 2),
    1 / 4 * (ξ 1 / ξ 0) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) - 1 / 2 * ξ 2 * ξ 3 + 1 / 4 * (ξ 1) ^ 3 -
      1 / 4 * ξ 4 * ((ξ 1) ^ 3 / ξ 0) - 1 / 2 * ξ 5 * (ξ 1 / ξ 0), 0, 0]

theorem ex4Vec2_def :
    ex4Vec2 = fun ξ ↦
      ![-1 / 4 * ((ξ 1) ^ 2 / ξ 0) * ξ 2 + 1 / 2 * ξ 1 * ξ 3,
        -(ξ 0 + 1 / 4 * ((ξ 1) ^ 2 / ξ 0)) * ξ 3 + 1 / 2 * ξ 1 * ξ 2,
        -1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) * (ξ 2) ^ 2 -
          (-1 / 2 + 1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)) * (ξ 3) ^ 2 +
          1 / 16 * ξ 4 * ((ξ 1) ^ 4 / (ξ 0) ^ 2) + 1 / 4 * ξ 5 * ((ξ 1) ^ 2 / (ξ 0) ^ 2),
        1 / 4 * (ξ 1 / ξ 0) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) - 1 / 2 * ξ 2 * ξ 3 + 1 / 4 * (ξ 1) ^ 3 -
          1 / 4 * ξ 4 * ((ξ 1) ^ 3 / ξ 0) - 1 / 2 * ξ 5 * (ξ 1 / ξ 0), 0, 0] := rfl

@[simp, grind =] theorem ex4Vec2_apply (ξ : Fin 6 → ℝ) (i : Fin 6) :
    ex4Vec2 ξ i =
      (![-1 / 4 * ((ξ 1) ^ 2 / ξ 0) * ξ 2 + 1 / 2 * ξ 1 * ξ 3,
        -(ξ 0 + 1 / 4 * ((ξ 1) ^ 2 / ξ 0)) * ξ 3 + 1 / 2 * ξ 1 * ξ 2,
        -1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) * (ξ 2) ^ 2 -
          (-1 / 2 + 1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)) * (ξ 3) ^ 2 +
          1 / 16 * ξ 4 * ((ξ 1) ^ 4 / (ξ 0) ^ 2) + 1 / 4 * ξ 5 * ((ξ 1) ^ 2 / (ξ 0) ^ 2),
        1 / 4 * (ξ 1 / ξ 0) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) - 1 / 2 * ξ 2 * ξ 3 + 1 / 4 * (ξ 1) ^ 3 -
          1 / 4 * ξ 4 * ((ξ 1) ^ 3 / ξ 0) - 1 / 2 * ξ 5 * (ξ 1 / ξ 0), 0, 0] :
          Fin 6 → ℝ) i := rfl

/-- Canonical rank-$4$ Poisson bivector matrix $\pi_0$ in conformally flat coordinates
$(x_1, x_2, y_1, y_2, c_1, c_2)$. -/
@[expose] def ex4Pi0 (ξ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ := ex3Pi0 ξ

theorem ex4Pi0_def : ex4Pi0 = ex3Pi0 := rfl

@[simp, grind =] theorem ex4Pi0_apply (ξ : Fin 6 → ℝ) (i j : Fin 6) :
    ex4Pi0 ξ i j = ex3Pi0 ξ i j := rfl

/-- Compatible Poisson bivector matrix $\pi_1(\bm{x}, \bm{y}, \bm{c})$ in conformally flat
coordinates $(x_1, x_2, y_1, y_2, c_1, c_2)$. -/
@[expose] noncomputable def ex4Pi1 (ξ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then ξ 0
    else if i = 2 ∧ j = 0 then -ξ 0
    else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1 / 2 * ξ 1
    else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(1 / 2 * ξ 1)
    else if i = 2 ∧ j = 3 then 1 / 2 * ξ 3
    else if i = 3 ∧ j = 2 then -(1 / 2 * ξ 3)
    else if j = 4 then ex4Vec1 ξ i
    else if i = 4 then -ex4Vec1 ξ j
    else if j = 5 then ex4Vec2 ξ i
    else if i = 5 then -ex4Vec2 ξ j
    else 0

theorem ex4Pi1_def :
    ex4Pi1 = fun ξ ↦
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 2 then ξ 0
        else if i = 2 ∧ j = 0 then -ξ 0
        else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1 / 2 * ξ 1
        else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(1 / 2 * ξ 1)
        else if i = 2 ∧ j = 3 then 1 / 2 * ξ 3
        else if i = 3 ∧ j = 2 then -(1 / 2 * ξ 3)
        else if j = 4 then ex4Vec1 ξ i
        else if i = 4 then -ex4Vec1 ξ j
        else if j = 5 then ex4Vec2 ξ i
        else if i = 5 then -ex4Vec2 ξ j
        else 0 := rfl

@[simp, grind =] theorem ex4Pi1_apply (ξ : Fin 6 → ℝ) (i j : Fin 6) :
    ex4Pi1 ξ i j =
      if i = 0 ∧ j = 2 then ξ 0
      else if i = 2 ∧ j = 0 then -ξ 0
      else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1 / 2 * ξ 1
      else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(1 / 2 * ξ 1)
      else if i = 2 ∧ j = 3 then 1 / 2 * ξ 3
      else if i = 3 ∧ j = 2 then -(1 / 2 * ξ 3)
      else if j = 4 then ex4Vec1 ξ i
      else if i = 4 then -ex4Vec1 ξ j
      else if j = 5 then ex4Vec2 ξ i
      else if i = 5 then -ex4Vec2 ξ j
      else 0 := rfl

/-- Pointwise skew-symmetry of `ex4Pi0`. -/
theorem ex4Pi0_isSkewSymmetric : IsSkewSymmetricOperatorField ex4Pi0 :=
  ex3Pi0_isSkewSymmetric

/-- `ex4Pi0` is a constant Poisson operator field on `Fin 6 → ℝ`. -/
theorem ex4Pi0_isPoissonOperatorField : IsPoissonOperatorField ex4Pi0 :=
  ex3Pi0_isPoissonOperatorField

/-- Pointwise skew-symmetry of `ex4Pi1`. -/
theorem ex4Pi1_isSkewSymmetric : IsSkewSymmetricOperatorField ex4Pi1 := by
  intro ξ; ext i j
  fin_cases i <;> fin_cases j <;> simp [ex4Pi1_apply, ex4Vec1_apply, ex4Vec2_apply]

private lemma grad_ex4Casimir1 (ξ : Fin 6 → ℝ) :
    grad ex4Casimir1 ξ = ![0, 0, 0, 0, 1, 0] := by
  ext i; rw [grad_apply, ex4Casimir1_def, partialDeriv_coord_eq_ite]
  fin_cases i <;> simp

private lemma grad_ex4Casimir2 (ξ : Fin 6 → ℝ) :
    grad ex4Casimir2 ξ = ![0, 0, 0, 0, 0, 1] := by
  ext i; rw [grad_apply, ex4Casimir2_def, partialDeriv_coord_eq_ite]
  fin_cases i <;> simp

private lemma grad_ex4Ham1 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) :
    grad ex4Ham1 ξ =
      ![-(1 / (2 * (ξ 0) ^ 2) * (ξ 2) ^ 2 + 1 / (2 * (ξ 0) ^ 2) * (ξ 3) ^ 2 - 2 * ξ 0 +
          ξ 4 * (1 - (ξ 1) ^ 2 / (4 * (ξ 0) ^ 2)) - ξ 5 / (ξ 0) ^ 2),
        -(-ξ 1 + 1 / 2 * ξ 4 * (ξ 1 / ξ 0)),
        ξ 2 / ξ 0, ξ 3 / ξ 0,
        -(ξ 0 + (ξ 1) ^ 2 / (4 * ξ 0)), -(1 / ξ 0)] := by
  have hdiv : ∀ {f : (Fin 6 → ℝ) → ℝ}, DifferentiableAt ℝ f ξ →
      DifferentiableAt ℝ (fun y ↦ f y / y 0) ξ :=
    fun hf ↦ differentiableAt_div_coord0 hf hx₁
  ext i; rw [grad_apply, ex4Ham1_def]
  rw [partialDeriv_sub i (by fun_prop) (hdiv (by fun_prop)),
    partialDeriv_sub i (by fun_prop) (hdiv (by fun_prop)),
    partialDeriv_sub i (by fun_prop) (by fun_prop),
    partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_add i (hdiv (by fun_prop)) (hdiv (by fun_prop)),
    partialDeriv_div_coord0 i (by fun_prop) hx₁,
    partialDeriv_div_coord0 i (by fun_prop) hx₁,
    partialDeriv_div_coord0 i (by fun_prop) hx₁,
    partialDeriv_div_coord0 i (by fun_prop) hx₁,
    partialDeriv_const_mul i (1 / 2), partialDeriv_const_mul i (1 / 2),
    partialDeriv_const_mul i (1 / 2), partialDeriv_const_mul i (1 / 4),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop)]
  simp only [partialDeriv_coord_sq, partialDeriv_coord_eq_ite]
  fin_cases i <;> simp <;> field_simp <;> ring

private lemma grad_ex4Ham2 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) :
    grad ex4Ham2 ξ =
      ![-(-1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) * (ξ 2) ^ 2 -
          (-1 / 2 + 1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)) * (ξ 3) ^ 2 +
          1 / 16 * ξ 4 * ((ξ 1) ^ 4 / (ξ 0) ^ 2) + 1 / 4 * ξ 5 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)),
        -(1 / 4 * (ξ 1 / ξ 0) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) - 1 / 2 * ξ 2 * ξ 3 + 1 / 4 * (ξ 1) ^ 3 -
          1 / 4 * ξ 4 * ((ξ 1) ^ 3 / ξ 0) - 1 / 2 * ξ 5 * (ξ 1 / ξ 0)),
        -1 / 4 * ((ξ 1) ^ 2 / ξ 0) * ξ 2 + 1 / 2 * ξ 1 * ξ 3,
        -(ξ 0 + 1 / 4 * ((ξ 1) ^ 2 / ξ 0)) * ξ 3 + 1 / 2 * ξ 1 * ξ 2,
        1 / 16 * ((ξ 1) ^ 4 / ξ 0), 1 / 4 * ((ξ 1) ^ 2 / ξ 0)] := by
  have hdiv : ∀ {f : (Fin 6 → ℝ) → ℝ}, DifferentiableAt ℝ f ξ →
      DifferentiableAt ℝ (fun y ↦ f y / y 0) ξ :=
    fun hf ↦ differentiableAt_div_coord0 hf hx₁
  ext i; rw [grad_apply, ex4Ham2_def]
  rw [partialDeriv_add i (by fun_prop) (hdiv (by fun_prop)),
    partialDeriv_add i (by fun_prop) (hdiv (by fun_prop)),
    partialDeriv_sub i (by fun_prop) (by fun_prop),
    partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_sub i (by fun_prop) (hdiv (by fun_prop)),
    partialDeriv_sub i (hdiv (by fun_prop)) (by fun_prop),
    partialDeriv_div_coord0 i (by fun_prop) hx₁,
    partialDeriv_div_coord0 i (by fun_prop) hx₁,
    partialDeriv_div_coord0 i (by fun_prop) hx₁,
    partialDeriv_div_coord0 i (by fun_prop) hx₁,
    partialDeriv_neg i,
    partialDeriv_const_mul i (1 / 8), partialDeriv_const_mul i (1 / 2),
    partialDeriv_const_mul i (1 / 8), partialDeriv_const_mul i (1 / 2),
    partialDeriv_const_mul i (1 / 16), partialDeriv_const_mul i (1 / 16),
    partialDeriv_const_mul i (1 / 4),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop)]
  simp only [partialDeriv_coord_sq, partialDeriv_coord_pow4, partialDeriv_coord_eq_ite]
  fin_cases i <;> simp <;> field_simp <;> ring

private lemma ex4_pi0_dc1 (ξ : Fin 6 → ℝ) :
    noncanonicalHamiltonianVec ex4Pi0 ex4Casimir1 ξ = 0 :=
  congrFun ex3_bihamiltonian_chain_01.1 ξ

private lemma ex4_pi0_dc2 (ξ : Fin 6 → ℝ) :
    noncanonicalHamiltonianVec ex4Pi0 ex4Casimir2 ξ = 0 :=
  congrFun ex3_bihamiltonian_chain_02.2.1 ξ

/-- Verification that $\pi_0 d h_1 = X_1$ for $x_1 \neq 0$ in the two-block Stäckel example. -/
theorem noncanonicalHamiltonianVec_ex4Pi0_ex4Ham1 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) :
    noncanonicalHamiltonianVec ex4Pi0 ex4Ham1 ξ = ex4Vec1 ξ := by
  ext i; rw [noncanonicalHamiltonianVec_apply, grad_ex4Ham1 hx₁, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec1_apply]

/-- Verification that $\pi_0 d h_2 = X_2$ for $x_1 \neq 0$ in the two-block Stäckel example. -/
theorem noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) :
    noncanonicalHamiltonianVec ex4Pi0 ex4Ham2 ξ = ex4Vec2 ξ := by
  ext i; rw [noncanonicalHamiltonianVec_apply, grad_ex4Ham2 hx₁, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec2_apply]

private lemma ex4_pi1_dc1 (ξ : Fin 6 → ℝ) :
    noncanonicalHamiltonianVec ex4Pi1 ex4Casimir1 ξ = ex4Vec1 ξ := by
  ext i; rw [noncanonicalHamiltonianVec_apply, grad_ex4Casimir1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex4Pi1_apply, ex4Vec1_apply]

private lemma ex4_pi1_dc2 (ξ : Fin 6 → ℝ) :
    noncanonicalHamiltonianVec ex4Pi1 ex4Casimir2 ξ = ex4Vec2 ξ := by
  ext i; rw [noncanonicalHamiltonianVec_apply, grad_ex4Casimir2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex4Pi1_apply, ex4Vec2_apply]

private lemma ex4_pi1_dh1 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) :
    noncanonicalHamiltonianVec ex4Pi1 ex4Ham1 ξ = 0 := by
  ext i; rw [noncanonicalHamiltonianVec_apply, grad_ex4Ham1 hx₁, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex4Pi1_apply, ex4Vec1_apply, ex4Vec2_apply] <;> field_simp <;> ring

private lemma ex4_pi1_dh2 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) :
    noncanonicalHamiltonianVec ex4Pi1 ex4Ham2 ξ = 0 := by
  ext i; rw [noncanonicalHamiltonianVec_apply, grad_ex4Ham2 hx₁, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex4Pi1_apply, ex4Vec1_apply, ex4Vec2_apply] <;> field_simp <;> ring

/-- First bi-Hamiltonian chain $(\pi_0, \pi_1)$ for the two-block Stäckel system ($x_1 \neq 0$):
$\pi_0 dc_1 = 0$, $\pi_0 dh_1 = X_1 = \pi_1 dc_1$, and $0 = \pi_1 dh_1$. -/
theorem ex4_bihamiltonian_chain_1 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) :
    noncanonicalHamiltonianVec ex4Pi0 ex4Casimir1 ξ = 0 ∧
      noncanonicalHamiltonianVec ex4Pi0 ex4Ham1 ξ = ex4Vec1 ξ ∧
      noncanonicalHamiltonianVec ex4Pi1 ex4Casimir1 ξ = ex4Vec1 ξ ∧
      noncanonicalHamiltonianVec ex4Pi1 ex4Ham1 ξ = 0 :=
  ⟨ex4_pi0_dc1 ξ, noncanonicalHamiltonianVec_ex4Pi0_ex4Ham1 hx₁, ex4_pi1_dc1 ξ,
    ex4_pi1_dh1 hx₁⟩

/-- Second bi-Hamiltonian chain $(\pi_0, \pi_1)$ for the two-block Stäckel system ($x_1 \neq 0$):
$\pi_0 dc_2 = 0$, $\pi_0 dh_2 = X_2 = \pi_1 dc_2$, and $0 = \pi_1 dh_2$. -/
theorem ex4_bihamiltonian_chain_2 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) :
    noncanonicalHamiltonianVec ex4Pi0 ex4Casimir2 ξ = 0 ∧
      noncanonicalHamiltonianVec ex4Pi0 ex4Ham2 ξ = ex4Vec2 ξ ∧
      noncanonicalHamiltonianVec ex4Pi1 ex4Casimir2 ξ = ex4Vec2 ξ ∧
      noncanonicalHamiltonianVec ex4Pi1 ex4Ham2 ξ = 0 :=
  ⟨ex4_pi0_dc2 ξ, noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2 hx₁, ex4_pi1_dc2 ξ,
    ex4_pi1_dh2 hx₁⟩

/-- Involution $\{h_1, h_2\}_{\pi_s} = 0$ for both Poisson structures $s \in \{0, 1\}$ when
$x_1 \neq 0$ in the two-block Stäckel system. -/
theorem ex4_involution {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) :
    noncanonicalBracket ex4Pi0 ex4Ham1 ex4Ham2 ξ = 0 ∧
      noncanonicalBracket ex4Pi1 ex4Ham1 ex4Ham2 ξ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [noncanonicalBracket_apply, ← noncanonicalHamiltonianVec_def,
      noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2 hx₁, grad_ex4Ham1 hx₁, dotProduct,
      Fin.sum_univ_six]
    simp [ex4Vec2_apply]; field_simp [hx₁]; ring
  · rw [noncanonicalBracket_apply, ← noncanonicalHamiltonianVec_def, ex4_pi1_dh2 hx₁]
    simp [dotProduct_zero]

end Example4

end Papers.arxiv_2401_04673
