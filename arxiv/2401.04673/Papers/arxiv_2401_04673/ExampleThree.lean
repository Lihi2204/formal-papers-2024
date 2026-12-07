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

public import Papers.arxiv_2401_04673.NoncanonicalPoisson

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One-Block Three-Hamiltonian Stäckel Example (Example 3)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
explicit one-block three-Hamiltonian Stäckel example in Section 5 of Błaszak–Marciniak
(`arXiv:2401.04673v2`), covering Example 3. Formalized errata counterexamples and
block-curve identifications live in `Papers/arxiv_2401_04673/ErrataCounterexamples.lean`, and
Poisson compatibility and pencil Jacobi identities live in
`Papers/arxiv_2401_04673/ExamplesPoissonPencil.lean`.

## Main declarations

- **One-block three-Hamiltonian Stäckel system**:
  `ex3Curve0`, `ex3Curve1`, `ex3Curve2`, `ex3_miura1_curve`, `ex3_miura2_curve`,
  `ex3Casimir1`, `ex3Casimir2`, `ex3Ham1`, `ex3Ham2`, `ex3Vec1`, `ex3Vec2`,
  `ex3Pi0`, `ex3Pi1`, `ex3Pi2`, `ex3Pi0_isSkewSymmetric`, `ex3Pi0_isPoissonOperatorField`,
  `ex3Pi1_isSkewSymmetric`, `ex3Pi2_isSkewSymmetric`,
  `noncanonicalHamiltonianVec_ex3Pi0_ex3Ham1`, `noncanonicalHamiltonianVec_ex3Pi0_ex3Ham2`,
  `ex3_bihamiltonian_chain_01`, `ex3_bihamiltonian_chain_02`, `ex3_bihamiltonian_chain_12`,
  `ex3_involution`.

## Source correspondence

From `main.tex` (`arXiv:2401.04673v2`):
- `\label{E2}`, `\label{jola2}`:
  one-block ($n = 2, m = 1, \alpha = 2$) algebraic curves, $s = 1, 2$ Miura maps,
  flat-coordinate Hamiltonians $(h_1, h_2)$, Poisson operators $(\pi_0, \pi_1, \pi_2)$,
  Hamiltonian vector fields $(X_1, X_2)$, and all three bi-Hamiltonian chains.

## Formalization notes

See `Papers/arxiv_2401_04673/ErrataCounterexamples.lean` and `Papers/arxiv_2401_04673/README.md`
(`## Formalization Notes`) for formalized counterexamples addressing the $+\widetilde{\lambda}$ vs
$+\widetilde{\lambda}^2$ discrepancy in `\label{jola2}` and the $-\frac{1}{8}x_2^3$ vs
$-\frac{1}{4}x_2^3$ discrepancy in `\label{E2}`.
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

/-! ### 1. One-block three-Hamiltonian Stäckel system -/

section Example3

/-- Separation curve for the one-block ($n = 2, m = 1, \alpha = 2$) Stäckel system in the
$s = 0$ representation:
$c_2 \lambda^3 + c_1 \lambda^2 + h_1 \lambda + h_2 = \frac{1}{2}\lambda\mu^2 + \lambda^4$. -/
@[expose] def ex3Curve0 (h₁ h₂ c₁ c₂ lam mu : ℝ) : Prop :=
  c₂ * lam ^ 3 + c₁ * lam ^ 2 + h₁ * lam + h₂ = 1 / 2 * lam * mu ^ 2 + lam ^ 4

theorem ex3Curve0_def (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex3Curve0 h₁ h₂ c₁ c₂ lam mu =
      (c₂ * lam ^ 3 + c₁ * lam ^ 2 + h₁ * lam + h₂ = 1 / 2 * lam * mu ^ 2 + lam ^ 4) := rfl

@[simp, grind =] theorem ex3Curve0_iff (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex3Curve0 h₁ h₂ c₁ c₂ lam mu ↔
      c₂ * lam ^ 3 + c₁ * lam ^ 2 + h₁ * lam + h₂ = 1 / 2 * lam * mu ^ 2 + lam ^ 4 := Iff.rfl

/-- Separation curve for the one-block Stäckel system in the $s = 1$ Miura representation:
$\bar{c}_2 \bar{\lambda}^2 + \bar{h}_1 \bar{\lambda} + \bar{h}_2 + \bar{c}_1 \bar{\lambda}^{-1}
= \frac{1}{2}\bar{\lambda}^2\bar{\mu}^2 + \bar{\lambda}^3$. -/
@[expose] def ex3Curve1 (h₁ h₂ c₁ c₂ lam mu : ℝ) : Prop :=
  c₂ * lam ^ 2 + h₁ * lam + h₂ + c₁ * lam⁻¹ = 1 / 2 * lam ^ 2 * mu ^ 2 + lam ^ 3

theorem ex3Curve1_def (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex3Curve1 h₁ h₂ c₁ c₂ lam mu =
      (c₂ * lam ^ 2 + h₁ * lam + h₂ + c₁ * lam⁻¹ = 1 / 2 * lam ^ 2 * mu ^ 2 + lam ^ 3) := rfl

@[simp, grind =] theorem ex3Curve1_iff (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex3Curve1 h₁ h₂ c₁ c₂ lam mu ↔
      c₂ * lam ^ 2 + h₁ * lam + h₂ + c₁ * lam⁻¹ = 1 / 2 * lam ^ 2 * mu ^ 2 + lam ^ 3 := Iff.rfl

/-- Separation curve for the one-block Stäckel system in the $s = 2$ Miura representation, with
the exact transformed right-hand side $+\widetilde{\lambda}^2$:
$\widetilde{h}_1 \widetilde{\lambda} + \widetilde{h}_2 + \widetilde{c}_2 \widetilde{\lambda}^{-1}
+ \widetilde{c}_1 \widetilde{\lambda}^{-2}
= \frac{1}{2}\widetilde{\lambda}^3\widetilde{\mu}^2 + \widetilde{\lambda}^2$. -/
@[expose] def ex3Curve2 (h₁ h₂ c₁ c₂ lam mu : ℝ) : Prop :=
  h₁ * lam + h₂ + c₂ * lam⁻¹ + c₁ * (lam ^ 2)⁻¹ = 1 / 2 * lam ^ 3 * mu ^ 2 + lam ^ 2

theorem ex3Curve2_def (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex3Curve2 h₁ h₂ c₁ c₂ lam mu =
      (h₁ * lam + h₂ + c₂ * lam⁻¹ + c₁ * (lam ^ 2)⁻¹ =
        1 / 2 * lam ^ 3 * mu ^ 2 + lam ^ 2) := rfl

@[simp, grind =] theorem ex3Curve2_iff (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex3Curve2 h₁ h₂ c₁ c₂ lam mu ↔
      h₁ * lam + h₂ + c₂ * lam⁻¹ + c₁ * (lam ^ 2)⁻¹ =
        1 / 2 * lam ^ 3 * mu ^ 2 + lam ^ 2 := Iff.rfl

/-- Algebraic invariance of the one-block curve under the $s = 1$ Miura map
$(\bar{\lambda}, \bar{\mu}) = (\lambda, \lambda^{-1}\mu)$,
$(\bar{c}_1, \bar{c}_2, \bar{h}_1, \bar{h}_2) = (h_2, c_2, c_1, h_1)$ for $\lambda \neq 0$. -/
theorem ex3_miura1_curve {lam : ℝ} (hlam : lam ≠ 0) (h₁ h₂ c₁ c₂ mu : ℝ) :
    ex3Curve0 h₁ h₂ c₁ c₂ lam mu ↔ ex3Curve1 c₁ h₁ h₂ c₂ lam (lam⁻¹ * mu) := by
  rw [ex3Curve0_iff, ex3Curve1_iff]
  constructor
  · intro h
    calc
      c₂ * lam ^ 2 + c₁ * lam + h₁ + h₂ * lam⁻¹
          = (c₂ * lam ^ 3 + c₁ * lam ^ 2 + h₁ * lam + h₂) * lam⁻¹ := by field_simp [hlam]
      _ = (1 / 2 * lam * mu ^ 2 + lam ^ 4) * lam⁻¹ := by rw [h]
      _ = 1 / 2 * lam ^ 2 * (lam⁻¹ * mu) ^ 2 + lam ^ 3 := by field_simp [hlam]
  · intro h
    calc
      c₂ * lam ^ 3 + c₁ * lam ^ 2 + h₁ * lam + h₂
          = (c₂ * lam ^ 2 + c₁ * lam + h₁ + h₂ * lam⁻¹) * lam := by field_simp [hlam]
      _ = (1 / 2 * lam ^ 2 * (lam⁻¹ * mu) ^ 2 + lam ^ 3) * lam := by rw [h]
      _ = 1 / 2 * lam * mu ^ 2 + lam ^ 4 := by field_simp [hlam]

/-- Algebraic invariance of the one-block curve under the $s = 2$ Miura map
$(\widetilde{\lambda}, \widetilde{\mu}) = (\lambda, \lambda^{-2}\mu)$,
$(\widetilde{c}_1, \widetilde{c}_2, \widetilde{h}_1, \widetilde{h}_2) = (h_2, h_1, c_2, c_1)$
for $\lambda \neq 0$. -/
theorem ex3_miura2_curve {lam : ℝ} (hlam : lam ≠ 0) (h₁ h₂ c₁ c₂ mu : ℝ) :
    ex3Curve0 h₁ h₂ c₁ c₂ lam mu ↔ ex3Curve2 c₂ c₁ h₂ h₁ lam ((lam ^ 2)⁻¹ * mu) := by
  rw [ex3Curve0_iff, ex3Curve2_iff]
  constructor
  · intro h
    calc
      c₂ * lam + c₁ + h₁ * lam⁻¹ + h₂ * (lam ^ 2)⁻¹
          = (c₂ * lam ^ 3 + c₁ * lam ^ 2 + h₁ * lam + h₂) * (lam ^ 2)⁻¹ := by
            field_simp [hlam]
      _ = (1 / 2 * lam * mu ^ 2 + lam ^ 4) * (lam ^ 2)⁻¹ := by rw [h]
      _ = 1 / 2 * lam ^ 3 * ((lam ^ 2)⁻¹ * mu) ^ 2 + lam ^ 2 := by field_simp [hlam]
  · intro h
    calc
      c₂ * lam ^ 3 + c₁ * lam ^ 2 + h₁ * lam + h₂
          = (c₂ * lam + c₁ + h₁ * lam⁻¹ + h₂ * (lam ^ 2)⁻¹) * lam ^ 2 := by
            field_simp [hlam]
      _ = (1 / 2 * lam ^ 3 * ((lam ^ 2)⁻¹ * mu) ^ 2 + lam ^ 2) * lam ^ 2 := by rw [h]
      _ = 1 / 2 * lam * mu ^ 2 + lam ^ 4 := by field_simp [hlam]

/-- First Casimir coordinate $c_1$ on `Fin 6 → ℝ` with coordinates
$(x_1, x_2, y_1, y_2, c_1, c_2)$. -/
@[expose] def ex3Casimir1 (ξ : Fin 6 → ℝ) : ℝ := ξ 4

theorem ex3Casimir1_def : ex3Casimir1 = fun ξ ↦ ξ 4 := rfl

@[simp, grind =] theorem ex3Casimir1_apply (ξ : Fin 6 → ℝ) : ex3Casimir1 ξ = ξ 4 := rfl

/-- Second Casimir coordinate $c_2$ on `Fin 6 → ℝ` with coordinates
$(x_1, x_2, y_1, y_2, c_1, c_2)$. -/
@[expose] def ex3Casimir2 (ξ : Fin 6 → ℝ) : ℝ := ξ 5

theorem ex3Casimir2_def : ex3Casimir2 = fun ξ ↦ ξ 5 := rfl

@[simp, grind =] theorem ex3Casimir2_apply (ξ : Fin 6 → ℝ) : ex3Casimir2 ξ = ξ 5 := rfl

/-- First Stäckel Hamiltonian $h_1$ in flat coordinates $(x_1, x_2, y_1, y_2, c_1, c_2)$:
$\frac{1}{2}y_1^2 + \frac{1}{2}y_2^2 + x_1^3 + \frac{1}{2}x_1 x_2^2
- c_2(x_1^2 + \frac{1}{4}x_2^2) - c_1 x_1$. -/
@[expose] noncomputable def ex3Ham1 (ξ : Fin 6 → ℝ) : ℝ :=
  1 / 2 * (ξ 2) ^ 2 + 1 / 2 * (ξ 3) ^ 2 + (ξ 0) ^ 3 + 1 / 2 * (ξ 0 * (ξ 1) ^ 2) -
    ξ 5 * ((ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2) - ξ 4 * ξ 0

theorem ex3Ham1_def :
    ex3Ham1 = fun ξ ↦
      1 / 2 * (ξ 2) ^ 2 + 1 / 2 * (ξ 3) ^ 2 + (ξ 0) ^ 3 + 1 / 2 * (ξ 0 * (ξ 1) ^ 2) -
        ξ 5 * ((ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2) - ξ 4 * ξ 0 := rfl

@[simp, grind =] theorem ex3Ham1_apply (ξ : Fin 6 → ℝ) :
    ex3Ham1 ξ =
      1 / 2 * (ξ 2) ^ 2 + 1 / 2 * (ξ 3) ^ 2 + (ξ 0) ^ 3 + 1 / 2 * (ξ 0 * (ξ 1) ^ 2) -
        ξ 5 * ((ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2) - ξ 4 * ξ 0 := rfl

/-- Second Stäckel Hamiltonian $h_2$ in flat coordinates $(x_1, x_2, y_1, y_2, c_1, c_2)$:
$\frac{1}{2}x_2 y_1 y_2 - \frac{1}{2}x_1 y_2^2 + \frac{1}{4}x_1^2 x_2^2 + \frac{1}{16}x_2^4
- \frac{1}{4}c_2 x_1 x_2^2 - \frac{1}{4}c_1 x_2^2$. -/
@[expose] noncomputable def ex3Ham2 (ξ : Fin 6 → ℝ) : ℝ :=
  1 / 2 * (ξ 1 * ξ 2 * ξ 3) - 1 / 2 * (ξ 0 * (ξ 3) ^ 2) +
    1 / 4 * ((ξ 0) ^ 2 * (ξ 1) ^ 2) + 1 / 16 * (ξ 1) ^ 4 -
    1 / 4 * (ξ 5 * ξ 0 * (ξ 1) ^ 2) - 1 / 4 * (ξ 4 * (ξ 1) ^ 2)

theorem ex3Ham2_def :
    ex3Ham2 = fun ξ ↦
      1 / 2 * (ξ 1 * ξ 2 * ξ 3) - 1 / 2 * (ξ 0 * (ξ 3) ^ 2) +
        1 / 4 * ((ξ 0) ^ 2 * (ξ 1) ^ 2) + 1 / 16 * (ξ 1) ^ 4 -
        1 / 4 * (ξ 5 * ξ 0 * (ξ 1) ^ 2) - 1 / 4 * (ξ 4 * (ξ 1) ^ 2) := rfl

@[simp, grind =] theorem ex3Ham2_apply (ξ : Fin 6 → ℝ) :
    ex3Ham2 ξ =
      1 / 2 * (ξ 1 * ξ 2 * ξ 3) - 1 / 2 * (ξ 0 * (ξ 3) ^ 2) +
        1 / 4 * ((ξ 0) ^ 2 * (ξ 1) ^ 2) + 1 / 16 * (ξ 1) ^ 4 -
        1 / 4 * (ξ 5 * ξ 0 * (ξ 1) ^ 2) - 1 / 4 * (ξ 4 * (ξ 1) ^ 2) := rfl

/-- First Hamiltonian vector field $X_1 = \pi_0 d h_1$ in flat coordinates
$(x_1, x_2, y_1, y_2, c_1, c_2)$. -/
@[expose] noncomputable def ex3Vec1 (ξ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![ξ 2, ξ 3, -3 * (ξ 0) ^ 2 - 1 / 2 * (ξ 1) ^ 2 + 2 * ξ 5 * ξ 0 + ξ 4,
    -ξ 0 * ξ 1 + 1 / 2 * ξ 5 * ξ 1, 0, 0]

theorem ex3Vec1_def :
    ex3Vec1 = fun ξ ↦
      ![ξ 2, ξ 3, -3 * (ξ 0) ^ 2 - 1 / 2 * (ξ 1) ^ 2 + 2 * ξ 5 * ξ 0 + ξ 4,
        -ξ 0 * ξ 1 + 1 / 2 * ξ 5 * ξ 1, 0, 0] := rfl

@[simp, grind =] theorem ex3Vec1_apply (ξ : Fin 6 → ℝ) (i : Fin 6) :
    ex3Vec1 ξ i =
      (![ξ 2, ξ 3, -3 * (ξ 0) ^ 2 - 1 / 2 * (ξ 1) ^ 2 + 2 * ξ 5 * ξ 0 + ξ 4,
        -ξ 0 * ξ 1 + 1 / 2 * ξ 5 * ξ 1, 0, 0] : Fin 6 → ℝ) i := rfl

/-- Second Hamiltonian vector field $X_2 = \pi_0 d h_2$ in flat coordinates
$(x_1, x_2, y_1, y_2, c_1, c_2)$, with the exact $-\frac{1}{4}x_2^3$ term in its fourth
component. -/
@[expose] noncomputable def ex3Vec2 (ξ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![1 / 2 * ξ 1 * ξ 3, 1 / 2 * ξ 1 * ξ 2 - ξ 0 * ξ 3,
    1 / 2 * (ξ 3) ^ 2 - 1 / 2 * ξ 0 * (ξ 1) ^ 2 + 1 / 4 * ξ 5 * (ξ 1) ^ 2,
    -1 / 2 * ξ 2 * ξ 3 - 1 / 2 * (ξ 0) ^ 2 * ξ 1 - 1 / 4 * (ξ 1) ^ 3 +
      1 / 2 * ξ 5 * ξ 0 * ξ 1 + 1 / 2 * ξ 4 * ξ 1, 0, 0]

theorem ex3Vec2_def :
    ex3Vec2 = fun ξ ↦
      ![1 / 2 * ξ 1 * ξ 3, 1 / 2 * ξ 1 * ξ 2 - ξ 0 * ξ 3,
        1 / 2 * (ξ 3) ^ 2 - 1 / 2 * ξ 0 * (ξ 1) ^ 2 + 1 / 4 * ξ 5 * (ξ 1) ^ 2,
        -1 / 2 * ξ 2 * ξ 3 - 1 / 2 * (ξ 0) ^ 2 * ξ 1 - 1 / 4 * (ξ 1) ^ 3 +
          1 / 2 * ξ 5 * ξ 0 * ξ 1 + 1 / 2 * ξ 4 * ξ 1, 0, 0] := rfl

@[simp, grind =] theorem ex3Vec2_apply (ξ : Fin 6 → ℝ) (i : Fin 6) :
    ex3Vec2 ξ i =
      (![1 / 2 * ξ 1 * ξ 3, 1 / 2 * ξ 1 * ξ 2 - ξ 0 * ξ 3,
        1 / 2 * (ξ 3) ^ 2 - 1 / 2 * ξ 0 * (ξ 1) ^ 2 + 1 / 4 * ξ 5 * (ξ 1) ^ 2,
        -1 / 2 * ξ 2 * ξ 3 - 1 / 2 * (ξ 0) ^ 2 * ξ 1 - 1 / 4 * (ξ 1) ^ 3 +
          1 / 2 * ξ 5 * ξ 0 * ξ 1 + 1 / 2 * ξ 4 * ξ 1, 0, 0] : Fin 6 → ℝ) i := rfl

/-- Canonical rank-$4$ Poisson bivector matrix $\pi_0$ on $(x_1, x_2, y_1, y_2, c_1, c_2)$. -/
@[expose] def ex3Pi0 (_ξ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
    else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1
    else 0

theorem ex3Pi0_def :
    ex3Pi0 = fun _ ↦
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
        else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1
        else 0 := rfl

@[simp, grind =] theorem ex3Pi0_apply (ξ : Fin 6 → ℝ) (i j : Fin 6) :
    ex3Pi0 ξ i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
      else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1
      else 0 := rfl

/-- First compatible Poisson bivector matrix $\pi_1(\bm{x}, \bm{y}, \bm{c})$ in flat
coordinates $(x_1, x_2, y_1, y_2, c_1, c_2)$. -/
@[expose] noncomputable def ex3Pi1 (ξ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then ξ 0
    else if i = 2 ∧ j = 0 then -ξ 0
    else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1 / 2 * ξ 1
    else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(1 / 2 * ξ 1)
    else if i = 2 ∧ j = 3 then 1 / 2 * ξ 3
    else if i = 3 ∧ j = 2 then -(1 / 2 * ξ 3)
    else if j = 4 then ex3Vec1 ξ i
    else if i = 4 then -ex3Vec1 ξ j
    else 0

theorem ex3Pi1_def :
    ex3Pi1 = fun ξ ↦
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 2 then ξ 0
        else if i = 2 ∧ j = 0 then -ξ 0
        else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1 / 2 * ξ 1
        else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(1 / 2 * ξ 1)
        else if i = 2 ∧ j = 3 then 1 / 2 * ξ 3
        else if i = 3 ∧ j = 2 then -(1 / 2 * ξ 3)
        else if j = 4 then ex3Vec1 ξ i
        else if i = 4 then -ex3Vec1 ξ j
        else 0 := rfl

@[simp, grind =] theorem ex3Pi1_apply (ξ : Fin 6 → ℝ) (i j : Fin 6) :
    ex3Pi1 ξ i j =
      if i = 0 ∧ j = 2 then ξ 0
      else if i = 2 ∧ j = 0 then -ξ 0
      else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1 / 2 * ξ 1
      else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(1 / 2 * ξ 1)
      else if i = 2 ∧ j = 3 then 1 / 2 * ξ 3
      else if i = 3 ∧ j = 2 then -(1 / 2 * ξ 3)
      else if j = 4 then ex3Vec1 ξ i
      else if i = 4 then -ex3Vec1 ξ j
      else 0 := rfl

/-- Second compatible Poisson bivector matrix $\pi_2(\bm{x}, \bm{y}, \bm{c})$ in flat
coordinates $(x_1, x_2, y_1, y_2, c_1, c_2)$. -/
@[expose] noncomputable def ex3Pi2 (ξ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then (ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2
    else if i = 2 ∧ j = 0 then -((ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2)
    else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1 / 2 * ξ 0 * ξ 1
    else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(1 / 2 * ξ 0 * ξ 1)
    else if i = 1 ∧ j = 3 then 1 / 4 * (ξ 1) ^ 2
    else if i = 3 ∧ j = 1 then -(1 / 4 * (ξ 1) ^ 2)
    else if i = 2 ∧ j = 3 then 1 / 2 * ξ 0 * ξ 3
    else if i = 3 ∧ j = 2 then -(1 / 2 * ξ 0 * ξ 3)
    else if j = 4 then ex3Vec2 ξ i
    else if i = 4 then -ex3Vec2 ξ j
    else if j = 5 then ex3Vec1 ξ i
    else if i = 5 then -ex3Vec1 ξ j
    else 0

theorem ex3Pi2_def :
    ex3Pi2 = fun ξ ↦
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 2 then (ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2
        else if i = 2 ∧ j = 0 then -((ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2)
        else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1 / 2 * ξ 0 * ξ 1
        else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(1 / 2 * ξ 0 * ξ 1)
        else if i = 1 ∧ j = 3 then 1 / 4 * (ξ 1) ^ 2
        else if i = 3 ∧ j = 1 then -(1 / 4 * (ξ 1) ^ 2)
        else if i = 2 ∧ j = 3 then 1 / 2 * ξ 0 * ξ 3
        else if i = 3 ∧ j = 2 then -(1 / 2 * ξ 0 * ξ 3)
        else if j = 4 then ex3Vec2 ξ i
        else if i = 4 then -ex3Vec2 ξ j
        else if j = 5 then ex3Vec1 ξ i
        else if i = 5 then -ex3Vec1 ξ j
        else 0 := rfl

@[simp, grind =] theorem ex3Pi2_apply (ξ : Fin 6 → ℝ) (i j : Fin 6) :
    ex3Pi2 ξ i j =
      if i = 0 ∧ j = 2 then (ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2
      else if i = 2 ∧ j = 0 then -((ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2)
      else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1 / 2 * ξ 0 * ξ 1
      else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(1 / 2 * ξ 0 * ξ 1)
      else if i = 1 ∧ j = 3 then 1 / 4 * (ξ 1) ^ 2
      else if i = 3 ∧ j = 1 then -(1 / 4 * (ξ 1) ^ 2)
      else if i = 2 ∧ j = 3 then 1 / 2 * ξ 0 * ξ 3
      else if i = 3 ∧ j = 2 then -(1 / 2 * ξ 0 * ξ 3)
      else if j = 4 then ex3Vec2 ξ i
      else if i = 4 then -ex3Vec2 ξ j
      else if j = 5 then ex3Vec1 ξ i
      else if i = 5 then -ex3Vec1 ξ j
      else 0 := rfl

/-- Pointwise skew-symmetry of `ex3Pi0`. -/
theorem ex3Pi0_isSkewSymmetric : IsSkewSymmetricOperatorField ex3Pi0 := by
  intro ξ; ext i j; fin_cases i <;> fin_cases j <;> simp [ex3Pi0_apply]

/-- `ex3Pi0` is a constant Poisson operator field on `Fin 6 → ℝ`. -/
theorem ex3Pi0_isPoissonOperatorField : IsPoissonOperatorField ex3Pi0 :=
  isPoissonOperatorField_const_of_transpose_eq_neg (ex3Pi0_isSkewSymmetric 0)

/-- Pointwise skew-symmetry of `ex3Pi1`. -/
theorem ex3Pi1_isSkewSymmetric : IsSkewSymmetricOperatorField ex3Pi1 := by
  intro ξ; ext i j
  fin_cases i <;> fin_cases j <;> simp [ex3Pi1_apply, ex3Vec1_apply, sub_eq_add_neg]

/-- Pointwise skew-symmetry of `ex3Pi2`. -/
theorem ex3Pi2_isSkewSymmetric : IsSkewSymmetricOperatorField ex3Pi2 := by
  intro ξ; ext i j
  fin_cases i <;> fin_cases j <;> simp [ex3Pi2_apply, ex3Vec1_apply, ex3Vec2_apply, sub_eq_add_neg]

private lemma grad_ex3Casimir1 (ξ : Fin 6 → ℝ) :
    grad ex3Casimir1 ξ = ![0, 0, 0, 0, 1, 0] := by
  ext i; rw [grad_apply, ex3Casimir1_def, partialDeriv_coord_eq_ite]
  fin_cases i <;> simp

private lemma grad_ex3Casimir2 (ξ : Fin 6 → ℝ) :
    grad ex3Casimir2 ξ = ![0, 0, 0, 0, 0, 1] := by
  ext i; rw [grad_apply, ex3Casimir2_def, partialDeriv_coord_eq_ite]
  fin_cases i <;> simp

private lemma grad_ex3Ham1 (ξ : Fin 6 → ℝ) :
    grad ex3Ham1 ξ =
      ![3 * (ξ 0) ^ 2 + 1 / 2 * (ξ 1) ^ 2 - 2 * ξ 5 * ξ 0 - ξ 4,
        ξ 0 * ξ 1 - 1 / 2 * ξ 5 * ξ 1, ξ 2, ξ 3, -ξ 0,
        -((ξ 0) ^ 2 + 1 / 4 * (ξ 1) ^ 2)] := by
  ext i; rw [grad_apply, ex3Ham1_def]
  rw [partialDeriv_sub i (by fun_prop) (by fun_prop),
    partialDeriv_sub i (by fun_prop) (by fun_prop),
    partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_const_mul i (1 / 2), partialDeriv_const_mul i (1 / 2),
    partialDeriv_const_mul i (1 / 2),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_const_mul i (1 / 4),
    partialDeriv_mul i (by fun_prop) (by fun_prop)]
  simp only [partialDeriv_coord_sq, partialDeriv_coord_cube, partialDeriv_coord_eq_ite]
  fin_cases i <;> simp <;> ring

private lemma grad_ex3Ham2 (ξ : Fin 6 → ℝ) :
    grad ex3Ham2 ξ =
      ![-1 / 2 * (ξ 3) ^ 2 + 1 / 2 * ξ 0 * (ξ 1) ^ 2 - 1 / 4 * ξ 5 * (ξ 1) ^ 2,
        1 / 2 * ξ 2 * ξ 3 + 1 / 2 * (ξ 0) ^ 2 * ξ 1 + 1 / 4 * (ξ 1) ^ 3 -
          1 / 2 * ξ 5 * ξ 0 * ξ 1 - 1 / 2 * ξ 4 * ξ 1,
        1 / 2 * ξ 1 * ξ 3, 1 / 2 * ξ 1 * ξ 2 - ξ 0 * ξ 3,
        -1 / 4 * (ξ 1) ^ 2, -1 / 4 * ξ 0 * (ξ 1) ^ 2] := by
  ext i; rw [grad_apply, ex3Ham2_def]
  rw [partialDeriv_sub i (by fun_prop) (by fun_prop),
    partialDeriv_sub i (by fun_prop) (by fun_prop),
    partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_sub i (by fun_prop) (by fun_prop),
    partialDeriv_const_mul i (1 / 2), partialDeriv_const_mul i (1 / 2),
    partialDeriv_const_mul i (1 / 4), partialDeriv_const_mul i (1 / 16),
    partialDeriv_const_mul i (1 / 4), partialDeriv_const_mul i (1 / 4),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop)]
  simp only [partialDeriv_coord_sq, partialDeriv_coord_pow4, partialDeriv_coord_eq_ite]
  fin_cases i <;> simp <;> ring

private lemma ex3_pi0_dc1 : noncanonicalHamiltonianVec ex3Pi0 ex3Casimir1 = 0 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Casimir1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi0_apply]

private lemma ex3_pi0_dc2 : noncanonicalHamiltonianVec ex3Pi0 ex3Casimir2 = 0 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Casimir2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi0_apply]

/-- Verification that $\pi_0 d h_1 = X_1$ in the one-block Stäckel example. -/
theorem noncanonicalHamiltonianVec_ex3Pi0_ex3Ham1 :
    noncanonicalHamiltonianVec ex3Pi0 ex3Ham1 = ex3Vec1 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Ham1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi0_apply, ex3Vec1_apply] <;> ring

/-- Verification that $\pi_0 d h_2 = X_2$ in the one-block Stäckel example. -/
theorem noncanonicalHamiltonianVec_ex3Pi0_ex3Ham2 :
    noncanonicalHamiltonianVec ex3Pi0 ex3Ham2 = ex3Vec2 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Ham2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi0_apply, ex3Vec2_apply] <;> ring

private lemma ex3_pi1_dc2 : noncanonicalHamiltonianVec ex3Pi1 ex3Casimir2 = 0 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Casimir2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi1_apply]

private lemma ex3_pi1_dc1 : noncanonicalHamiltonianVec ex3Pi1 ex3Casimir1 = ex3Vec1 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Casimir1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi1_apply, ex3Vec1_apply]

private lemma ex3_pi1_dh1 : noncanonicalHamiltonianVec ex3Pi1 ex3Ham1 = ex3Vec2 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Ham1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi1_apply, ex3Vec1_apply, ex3Vec2_apply] <;> ring

private lemma ex3_pi1_dh2 : noncanonicalHamiltonianVec ex3Pi1 ex3Ham2 = 0 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Ham2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi1_apply, ex3Vec1_apply] <;> ring

private lemma ex3_pi2_dc2 : noncanonicalHamiltonianVec ex3Pi2 ex3Casimir2 = ex3Vec1 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Casimir2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi2_apply, ex3Vec1_apply]

private lemma ex3_pi2_dc1 : noncanonicalHamiltonianVec ex3Pi2 ex3Casimir1 = ex3Vec2 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Casimir1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi2_apply, ex3Vec2_apply]

private lemma ex3_pi2_dh1 : noncanonicalHamiltonianVec ex3Pi2 ex3Ham1 = 0 := by
  ext ξ i; rw [noncanonicalHamiltonianVec_apply, grad_ex3Ham1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  fin_cases i <;> simp [ex3Pi2_apply, ex3Vec1_apply, ex3Vec2_apply] <;> ring

/-- First bi-Hamiltonian chain $(\pi_0, \pi_1)$ for the one-block Stäckel system:
$\pi_0 dc_1 = 0$, $\pi_0 dh_1 = X_1 = \pi_1 dc_1$, $\pi_0 dh_2 = X_2 = \pi_1 dh_1$,
and $0 = \pi_1 dh_2$. -/
theorem ex3_bihamiltonian_chain_01 :
    noncanonicalHamiltonianVec ex3Pi0 ex3Casimir1 = 0 ∧
      noncanonicalHamiltonianVec ex3Pi0 ex3Ham1 = ex3Vec1 ∧
      noncanonicalHamiltonianVec ex3Pi1 ex3Casimir1 = ex3Vec1 ∧
      noncanonicalHamiltonianVec ex3Pi0 ex3Ham2 = ex3Vec2 ∧
      noncanonicalHamiltonianVec ex3Pi1 ex3Ham1 = ex3Vec2 ∧
      noncanonicalHamiltonianVec ex3Pi1 ex3Ham2 = 0 :=
  ⟨ex3_pi0_dc1, noncanonicalHamiltonianVec_ex3Pi0_ex3Ham1, ex3_pi1_dc1,
    noncanonicalHamiltonianVec_ex3Pi0_ex3Ham2, ex3_pi1_dh1, ex3_pi1_dh2⟩

/-- Second bi-Hamiltonian chain $(\pi_0, \pi_2)$ for the one-block Stäckel system:
$\pi_0 dc_1 = 0$, $\pi_0 dc_2 = 0$, $\pi_0 dh_1 = X_1 = \pi_2 dc_2$,
$\pi_0 dh_2 = X_2 = \pi_2 dc_1$, and $0 = \pi_2 dh_1$. -/
theorem ex3_bihamiltonian_chain_02 :
    noncanonicalHamiltonianVec ex3Pi0 ex3Casimir1 = 0 ∧
      noncanonicalHamiltonianVec ex3Pi0 ex3Casimir2 = 0 ∧
      noncanonicalHamiltonianVec ex3Pi0 ex3Ham1 = ex3Vec1 ∧
      noncanonicalHamiltonianVec ex3Pi2 ex3Casimir2 = ex3Vec1 ∧
      noncanonicalHamiltonianVec ex3Pi0 ex3Ham2 = ex3Vec2 ∧
      noncanonicalHamiltonianVec ex3Pi2 ex3Casimir1 = ex3Vec2 ∧
      noncanonicalHamiltonianVec ex3Pi2 ex3Ham1 = 0 :=
  ⟨ex3_pi0_dc1, ex3_pi0_dc2, noncanonicalHamiltonianVec_ex3Pi0_ex3Ham1, ex3_pi2_dc2,
    noncanonicalHamiltonianVec_ex3Pi0_ex3Ham2, ex3_pi2_dc1, ex3_pi2_dh1⟩

/-- Third bi-Hamiltonian chain $(\pi_1, \pi_2)$ for the one-block Stäckel system:
$\pi_1 dc_2 = 0$, $\pi_1 dc_1 = X_1 = \pi_2 dc_2$, $\pi_1 dh_1 = X_2 = \pi_2 dc_1$,
and $0 = \pi_2 dh_1$. -/
theorem ex3_bihamiltonian_chain_12 :
    noncanonicalHamiltonianVec ex3Pi1 ex3Casimir2 = 0 ∧
      noncanonicalHamiltonianVec ex3Pi1 ex3Casimir1 = ex3Vec1 ∧
      noncanonicalHamiltonianVec ex3Pi2 ex3Casimir2 = ex3Vec1 ∧
      noncanonicalHamiltonianVec ex3Pi1 ex3Ham1 = ex3Vec2 ∧
      noncanonicalHamiltonianVec ex3Pi2 ex3Casimir1 = ex3Vec2 ∧
      noncanonicalHamiltonianVec ex3Pi2 ex3Ham1 = 0 :=
  ⟨ex3_pi1_dc2, ex3_pi1_dc1, ex3_pi2_dc2, ex3_pi1_dh1, ex3_pi2_dc1, ex3_pi2_dh1⟩

/-- Involution $\{h_1, h_2\}_{\pi_s} = 0$ for all three Poisson structures $s \in \{0, 1, 2\}$
in the one-block Stäckel system. -/
theorem ex3_involution (ξ : Fin 6 → ℝ) :
    noncanonicalBracket ex3Pi0 ex3Ham1 ex3Ham2 ξ = 0 ∧
      noncanonicalBracket ex3Pi1 ex3Ham1 ex3Ham2 ξ = 0 ∧
      noncanonicalBracket ex3Pi2 ex3Ham1 ex3Ham2 ξ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : noncanonicalHamiltonianVec ex3Pi0 ex3Ham2 ξ = ex3Vec2 ξ :=
      congrFun noncanonicalHamiltonianVec_ex3Pi0_ex3Ham2 ξ
    rw [noncanonicalBracket_apply, ← noncanonicalHamiltonianVec_def, h, grad_ex3Ham1, dotProduct,
      Fin.sum_univ_six]
    simp [ex3Vec2_apply]; ring
  · have h : noncanonicalHamiltonianVec ex3Pi1 ex3Ham2 ξ = 0 := congrFun ex3_pi1_dh2 ξ
    rw [noncanonicalBracket_apply, ← noncanonicalHamiltonianVec_def, h]
    simp [dotProduct_zero]
  · rw [ex3Pi2_isSkewSymmetric.noncanonicalBracket_swap, noncanonicalBracket_apply,
      ← noncanonicalHamiltonianVec_def, congrFun ex3_pi2_dh1 ξ]
    simp [dotProduct_zero]

end Example3

end Papers.arxiv_2401_04673
