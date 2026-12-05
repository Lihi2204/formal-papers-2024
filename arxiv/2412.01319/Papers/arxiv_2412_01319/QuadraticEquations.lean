module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuma Furuta, "On the classification of
   duality defects in $c=2$ compact boson CFTs with a discrete group orbifold", arXiv:2412.01319
   (v1), https://arxiv.org/abs/2412.01319, DOI: https://doi.org/10.1007/JHEP06(2025)219.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic

/-!
# Quadratic Equations and Integrality Predicates for Duality Defects

This module defines the quadratic equations in two integer variables, the real-integrality
predicate `IsIntReal`, the auxiliary matrix-entry expressions for all four T-duality types
$(m, i) \in (\mathbb{Z}/2\mathbb{Z})^2$, and the Proposition 3.2 complex domain for Yuma Furuta,
*On the classification of duality defects in $c=2$ compact boson CFTs with a discrete group
orbifold* (`arXiv:2412.01319v1`, Section 3.2 and Section 3.3).

## Main declarations

* `Papers.arxiv_2412_01319.IsIntReal`: predicate asserting that a real number lies in the image
  of `ℤ → ℝ`.
* `Papers.arxiv_2412_01319.quadEqTau00`, `Papers.arxiv_2412_01319.quadEqRho00`: unscaled
  two-variable quadratic equations for types $(0, 0)$ and $(0, 1)$.
* `Papers.arxiv_2412_01319.quadEqTauScaled`, `Papers.arxiv_2412_01319.quadEqRhoScaled`:
  $(p, q)$-weighted two-variable quadratic equations for types $(1, 0)$ and $(1, 1)$.
* `Papers.arxiv_2412_01319.z0Type00`–`Papers.arxiv_2412_01319.w0PrimeType00`,
  `Papers.arxiv_2412_01319.z0Type10`–`Papers.arxiv_2412_01319.w0PrimeType10`,
  `Papers.arxiv_2412_01319.z0Type01`–`Papers.arxiv_2412_01319.w0PrimeType01`,
  `Papers.arxiv_2412_01319.z0Type11`–`Papers.arxiv_2412_01319.w0PrimeType11`: auxiliary real
  expressions whose integrality characterizes $\mathrm{SL}(2, \mathbb{Z})$ matrix entries.
* `Papers.arxiv_2412_01319.Prop32Domain`, `Papers.arxiv_2412_01319.quadEqProp32`: complex
  region and normalized quadratic equation for Proposition 3.2.

## Source correspondence

* `Furuta2411.tex:477-495` (Theorem 3.3, Equations (3.25)–(3.26),
  `\label{eq:3.19}`–`\label{eq:3.20}`).
* `Furuta2411.tex:651-669` (Theorem 3.4, Equations (3.40)–(3.41),
  `\label{eq:3.35}`–`\label{eq:3.36}`).
* `Furuta2411.tex:747-765` (Theorem 3.5, Equations (3.48)–(3.49),
  `\label{eq:3.43}`–`\label{eq:3.44}`).
* `Furuta2411.tex:792-810` (Theorem 3.6, Equations (3.53)–(3.54),
  `\label{eq:3.48}`–`\label{eq:3.49}`).
* `Furuta2411.tex:853-859` (Proposition 3.7, Equation (3.59)).

## Formalization Notes

* `z0Type01`–`w0PrimeType01` and `z0Type11`–`w0PrimeType11` state the repaired auxiliary
  integrality expressions for types $(0, 1)$ and $(1, 1)$; see `README.md#formalization-notes` and
  `Counterexamples.lean` for counterexamples to printed Equations (3.49) and
  (3.54).
-/

public section

namespace Papers.arxiv_2412_01319

/-! ### Real Integrality Predicate -/

/-- Predicate asserting that a real number $r \in \mathbb{R}$ is an integer ($r \in \mathbb{Z}$). -/
def IsIntReal (r : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) = r

/-- Unfolding equivalence for `IsIntReal`. -/
theorem isIntReal_iff (r : ℝ) : IsIntReal r ↔ ∃ k : ℤ, (k : ℝ) = r := by rfl

@[simp]
theorem isIntReal_intCast (k : ℤ) : IsIntReal (k : ℝ) := ⟨k, rfl⟩

@[simp]
theorem isIntReal_natCast (n : ℕ) : IsIntReal (n : ℝ) := ⟨n, Int.cast_natCast n⟩

@[simp]
theorem isIntReal_zero : IsIntReal 0 := ⟨0, Int.cast_zero⟩

@[simp]
theorem isIntReal_one : IsIntReal 1 := ⟨1, Int.cast_one⟩

/-- Negation preserves `IsIntReal`. -/
theorem IsIntReal.neg {r : ℝ} : IsIntReal r → IsIntReal (-r) := fun ⟨k, hk⟩ ↦
  ⟨-k, by simp [hk]⟩

/-- Addition preserves `IsIntReal`. -/
theorem IsIntReal.add {r s : ℝ} : IsIntReal r → IsIntReal s → IsIntReal (r + s) :=
  fun ⟨k, hk⟩ ⟨m, hm⟩ ↦ ⟨k + m, by simp [hk, hm]⟩

/-- Subtraction preserves `IsIntReal`. -/
theorem IsIntReal.sub {r s : ℝ} : IsIntReal r → IsIntReal s → IsIntReal (r - s) :=
  fun ⟨k, hk⟩ ⟨m, hm⟩ ↦ ⟨k - m, by simp [hk, hm]⟩

/-- Multiplication preserves `IsIntReal`. -/
theorem IsIntReal.mul {r s : ℝ} : IsIntReal r → IsIntReal s → IsIntReal (r * s) :=
  fun ⟨k, hk⟩ ⟨m, hm⟩ ↦ ⟨k * m, by simp [hk, hm]⟩

/-! ### Two-Variable Quadratic Equations -/

/-- Unscaled quadratic equation in $(x, y)$ associated with complex modulus $\tau$:
$(N_2 W_1)^2 x^2 - 2 N_1 N_2 W_1 W_2 (\mathrm{Re}\,\tau) x y + (N_1 W_2)^2 |\tau|^2 y^2 =
N_1 N_2 W_1 W_2$. -/
def quadEqTau00 (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x y : ℤ) : Prop :=
  ((N₂ * W₁ : ℝ) ^ 2) * (x : ℝ) ^ 2 -
      2 * (N₁ * N₂ * W₁ * W₂ : ℝ) * τ.re * (x : ℝ) * (y : ℝ) +
      ((N₁ * W₂ : ℝ) ^ 2) * ‖τ‖ ^ 2 * (y : ℝ) ^ 2 =
    (N₁ * N₂ * W₁ * W₂ : ℝ)

@[simp]
theorem quadEqTau00_iff (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x y : ℤ) :
    quadEqTau00 N₁ N₂ W₁ W₂ τ x y ↔
      ((N₂ * W₁ : ℝ) ^ 2) * (x : ℝ) ^ 2 -
          2 * (N₁ * N₂ * W₁ * W₂ : ℝ) * τ.re * (x : ℝ) * (y : ℝ) +
          ((N₁ * W₂ : ℝ) ^ 2) * ‖τ‖ ^ 2 * (y : ℝ) ^ 2 =
        (N₁ * N₂ * W₁ * W₂ : ℝ) := by rfl

/-- Unscaled quadratic equation in $(x', y')$ associated with Kähler modulus $\rho$:
$(N_1 N_2)^2 x'^2 - 2 N_1 N_2 W_1 W_2 (\mathrm{Re}\,\rho) x' y' + (W_1 W_2)^2 |\rho|^2 y'^2 =
N_1 N_2 W_1 W_2$. -/
def quadEqRho00 (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x' y' : ℤ) : Prop :=
  ((N₁ * N₂ : ℝ) ^ 2) * (x' : ℝ) ^ 2 -
      2 * (N₁ * N₂ * W₁ * W₂ : ℝ) * ρ.re * (x' : ℝ) * (y' : ℝ) +
      ((W₁ * W₂ : ℝ) ^ 2) * ‖ρ‖ ^ 2 * (y' : ℝ) ^ 2 =
    (N₁ * N₂ * W₁ * W₂ : ℝ)

@[simp]
theorem quadEqRho00_iff (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x' y' : ℤ) :
    quadEqRho00 N₁ N₂ W₁ W₂ ρ x' y' ↔
      ((N₁ * N₂ : ℝ) ^ 2) * (x' : ℝ) ^ 2 -
          2 * (N₁ * N₂ * W₁ * W₂ : ℝ) * ρ.re * (x' : ℝ) * (y' : ℝ) +
          ((W₁ * W₂ : ℝ) ^ 2) * ‖ρ‖ ^ 2 * (y' : ℝ) ^ 2 =
        (N₁ * N₂ * W₁ * W₂ : ℝ) := by rfl

/-- Scaled quadratic equation in $(x, y)$ with linear-dependence weights $(p, q)$ for $\tau$:
$p (N_2 W_1)^2 x^2 - 2 p N_1 N_2 W_1 W_2 (\mathrm{Re}\,\tau) x y + p (N_1 W_2)^2 |\tau|^2 y^2 =
q N_1 N_2 W_1 W_2$. -/
def quadEqTauScaled (p q : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x y : ℤ) : Prop :=
  p * ((N₂ * W₁ : ℝ) ^ 2) * (x : ℝ) ^ 2 -
      2 * p * (N₁ * N₂ * W₁ * W₂ : ℝ) * τ.re * (x : ℝ) * (y : ℝ) +
      p * ((N₁ * W₂ : ℝ) ^ 2) * ‖τ‖ ^ 2 * (y : ℝ) ^ 2 =
    q * (N₁ * N₂ * W₁ * W₂ : ℝ)

@[simp]
theorem quadEqTauScaled_iff (p q : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x y : ℤ) :
    quadEqTauScaled p q N₁ N₂ W₁ W₂ τ x y ↔
      p * ((N₂ * W₁ : ℝ) ^ 2) * (x : ℝ) ^ 2 -
          2 * p * (N₁ * N₂ * W₁ * W₂ : ℝ) * τ.re * (x : ℝ) * (y : ℝ) +
          p * ((N₁ * W₂ : ℝ) ^ 2) * ‖τ‖ ^ 2 * (y : ℝ) ^ 2 =
        q * (N₁ * N₂ * W₁ * W₂ : ℝ) := by rfl

/-- Scaled quadratic equation in $(x', y')$ with linear-dependence weights $(p, q)$ for $\rho$:
$q (N_1 N_2)^2 x'^2 - 2 q N_1 N_2 W_1 W_2 (\mathrm{Re}\,\rho) x' y' +
q (W_1 W_2)^2 |\rho|^2 y'^2 = p N_1 N_2 W_1 W_2$. -/
def quadEqRhoScaled (p q : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x' y' : ℤ) : Prop :=
  q * ((N₁ * N₂ : ℝ) ^ 2) * (x' : ℝ) ^ 2 -
      2 * q * (N₁ * N₂ * W₁ * W₂ : ℝ) * ρ.re * (x' : ℝ) * (y' : ℝ) +
      q * ((W₁ * W₂ : ℝ) ^ 2) * ‖ρ‖ ^ 2 * (y' : ℝ) ^ 2 =
    p * (N₁ * N₂ * W₁ * W₂ : ℝ)

@[simp]
theorem quadEqRhoScaled_iff (p q : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x' y' : ℤ) :
    quadEqRhoScaled p q N₁ N₂ W₁ W₂ ρ x' y' ↔
      q * ((N₁ * N₂ : ℝ) ^ 2) * (x' : ℝ) ^ 2 -
          2 * q * (N₁ * N₂ * W₁ * W₂ : ℝ) * ρ.re * (x' : ℝ) * (y' : ℝ) +
          q * ((W₁ * W₂ : ℝ) ^ 2) * ‖ρ‖ ^ 2 * (y' : ℝ) ^ 2 =
        p * (N₁ * N₂ * W₁ * W₂ : ℝ) := by rfl

/-! ### Auxiliary Matrix-Entry Expressions -/

/-- Upper-right matrix entry candidate $z_0 = -\frac{N_1 W_2}{N_2 W_1}|\tau|^2 y_0$ for type
$(0, 0)$. -/
noncomputable def z0Type00 (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (y₀ : ℤ) : ℝ :=
  -((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * ‖τ‖ ^ 2 * (y₀ : ℝ)

/-- Lower-right matrix entry candidate $w_0 = -2(\mathrm{Re}\,\tau) y_0 +
\frac{N_2 W_1}{N_1 W_2} x_0$ for type $(0, 0)$. -/
noncomputable def w0Type00 (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x₀ y₀ : ℤ) : ℝ :=
  -2 * τ.re * (y₀ : ℝ) + ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ)

/-- Primed upper-right matrix entry candidate $z'_0 = -\frac{W_1 W_2}{N_1 N_2}|\rho|^2 y'_0$ for
type $(0, 0)$. -/
noncomputable def z0PrimeType00 (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (y'₀ : ℤ) : ℝ :=
  -((W₁ * W₂ : ℝ) / (N₁ * N₂ : ℝ)) * ‖ρ‖ ^ 2 * (y'₀ : ℝ)

/-- Primed lower-right matrix entry candidate $w'_0 = -2(\mathrm{Re}\,\rho) y'_0 +
\frac{N_1 N_2}{W_1 W_2} x'_0$ for type $(0, 0)$. -/
noncomputable def w0PrimeType00 (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x'₀ y'₀ : ℤ) : ℝ :=
  -2 * ρ.re * (y'₀ : ℝ) + ((N₁ * N₂ : ℝ) / (W₁ * W₂ : ℝ)) * (x'₀ : ℝ)

@[simp]
theorem z0Type00_apply (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (y₀ : ℤ) :
    z0Type00 N₁ N₂ W₁ W₂ τ y₀ =
      -((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * ‖τ‖ ^ 2 * (y₀ : ℝ) := by rfl

@[simp]
theorem w0Type00_apply (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x₀ y₀ : ℤ) :
    w0Type00 N₁ N₂ W₁ W₂ τ x₀ y₀ =
      -2 * τ.re * (y₀ : ℝ) + ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ) := by rfl

@[simp]
theorem z0PrimeType00_apply (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (y'₀ : ℤ) :
    z0PrimeType00 N₁ N₂ W₁ W₂ ρ y'₀ =
      -((W₁ * W₂ : ℝ) / (N₁ * N₂ : ℝ)) * ‖ρ‖ ^ 2 * (y'₀ : ℝ) := by rfl

@[simp]
theorem w0PrimeType00_apply (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x'₀ y'₀ : ℤ) :
    w0PrimeType00 N₁ N₂ W₁ W₂ ρ x'₀ y'₀ =
      -2 * ρ.re * (y'₀ : ℝ) + ((N₁ * N₂ : ℝ) / (W₁ * W₂ : ℝ)) * (x'₀ : ℝ) := by rfl

/-- Upper-right matrix entry candidate $z_0 = \frac{t}{q} x_0 -
\frac{p N_1 W_2}{q N_2 W_1}|\tau|^2 y_0$ for type $(1, 0)$. -/
noncomputable def z0Type10 (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x₀ y₀ : ℤ) : ℝ :=
  (t / q) * (x₀ : ℝ) - ((p * (N₁ * W₂ : ℝ)) / (q * (N₂ * W₁ : ℝ))) * ‖τ‖ ^ 2 * (y₀ : ℝ)

/-- Lower-right matrix entry candidate $w_0 = -\left(2(\mathrm{Re}\,\rho) + \frac{t}{q}\right) y_0
+ \frac{p N_2 W_1}{q N_1 W_2} x_0$ for type $(1, 0)$. -/
noncomputable def w0Type10 (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x₀ y₀ : ℤ) : ℝ :=
  -(2 * ρ.re + t / q) * (y₀ : ℝ) + ((p * (N₂ * W₁ : ℝ)) / (q * (N₁ * W₂ : ℝ))) * (x₀ : ℝ)

/-- Primed upper-right matrix entry candidate $z'_0 = -\frac{t}{p} x'_0 -
\frac{q W_1 W_2}{p N_1 N_2}|\rho|^2 y'_0$ for type $(1, 0)$. -/
noncomputable def z0PrimeType10 (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x'₀ y'₀ : ℤ) : ℝ :=
  -(t / p) * (x'₀ : ℝ) - ((q * (W₁ * W₂ : ℝ)) / (p * (N₁ * N₂ : ℝ))) * ‖ρ‖ ^ 2 * (y'₀ : ℝ)

/-- Primed lower-right matrix entry candidate $w'_0 = -\left(2(\mathrm{Re}\,\tau) -
\frac{t}{p}\right) y'_0 + \frac{q N_1 N_2}{p W_1 W_2} x'_0$ for type $(1, 0)$. -/
noncomputable def w0PrimeType10 (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x'₀ y'₀ : ℤ) : ℝ :=
  -(2 * τ.re - t / p) * (y'₀ : ℝ) + ((q * (N₁ * N₂ : ℝ)) / (p * (W₁ * W₂ : ℝ))) * (x'₀ : ℝ)

@[simp]
theorem z0Type10_apply (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x₀ y₀ : ℤ) :
    z0Type10 p q t N₁ N₂ W₁ W₂ τ x₀ y₀ =
      (t / q) * (x₀ : ℝ) -
        ((p * (N₁ * W₂ : ℝ)) / (q * (N₂ * W₁ : ℝ))) * ‖τ‖ ^ 2 * (y₀ : ℝ) := by rfl

@[simp]
theorem w0Type10_apply (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x₀ y₀ : ℤ) :
    w0Type10 p q t N₁ N₂ W₁ W₂ ρ x₀ y₀ =
      -(2 * ρ.re + t / q) * (y₀ : ℝ) +
        ((p * (N₂ * W₁ : ℝ)) / (q * (N₁ * W₂ : ℝ))) * (x₀ : ℝ) := by rfl

@[simp]
theorem z0PrimeType10_apply (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x'₀ y'₀ : ℤ) :
    z0PrimeType10 p q t N₁ N₂ W₁ W₂ ρ x'₀ y'₀ =
      -(t / p) * (x'₀ : ℝ) -
        ((q * (W₁ * W₂ : ℝ)) / (p * (N₁ * N₂ : ℝ))) * ‖ρ‖ ^ 2 * (y'₀ : ℝ) := by rfl

@[simp]
theorem w0PrimeType10_apply (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x'₀ y'₀ : ℤ) :
    w0PrimeType10 p q t N₁ N₂ W₁ W₂ τ x'₀ y'₀ =
      -(2 * τ.re - t / p) * (y'₀ : ℝ) +
        ((q * (N₁ * N₂ : ℝ)) / (p * (W₁ * W₂ : ℝ))) * (x'₀ : ℝ) := by rfl

/-- Upper-right matrix entry candidate $z_0 = 2(\mathrm{Re}\,\tau) x_0 -
\frac{N_1 W_2}{N_2 W_1}|\tau|^2 y_0$ for type $(0, 1)$. -/
noncomputable def z0Type01 (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x₀ y₀ : ℤ) : ℝ :=
  2 * τ.re * (x₀ : ℝ) - ((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * ‖τ‖ ^ 2 * (y₀ : ℝ)

/-- Lower-right matrix entry candidate $w_0 = \frac{N_2 W_1}{N_1 W_2} x_0$ for type $(0, 1)$. -/
noncomputable def w0Type01 (N₁ N₂ W₁ W₂ : ℕ) (x₀ : ℤ) : ℝ :=
  ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ)

/-- Primed upper-right matrix entry candidate $z'_0 = 2(\mathrm{Re}\,\rho) x'_0 -
\frac{W_1 W_2}{N_1 N_2}|\rho|^2 y'_0$ for type $(0, 1)$. -/
noncomputable def z0PrimeType01 (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x'₀ y'₀ : ℤ) : ℝ :=
  2 * ρ.re * (x'₀ : ℝ) - ((W₁ * W₂ : ℝ) / (N₁ * N₂ : ℝ)) * ‖ρ‖ ^ 2 * (y'₀ : ℝ)

/-- Primed lower-right matrix entry candidate $w'_0 = \frac{N_1 N_2}{W_1 W_2} x'_0$ for type
$(0, 1)$. -/
noncomputable def w0PrimeType01 (N₁ N₂ W₁ W₂ : ℕ) (x'₀ : ℤ) : ℝ :=
  ((N₁ * N₂ : ℝ) / (W₁ * W₂ : ℝ)) * (x'₀ : ℝ)

@[simp]
theorem z0Type01_apply (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x₀ y₀ : ℤ) :
    z0Type01 N₁ N₂ W₁ W₂ τ x₀ y₀ =
      2 * τ.re * (x₀ : ℝ) - ((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * ‖τ‖ ^ 2 * (y₀ : ℝ) := by rfl

@[simp]
theorem w0Type01_apply (N₁ N₂ W₁ W₂ : ℕ) (x₀ : ℤ) :
    w0Type01 N₁ N₂ W₁ W₂ x₀ = ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ) := by rfl

@[simp]
theorem z0PrimeType01_apply (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x'₀ y'₀ : ℤ) :
    z0PrimeType01 N₁ N₂ W₁ W₂ ρ x'₀ y'₀ =
      2 * ρ.re * (x'₀ : ℝ) - ((W₁ * W₂ : ℝ) / (N₁ * N₂ : ℝ)) * ‖ρ‖ ^ 2 * (y'₀ : ℝ) := by rfl

@[simp]
theorem w0PrimeType01_apply (N₁ N₂ W₁ W₂ : ℕ) (x'₀ : ℤ) :
    w0PrimeType01 N₁ N₂ W₁ W₂ x'₀ = ((N₁ * N₂ : ℝ) / (W₁ * W₂ : ℝ)) * (x'₀ : ℝ) := by rfl

/-- Upper-right matrix entry candidate $z_0 = \left(2(\mathrm{Re}\,\rho) + \frac{t}{q}\right) x_0
- \frac{p N_1 W_2}{q N_2 W_1}|\tau|^2 y_0$ for type $(1, 1)$. -/
noncomputable def z0Type11 (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ ρ : ℂ) (x₀ y₀ : ℤ) : ℝ :=
  (2 * ρ.re + t / q) * (x₀ : ℝ) -
    ((p * (N₁ * W₂ : ℝ)) / (q * (N₂ * W₁ : ℝ))) * ‖τ‖ ^ 2 * (y₀ : ℝ)

/-- Lower-right matrix entry candidate $w_0 = -\frac{t}{q} y_0 + \frac{p N_2 W_1}{q N_1 W_2} x_0$
for type $(1, 1)$. -/
noncomputable def w0Type11 (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (x₀ y₀ : ℤ) : ℝ :=
  -(t / q) * (y₀ : ℝ) + ((p * (N₂ * W₁ : ℝ)) / (q * (N₁ * W₂ : ℝ))) * (x₀ : ℝ)

/-- Primed upper-right matrix entry candidate $z'_0 = \left(2(\mathrm{Re}\,\tau) -
\frac{t}{p}\right) x'_0 - \frac{q W_1 W_2}{p N_1 N_2}|\rho|^2 y'_0$ for type $(1, 1)$. -/
noncomputable def z0PrimeType11 (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ ρ : ℂ) (x'₀ y'₀ : ℤ) : ℝ :=
  (2 * τ.re - t / p) * (x'₀ : ℝ) -
    ((q * (W₁ * W₂ : ℝ)) / (p * (N₁ * N₂ : ℝ))) * ‖ρ‖ ^ 2 * (y'₀ : ℝ)

/-- Primed lower-right matrix entry candidate $w'_0 = \frac{t}{p} y'_0 +
\frac{q N_1 N_2}{p W_1 W_2} x'_0$ for type $(1, 1)$. -/
noncomputable def w0PrimeType11 (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (x'₀ y'₀ : ℤ) : ℝ :=
  (t / p) * (y'₀ : ℝ) + ((q * (N₁ * N₂ : ℝ)) / (p * (W₁ * W₂ : ℝ))) * (x'₀ : ℝ)

@[simp]
theorem z0Type11_apply (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ ρ : ℂ) (x₀ y₀ : ℤ) :
    z0Type11 p q t N₁ N₂ W₁ W₂ τ ρ x₀ y₀ =
      (2 * ρ.re + t / q) * (x₀ : ℝ) -
        ((p * (N₁ * W₂ : ℝ)) / (q * (N₂ * W₁ : ℝ))) * ‖τ‖ ^ 2 * (y₀ : ℝ) := by rfl

@[simp]
theorem w0Type11_apply (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (x₀ y₀ : ℤ) :
    w0Type11 p q t N₁ N₂ W₁ W₂ x₀ y₀ =
      -(t / q) * (y₀ : ℝ) + ((p * (N₂ * W₁ : ℝ)) / (q * (N₁ * W₂ : ℝ))) * (x₀ : ℝ) := by rfl

@[simp]
theorem z0PrimeType11_apply (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ ρ : ℂ) (x'₀ y'₀ : ℤ) :
    z0PrimeType11 p q t N₁ N₂ W₁ W₂ τ ρ x'₀ y'₀ =
      (2 * τ.re - t / p) * (x'₀ : ℝ) -
        ((q * (W₁ * W₂ : ℝ)) / (p * (N₁ * N₂ : ℝ))) * ‖ρ‖ ^ 2 * (y'₀ : ℝ) := by rfl

@[simp]
theorem w0PrimeType11_apply (p q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (x'₀ y'₀ : ℤ) :
    w0PrimeType11 p q t N₁ N₂ W₁ W₂ x'₀ y'₀ =
      (t / p) * (y'₀ : ℝ) + ((q * (N₁ * N₂ : ℝ)) / (p * (W₁ * W₂ : ℝ))) * (x'₀ : ℝ) := by rfl

/-! ### Proposition 3.2 Domain and Normalized Equation -/

/-- Complex-plane region $(\mathrm{Re}\,\tau \ge 0 \wedge (\mathrm{Im}\,\tau)^2 > \mathrm{Re}\,\tau
+ 1/4) \vee (\mathrm{Re}\,\tau < 0 \wedge (\mathrm{Im}\,\tau)^2 > -\mathrm{Re}\,\tau + 1/4)$ forcing
vanishing of $x$ or $y$ in integer quadratic solutions. -/
def Prop32Domain (τ : ℂ) : Prop :=
  (0 ≤ τ.re ∧ τ.re + 1 / 4 < τ.im ^ 2) ∨ (τ.re < 0 ∧ -τ.re + 1 / 4 < τ.im ^ 2)

@[simp]
theorem prop32Domain_iff (τ : ℂ) :
    Prop32Domain τ ↔
      (0 ≤ τ.re ∧ τ.re + 1 / 4 < τ.im ^ 2) ∨ (τ.re < 0 ∧ -τ.re + 1 / 4 < τ.im ^ 2) := by rfl

/-- Normalized quadratic equation $\frac{N_1 W_2}{N_2 W_1} x^2 - 2(\mathrm{Re}\,\tau) x y +
\frac{N_2 W_1}{N_1 W_2}|\tau|^2 y^2 = 1$. -/
def quadEqProp32 (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x y : ℤ) : Prop :=
  ((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * (x : ℝ) ^ 2 - 2 * τ.re * (x : ℝ) * (y : ℝ) +
    ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * ‖τ‖ ^ 2 * (y : ℝ) ^ 2 = 1

@[simp]
theorem quadEqProp32_iff (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x y : ℤ) :
    quadEqProp32 N₁ N₂ W₁ W₂ τ x y ↔
      ((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * (x : ℝ) ^ 2 - 2 * τ.re * (x : ℝ) * (y : ℝ) +
        ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * ‖τ‖ ^ 2 * (y : ℝ) ^ 2 = 1 := by rfl

end Papers.arxiv_2412_01319

end
