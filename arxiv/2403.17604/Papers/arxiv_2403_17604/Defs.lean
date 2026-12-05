module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Darlla, Ö. Yeşiltaş, J. Furtado,
   "Massless fermions in black string spacetime", arXiv:2403.17604 (v1),
   https://arxiv.org/abs/2403.17604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Shared Definitions for Lemos Black String Massless Fermion Analysis

Core radial metric lapse `blackStringLapse`, horizon radius `horizonRadius`, radial decoupling
potentials `blackStringV1` and `blackStringV2`, Liouville potentials `liouvilleExactPotential` and
`liouvillePrintedPotential`, and near-point quadratic Taylor coefficients `nearPointC1`,
`nearPointC2`, and `nearPointC3` for the massless Dirac (Weyl) system in four-dimensional Lemos
black string spacetime (`arXiv:2403.17604v1`).

## Main declarations

* `Papers.arxiv_2403_17604.blackStringLapse`, `blackStringLapseDeriv`,
  `blackStringLapseDeriv2`, `horizonRadius`: Lemos black string lapse `A(r)`, its radial
  derivatives, and the horizon radius `r_h`.
* `Papers.arxiv_2403_17604.blackStringS`, `blackStringV1`, `blackStringV2`: auxiliary radial
  coefficient `S(r)` and decoupled second-order potentials `V₁(r)` and `V₂(r)`.
* `Papers.arxiv_2403_17604.liouvilleExactPotential`, `liouvillePrintedPotential`: exact and
  printed Liouville potentials `U(r)`.
* `Papers.arxiv_2403_17604.nearPointC1`, `nearPointC2`, `nearPointC3`,
  `nearPointQuadPotential`: near-point quadratic coefficients from Appendix A and potential
  `U_a(r)`.

## Source correspondence

* `main.tex` (`arXiv:2403.17604v1`), cited by `main.tex` line numbers:
  - `main.tex:111–113`: `blackStringLapse`, `horizonRadius`.
  - `main.tex:192, 199`: `blackStringS`.
  - `main.tex:203–207`: `blackStringV1`, `blackStringV2`.
  - `main.tex:222–225`: `liouvilleExactPotential`, `liouvillePrintedPotential`.
  - `main.tex:231, 346–352`: `nearPointC1`, `nearPointC2`, `nearPointC3`,
    `nearPointQuadPotential`.
  - Formalization note: `main.tex:223–224` differs from the exact Liouville potential derived
    from `main.tex:196` and `main.tex:215` on three terms (`A(r)^2` vs `A(r)`, `A(r)` vs
    `√A(r)`, and `A'(r)^2 / A(r)^2` vs `A'(r)^2 / (4 A(r)^2)`); Appendix A coefficients
    `C₁, C₂, C₃` match the Taylor expansion of `liouvilleExactPotential` at any regular point
    `a` (`A(a) ≠ 0`, rather than `r = r_h`).
-/

public section

namespace Papers.arxiv_2403_17604

open Complex

noncomputable section

/-! ### Black String Lapse Function and Horizon Radius -/

/-- The Lemos black string radial lapse function `A(r) = α² r² - 4 μ / (α r)`. -/
def blackStringLapse (α μ r : ℝ) : ℝ :=
  α ^ 2 * r ^ 2 - 4 * μ / (α * r)

/-- Definitional expansion of `blackStringLapse`. -/
theorem blackStringLapse_def (α μ r : ℝ) :
    blackStringLapse α μ r = α ^ 2 * r ^ 2 - 4 * μ / (α * r) := by
  rfl

/-- First radial derivative `A'(r) = 2 α² r + 4 μ / (α r²)`. -/
def blackStringLapseDeriv (α μ r : ℝ) : ℝ :=
  2 * α ^ 2 * r + 4 * μ / (α * r ^ 2)

/-- Definitional expansion of `blackStringLapseDeriv`. -/
theorem blackStringLapseDeriv_def (α μ r : ℝ) :
    blackStringLapseDeriv α μ r = 2 * α ^ 2 * r + 4 * μ / (α * r ^ 2) := by
  rfl

/-- Second radial derivative `A''(r) = 2 α² - 8 μ / (α r³)`. -/
def blackStringLapseDeriv2 (α μ r : ℝ) : ℝ :=
  2 * α ^ 2 - 8 * μ / (α * r ^ 3)

/-- Definitional expansion of `blackStringLapseDeriv2`. -/
theorem blackStringLapseDeriv2_def (α μ r : ℝ) :
    blackStringLapseDeriv2 α μ r = 2 * α ^ 2 - 8 * μ / (α * r ^ 3) := by
  rfl

/-- Event horizon radius `r_h = (4 μ / α³) ^ (1 / 3)` of the Lemos black string. -/
def horizonRadius (α μ : ℝ) : ℝ :=
  (4 * μ / α ^ 3) ^ (1 / 3 : ℝ)

/-- Definitional expansion of `horizonRadius`. -/
theorem horizonRadius_def (α μ : ℝ) :
    horizonRadius α μ = (4 * μ / α ^ 3) ^ (1 / 3 : ℝ) := by
  rfl

/-- Positivity of `horizonRadius` for `α > 0` and `μ > 0`. -/
theorem horizonRadius_pos {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    0 < horizonRadius α μ := by
  rw [horizonRadius_def]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) hμ) (pow_pos hα 3)) _

/-- Cube of the horizon radius `r_h³ = 4 μ / α³` for `α > 0` and `μ ≥ 0`. -/
theorem horizonRadius_pow_three {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) :
    horizonRadius α μ ^ 3 = 4 * μ / α ^ 3 := by
  rw [horizonRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- At the horizon `r = r_h`, the lapse vanishes: `A(r_h) = 0`. -/
theorem blackStringLapse_horizonRadius {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    blackStringLapse α μ (horizonRadius α μ) = 0 := by
  have hr : horizonRadius α μ ≠ 0 := (horizonRadius_pos hα hμ).ne'
  have h3 : α ^ 3 * horizonRadius α μ ^ 3 = 4 * μ := by
    rw [horizonRadius_pow_three hα hμ.le]
    field_simp [hα.ne']
  rw [blackStringLapse_def]
  field_simp [hα.ne', hr]
  linear_combination h3

/-- Characterization of the exterior region `A(r) > 0` for `α > 0`, `μ > 0`, `r > 0`:
`A(r) > 0 ↔ horizonRadius α μ < r`. -/
theorem blackStringLapse_pos_iff {α μ r : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hr : 0 < r) :
    0 < blackStringLapse α μ r ↔ horizonRadius α μ < r := by
  have hr3 : (horizonRadius α μ) ^ 3 = 4 * μ / α ^ 3 := horizonRadius_pow_three hα hμ.le
  have hrew : blackStringLapse α μ r = α ^ 2 / r * (r ^ 3 - (horizonRadius α μ) ^ 3) := by
    rw [blackStringLapse_def, hr3]
    field_simp [hα.ne', hr.ne']
  rw [hrew, mul_pos_iff_of_pos_left (div_pos (sq_pos_of_pos hα) hr), sub_pos]
  constructor
  · intro hlt
    by_contra hle
    have hpow : r ^ 3 ≤ (horizonRadius α μ) ^ 3 :=
      pow_le_pow_left₀ hr.le (not_lt.mp hle) 3
    linarith
  · intro hlt
    exact pow_lt_pow_left₀ hlt (horizonRadius_pos hα hμ).le (by norm_num)

/-- Characterization of the interior region `A(r) < 0` for `α > 0`, `μ > 0`, `r > 0`:
`A(r) < 0 ↔ r < horizonRadius α μ`. -/
theorem blackStringLapse_neg_iff {α μ r : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hr : 0 < r) :
    blackStringLapse α μ r < 0 ↔ r < horizonRadius α μ := by
  have hr3 : (horizonRadius α μ) ^ 3 = 4 * μ / α ^ 3 := horizonRadius_pow_three hα hμ.le
  have hrew : blackStringLapse α μ r = α ^ 2 / r * (r ^ 3 - (horizonRadius α μ) ^ 3) := by
    rw [blackStringLapse_def, hr3]
    field_simp [hα.ne', hr.ne']
  have hc : 0 < α ^ 2 / r := div_pos (sq_pos_of_pos hα) hr
  have hneg : α ^ 2 / r * (r ^ 3 - horizonRadius α μ ^ 3) < 0 ↔
      r ^ 3 - horizonRadius α μ ^ 3 < 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  rw [hrew, hneg, sub_neg]
  constructor
  · intro hlt
    by_contra hle
    have hpow : (horizonRadius α μ) ^ 3 ≤ r ^ 3 :=
      pow_le_pow_left₀ (horizonRadius_pos hα hμ).le (not_lt.mp hle) 3
    linarith
  · intro hlt
    exact pow_lt_pow_left₀ hlt hr.le (by norm_num)

/-- Nonvanishing of `blackStringLapse` away from `horizonRadius` on `r > 0`. -/
theorem blackStringLapse_ne_zero_of_ne {α μ r : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hr : 0 < r)
    (hne : r ≠ horizonRadius α μ) : blackStringLapse α μ r ≠ 0 := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact ((blackStringLapse_neg_iff hα hμ hr).2 hlt).ne
  · exact ((blackStringLapse_pos_iff hα hμ hr).2 hgt).ne'

/-- First derivative of `r ↦ blackStringLapse α μ r` for `α ≠ 0` and `r ≠ 0`. -/
theorem hasDerivAt_blackStringLapse {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (blackStringLapse α μ) (blackStringLapseDeriv α μ r) r := by
  have hfun : blackStringLapse α μ =
      fun x : ℝ ↦ α ^ 2 * x ^ 2 - (4 * μ / α) * x⁻¹ := by
    ext x
    rw [blackStringLapse_def]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ α ^ 2 * x ^ 2) (α ^ 2 * (2 * r ^ (2 - 1))) r :=
    (hasDerivAt_pow 2 r).const_mul (α ^ 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ (4 * μ / α) * x⁻¹) ((4 * μ / α) * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr).const_mul (4 * μ / α)
  convert h1.sub h2 using 1
  rw [blackStringLapseDeriv_def]
  field_simp [hα, hr]
  ring

/-- Derivative of `blackStringLapse` on `r ≠ 0`. -/
theorem deriv_blackStringLapse {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    deriv (blackStringLapse α μ) r = blackStringLapseDeriv α μ r :=
  (hasDerivAt_blackStringLapse hα hr).deriv

/-- First derivative of `r ↦ blackStringLapseDeriv α μ r` for `α ≠ 0` and `r ≠ 0`. -/
theorem hasDerivAt_blackStringLapseDeriv {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (blackStringLapseDeriv α μ) (blackStringLapseDeriv2 α μ r) r := by
  have hfun : blackStringLapseDeriv α μ =
      fun x : ℝ ↦ 2 * α ^ 2 * x + (4 * μ / α) * (x ^ 2)⁻¹ := by
    ext x
    rw [blackStringLapseDeriv_def]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * α ^ 2 * x) (2 * α ^ 2 * 1) r :=
    (hasDerivAt_id r).const_mul (2 * α ^ 2)
  have hpow : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)
  have h2 : HasDerivAt (fun x : ℝ ↦ (4 * μ / α) * (x ^ 2)⁻¹)
      ((4 * μ / α) * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r :=
    hpow.const_mul (4 * μ / α)
  convert h1.add h2 using 1
  rw [blackStringLapseDeriv2_def]
  field_simp [hα, hr]
  ring

/-- Second derivative of `blackStringLapse` on `r ≠ 0`. -/
theorem deriv_blackStringLapseDeriv {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    deriv (blackStringLapseDeriv α μ) r = blackStringLapseDeriv2 α μ r :=
  (hasDerivAt_blackStringLapseDeriv hα hr).deriv

/-! ### Auxiliary Function `S(r)` and Decoupled Potentials `V₁, V₂` -/

/-- Auxiliary radial function `S(r) = α² r + 2 μ / (α r²) + 2 A(r) / r`. -/
def blackStringS (α μ : ℝ) (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  α ^ 2 * r + 2 * μ / (α * r ^ 2) + 2 * A r / r

/-- Definitional expansion of `blackStringS`. -/
theorem blackStringS_def (α μ : ℝ) (A : ℝ → ℝ) (r : ℝ) :
    blackStringS α μ A r = α ^ 2 * r + 2 * μ / (α * r ^ 2) + 2 * A r / r := by
  rfl

/-- Evaluation of `blackStringS` on `blackStringLapse α μ` for `α ≠ 0` and `r ≠ 0`. -/
theorem blackStringS_on_lapse {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    blackStringS α μ (blackStringLapse α μ) r = 3 * (α ^ 3 * r ^ 3 - 2 * μ) / (α * r ^ 2) := by
  rw [blackStringS_def, blackStringLapse_def]
  field_simp [hα, hr]
  ring

/-- First derivative of `r ↦ blackStringS α μ (blackStringLapse α μ) r` for `α ≠ 0, r ≠ 0`. -/
theorem hasDerivAt_blackStringS_on_lapse {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (blackStringS α μ (blackStringLapse α μ))
      (3 * α ^ 2 + 12 * μ / (α * r ^ 3)) r := by
  have heq : blackStringS α μ (blackStringLapse α μ) =ᶠ[nhds r]
      fun x : ℝ ↦ 3 * α ^ 2 * x - (6 * μ / α) * (x ^ 2)⁻¹ := by
    filter_upwards [eventually_ne_nhds hr] with x hx
    rw [blackStringS_on_lapse hα hx]
    field_simp [hα, hx]
    ring
  have h1 : HasDerivAt (fun x : ℝ ↦ 3 * α ^ 2 * x) (3 * α ^ 2 * 1) r :=
    (hasDerivAt_id r).const_mul (3 * α ^ 2)
  have hpow : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)
  have h2 : HasDerivAt (fun x : ℝ ↦ (6 * μ / α) * (x ^ 2)⁻¹)
      ((6 * μ / α) * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r :=
    hpow.const_mul (6 * μ / α)
  refine (h1.sub h2).congr_of_eventuallyEq heq |>.congr_deriv ?_
  field_simp [hα, hr]
  ring

/-- Derivative of `blackStringS α μ (blackStringLapse α μ)` on `r ≠ 0`. -/
theorem deriv_blackStringS_on_lapse {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    deriv (blackStringS α μ (blackStringLapse α μ)) r = 3 * α ^ 2 + 12 * μ / (α * r ^ 3) :=
  (hasDerivAt_blackStringS_on_lapse hα hr).deriv

/-- First decoupled radial potential `V₁(r)`. -/
def blackStringV1 (m k α : ℝ) (A A' S : ℝ → ℝ) (r : ℝ) : ℂ :=
  -((k - m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) * (A r : ℂ) -
    I / (r : ℂ) ^ 2 * (A r : ℂ) ^ (3 / 2 : ℂ) * ((m : ℂ) - (k : ℂ) / (α : ℂ)) -
    (S r : ℂ) ^ 2 / 16 +
    I * ((m : ℂ) - (k : ℂ) / (α : ℂ)) / (2 * (r : ℂ)) * (A' r : ℂ) * (A r : ℂ) ^ (1 / 2 : ℂ) +
    (1 / 4 : ℂ) * (A r : ℂ) * ((deriv S r : ℝ) : ℂ)

/-- Definitional expansion of `blackStringV1`. -/
theorem blackStringV1_def (m k α : ℝ) (A A' S : ℝ → ℝ) (r : ℝ) :
    blackStringV1 m k α A A' S r =
      -((k - m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) * (A r : ℂ) -
        I / (r : ℂ) ^ 2 * (A r : ℂ) ^ (3 / 2 : ℂ) * ((m : ℂ) - (k : ℂ) / (α : ℂ)) -
        (S r : ℂ) ^ 2 / 16 +
        I * ((m : ℂ) - (k : ℂ) / (α : ℂ)) / (2 * (r : ℂ)) * (A' r : ℂ) *
          (A r : ℂ) ^ (1 / 2 : ℂ) +
        (1 / 4 : ℂ) * (A r : ℂ) * ((deriv S r : ℝ) : ℂ) := by
  rfl

/-- Second decoupled radial potential `V₂(r)`. -/
def blackStringV2 (m k α : ℝ) (A A' S : ℝ → ℝ) (r : ℝ) : ℂ :=
  -((k - m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) * (A r : ℂ) +
    I / (r : ℂ) ^ 2 * (A r : ℂ) ^ (3 / 2 : ℂ) * ((m : ℂ) - (k : ℂ) / (α : ℂ)) -
    (S r : ℂ) ^ 2 / 16 -
    I * ((m : ℂ) - (k : ℂ) / (α : ℂ)) / (2 * (r : ℂ)) * (A' r : ℂ) * (A r : ℂ) ^ (1 / 2 : ℂ) +
    (1 / 4 : ℂ) * (A r : ℂ) * ((deriv S r : ℝ) : ℂ)

/-- Definitional expansion of `blackStringV2`. -/
theorem blackStringV2_def (m k α : ℝ) (A A' S : ℝ → ℝ) (r : ℝ) :
    blackStringV2 m k α A A' S r =
      -((k - m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) * (A r : ℂ) +
        I / (r : ℂ) ^ 2 * (A r : ℂ) ^ (3 / 2 : ℂ) * ((m : ℂ) - (k : ℂ) / (α : ℂ)) -
        (S r : ℂ) ^ 2 / 16 -
        I * ((m : ℂ) - (k : ℂ) / (α : ℂ)) / (2 * (r : ℂ)) * (A' r : ℂ) *
          (A r : ℂ) ^ (1 / 2 : ℂ) +
        (1 / 4 : ℂ) * (A r : ℂ) * ((deriv S r : ℝ) : ℂ) := by
  rfl

/-- Symmetry `V₂(m, k) = V₁(-m, -k)`. -/
theorem blackStringV2_eq_blackStringV1_neg (m k α : ℝ) (A A' S : ℝ → ℝ) (r : ℝ) :
    blackStringV2 m k α A A' S r = blackStringV1 (-m) (-k) α A A' S r := by
  rw [blackStringV2_def, blackStringV1_def]
  push_cast
  ring

/-! ### Exact vs Printed Liouville Potentials -/

/-- Exact Liouville potential `U_exact(r)` obtained from the decoupled equation for `ψ₁`. -/
def liouvilleExactPotential (α m k E : ℝ) (A A' A'' : ℝ → ℝ) (r : ℝ) : ℂ :=
  (E : ℂ) ^ 2 / (A r : ℂ) ^ 2 +
    ((k : ℂ) - (m : ℂ) * (α : ℂ)) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ) ^ 2 * (A r : ℂ)) +
    I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) / ((r : ℂ) ^ 2 * (α : ℂ) * (A r : ℂ) ^ (1 / 2 : ℂ)) -
    I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (A' r : ℂ) /
      (2 * (r : ℂ) * (α : ℂ) * (A r : ℂ) ^ (3 / 2 : ℂ)) +
    (A' r : ℂ) ^ 2 / (4 * (A r : ℂ) ^ 2) - (A'' r : ℂ) / (2 * (A r : ℂ))

/-- Definitional expansion of `liouvilleExactPotential`. -/
theorem liouvilleExactPotential_def (α m k E : ℝ) (A A' A'' : ℝ → ℝ) (r : ℝ) :
    liouvilleExactPotential α m k E A A' A'' r =
      (E : ℂ) ^ 2 / (A r : ℂ) ^ 2 +
        ((k : ℂ) - (m : ℂ) * (α : ℂ)) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ) ^ 2 * (A r : ℂ)) +
        I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) /
          ((r : ℂ) ^ 2 * (α : ℂ) * (A r : ℂ) ^ (1 / 2 : ℂ)) -
        I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (A' r : ℂ) /
          (2 * (r : ℂ) * (α : ℂ) * (A r : ℂ) ^ (3 / 2 : ℂ)) +
        (A' r : ℂ) ^ 2 / (4 * (A r : ℂ) ^ 2) - (A'' r : ℂ) / (2 * (A r : ℂ)) := by
  rfl

/-- Printed Liouville potential from `main.tex:223–224` in the source paper. -/
def liouvillePrintedPotential (α m k E : ℝ) (A A' A'' : ℝ → ℝ) (r : ℝ) : ℂ :=
  (E : ℂ) ^ 2 / (A r : ℂ) ^ 2 +
    ((k : ℂ) ^ 2 - 2 * (k : ℂ) * (m : ℂ) * (α : ℂ) + (m : ℂ) ^ 2 * (α : ℂ) ^ 2) /
      ((α : ℂ) ^ 2 * (r : ℂ) ^ 2 * (A r : ℂ) ^ 2) +
    I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) / ((r : ℂ) ^ 2 * (α : ℂ) * (A r : ℂ)) -
    I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (A' r : ℂ) /
      (2 * (r : ℂ) * (α : ℂ) * (A r : ℂ) ^ (3 / 2 : ℂ)) +
    (A' r : ℂ) ^ 2 / (A r : ℂ) ^ 2 - (A'' r : ℂ) / (2 * (A r : ℂ))

/-- Definitional expansion of `liouvillePrintedPotential`. -/
theorem liouvillePrintedPotential_def (α m k E : ℝ) (A A' A'' : ℝ → ℝ) (r : ℝ) :
    liouvillePrintedPotential α m k E A A' A'' r =
      (E : ℂ) ^ 2 / (A r : ℂ) ^ 2 +
        ((k : ℂ) ^ 2 - 2 * (k : ℂ) * (m : ℂ) * (α : ℂ) + (m : ℂ) ^ 2 * (α : ℂ) ^ 2) /
          ((α : ℂ) ^ 2 * (r : ℂ) ^ 2 * (A r : ℂ) ^ 2) +
        I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) / ((r : ℂ) ^ 2 * (α : ℂ) * (A r : ℂ)) -
        I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (A' r : ℂ) /
          (2 * (r : ℂ) * (α : ℂ) * (A r : ℂ) ^ (3 / 2 : ℂ)) +
        (A' r : ℂ) ^ 2 / (A r : ℂ) ^ 2 - (A'' r : ℂ) / (2 * (A r : ℂ)) := by
  rfl

/-! ### Appendix A Near-Point Quadratic Coefficients `C₁, C₂, C₃` -/

/-- Near-point constant Taylor coefficient `C₁` around `r = a` (Appendix A). -/
def nearPointC1 (α μ m k E a : ℝ) : ℂ :=
  ((α : ℂ) ^ 3 * (a : ℂ) ^ 4 * ((E : ℂ) ^ 2 + ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2) +
      12 * (α : ℂ) ^ 4 * (a : ℂ) ^ 3 * (μ : ℂ) -
      2 * (a : ℂ) * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)) *
        (-3 * I * (α : ℂ) * (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ) + 2 * (k : ℂ) -
          2 * (α : ℂ) * (m : ℂ)) -
      12 * (α : ℂ) * (μ : ℂ) ^ 2) /
    ((α : ℂ) * ((a : ℂ) ^ 4 * (α : ℂ) ^ 3 - 4 * (a : ℂ) * (μ : ℂ)) ^ 2)

/-- Definitional expansion of `nearPointC1`. -/
theorem nearPointC1_def (α μ m k E a : ℝ) :
    nearPointC1 α μ m k E a =
      ((α : ℂ) ^ 3 * (a : ℂ) ^ 4 * ((E : ℂ) ^ 2 + ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2) +
          12 * (α : ℂ) ^ 4 * (a : ℂ) ^ 3 * (μ : ℂ) -
          2 * (a : ℂ) * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)) *
            (-3 * I * (α : ℂ) * (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ) + 2 * (k : ℂ) -
              2 * (α : ℂ) * (m : ℂ)) -
          12 * (α : ℂ) * (μ : ℂ) ^ 2) /
        ((α : ℂ) * ((a : ℂ) ^ 4 * (α : ℂ) ^ 3 - 4 * (a : ℂ) * (μ : ℂ)) ^ 2) := by
  rfl

/-- Near-point linear Taylor coefficient `C₂` around `r = a` (Appendix A). -/
def nearPointC2 (α μ m k E a : ℝ) : ℂ :=
  -(3 * I * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 2 * (μ : ℂ)) * ((α : ℂ) * (m : ℂ) - (k : ℂ)) /
      ((a : ℂ) ^ 3 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) *
        (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ))) +
    2 / (a : ℂ) ^ 3 +
    3 * I *
        ((a : ℂ) ^ 6 * (α : ℂ) ^ 6 + 6 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) -
          4 * (μ : ℂ) ^ 2) *
        ((α : ℂ) * (m : ℂ) - (k : ℂ)) /
      ((a : ℂ) ^ 3 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 2 *
        (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ)) -
    4 * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - (μ : ℂ)) *
        ((k : ℂ) ^ 2 - 2 * (α : ℂ) * (k : ℂ) * (m : ℂ) + (α : ℂ) ^ 2 * (m : ℂ) ^ 2) /
      ((a : ℂ) ^ 2 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 2) -
    2 * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 + 2 * (μ : ℂ)) *
        ((a : ℂ) ^ 6 * (α : ℂ) ^ 6 + 2 * (a : ℂ) ^ 4 * (α : ℂ) ^ 2 * (E : ℂ) ^ 2 +
          16 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) - 8 * (μ : ℂ) ^ 2) /
      ((a : ℂ) ^ 4 * (α : ℂ) ^ 3 - 4 * (a : ℂ) * (μ : ℂ)) ^ 3

/-- Definitional expansion of `nearPointC2`. -/
theorem nearPointC2_def (α μ m k E a : ℝ) :
    nearPointC2 α μ m k E a =
      -(3 * I * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 2 * (μ : ℂ)) * ((α : ℂ) * (m : ℂ) - (k : ℂ)) /
          ((a : ℂ) ^ 3 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) *
            (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ))) +
        2 / (a : ℂ) ^ 3 +
        3 * I *
            ((a : ℂ) ^ 6 * (α : ℂ) ^ 6 + 6 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) -
              4 * (μ : ℂ) ^ 2) *
            ((α : ℂ) * (m : ℂ) - (k : ℂ)) /
          ((a : ℂ) ^ 3 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 2 *
            (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ)) -
        4 * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - (μ : ℂ)) *
            ((k : ℂ) ^ 2 - 2 * (α : ℂ) * (k : ℂ) * (m : ℂ) + (α : ℂ) ^ 2 * (m : ℂ) ^ 2) /
          ((a : ℂ) ^ 2 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 2) -
        2 * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 + 2 * (μ : ℂ)) *
            ((a : ℂ) ^ 6 * (α : ℂ) ^ 6 + 2 * (a : ℂ) ^ 4 * (α : ℂ) ^ 2 * (E : ℂ) ^ 2 +
              16 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) - 8 * (μ : ℂ) ^ 2) /
          ((a : ℂ) ^ 4 * (α : ℂ) ^ 3 - 4 * (a : ℂ) * (μ : ℂ)) ^ 3 := by
  rfl

/-- Near-point quadratic Taylor coefficient `C₃` around `r = a` (Appendix A). -/
def nearPointC3 (α μ m k E a : ℝ) : ℂ :=
  -3 / (a : ℂ) ^ 4 +
    2 * (α : ℂ) ^ 2 * (E : ℂ) ^ 2 *
        (5 * (a : ℂ) ^ 6 * (α : ℂ) ^ 6 + 32 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) +
          8 * (μ : ℂ) ^ 2) /
      ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 4 +
    2 * (5 * (a : ℂ) ^ 6 * (α : ℂ) ^ 6 - 4 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) +
          8 * (μ : ℂ) ^ 2) *
        ((k : ℂ) ^ 2 - 2 * (α : ℂ) * (k : ℂ) * (m : ℂ) + (α : ℂ) ^ 2 * (m : ℂ) ^ 2) /
      ((a : ℂ) ^ 3 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 3) +
    6 * I *
        ((a : ℂ) ^ 6 * (α : ℂ) ^ 6 - 3 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) +
          5 * (μ : ℂ) ^ 2) *
        ((α : ℂ) * (m : ℂ) - (k : ℂ)) /
      ((a : ℂ) ^ 4 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 2 *
        (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ)) -
    6 * I *
        ((a : ℂ) ^ 9 * (α : ℂ) ^ 9 + 14 * (a : ℂ) ^ 6 * (α : ℂ) ^ 6 * (μ : ℂ) -
          7 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) ^ 2 + 10 * (μ : ℂ) ^ 3) *
        ((α : ℂ) * (m : ℂ) - (k : ℂ)) /
      ((a : ℂ) ^ 4 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 3 *
        (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ)) +
    3 *
        ((a : ℂ) ^ 12 * (α : ℂ) ^ 12 + 44 * (a : ℂ) ^ 9 * (α : ℂ) ^ 9 * (μ : ℂ) +
          144 * (a : ℂ) ^ 6 * (α : ℂ) ^ 6 * (μ : ℂ) ^ 2 -
          64 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) ^ 3 + 64 * (μ : ℂ) ^ 4) /
      ((a : ℂ) ^ 4 * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 4)

/-- Definitional expansion of `nearPointC3`. -/
theorem nearPointC3_def (α μ m k E a : ℝ) :
    nearPointC3 α μ m k E a =
      -3 / (a : ℂ) ^ 4 +
        2 * (α : ℂ) ^ 2 * (E : ℂ) ^ 2 *
            (5 * (a : ℂ) ^ 6 * (α : ℂ) ^ 6 + 32 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) +
              8 * (μ : ℂ) ^ 2) /
          ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 4 +
        2 * (5 * (a : ℂ) ^ 6 * (α : ℂ) ^ 6 - 4 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) +
              8 * (μ : ℂ) ^ 2) *
            ((k : ℂ) ^ 2 - 2 * (α : ℂ) * (k : ℂ) * (m : ℂ) + (α : ℂ) ^ 2 * (m : ℂ) ^ 2) /
          ((a : ℂ) ^ 3 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 3) +
        6 * I *
            ((a : ℂ) ^ 6 * (α : ℂ) ^ 6 - 3 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) +
              5 * (μ : ℂ) ^ 2) *
            ((α : ℂ) * (m : ℂ) - (k : ℂ)) /
          ((a : ℂ) ^ 4 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 2 *
            (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ)) -
        6 * I *
            ((a : ℂ) ^ 9 * (α : ℂ) ^ 9 + 14 * (a : ℂ) ^ 6 * (α : ℂ) ^ 6 * (μ : ℂ) -
              7 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) ^ 2 + 10 * (μ : ℂ) ^ 3) *
            ((α : ℂ) * (m : ℂ) - (k : ℂ)) /
          ((a : ℂ) ^ 4 * (α : ℂ) * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 3 *
            (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ)) +
        3 *
            ((a : ℂ) ^ 12 * (α : ℂ) ^ 12 + 44 * (a : ℂ) ^ 9 * (α : ℂ) ^ 9 * (μ : ℂ) +
              144 * (a : ℂ) ^ 6 * (α : ℂ) ^ 6 * (μ : ℂ) ^ 2 -
              64 * (a : ℂ) ^ 3 * (α : ℂ) ^ 3 * (μ : ℂ) ^ 3 + 64 * (μ : ℂ) ^ 4) /
          ((a : ℂ) ^ 4 * ((a : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ)) ^ 4) := by
  rfl

/-- Quadratic potential approximation `U_a(r) = C₁ + C₂ (r - a) + C₃ (r - a)²`. -/
def nearPointQuadPotential (α μ m k E a r : ℝ) : ℂ :=
  nearPointC1 α μ m k E a + nearPointC2 α μ m k E a * ((r : ℂ) - a) +
    nearPointC3 α μ m k E a * ((r : ℂ) - a) ^ 2

/-- Definitional expansion of `nearPointQuadPotential`. -/
theorem nearPointQuadPotential_def (α μ m k E a r : ℝ) :
    nearPointQuadPotential α μ m k E a r =
      nearPointC1 α μ m k E a + nearPointC2 α μ m k E a * ((r : ℂ) - a) +
        nearPointC3 α μ m k E a * ((r : ℂ) - a) ^ 2 := by
  rfl

end

end Papers.arxiv_2403_17604
