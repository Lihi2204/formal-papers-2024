module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeni Grishin, "Irregular Fixation: I.
   Fixed points and librating orbits of the Brown Hamiltonian", arXiv:2407.05122 (v1),
   https://arxiv.org/abs/2407.05122, DOI: https://doi.org/10.1093/mnras/stae1833. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05122.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Brown Hamiltonian and Equations of Motion in Delaunay Variables

Formalizes the double-averaged quadrupole Hamiltonian `ℋ_sec`, the Brown Hamiltonian `ℋ_B`, their
Delaunay-element representations, and the resulting secular equations of motion for `dω₁/dt`,
`dΩ₁/dt`, `dϖ₁/dt`, and `de₁/dt` from Sections 2.1 and 2.2 of Evgeni Grishin, *Irregular Fixation:
I. Fixed points and librating orbits of the Brown Hamiltonian* (`arXiv:2407.05122v1`).

## Main declarations

- `quadrupoleHamiltonian`, `brownHamiltonian`, `totalHamiltonian`: orbital-element Hamiltonians.
- `quadrupoleHamiltonianDelaunay`, `brownHamiltonianDelaunay`, `totalHamiltonianDelaunay`:
  Delaunay-variable Hamiltonians.
- `quadrupoleHamiltonianDelaunay_eq`, `brownHamiltonianDelaunay_eq`: coordinate transformations.
- `dOmegaDtQuadDelaunay`, `dOmegaDtBrownDelaunay`, `hasDerivAt_quadrupoleHamiltonianDelaunay_G₁`,
  `hasDerivAt_brownHamiltonianDelaunay_G₁`, `hasDerivAt_totalHamiltonianDelaunay_G₁`: apsidal
  precession rates `dω₁/dt = ∂ℋ/∂G₁`.
- `dBigOmegaDtQuadDelaunay`, `dBigOmegaDtBrownDelaunay`,
  `hasDerivAt_quadrupoleHamiltonianDelaunay_H₁`, `hasDerivAt_brownHamiltonianDelaunay_H₁`,
  `tauSecOmegaNodeDot_coplanar_circular`, `tauSecVarpiDot_coplanar_circular`: nodal precession
  `dΩ₁/dt = ∂ℋ/∂H₁` and coplanar circular longitude of pericentre advance `dϖ₁/dt`.
- `tauSecOmegaDot`, `tauSecOmegaDot_eq_total_deriv`: bridge from total Delaunay `∂ℋ/∂G₁` to the
  normalized apsidal precession rate.
- `tauSecDeDtBrown`, `hasDerivAt_totalHamiltonianDelaunay_ω₁_pi_div_two`,
  `tauSecDeDtBrown_paper_cos_counterexample`: eccentricity evolution and equilibrium at `ω₁ = π/2`.

## Source correspondence

- `mnras_guide.tex`, Eq. `(1)`, Eq. `(2)`, Eq. `(4)`, Eq. `(8)` (which omits the additive gauge
  constant `-5 C` relative to Eq. `(2)`), Eq. `(9)`, Eq. `(10)` (line 208), line 211 (coplanar
  circular `ω̇₁`, `Ω̇₁`, `ϖ̇₁`), Eq. `(11)`, and Eq. `(12)` (lines 256–257).

## Formalization Notes

- In `mnras_guide.tex` line 211, the coplanar circular (`e₁ = 0`, `ι = 0`) nodal rate derived from
  `τ_sec ∂(ℋ_sec + ℋ_B)/∂H₁` is `-1 + (9/24) ε_SA = -1 + (3/8) ε_SA` (and the longitude of
  pericentre advance is `τ_sec (ω̇₁ + Ω̇₁) = 1 + (225/24) ε_SA`, matching
  `(3/4) ε (1 + (225/24) ε) = (3/4) ε + (225/32) ε²` in Eq. `(1)`), whereas line 211 prints
  `Ω̇₁ = -9 ε_SA / 32` and `ϖ̇₁ = 2 + 225 ε_SA / 24`.
- In `mnras_guide.tex` lines 215–216 (`Eq. (11)`), differentiating `G₁ = L₁ √(1 - e₁²)` gives
  `dG₁/dt = -(L₁ e₁ / √(1 - e₁²)) de₁/dt`, so Hamilton's equation `dG₁/dt = -∂ℋ/∂ω₁` yields
  `de₁/dt = +(√(1 - e₁²) / (L₁ e₁)) ∂ℋ/∂ω₁`; line 215 omits the minus sign from `dG₁/de₁`
  (and prints a redundant `1/τ_sec` in the denominator), while line 216 prints `+45/64`
  instead of `+45/16` and misprints `∂(sin² ω₁)/∂ω₁ = sin(2ω₁)` as `cos(2ω₁)`.
-/

public section

namespace Papers.arxiv_2407_05122

noncomputable section

/-- Double-averaged quadrupole Hamiltonian
`ℋ_sec = C [1 - 6 e₁² - 3(1 - e₁²) cos² ι + 15 e₁² sin² ι sin² ω₁]`. -/
def quadrupoleHamiltonian (C e₁ inc ω₁ : ℝ) : ℝ :=
  C * (1 - 6 * e₁ ^ 2 - 3 * (1 - e₁ ^ 2) * Real.cos inc ^ 2 +
    15 * e₁ ^ 2 * Real.sin inc ^ 2 * Real.sin ω₁ ^ 2)

/-- Brown Hamiltonian in orbital elements (neglecting quadratic `e₂²` terms):
`ℋ_B = -ε_SA C (27/8) j_z [(1 - j_z²)/3 + 8 e₁² - 5 e₁² sin² ω₁ sin² ι]`. -/
def brownHamiltonian (C epsSA jz e₁ inc ω₁ : ℝ) : ℝ :=
  -epsSA * C * ((27 : ℝ) / 8) * jz *
    ((1 - jz ^ 2) / 3 + 8 * e₁ ^ 2 - 5 * e₁ ^ 2 * Real.sin ω₁ ^ 2 * Real.sin inc ^ 2)

/-- Total secular Hamiltonian `ℋ = ℋ_sec + ℋ_B` in orbital elements. -/
def totalHamiltonian (C epsSA jz e₁ inc ω₁ : ℝ) : ℝ :=
  quadrupoleHamiltonian C e₁ inc ω₁ + brownHamiltonian C epsSA jz e₁ inc ω₁

/-- Double-averaged quadrupole Hamiltonian in Delaunay elements `(G₁, H₁, ω₁)` (shifted by
`+5 C` relative to `quadrupoleHamiltonian`). -/
def quadrupoleHamiltonianDelaunay (C L₁ G₁ H₁ ω₁ : ℝ) : ℝ :=
  C * (6 * (G₁ ^ 2 / L₁ ^ 2) - 3 * (H₁ ^ 2 / L₁ ^ 2) +
    15 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2) * Real.sin ω₁ ^ 2)

/-- Brown Hamiltonian in Delaunay elements `(G₁, H₁, ω₁)` with `j_z = H₁ / L₁`. -/
def brownHamiltonianDelaunay (C epsSA L₁ G₁ H₁ ω₁ : ℝ) : ℝ :=
  -epsSA * C * ((27 : ℝ) / 8) * (H₁ / L₁) *
    ((1 - (H₁ / L₁) ^ 2) / 3 + 8 + (-8 + 5 * Real.sin ω₁ ^ 2) * (G₁ ^ 2 / L₁ ^ 2) +
      5 * Real.sin ω₁ ^ 2 * (H₁ ^ 2 / G₁ ^ 2 - 1 - (H₁ / L₁) ^ 2))

/-- Total secular Hamiltonian `ℋ_sec + ℋ_B` in Delaunay elements `(G₁, H₁, ω₁)`. -/
def totalHamiltonianDelaunay (C epsSA L₁ G₁ H₁ ω₁ : ℝ) : ℝ :=
  quadrupoleHamiltonianDelaunay C L₁ G₁ H₁ ω₁ + brownHamiltonianDelaunay C epsSA L₁ G₁ H₁ ω₁

/-- Quadrupole contribution `∂ℋ_sec/∂G₁` to the apsidal precession rate in Delaunay variables. -/
def dOmegaDtQuadDelaunay (C L₁ G₁ H₁ ω₁ : ℝ) : ℝ :=
  C * (12 * (G₁ / L₁ ^ 2) + 30 * Real.sin ω₁ ^ 2 * (H₁ ^ 2 / G₁ ^ 3 - G₁ / L₁ ^ 2))

/-- Brown contribution `∂ℋ_B/∂G₁` to the apsidal precession rate `dω₁/dt` in Delaunay variables. -/
def dOmegaDtBrownDelaunay (C epsSA L₁ G₁ H₁ ω₁ : ℝ) : ℝ :=
  -epsSA * C * ((27 : ℝ) / 8) * (H₁ / L₁) *
    (-16 * (G₁ / L₁ ^ 2) + 10 * Real.sin ω₁ ^ 2 * (G₁ / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 3))

/-- Brown contribution to `dω₁/dt` expressed in orbital elements `(e₁, ι, ω₁)`. -/
def dOmegaDtBrown (C epsSA L₁ e₁ inc ω₁ : ℝ) : ℝ :=
  -epsSA * (6 * C / (L₁ * Real.sqrt (1 - e₁ ^ 2))) * ((9 : ℝ) / 8) *
    verticalAngularMomentum e₁ inc *
    (-8 * (1 - e₁ ^ 2) + 5 * Real.sin ω₁ ^ 2 * (1 - e₁ ^ 2) -
      5 * Real.cos inc ^ 2 * Real.sin ω₁ ^ 2)

/-- Quadrupole contribution `∂ℋ_sec/∂H₁` to the nodal precession rate `dΩ₁/dt` in Delaunay
variables. -/
def dBigOmegaDtQuadDelaunay (C L₁ G₁ H₁ ω₁ : ℝ) : ℝ :=
  C * (-6 * (H₁ / L₁ ^ 2) + 30 * Real.sin ω₁ ^ 2 * (H₁ / L₁ ^ 2 - H₁ / G₁ ^ 2))

/-- Brown contribution `∂ℋ_B/∂H₁` to the nodal precession rate `dΩ₁/dt` in Delaunay variables,
differentiating `j_z = H₁ / L₁` consistently throughout. -/
def dBigOmegaDtBrownDelaunay (C epsSA L₁ G₁ H₁ ω₁ : ℝ) : ℝ :=
  -epsSA * (C / L₁) * ((27 : ℝ) / 8) *
    ((1 - (H₁ / L₁) ^ 2) / 3 + 8 + (-8 + 5 * Real.sin ω₁ ^ 2) * (G₁ ^ 2 / L₁ ^ 2) +
      5 * Real.sin ω₁ ^ 2 * (H₁ ^ 2 / G₁ ^ 2 - 1 - (H₁ / L₁) ^ 2)) -
    epsSA * C * ((27 : ℝ) / 8) * (H₁ / L₁) *
      (-(2 * H₁ / (3 * L₁ ^ 2)) + 5 * Real.sin ω₁ ^ 2 * (2 * H₁ / G₁ ^ 2 - 2 * H₁ / L₁ ^ 2))

/-- Normalized Brown eccentricity rate `τ_sec de₁/dt|_B` derived from Hamilton's equation
`dG₁/dt = -∂ℋ_B/∂ω₁` and `G₁ = L₁ √(1 - e₁²)`
(so `de₁/dt|_B = (√(1 - e₁²) / (L₁ e₁)) ∂ℋ_B/∂ω₁`). -/
def tauSecDeDtBrown (epsSA e₁ inc ω₁ : ℝ) : ℝ :=
  ((45 : ℝ) / 16) * epsSA * (1 - e₁ ^ 2) * e₁ * Real.cos inc * Real.sin inc ^ 2 *
    Real.sin (2 * ω₁)

/-- Combined quadrupole and Brown normalized apsidal precession rate `τ_sec √(1 - e₁²) dω₁/dt`. -/
def tauSecOmegaDot (epsSA jz e₁ inc ω₁ : ℝ) : ℝ :=
  2 * (1 - e₁ ^ 2) + 5 * Real.sin ω₁ ^ 2 * (e₁ ^ 2 - Real.sin inc ^ 2) -
    9 * epsSA * jz *
      (-(1 - e₁ ^ 2) + ((5 : ℝ) / 8) * Real.sin ω₁ ^ 2 * (1 - e₁ ^ 2) -
        ((5 : ℝ) / 8) * Real.cos inc ^ 2 * Real.sin ω₁ ^ 2)

theorem quadrupoleHamiltonian_apply (C e₁ inc ω₁ : ℝ) :
    quadrupoleHamiltonian C e₁ inc ω₁ =
      C * (1 - 6 * e₁ ^ 2 - 3 * (1 - e₁ ^ 2) * Real.cos inc ^ 2 +
        15 * e₁ ^ 2 * Real.sin inc ^ 2 * Real.sin ω₁ ^ 2) := by
  unfold quadrupoleHamiltonian; rfl

theorem brownHamiltonian_apply (C epsSA jz e₁ inc ω₁ : ℝ) :
    brownHamiltonian C epsSA jz e₁ inc ω₁ =
      -epsSA * C * ((27 : ℝ) / 8) * jz *
        ((1 - jz ^ 2) / 3 + 8 * e₁ ^ 2 - 5 * e₁ ^ 2 * Real.sin ω₁ ^ 2 * Real.sin inc ^ 2) := by
  unfold brownHamiltonian; rfl

@[simp]
theorem totalHamiltonian_apply (C epsSA jz e₁ inc ω₁ : ℝ) :
    totalHamiltonian C epsSA jz e₁ inc ω₁ =
      quadrupoleHamiltonian C e₁ inc ω₁ + brownHamiltonian C epsSA jz e₁ inc ω₁ := by
  unfold totalHamiltonian; rfl

theorem quadrupoleHamiltonianDelaunay_apply (C L₁ G₁ H₁ ω₁ : ℝ) :
    quadrupoleHamiltonianDelaunay C L₁ G₁ H₁ ω₁ =
      C * (6 * (G₁ ^ 2 / L₁ ^ 2) - 3 * (H₁ ^ 2 / L₁ ^ 2) +
        15 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2) * Real.sin ω₁ ^ 2) := by
  unfold quadrupoleHamiltonianDelaunay; rfl

theorem brownHamiltonianDelaunay_apply (C epsSA L₁ G₁ H₁ ω₁ : ℝ) :
    brownHamiltonianDelaunay C epsSA L₁ G₁ H₁ ω₁ =
      -epsSA * C * ((27 : ℝ) / 8) * (H₁ / L₁) *
        ((1 - (H₁ / L₁) ^ 2) / 3 + 8 + (-8 + 5 * Real.sin ω₁ ^ 2) * (G₁ ^ 2 / L₁ ^ 2) +
          5 * Real.sin ω₁ ^ 2 * (H₁ ^ 2 / G₁ ^ 2 - 1 - (H₁ / L₁) ^ 2)) := by
  unfold brownHamiltonianDelaunay; rfl

@[simp]
theorem totalHamiltonianDelaunay_apply (C epsSA L₁ G₁ H₁ ω₁ : ℝ) :
    totalHamiltonianDelaunay C epsSA L₁ G₁ H₁ ω₁ =
      quadrupoleHamiltonianDelaunay C L₁ G₁ H₁ ω₁ +
        brownHamiltonianDelaunay C epsSA L₁ G₁ H₁ ω₁ := by
  unfold totalHamiltonianDelaunay; rfl

theorem dOmegaDtQuadDelaunay_apply (C L₁ G₁ H₁ ω₁ : ℝ) :
    dOmegaDtQuadDelaunay C L₁ G₁ H₁ ω₁ =
      C * (12 * (G₁ / L₁ ^ 2) + 30 * Real.sin ω₁ ^ 2 * (H₁ ^ 2 / G₁ ^ 3 - G₁ / L₁ ^ 2)) := by
  unfold dOmegaDtQuadDelaunay; rfl

theorem dOmegaDtBrownDelaunay_apply (C epsSA L₁ G₁ H₁ ω₁ : ℝ) :
    dOmegaDtBrownDelaunay C epsSA L₁ G₁ H₁ ω₁ =
      -epsSA * C * ((27 : ℝ) / 8) * (H₁ / L₁) *
        (-16 * (G₁ / L₁ ^ 2) + 10 * Real.sin ω₁ ^ 2 * (G₁ / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 3)) := by
  unfold dOmegaDtBrownDelaunay; rfl

theorem dOmegaDtBrown_apply (C epsSA L₁ e₁ inc ω₁ : ℝ) :
    dOmegaDtBrown C epsSA L₁ e₁ inc ω₁ =
      -epsSA * (6 * C / (L₁ * Real.sqrt (1 - e₁ ^ 2))) * ((9 : ℝ) / 8) *
        verticalAngularMomentum e₁ inc *
        (-8 * (1 - e₁ ^ 2) + 5 * Real.sin ω₁ ^ 2 * (1 - e₁ ^ 2) -
          5 * Real.cos inc ^ 2 * Real.sin ω₁ ^ 2) := by
  unfold dOmegaDtBrown; rfl

theorem dBigOmegaDtQuadDelaunay_apply (C L₁ G₁ H₁ ω₁ : ℝ) :
    dBigOmegaDtQuadDelaunay C L₁ G₁ H₁ ω₁ =
      C * (-6 * (H₁ / L₁ ^ 2) + 30 * Real.sin ω₁ ^ 2 * (H₁ / L₁ ^ 2 - H₁ / G₁ ^ 2)) := by
  unfold dBigOmegaDtQuadDelaunay; rfl

theorem dBigOmegaDtBrownDelaunay_apply (C epsSA L₁ G₁ H₁ ω₁ : ℝ) :
    dBigOmegaDtBrownDelaunay C epsSA L₁ G₁ H₁ ω₁ =
      -epsSA * (C / L₁) * ((27 : ℝ) / 8) *
        ((1 - (H₁ / L₁) ^ 2) / 3 + 8 + (-8 + 5 * Real.sin ω₁ ^ 2) * (G₁ ^ 2 / L₁ ^ 2) +
          5 * Real.sin ω₁ ^ 2 * (H₁ ^ 2 / G₁ ^ 2 - 1 - (H₁ / L₁) ^ 2)) -
        epsSA * C * ((27 : ℝ) / 8) * (H₁ / L₁) *
          (-(2 * H₁ / (3 * L₁ ^ 2)) +
            5 * Real.sin ω₁ ^ 2 * (2 * H₁ / G₁ ^ 2 - 2 * H₁ / L₁ ^ 2)) := by
  unfold dBigOmegaDtBrownDelaunay; rfl

theorem tauSecDeDtBrown_apply (epsSA e₁ inc ω₁ : ℝ) :
    tauSecDeDtBrown epsSA e₁ inc ω₁ =
      ((45 : ℝ) / 16) * epsSA * (1 - e₁ ^ 2) * e₁ * Real.cos inc * Real.sin inc ^ 2 *
        Real.sin (2 * ω₁) := by
  unfold tauSecDeDtBrown; rfl

theorem tauSecOmegaDot_apply (epsSA jz e₁ inc ω₁ : ℝ) :
    tauSecOmegaDot epsSA jz e₁ inc ω₁ =
      2 * (1 - e₁ ^ 2) + 5 * Real.sin ω₁ ^ 2 * (e₁ ^ 2 - Real.sin inc ^ 2) -
        9 * epsSA * jz *
          (-(1 - e₁ ^ 2) + ((5 : ℝ) / 8) * Real.sin ω₁ ^ 2 * (1 - e₁ ^ 2) -
            ((5 : ℝ) / 8) * Real.cos inc ^ 2 * Real.sin ω₁ ^ 2) := by
  unfold tauSecOmegaDot; rfl

/-- Coordinate transformation for the quadrupole Hamiltonian from orbital elements `(e₁, ι, ω₁)`
to Delaunay variables `(G₁, H₁, ω₁)` (differing by the additive constant `5 C`). -/
theorem quadrupoleHamiltonianDelaunay_eq (C L₁ e₁ inc ω₁ : ℝ) (hL : L₁ ≠ 0) (he : e₁ ^ 2 < 1) :
    quadrupoleHamiltonianDelaunay C L₁ (L₁ * Real.sqrt (1 - e₁ ^ 2))
      (L₁ * Real.sqrt (1 - e₁ ^ 2) * Real.cos inc) ω₁ =
      quadrupoleHamiltonian C e₁ inc ω₁ + 5 * C := by
  have h1 : 0 < 1 - e₁ ^ 2 := by linarith
  have hs : Real.sqrt (1 - e₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsq : Real.sqrt (1 - e₁ ^ 2) ^ 2 = 1 - e₁ ^ 2 := Real.sq_sqrt h1.le
  have hsin : Real.sin inc ^ 2 = 1 - Real.cos inc ^ 2 := Real.sin_sq inc
  rw [quadrupoleHamiltonianDelaunay_apply, quadrupoleHamiltonian_apply]
  field_simp [hL, hs]
  rw [hsq, hsin]
  ring

/-- Coordinate transformation for the Brown Hamiltonian from orbital elements `(e₁, ι, ω₁)`
to Delaunay variables `(G₁, H₁, ω₁)`. -/
theorem brownHamiltonianDelaunay_eq (C epsSA L₁ e₁ inc ω₁ : ℝ) (hL : L₁ ≠ 0) (he : e₁ ^ 2 < 1) :
    brownHamiltonianDelaunay C epsSA L₁ (L₁ * Real.sqrt (1 - e₁ ^ 2))
      (L₁ * Real.sqrt (1 - e₁ ^ 2) * Real.cos inc) ω₁ =
      brownHamiltonian C epsSA (verticalAngularMomentum e₁ inc) e₁ inc ω₁ := by
  have h1 : 0 < 1 - e₁ ^ 2 := by linarith
  have hs : Real.sqrt (1 - e₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsq : Real.sqrt (1 - e₁ ^ 2) ^ 2 = 1 - e₁ ^ 2 := Real.sq_sqrt h1.le
  have hsin : Real.sin inc ^ 2 = 1 - Real.cos inc ^ 2 := Real.sin_sq inc
  rw [brownHamiltonianDelaunay_apply, brownHamiltonian_apply, verticalAngularMomentum_apply]
  field_simp [hL, hs]
  rw [hsq, hsin]
  ring

/-- Coordinate transformation for the total Hamiltonian `ℋ_sec + ℋ_B` in Delaunay variables. -/
theorem totalHamiltonianDelaunay_eq (C epsSA L₁ e₁ inc ω₁ : ℝ) (hL : L₁ ≠ 0) (he : e₁ ^ 2 < 1) :
    totalHamiltonianDelaunay C epsSA L₁ (L₁ * Real.sqrt (1 - e₁ ^ 2))
      (L₁ * Real.sqrt (1 - e₁ ^ 2) * Real.cos inc) ω₁ =
      totalHamiltonian C epsSA (verticalAngularMomentum e₁ inc) e₁ inc ω₁ + 5 * C := by
  rw [totalHamiltonianDelaunay_apply, totalHamiltonian_apply,
    quadrupoleHamiltonianDelaunay_eq C L₁ e₁ inc ω₁ hL he,
    brownHamiltonianDelaunay_eq C epsSA L₁ e₁ inc ω₁ hL he]
  ring

/-- Partial derivative `∂ℋ_sec/∂G₁` of the quadrupole Hamiltonian in Delaunay elements. -/
theorem hasDerivAt_quadrupoleHamiltonianDelaunay_G₁ (C L₁ G₁ H₁ ω₁ : ℝ) (hG : G₁ ≠ 0) :
    HasDerivAt (fun g ↦ quadrupoleHamiltonianDelaunay C L₁ g H₁ ω₁)
      (dOmegaDtQuadDelaunay C L₁ G₁ H₁ ω₁) G₁ := by
  unfold quadrupoleHamiltonianDelaunay dOmegaDtQuadDelaunay
  have hg_sq : HasDerivAt (fun g : ℝ ↦ g ^ 2) (2 * G₁) G₁ := by
    have h : HasDerivAt (fun g : ℝ ↦ g * g) (1 * G₁ + G₁ * 1) G₁ :=
      (hasDerivAt_id' G₁).mul (hasDerivAt_id' G₁)
    simpa only [sq, one_mul, mul_one, two_mul] using h
  have hd1 : HasDerivAt (fun g : ℝ ↦ g ^ 2 / L₁ ^ 2) ((2 * G₁) / L₁ ^ 2) G₁ :=
    hg_sq.div_const (L₁ ^ 2)
  have hd2 : HasDerivAt (fun g : ℝ ↦ H₁ ^ 2 / g ^ 2)
      (H₁ ^ 2 * (-(2 * G₁) / (G₁ ^ 2) ^ 2)) G₁ := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using
      (hg_sq.inv (pow_ne_zero 2 hG)).const_mul (H₁ ^ 2)
  have hconst1 : HasDerivAt (fun _ : ℝ ↦ -(3 * (H₁ ^ 2 / L₁ ^ 2))) 0 G₁ :=
    hasDerivAt_const G₁ _
  have hconst2 : HasDerivAt (fun _ : ℝ ↦ 1 + H₁ ^ 2 / L₁ ^ 2) 0 G₁ :=
    hasDerivAt_const G₁ _
  have ht1 := hd1.const_mul 6
  have ht2 := ((hconst2.sub hd1).sub hd2).const_mul (15 * Real.sin ω₁ ^ 2)
  have hd_inner : HasDerivAt
      (fun g : ℝ ↦ 6 * (g ^ 2 / L₁ ^ 2) - 3 * (H₁ ^ 2 / L₁ ^ 2) +
        15 * (1 - g ^ 2 / L₁ ^ 2 - H₁ ^ 2 / g ^ 2 + H₁ ^ 2 / L₁ ^ 2) * Real.sin ω₁ ^ 2)
      (6 * ((2 * G₁) / L₁ ^ 2) +
        15 * Real.sin ω₁ ^ 2 * (-((2 * G₁) / L₁ ^ 2) - H₁ ^ 2 * (-(2 * G₁) / (G₁ ^ 2) ^ 2)))
      G₁ := by
    convert (ht1.add hconst1).add ht2 using 1
    · ext g
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · ring
  refine (hd_inner.const_mul C).congr_deriv ?_
  field_simp [hG]
  ring

/-- Partial derivative `∂ℋ_B/∂G₁` of the Brown Hamiltonian in Delaunay elements. -/
theorem hasDerivAt_brownHamiltonianDelaunay_G₁ (C epsSA L₁ G₁ H₁ ω₁ : ℝ) (hG : G₁ ≠ 0) :
    HasDerivAt (fun g ↦ brownHamiltonianDelaunay C epsSA L₁ g H₁ ω₁)
      (dOmegaDtBrownDelaunay C epsSA L₁ G₁ H₁ ω₁) G₁ := by
  unfold brownHamiltonianDelaunay dOmegaDtBrownDelaunay
  have hg_sq : HasDerivAt (fun g : ℝ ↦ g ^ 2) (2 * G₁) G₁ := by
    have h : HasDerivAt (fun g : ℝ ↦ g * g) (1 * G₁ + G₁ * 1) G₁ :=
      (hasDerivAt_id' G₁).mul (hasDerivAt_id' G₁)
    simpa only [sq, one_mul, mul_one, two_mul] using h
  have hd1 : HasDerivAt (fun g : ℝ ↦ g ^ 2 / L₁ ^ 2) ((2 * G₁) / L₁ ^ 2) G₁ :=
    hg_sq.div_const (L₁ ^ 2)
  have hd2 : HasDerivAt (fun g : ℝ ↦ H₁ ^ 2 / g ^ 2)
      (H₁ ^ 2 * (-(2 * G₁) / (G₁ ^ 2) ^ 2)) G₁ := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using
      (hg_sq.inv (pow_ne_zero 2 hG)).const_mul (H₁ ^ 2)
  have hconst1 : HasDerivAt (fun _ : ℝ ↦ (1 - (H₁ / L₁) ^ 2) / 3 + 8) 0 G₁ :=
    hasDerivAt_const G₁ _
  have hconst2 : HasDerivAt (fun _ : ℝ ↦ (-1 - (H₁ / L₁) ^ 2 : ℝ)) 0 G₁ :=
    hasDerivAt_const G₁ _
  have hterm1 := hd1.const_mul (-8 + 5 * Real.sin ω₁ ^ 2)
  have hterm2 := (hd2.add hconst2).const_mul (5 * Real.sin ω₁ ^ 2)
  have hd_inner : HasDerivAt
      (fun g : ℝ ↦ (1 - (H₁ / L₁) ^ 2) / 3 + 8 + (-8 + 5 * Real.sin ω₁ ^ 2) * (g ^ 2 / L₁ ^ 2) +
        5 * Real.sin ω₁ ^ 2 * (H₁ ^ 2 / g ^ 2 - 1 - (H₁ / L₁) ^ 2))
      ((-8 + 5 * Real.sin ω₁ ^ 2) * ((2 * G₁) / L₁ ^ 2) +
        5 * Real.sin ω₁ ^ 2 * (H₁ ^ 2 * (-(2 * G₁) / (G₁ ^ 2) ^ 2))) G₁ := by
    convert (hconst1.add hterm1).add hterm2 using 1
    · ext g
      simp only [Pi.add_apply]
      ring
    · ring
  refine (hd_inner.const_mul (-epsSA * C * ((27 : ℝ) / 8) * (H₁ / L₁))).congr_deriv ?_
  field_simp [hG]
  ring

/-- Partial derivative `∂(ℋ_sec + ℋ_B)/∂G₁` of the total Hamiltonian in Delaunay elements. -/
theorem hasDerivAt_totalHamiltonianDelaunay_G₁ (C epsSA L₁ G₁ H₁ ω₁ : ℝ) (hG : G₁ ≠ 0) :
    HasDerivAt (fun g ↦ totalHamiltonianDelaunay C epsSA L₁ g H₁ ω₁)
      (dOmegaDtQuadDelaunay C L₁ G₁ H₁ ω₁ + dOmegaDtBrownDelaunay C epsSA L₁ G₁ H₁ ω₁) G₁ :=
  (hasDerivAt_quadrupoleHamiltonianDelaunay_G₁ C L₁ G₁ H₁ ω₁ hG).add
    (hasDerivAt_brownHamiltonianDelaunay_G₁ C epsSA L₁ G₁ H₁ ω₁ hG)

/-- Equivalence of the Delaunay-element and orbital-element formulas for `dω₁/dt|_B`. -/
theorem dOmegaDtBrownDelaunay_eq (C epsSA L₁ e₁ inc ω₁ : ℝ) (hL : L₁ ≠ 0) (he : e₁ ^ 2 < 1) :
    dOmegaDtBrownDelaunay C epsSA L₁ (L₁ * Real.sqrt (1 - e₁ ^ 2))
      (L₁ * Real.sqrt (1 - e₁ ^ 2) * Real.cos inc) ω₁ =
      dOmegaDtBrown C epsSA L₁ e₁ inc ω₁ := by
  have h1 : 0 < 1 - e₁ ^ 2 := by linarith
  have hs : Real.sqrt (1 - e₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsq : Real.sqrt (1 - e₁ ^ 2) ^ 2 = 1 - e₁ ^ 2 := Real.sq_sqrt h1.le
  rw [dOmegaDtBrownDelaunay_apply, dOmegaDtBrown_apply, verticalAngularMomentum_apply]
  field_simp [hL, hs]
  rw [hsq]
  ring

/-- Bridge theorem equating the normalized total Delaunay derivative
`τ_sec √(1 - e₁²) (∂ℋ_sec/∂G₁ + ∂ℋ_B/∂G₁)` to `tauSecOmegaDot`. -/
theorem tauSecOmegaDot_eq_total_deriv (C epsSA L₁ e₁ inc ω₁ : ℝ) (hC : C ≠ 0) (hL : L₁ ≠ 0)
    (he : e₁ ^ 2 < 1) :
    (L₁ / (6 * C)) * Real.sqrt (1 - e₁ ^ 2) *
        (dOmegaDtQuadDelaunay C L₁ (L₁ * Real.sqrt (1 - e₁ ^ 2))
            (L₁ * Real.sqrt (1 - e₁ ^ 2) * Real.cos inc) ω₁ +
          dOmegaDtBrownDelaunay C epsSA L₁ (L₁ * Real.sqrt (1 - e₁ ^ 2))
            (L₁ * Real.sqrt (1 - e₁ ^ 2) * Real.cos inc) ω₁) =
      tauSecOmegaDot epsSA (verticalAngularMomentum e₁ inc) e₁ inc ω₁ := by
  have h1 : 0 < 1 - e₁ ^ 2 := by linarith
  have hs : Real.sqrt (1 - e₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsq : Real.sqrt (1 - e₁ ^ 2) ^ 2 = 1 - e₁ ^ 2 := Real.sq_sqrt h1.le
  have hsin : Real.sin inc ^ 2 = 1 - Real.cos inc ^ 2 := Real.sin_sq inc
  rw [dOmegaDtQuadDelaunay_apply, dOmegaDtBrownDelaunay_apply, tauSecOmegaDot_apply,
    verticalAngularMomentum_apply]
  field_simp [hC, hL, hs]
  rw [hsq, hsin]
  ring

/-- Sanity check at `ω₁ = π / 2` and `e₁ = 0`:
`τ_sec dω₁/dt|_B = 9 ε_SA cos ι (1 - (5/8) sin² ι)`. -/
theorem tauSec_dOmegaDtBrown_pi_div_two_zero_ecc (C epsSA L₁ inc : ℝ) (hC : C ≠ 0) (hL : L₁ ≠ 0) :
    (L₁ / (6 * C)) * dOmegaDtBrown C epsSA L₁ 0 inc (Real.pi / 2) =
      9 * epsSA * Real.cos inc * (1 - ((5 : ℝ) / 8) * Real.sin inc ^ 2) := by
  have hsin : Real.sin inc ^ 2 = 1 - Real.cos inc ^ 2 := Real.sin_sq inc
  rw [dOmegaDtBrown_apply, verticalAngularMomentum_apply, Real.sin_pi_div_two]
  norm_num
  field_simp [hC, hL]
  rw [hsin]
  ring

/-- Partial derivative `∂ℋ_sec/∂ω₁` of the quadrupole Hamiltonian in Delaunay variables. -/
theorem hasDerivAt_quadrupoleHamiltonianDelaunay_ω₁ (C L₁ G₁ H₁ ω₁ : ℝ) :
    HasDerivAt (fun ω ↦ quadrupoleHamiltonianDelaunay C L₁ G₁ H₁ ω)
      (C * (15 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2) *
        Real.sin (2 * ω₁))) ω₁ := by
  unfold quadrupoleHamiltonianDelaunay
  have hsin_sq : HasDerivAt (fun ω : ℝ ↦ Real.sin ω ^ 2) (Real.sin (2 * ω₁)) ω₁ := by
    have h1 : HasDerivAt (fun ω : ℝ ↦ Real.sin ω * Real.sin ω)
        (Real.cos ω₁ * Real.sin ω₁ + Real.sin ω₁ * Real.cos ω₁) ω₁ :=
      (Real.hasDerivAt_sin ω₁).mul (Real.hasDerivAt_sin ω₁)
    have h2 : HasDerivAt (fun ω : ℝ ↦ Real.sin ω ^ 2)
        (Real.cos ω₁ * Real.sin ω₁ + Real.sin ω₁ * Real.cos ω₁) ω₁ := by
      simpa only [sq] using h1
    refine h2.congr_deriv ?_
    rw [Real.sin_two_mul]
    ring
  have hc : HasDerivAt (fun _ : ℝ ↦ 6 * (G₁ ^ 2 / L₁ ^ 2) - 3 * (H₁ ^ 2 / L₁ ^ 2)) 0 ω₁ :=
    hasDerivAt_const ω₁ _
  have ht := hsin_sq.const_mul
    (15 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2))
  have hd_inner : HasDerivAt
      (fun ω : ℝ ↦ 6 * (G₁ ^ 2 / L₁ ^ 2) - 3 * (H₁ ^ 2 / L₁ ^ 2) +
        15 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2) * Real.sin ω ^ 2)
      (15 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2) *
        Real.sin (2 * ω₁)) ω₁ := by
    have hfun :
        (fun ω : ℝ ↦ 6 * (G₁ ^ 2 / L₁ ^ 2) - 3 * (H₁ ^ 2 / L₁ ^ 2) +
          15 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2) * Real.sin ω ^ 2) =
        (fun ω : ℝ ↦ (6 * (G₁ ^ 2 / L₁ ^ 2) - 3 * (H₁ ^ 2 / L₁ ^ 2)) +
          15 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2) * Real.sin ω ^ 2) :=
      rfl
    rw [hfun]
    exact (hc.add ht).congr_deriv (by ring)
  exact hd_inner.const_mul C

/-- Partial derivative `∂ℋ_B/∂ω₁` of the Brown Hamiltonian in Delaunay variables. -/
theorem hasDerivAt_brownHamiltonianDelaunay_ω₁ (C epsSA L₁ G₁ H₁ ω₁ : ℝ) :
    HasDerivAt (fun ω ↦ brownHamiltonianDelaunay C epsSA L₁ G₁ H₁ ω)
      (-epsSA * C * ((27 : ℝ) / 8) * (H₁ / L₁) *
        (-5 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2) *
          Real.sin (2 * ω₁))) ω₁ := by
  unfold brownHamiltonianDelaunay
  have hsin_sq : HasDerivAt (fun ω : ℝ ↦ Real.sin ω ^ 2) (Real.sin (2 * ω₁)) ω₁ := by
    have h1 : HasDerivAt (fun ω : ℝ ↦ Real.sin ω * Real.sin ω)
        (Real.cos ω₁ * Real.sin ω₁ + Real.sin ω₁ * Real.cos ω₁) ω₁ :=
      (Real.hasDerivAt_sin ω₁).mul (Real.hasDerivAt_sin ω₁)
    have h2 : HasDerivAt (fun ω : ℝ ↦ Real.sin ω ^ 2)
        (Real.cos ω₁ * Real.sin ω₁ + Real.sin ω₁ * Real.cos ω₁) ω₁ := by
      simpa only [sq] using h1
    refine h2.congr_deriv ?_
    rw [Real.sin_two_mul]
    ring
  have hc1 : HasDerivAt (fun _ : ℝ ↦ (1 - (H₁ / L₁) ^ 2) / 3 + 8) 0 ω₁ :=
    hasDerivAt_const ω₁ _
  have hc2 : HasDerivAt (fun _ : ℝ ↦ (-8 : ℝ)) 0 ω₁ := hasDerivAt_const ω₁ _
  have ht1 := (hc2.add (hsin_sq.const_mul 5)).mul_const (G₁ ^ 2 / L₁ ^ 2)
  have ht2 := (hsin_sq.const_mul 5).mul_const (H₁ ^ 2 / G₁ ^ 2 - 1 - (H₁ / L₁) ^ 2)
  have hd_inner : HasDerivAt
      (fun ω : ℝ ↦ (1 - (H₁ / L₁) ^ 2) / 3 + 8 + (-8 + 5 * Real.sin ω ^ 2) * (G₁ ^ 2 / L₁ ^ 2) +
        5 * Real.sin ω ^ 2 * (H₁ ^ 2 / G₁ ^ 2 - 1 - (H₁ / L₁) ^ 2))
      ((-5 * (1 - G₁ ^ 2 / L₁ ^ 2 - H₁ ^ 2 / G₁ ^ 2 + H₁ ^ 2 / L₁ ^ 2)) *
        Real.sin (2 * ω₁)) ω₁ := by
    convert (hc1.add ht1).add ht2 using 1
    ring
  exact hd_inner.const_mul (-epsSA * C * ((27 : ℝ) / 8) * (H₁ / L₁))

/-- At `ω₁ = π / 2`, the total Hamiltonian partial derivative `∂(ℋ_sec + ℋ_B)/∂ω₁` vanishes
(so both the quadrupole and Brown contributions to `de₁/dt` are zero). -/
theorem hasDerivAt_totalHamiltonianDelaunay_ω₁_pi_div_two (C epsSA L₁ G₁ H₁ : ℝ) :
    HasDerivAt (fun ω ↦ totalHamiltonianDelaunay C epsSA L₁ G₁ H₁ ω) 0 (Real.pi / 2) := by
  have h1 := hasDerivAt_quadrupoleHamiltonianDelaunay_ω₁ C L₁ G₁ H₁ (Real.pi / 2)
  have h2 := hasDerivAt_brownHamiltonianDelaunay_ω₁ C epsSA L₁ G₁ H₁ (Real.pi / 2)
  have hsum := h1.add h2
  refine hsum.congr_deriv ?_
  have hsin2 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have h : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h, Real.sin_pi]
  rw [hsin2]
  ring

/-- Partial derivative `∂ℋ_sec/∂H₁` of the quadrupole Hamiltonian in Delaunay variables. -/
theorem hasDerivAt_quadrupoleHamiltonianDelaunay_H₁ (C L₁ G₁ H₁ ω₁ : ℝ) :
    HasDerivAt (fun h ↦ quadrupoleHamiltonianDelaunay C L₁ G₁ h ω₁)
      (dBigOmegaDtQuadDelaunay C L₁ G₁ H₁ ω₁) H₁ := by
  unfold quadrupoleHamiltonianDelaunay dBigOmegaDtQuadDelaunay
  have hh_sq : HasDerivAt (fun h : ℝ ↦ h ^ 2) (2 * H₁) H₁ := by
    have h : HasDerivAt (fun h : ℝ ↦ h * h) (1 * H₁ + H₁ * 1) H₁ :=
      (hasDerivAt_id' H₁).mul (hasDerivAt_id' H₁)
    simpa only [sq, one_mul, mul_one, two_mul] using h
  have hd1 : HasDerivAt (fun h : ℝ ↦ h ^ 2 / L₁ ^ 2) ((2 * H₁) / L₁ ^ 2) H₁ :=
    hh_sq.div_const (L₁ ^ 2)
  have hd2 : HasDerivAt (fun h : ℝ ↦ h ^ 2 / G₁ ^ 2) ((2 * H₁) / G₁ ^ 2) H₁ :=
    hh_sq.div_const (G₁ ^ 2)
  have hc1 : HasDerivAt (fun _ : ℝ ↦ 6 * (G₁ ^ 2 / L₁ ^ 2)) 0 H₁ := hasDerivAt_const H₁ _
  have hc2 : HasDerivAt (fun _ : ℝ ↦ 1 - G₁ ^ 2 / L₁ ^ 2) 0 H₁ := hasDerivAt_const H₁ _
  have ht1 := hd1.const_mul 3
  have ht2 := ((hc2.sub hd2).add hd1).const_mul (15 * Real.sin ω₁ ^ 2)
  have hd_inner : HasDerivAt
      (fun h : ℝ ↦ 6 * (G₁ ^ 2 / L₁ ^ 2) - 3 * (h ^ 2 / L₁ ^ 2) +
        15 * (1 - G₁ ^ 2 / L₁ ^ 2 - h ^ 2 / G₁ ^ 2 + h ^ 2 / L₁ ^ 2) * Real.sin ω₁ ^ 2)
      (-(3 * ((2 * H₁) / L₁ ^ 2)) +
        15 * Real.sin ω₁ ^ 2 * (-((2 * H₁) / G₁ ^ 2) + (2 * H₁) / L₁ ^ 2))
      H₁ := by
    have hfun :
        (fun h : ℝ ↦ 6 * (G₁ ^ 2 / L₁ ^ 2) - 3 * (h ^ 2 / L₁ ^ 2) +
          15 * (1 - G₁ ^ 2 / L₁ ^ 2 - h ^ 2 / G₁ ^ 2 + h ^ 2 / L₁ ^ 2) * Real.sin ω₁ ^ 2) =
        (fun h : ℝ ↦ 6 * (G₁ ^ 2 / L₁ ^ 2) - 3 * (h ^ 2 / L₁ ^ 2) +
          15 * Real.sin ω₁ ^ 2 * (1 - G₁ ^ 2 / L₁ ^ 2 - h ^ 2 / G₁ ^ 2 + h ^ 2 / L₁ ^ 2)) := by
      funext h; ring
    rw [hfun]
    exact ((hc1.sub ht1).add ht2).congr_deriv (by ring)
  refine (hd_inner.const_mul C).congr_deriv ?_
  ring

/-- Partial derivative `∂ℋ_B/∂H₁` of the Brown Hamiltonian in Delaunay variables. -/
theorem hasDerivAt_brownHamiltonianDelaunay_H₁ (C epsSA L₁ G₁ H₁ ω₁ : ℝ) :
    HasDerivAt (fun h ↦ brownHamiltonianDelaunay C epsSA L₁ G₁ h ω₁)
      (dBigOmegaDtBrownDelaunay C epsSA L₁ G₁ H₁ ω₁) H₁ := by
  unfold brownHamiltonianDelaunay dBigOmegaDtBrownDelaunay
  have hh_sq : HasDerivAt (fun h : ℝ ↦ h ^ 2) (2 * H₁) H₁ := by
    have h : HasDerivAt (fun h : ℝ ↦ h * h) (1 * H₁ + H₁ * 1) H₁ :=
      (hasDerivAt_id' H₁).mul (hasDerivAt_id' H₁)
    simpa only [sq, one_mul, mul_one, two_mul] using h
  have hd_lin : HasDerivAt (fun h : ℝ ↦ -epsSA * C * ((27 : ℝ) / 8) * (h / L₁))
      (-epsSA * C * ((27 : ℝ) / 8) * (1 / L₁)) H₁ := by
    simpa using ((hasDerivAt_id' H₁).div_const L₁).const_mul (-epsSA * C * ((27 : ℝ) / 8))
  have hd1 : HasDerivAt (fun h : ℝ ↦ (h / L₁) ^ 2) ((2 * H₁) / L₁ ^ 2) H₁ := by
    convert hh_sq.div_const (L₁ ^ 2) using 1
    ext h; ring
  have hd2 : HasDerivAt (fun h : ℝ ↦ h ^ 2 / G₁ ^ 2) ((2 * H₁) / G₁ ^ 2) H₁ :=
    hh_sq.div_const (G₁ ^ 2)
  have hc1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 H₁ := hasDerivAt_const H₁ _
  have hc2 : HasDerivAt (fun _ : ℝ ↦ 8 + (-8 + 5 * Real.sin ω₁ ^ 2) * (G₁ ^ 2 / L₁ ^ 2)) 0 H₁ :=
    hasDerivAt_const H₁ _
  have htermA := ((hc1.sub hd1).div_const 3).add hc2
  have hc3 : HasDerivAt (fun _ : ℝ ↦ (-1 : ℝ)) 0 H₁ := hasDerivAt_const H₁ _
  have htermB := ((hd2.add hc3).sub hd1).const_mul (5 * Real.sin ω₁ ^ 2)
  have hd_inner : HasDerivAt
      (fun h : ℝ ↦ (1 - (h / L₁) ^ 2) / 3 + 8 + (-8 + 5 * Real.sin ω₁ ^ 2) * (G₁ ^ 2 / L₁ ^ 2) +
        5 * Real.sin ω₁ ^ 2 * (h ^ 2 / G₁ ^ 2 - 1 - (h / L₁) ^ 2))
      (-(2 * H₁) / L₁ ^ 2 / 3 + 5 * Real.sin ω₁ ^ 2 * ((2 * H₁) / G₁ ^ 2 - (2 * H₁) / L₁ ^ 2))
      H₁ := by
    convert htermA.add htermB using 1
    · ext h
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · ring
  refine (hd_lin.mul hd_inner).congr_deriv ?_
  ring

/-- Coplanar circular nodal precession rate (`e₁ = 0`, `ι = 0`, so `G₁ = H₁ = L₁`):
`τ_sec ∂ℋ_sec/∂H₁ = -1` and `τ_sec ∂ℋ_B/∂H₁ = (9/24) ε_SA = (3/8) ε_SA`, giving
`τ_sec dΩ₁/dt = -1 + (9/24) ε_SA`. -/
theorem tauSecOmegaNodeDot_coplanar_circular (C epsSA L₁ ω₁ : ℝ) (hC : C ≠ 0) (hL : L₁ ≠ 0) :
    (L₁ / (6 * C)) * dBigOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ = -1 ∧
      (L₁ / (6 * C)) * dBigOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁ = ((9 : ℝ) / 24) * epsSA ∧
      (L₁ / (6 * C)) *
          (dBigOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ + dBigOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁) =
        -1 + ((9 : ℝ) / 24) * epsSA := by
  rw [dBigOmegaDtQuadDelaunay_apply, dBigOmegaDtBrownDelaunay_apply]
  have hq : (L₁ / (6 * C)) *
      (C * (-6 * (L₁ / L₁ ^ 2) + 30 * Real.sin ω₁ ^ 2 * (L₁ / L₁ ^ 2 - L₁ / L₁ ^ 2))) = -1 := by
    field_simp [hC, hL]
    ring
  have hb : (L₁ / (6 * C)) *
      (-epsSA * (C / L₁) * ((27 : ℝ) / 8) *
        ((1 - (L₁ / L₁) ^ 2) / 3 + 8 + (-8 + 5 * Real.sin ω₁ ^ 2) * (L₁ ^ 2 / L₁ ^ 2) +
          5 * Real.sin ω₁ ^ 2 * (L₁ ^ 2 / L₁ ^ 2 - 1 - (L₁ / L₁) ^ 2)) -
        epsSA * C * ((27 : ℝ) / 8) * (L₁ / L₁) *
          (-(2 * L₁ / (3 * L₁ ^ 2)) + 5 * Real.sin ω₁ ^ 2 * (2 * L₁ / L₁ ^ 2 - 2 * L₁ / L₁ ^ 2))) =
      ((9 : ℝ) / 24) * epsSA := by
    field_simp [hC, hL]
    ring
  refine ⟨hq, hb, ?_⟩
  rw [mul_add, hq, hb]

/-- Coplanar circular apsidal and longitude-of-pericentre precession rates (`e₁ = 0`, `ι = 0`):
`τ_sec dω₁/dt = 2 + 9 ε_SA`, `τ_sec dϖ₁/dt = τ_sec(dω₁/dt + dΩ₁/dt) = 1 + (225/24) ε_SA`, and
multiplying by `(3/4) ε` recovers `(3/4) ε + (225/32) ε²` in agreement with Lunar theory. -/
theorem tauSecVarpiDot_coplanar_circular (C epsSA L₁ ω₁ : ℝ) (hC : C ≠ 0) (hL : L₁ ≠ 0) :
    (L₁ / (6 * C)) *
        (dOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ + dOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁) =
        2 + 9 * epsSA ∧
      (L₁ / (6 * C)) *
          ((dOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ + dOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁) +
            (dBigOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ +
              dBigOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁)) =
        1 + ((225 : ℝ) / 24) * epsSA ∧
      ((3 : ℝ) / 4) * epsSA *
          ((L₁ / (6 * C)) *
            ((dOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ + dOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁) +
              (dBigOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ +
                dBigOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁))) =
        ((3 : ℝ) / 4) * epsSA + ((225 : ℝ) / 32) * epsSA ^ 2 := by
  have hom :
      (L₁ / (6 * C)) *
          (dOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ + dOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁) =
        2 + 9 * epsSA := by
    rw [dOmegaDtQuadDelaunay_apply, dOmegaDtBrownDelaunay_apply]
    field_simp [hC, hL]
    ring
  have hOm := (tauSecOmegaNodeDot_coplanar_circular C epsSA L₁ ω₁ hC hL).2.2
  have hvarpi :
      (L₁ / (6 * C)) *
          ((dOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ + dOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁) +
            (dBigOmegaDtQuadDelaunay C L₁ L₁ L₁ ω₁ +
              dBigOmegaDtBrownDelaunay C epsSA L₁ L₁ L₁ ω₁)) =
        1 + ((225 : ℝ) / 24) * epsSA := by
    rw [mul_add, hom, hOm]
    ring
  refine ⟨hom, hvarpi, ?_⟩
  rw [hvarpi]
  ring

/-- Counterexample showing that the compiled coplanar nodal and longitude-of-pericentre expressions
`-9 ε_SA / 32` and `2 + 225 ε_SA / 24` differ from the true Delaunay partial derivatives at
`e₁ = 0`, `ι = 0`, `ε_SA = 1/10`. -/
theorem coplanar_nodal_varpi_paper_counterexample :
    (-((9 : ℝ) / 32) * ((1 : ℝ) / 10) ≠ -1 + ((9 : ℝ) / 24) * ((1 : ℝ) / 10)) ∧
      (2 + ((225 : ℝ) / 24) * ((1 : ℝ) / 10) ≠ 1 + ((225 : ℝ) / 24) * ((1 : ℝ) / 10)) := by
  constructor <;> norm_num

/-- Derivative `dG₁/de₁ = -L₁ e₁ / √(1 - e₁²)` of `G₁(e₁) = L₁ √(1 - e₁²)`. -/
theorem hasDerivAt_delaunayG₁_ecc (L₁ e₁ : ℝ) (he₁ : e₁ ^ 2 < 1) :
    HasDerivAt (fun e ↦ L₁ * Real.sqrt (1 - e ^ 2))
      (-(L₁ * e₁ / Real.sqrt (1 - e₁ ^ 2))) e₁ := by
  have h1 : 0 < 1 - e₁ ^ 2 := by linarith
  have he_sq : HasDerivAt (fun e : ℝ ↦ e ^ 2) (2 * e₁) e₁ := by
    have h : HasDerivAt (fun e : ℝ ↦ e * e) (1 * e₁ + e₁ * 1) e₁ :=
      (hasDerivAt_id' e₁).mul (hasDerivAt_id' e₁)
    simpa only [sq, one_mul, mul_one, two_mul] using h
  have hinner : HasDerivAt (fun e : ℝ ↦ 1 - e ^ 2) (-2 * e₁) e₁ := by
    convert (hasDerivAt_const e₁ (1 : ℝ)).sub he_sq using 1
    ring
  have hsqrt : HasDerivAt (fun e : ℝ ↦ Real.sqrt (1 - e ^ 2))
      ((-2 * e₁) / (2 * Real.sqrt (1 - e₁ ^ 2))) e₁ :=
    hinner.sqrt h1.ne'
  refine (hsqrt.const_mul L₁).congr_deriv ?_
  have hs : Real.sqrt (1 - e₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  field_simp [hs]

/-- Orbital-element evaluation of `∂ℋ_B/∂ω₁` from `hasDerivAt_brownHamiltonianDelaunay_ω₁`. -/
theorem hasDerivAt_brownHamiltonianDelaunay_ω₁_orbital (C epsSA L₁ e₁ inc ω₁ : ℝ) (hL : L₁ ≠ 0)
    (he₁ : e₁ ^ 2 < 1) :
    HasDerivAt
      (fun ω ↦ brownHamiltonianDelaunay C epsSA L₁ (L₁ * Real.sqrt (1 - e₁ ^ 2))
        (L₁ * Real.sqrt (1 - e₁ ^ 2) * Real.cos inc) ω)
      (-epsSA * C * ((27 : ℝ) / 8) * verticalAngularMomentum e₁ inc *
        (-5 * (e₁ ^ 2 * Real.sin inc ^ 2) * Real.sin (2 * ω₁))) ω₁ := by
  have h1 : 0 < 1 - e₁ ^ 2 := by linarith
  have hs : Real.sqrt (1 - e₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsq : Real.sqrt (1 - e₁ ^ 2) ^ 2 = 1 - e₁ ^ 2 := Real.sq_sqrt h1.le
  have hsin : Real.sin inc ^ 2 = 1 - Real.cos inc ^ 2 := Real.sin_sq inc
  refine (hasDerivAt_brownHamiltonianDelaunay_ω₁ C epsSA L₁ (L₁ * Real.sqrt (1 - e₁ ^ 2))
    (L₁ * Real.sqrt (1 - e₁ ^ 2) * Real.cos inc) ω₁).congr_deriv ?_
  rw [verticalAngularMomentum_apply]
  field_simp [hL, hs]
  rw [hsq, hsin]
  ring

/-- Normalized Brown eccentricity rate `τ_sec de₁/dt|_B`: differentiating `G₁ = L₁ √(1 - e₁²)`
gives `dG₁/de₁ = -L₁ e₁ / √(1 - e₁²)`, so Hamilton's equation `dG₁/dt = -∂ℋ_B/∂ω₁` yields
`τ_sec de₁/dt|_B = (τ_sec √(1 - e₁²) / (L₁ e₁)) ∂ℋ_B/∂ω₁`, which equals
`+(45/16) ε_SA (1 - e₁²) e₁ cos ι sin² ι sin(2ω₁)`. -/
theorem tauSecDeDtBrown_eq_deriv (C epsSA L₁ e₁ inc ω₁ : ℝ) (hC : C ≠ 0) (hL : L₁ ≠ 0)
    (he₀ : e₁ ≠ 0) (he₁ : e₁ ^ 2 < 1) :
    (L₁ / (6 * C)) * (Real.sqrt (1 - e₁ ^ 2) / (L₁ * e₁)) *
        (-epsSA * C * ((27 : ℝ) / 8) * verticalAngularMomentum e₁ inc *
          (-5 * (e₁ ^ 2 * Real.sin inc ^ 2) * Real.sin (2 * ω₁))) =
      tauSecDeDtBrown epsSA e₁ inc ω₁ := by
  have h1 : 0 < 1 - e₁ ^ 2 := by linarith
  have hsq : Real.sqrt (1 - e₁ ^ 2) ^ 2 = 1 - e₁ ^ 2 := Real.sq_sqrt h1.le
  rw [verticalAngularMomentum_apply, tauSecDeDtBrown_apply]
  field_simp [hC, hL, he₀]
  rw [hsq]
  ring

/-- Counterexample showing that the compiled `cos(2ω₁)` formula for `τ_sec de₁/dt|_B` does not
vanish at `ω₁ = π / 2` and differs from the true Hamiltonian derivative `tauSecDeDtBrown`. -/
theorem tauSecDeDtBrown_paper_cos_counterexample :
    ((45 : ℝ) / 64) * ((1 : ℝ) / 10) * (1 - ((1 : ℝ) / 2) ^ 2) * ((1 : ℝ) / 2) *
      Real.cos (Real.pi / 3) * Real.sin (Real.pi / 3) ^ 2 * Real.cos (2 * (Real.pi / 2)) ≠
      tauSecDeDtBrown ((1 : ℝ) / 10) ((1 : ℝ) / 2) (Real.pi / 3) (Real.pi / 2) := by
  rw [tauSecDeDtBrown_apply]
  have hsin2 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have h : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h, Real.sin_pi]
  have hcos2 : Real.cos (2 * (Real.pi / 2)) = -1 := by
    have h : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h, Real.cos_pi]
  rw [hsin2, hcos2, Real.cos_pi_div_three, Real.sin_pi_div_three]
  norm_num

/-- In the coplanar circular limit (`e₁ = 0`, `ι = 0`, `j_z = 1`), the normalized apsidal advance
rate reduces to `τ_sec dω₁/dt = 2 + 9 ε_SA`. -/
theorem tauSecOmegaDot_coplanar_circular (epsSA ω₁ : ℝ) :
    tauSecOmegaDot epsSA 1 0 0 ω₁ = 2 + 9 * epsSA := by
  rw [tauSecOmegaDot_apply, Real.sin_zero, Real.cos_zero]
  ring

end

end Papers.arxiv_2407_05122
