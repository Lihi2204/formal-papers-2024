module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sauvik Sen, "Quantum tunneling driven by
   quintessence and the role of GUP", arXiv:2408.15711 (v1), https://arxiv.org/abs/2408.15711,
   DOI: https://doi.org/10.1007/s10714-025-03440-y. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions for Quantum Tunneling Driven by Quintessence and GUP

Core definitions for the formalization of Sauvik Sen's paper on quantum tunneling of massless and
massive particles from a Schwarzschild black hole surrounded by quintessence (`w = -1/3` and
`w = -2/3`) and a GUP-deformed Schwarzschild black hole.

All definitions are verified under standard Lean axioms and placed inside
`namespace Papers.arxiv_2408_15711`, with explicit defining lemmas (`*_def`) and `@[simp]`
entry/reduction lemmas to preserve cross-module abstraction boundaries.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_15711

/-! ### Metric, Equation of State, Quintessence Horizons, and GUP -/

/-- Schwarzschild blackening function `f(r) = 1 - 2 M / r`. -/
def schwarzschildF (M r : ℝ) : ℝ := 1 - 2 * M / r

theorem schwarzschildF_def (M r : ℝ) :
    schwarzschildF M r = 1 - 2 * M / r := by
  unfold schwarzschildF; rfl

/-- Scalar field pressure `K - V` from kinetic term `K` and potential term `V`. -/
def scalarPressure (K V : ℝ) : ℝ := K - V

theorem scalarPressure_def (K V : ℝ) :
    scalarPressure K V = K - V := by
  unfold scalarPressure; rfl

/-- Scalar field energy density `K + V` from kinetic term `K` and potential term `V`. -/
def scalarEnergyDensity (K V : ℝ) : ℝ := K + V

theorem scalarEnergyDensity_def (K V : ℝ) :
    scalarEnergyDensity K V = K + V := by
  unfold scalarEnergyDensity; rfl

/-- Equation-of-state parameter `w = (K - V) / (K + V)` for a homogeneous scalar field. -/
def eosRatio (K V : ℝ) : ℝ := scalarPressure K V / scalarEnergyDensity K V

theorem eosRatio_def (K V : ℝ) :
    eosRatio K V = scalarPressure K V / scalarEnergyDensity K V := by
  unfold eosRatio; rfl

/-- Kiselev blackening function `f^(q)(r) = 1 - 2 M / r - α / r ^ (3 w + 1)`. -/
def kiselevF (M α w r : ℝ) : ℝ := 1 - 2 * M / r - α / r ^ (3 * w + 1)

theorem kiselevF_def (M α w r : ℝ) :
    kiselevF M α w r = 1 - 2 * M / r - α / r ^ (3 * w + 1) := by
  unfold kiselevF; rfl

/-- Kiselev blackening function specialized to `w = -1 / 3`. -/
def kiselevFOneThird (M α r : ℝ) : ℝ := 1 - 2 * M / r - α

theorem kiselevFOneThird_def (M α r : ℝ) :
    kiselevFOneThird M α r = 1 - 2 * M / r - α := by
  unfold kiselevFOneThird; rfl

@[simp]
theorem kiselevFOneThird_zero_alpha (M r : ℝ) :
    kiselevFOneThird M 0 r = schwarzschildF M r := by
  rw [kiselevFOneThird_def, schwarzschildF_def, sub_zero]

/-- Kiselev blackening function specialized to `w = -2 / 3`. -/
def kiselevFTwoThirds (M α r : ℝ) : ℝ := 1 - 2 * M / r - α * r

theorem kiselevFTwoThirds_def (M α r : ℝ) :
    kiselevFTwoThirds M α r = 1 - 2 * M / r - α * r := by
  unfold kiselevFTwoThirds; rfl

@[simp]
theorem kiselevFTwoThirds_zero_alpha (M r : ℝ) :
    kiselevFTwoThirds M 0 r = schwarzschildF M r := by
  rw [kiselevFTwoThirds_def, schwarzschildF_def, zero_mul, sub_zero]

/-- Complexified Kiselev blackening function for `w = -1 / 3`, used in contour integration. -/
def kiselevFOneThirdC (M α : ℝ) (z : ℂ) : ℂ := 1 - 2 * (M : ℂ) / z - (α : ℂ)

theorem kiselevFOneThirdC_def (M α : ℝ) (z : ℂ) :
    kiselevFOneThirdC M α z = 1 - 2 * (M : ℂ) / z - (α : ℂ) := by
  unfold kiselevFOneThirdC; rfl

/-- Complexified Kiselev blackening function for `w = -2 / 3`, used in contour integration. -/
def kiselevFTwoThirdsC (M α : ℝ) (z : ℂ) : ℂ := 1 - 2 * (M : ℂ) / z - (α : ℂ) * z

theorem kiselevFTwoThirdsC_def (M α : ℝ) (z : ℂ) :
    kiselevFTwoThirdsC M α z = 1 - 2 * (M : ℂ) / z - (α : ℂ) * z := by
  unfold kiselevFTwoThirdsC; rfl

/-- Initial event horizon radius `r_in = 2 M / (1 - α)` for quintessence `w = -1 / 3`. -/
def horizonInOneThird (M α : ℝ) : ℝ := 2 * M / (1 - α)

theorem horizonInOneThird_def (M α : ℝ) :
    horizonInOneThird M α = 2 * M / (1 - α) := by
  unfold horizonInOneThird; rfl

@[simp]
theorem horizonInOneThird_zero (M : ℝ) :
    horizonInOneThird M 0 = 2 * M := by
  rw [horizonInOneThird_def, sub_zero, div_one]

/-- Post-emission horizon radius `r_out = 2 (M - Ω) / (1 - α)` for `w = -1 / 3`. -/
def horizonOutOneThird (M Ω α : ℝ) : ℝ := horizonInOneThird (M - Ω) α

theorem horizonOutOneThird_def (M Ω α : ℝ) :
    horizonOutOneThird M Ω α = horizonInOneThird (M - Ω) α := by
  unfold horizonOutOneThird; rfl

@[simp]
theorem horizonOutOneThird_zero_omega (M α : ℝ) :
    horizonOutOneThird M 0 α = horizonInOneThird M α := by
  rw [horizonOutOneThird_def, sub_zero]

/-- Outer (cosmological) horizon root `(1 + √(1 - 8 α M)) / (2 α)` for `w = -2 / 3`. -/
def horizonInTwoThirdsPlus (M α : ℝ) : ℝ := (1 + Real.sqrt (1 - 8 * α * M)) / (2 * α)

theorem horizonInTwoThirdsPlus_def (M α : ℝ) :
    horizonInTwoThirdsPlus M α = (1 + Real.sqrt (1 - 8 * α * M)) / (2 * α) := by
  unfold horizonInTwoThirdsPlus; rfl

/-- Post-emission outer horizon root for `w = -2 / 3` with mass `M - Ω`. -/
def horizonOutTwoThirdsPlus (M Ω α : ℝ) : ℝ := horizonInTwoThirdsPlus (M - Ω) α

theorem horizonOutTwoThirdsPlus_def (M Ω α : ℝ) :
    horizonOutTwoThirdsPlus M Ω α = horizonInTwoThirdsPlus (M - Ω) α := by
  unfold horizonOutTwoThirdsPlus; rfl

@[simp]
theorem horizonOutTwoThirdsPlus_zero_omega (M α : ℝ) :
    horizonOutTwoThirdsPlus M 0 α = horizonInTwoThirdsPlus M α := by
  rw [horizonOutTwoThirdsPlus_def, sub_zero]

/-- Inner (black hole event) horizon root `(1 - √(1 - 8 α M)) / (2 α)` for `w = -2 / 3`. -/
def horizonInTwoThirdsMinus (M α : ℝ) : ℝ := (1 - Real.sqrt (1 - 8 * α * M)) / (2 * α)

theorem horizonInTwoThirdsMinus_def (M α : ℝ) :
    horizonInTwoThirdsMinus M α = (1 - Real.sqrt (1 - 8 * α * M)) / (2 * α) := by
  unfold horizonInTwoThirdsMinus; rfl

/-- Post-emission inner horizon root for `w = -2 / 3` with mass `M - Ω`. -/
def horizonOutTwoThirdsMinus (M Ω α : ℝ) : ℝ := horizonInTwoThirdsMinus (M - Ω) α

theorem horizonOutTwoThirdsMinus_def (M Ω α : ℝ) :
    horizonOutTwoThirdsMinus M Ω α = horizonInTwoThirdsMinus (M - Ω) α := by
  unfold horizonOutTwoThirdsMinus; rfl

@[simp]
theorem horizonOutTwoThirdsMinus_zero_omega (M α : ℝ) :
    horizonOutTwoThirdsMinus M 0 α = horizonInTwoThirdsMinus M α := by
  rw [horizonOutTwoThirdsMinus_def, sub_zero]

/-- Linear-plus-quadratic Generalized Uncertainty Principle inequality. -/
def gupInequality (dx dp hbar β lp : ℝ) : Prop :=
  hbar / 2 * (1 - (β * lp / hbar) * dp + (β * lp ^ 2 / hbar ^ 2) * dp ^ 2) ≤ dx * dp

theorem gupInequality_def (dx dp hbar β lp : ℝ) :
    gupInequality dx dp hbar β lp ↔
      hbar / 2 * (1 - (β * lp / hbar) * dp + (β * lp ^ 2 / hbar ^ 2) * dp ^ 2) ≤ dx * dp := by
  unfold gupInequality; rfl

/-- GUP-deformed black hole mass `M (1 - 2 β / M + 4 β / M ^ 2)`. -/
def gupDeformedMass (M β : ℝ) : ℝ := M * (1 - 2 * β / M + 4 * β / M ^ 2)

theorem gupDeformedMass_def (M β : ℝ) :
    gupDeformedMass M β = M * (1 - 2 * β / M + 4 * β / M ^ 2) := by
  unfold gupDeformedMass; rfl

@[simp]
theorem gupDeformedMass_zero (M : ℝ) :
    gupDeformedMass M 0 = M := by
  rw [gupDeformedMass_def]
  ring

/-- GUP-deformed Schwarzschild blackening function `1 - 2 ℳ / r`. -/
def gupF (M β r : ℝ) : ℝ := 1 - 2 * gupDeformedMass M β / r

theorem gupF_def (M β r : ℝ) :
    gupF M β r = 1 - 2 * gupDeformedMass M β / r := by
  unfold gupF; rfl

@[simp]
theorem gupF_zero (M r : ℝ) :
    gupF M 0 r = schwarzschildF M r := by
  rw [gupF_def, gupDeformedMass_zero, schwarzschildF_def]

/-- Complexified GUP-deformed blackening function for contour integration. -/
def gupFC (M β : ℝ) (z : ℂ) : ℂ := 1 - 2 * (gupDeformedMass M β : ℂ) / z

theorem gupFC_def (M β : ℝ) (z : ℂ) :
    gupFC M β z = 1 - 2 * (gupDeformedMass M β : ℂ) / z := by
  unfold gupFC; rfl

/-- Initial GUP-deformed event horizon radius `r_in^(g) = 2 ℳ(M, β)`. -/
def horizonInGUP (M β : ℝ) : ℝ := 2 * gupDeformedMass M β

theorem horizonInGUP_def (M β : ℝ) :
    horizonInGUP M β = 2 * gupDeformedMass M β := by
  unfold horizonInGUP; rfl

@[simp]
theorem horizonInGUP_zero (M : ℝ) :
    horizonInGUP M 0 = 2 * M := by
  rw [horizonInGUP_def, gupDeformedMass_zero]

/-- Post-emission GUP-deformed event horizon radius `r_out^(g) = 2 ℳ(M - Ω, β)`. -/
def horizonOutGUP (M Ω β : ℝ) : ℝ := horizonInGUP (M - Ω) β

theorem horizonOutGUP_def (M Ω β : ℝ) :
    horizonOutGUP M Ω β = horizonInGUP (M - Ω) β := by
  unfold horizonOutGUP; rfl

@[simp]
theorem horizonOutGUP_zero_omega (M β : ℝ) :
    horizonOutGUP M 0 β = horizonInGUP M β := by
  rw [horizonOutGUP_def, sub_zero]

/-! ### Painlevé–Gullstrand Metric and Geodesic Kinematics -/

/-- Schwarzschild-type spacetime metric tensor in `(t, r, θ, φ)` coordinates. -/
def schwarzschildMetricMatrix (f r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -f
    else if i = 1 ∧ j = 1 then f⁻¹
    else if i = 2 ∧ j = 2 then r ^ 2
    else if i = 3 ∧ j = 3 then r ^ 2 * Real.sin θ ^ 2
    else 0

theorem schwarzschildMetricMatrix_def (f r θ : ℝ) :
    schwarzschildMetricMatrix f r θ =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -f
        else if i = 1 ∧ j = 1 then f⁻¹
        else if i = 2 ∧ j = 2 then r ^ 2
        else if i = 3 ∧ j = 3 then r ^ 2 * Real.sin θ ^ 2
        else 0 := by
  unfold schwarzschildMetricMatrix; rfl

@[simp]
theorem schwarzschildMetricMatrix_apply (f r θ : ℝ) (i j : Fin 4) :
    schwarzschildMetricMatrix f r θ i j =
      if i = 0 ∧ j = 0 then -f
      else if i = 1 ∧ j = 1 then f⁻¹
      else if i = 2 ∧ j = 2 then r ^ 2
      else if i = 3 ∧ j = 3 then r ^ 2 * Real.sin θ ^ 2
      else 0 := by
  rw [schwarzschildMetricMatrix_def, Matrix.of_apply]

/-- Jacobian matrix for `t = T - ξ(r)` (`dt = dT - ξ' dr`), fixing `(r, θ, φ)`. -/
def pgCoordinateJacobian (ξ' : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -ξ'
    else if i = j then 1
    else 0

theorem pgCoordinateJacobian_def (ξ' : ℝ) :
    pgCoordinateJacobian ξ' =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then -ξ'
        else if i = j then 1
        else 0 := by
  unfold pgCoordinateJacobian; rfl

@[simp]
theorem pgCoordinateJacobian_apply (ξ' : ℝ) (i j : Fin 4) :
    pgCoordinateJacobian ξ' i j =
      if i = 0 ∧ j = 1 then -ξ'
      else if i = j then 1
      else 0 := by
  rw [pgCoordinateJacobian_def, Matrix.of_apply]

/-- Metric tensor after the general time translation `T = t + ξ(r)` in `(T, r, θ, φ)`. -/
def pgTransformedMetricMatrix (f ξ' r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -f
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then f * ξ'
    else if i = 1 ∧ j = 1 then f⁻¹ - f * ξ' ^ 2
    else if i = 2 ∧ j = 2 then r ^ 2
    else if i = 3 ∧ j = 3 then r ^ 2 * Real.sin θ ^ 2
    else 0

theorem pgTransformedMetricMatrix_def (f ξ' r θ : ℝ) :
    pgTransformedMetricMatrix f ξ' r θ =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -f
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then f * ξ'
        else if i = 1 ∧ j = 1 then f⁻¹ - f * ξ' ^ 2
        else if i = 2 ∧ j = 2 then r ^ 2
        else if i = 3 ∧ j = 3 then r ^ 2 * Real.sin θ ^ 2
        else 0 := by
  unfold pgTransformedMetricMatrix; rfl

@[simp]
theorem pgTransformedMetricMatrix_apply (f ξ' r θ : ℝ) (i j : Fin 4) :
    pgTransformedMetricMatrix f ξ' r θ i j =
      if i = 0 ∧ j = 0 then -f
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then f * ξ'
      else if i = 1 ∧ j = 1 then f⁻¹ - f * ξ' ^ 2
      else if i = 2 ∧ j = 2 then r ^ 2
      else if i = 3 ∧ j = 3 then r ^ 2 * Real.sin θ ^ 2
      else 0 := by
  rw [pgTransformedMetricMatrix_def, Matrix.of_apply]

/-- Painlevé–Gullstrand metric tensor in `(T, r, θ, φ)` coordinates. -/
def pgMetricMatrix (f r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -f
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then Real.sqrt (1 - f)
    else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then r ^ 2
    else if i = 3 ∧ j = 3 then r ^ 2 * Real.sin θ ^ 2
    else 0

theorem pgMetricMatrix_def (f r θ : ℝ) :
    pgMetricMatrix f r θ =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -f
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then Real.sqrt (1 - f)
        else if i = 1 ∧ j = 1 then 1
        else if i = 2 ∧ j = 2 then r ^ 2
        else if i = 3 ∧ j = 3 then r ^ 2 * Real.sin θ ^ 2
        else 0 := by
  unfold pgMetricMatrix; rfl

@[simp]
theorem pgMetricMatrix_apply (f r θ : ℝ) (i j : Fin 4) :
    pgMetricMatrix f r θ i j =
      if i = 0 ∧ j = 0 then -f
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then Real.sqrt (1 - f)
      else if i = 1 ∧ j = 1 then 1
      else if i = 2 ∧ j = 2 then r ^ 2
      else if i = 3 ∧ j = 3 then r ^ 2 * Real.sin θ ^ 2
      else 0 := by
  rw [pgMetricMatrix_def, Matrix.of_apply]

/-- Outgoing radial null geodesic velocity `dr / dT = 1 - √(1 - f)`. -/
def radialNullVelocityOut (f : ℝ) : ℝ := 1 - Real.sqrt (1 - f)

theorem radialNullVelocityOut_def (f : ℝ) :
    radialNullVelocityOut f = 1 - Real.sqrt (1 - f) := by
  unfold radialNullVelocityOut; rfl

/-- Ingoing radial null geodesic velocity `dr / dT = -1 - √(1 - f)`. -/
def radialNullVelocityIn (f : ℝ) : ℝ := -1 - Real.sqrt (1 - f)

theorem radialNullVelocityIn_def (f : ℝ) :
    radialNullVelocityIn f = -1 - Real.sqrt (1 - f) := by
  unfold radialNullVelocityIn; rfl

/-- Massive particle Painlevé–Gullstrand geodesic Lagrangian with cross coefficient
`2 √(1 - f)`. -/
def massivePGLagrangian (m f Tdot rdot θdot φdot r θ : ℝ) : ℝ :=
  m / 2 * (-f * Tdot ^ 2 + rdot ^ 2 + 2 * Real.sqrt (1 - f) * rdot * Tdot +
    r ^ 2 * θdot ^ 2 + r ^ 2 * Real.sin θ ^ 2 * φdot ^ 2)

theorem massivePGLagrangian_def (m f Tdot rdot θdot φdot r θ : ℝ) :
    massivePGLagrangian m f Tdot rdot θdot φdot r θ =
      m / 2 * (-f * Tdot ^ 2 + rdot ^ 2 + 2 * Real.sqrt (1 - f) * rdot * Tdot +
        r ^ 2 * θdot ^ 2 + r ^ 2 * Real.sin θ ^ 2 * φdot ^ 2) := by
  unfold massivePGLagrangian; rfl

/-- Variant of the massive PG geodesic Lagrangian with cross coefficient `2 √(1 - 2 f)` as
printed in the source manuscript. -/
def massivePGLagrangianTypo (m f Tdot rdot θdot φdot r θ : ℝ) : ℝ :=
  m / 2 * (-f * Tdot ^ 2 + rdot ^ 2 + 2 * Real.sqrt (1 - 2 * f) * rdot * Tdot +
    r ^ 2 * θdot ^ 2 + r ^ 2 * Real.sin θ ^ 2 * φdot ^ 2)

theorem massivePGLagrangianTypo_def (m f Tdot rdot θdot φdot r θ : ℝ) :
    massivePGLagrangianTypo m f Tdot rdot θdot φdot r θ =
      m / 2 * (-f * Tdot ^ 2 + rdot ^ 2 + 2 * Real.sqrt (1 - 2 * f) * rdot * Tdot +
        r ^ 2 * θdot ^ 2 + r ^ 2 * Real.sin θ ^ 2 * φdot ^ 2) := by
  unfold massivePGLagrangianTypo; rfl

/-- Radial proper-time derivative `dr / dτ` for an outgoing massive radial geodesic. -/
def massiveRadialVel (m Ω f : ℝ) : ℝ :=
  (Ω / m) * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f)

theorem massiveRadialVel_def (m Ω f : ℝ) :
    massiveRadialVel m Ω f = (Ω / m) * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f) := by
  unfold massiveRadialVel; rfl

/-- Painlevé time proper-time derivative `dT / dτ` for an outgoing massive radial geodesic. -/
def massivePGTdot (m Ω f : ℝ) : ℝ :=
  (Ω / m) * (Real.sqrt (1 - f) * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f) + 1) / f

theorem massivePGTdot_def (m Ω f : ℝ) :
    massivePGTdot m Ω f =
      (Ω / m) * (Real.sqrt (1 - f) * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f) + 1) / f := by
  unfold massivePGTdot; rfl

/-- Outgoing massive particle coordinate velocity `v_c = (dr / dτ) / (dT / dτ)`. -/
def massiveCoordVel (f m Ω : ℝ) : ℝ :=
  (f * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f)) /
    (1 + Real.sqrt (1 - f) * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f))

theorem massiveCoordVel_def (f m Ω : ℝ) :
    massiveCoordVel f m Ω =
      (f * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f)) /
        (1 + Real.sqrt (1 - f) * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f)) := by
  unfold massiveCoordVel; rfl

/-! ### Tunneling Actions, Probabilities, Thermodynamics, and Integrands -/

/-- WKB tunneling probability `Γ = exp(-2 Im ζ)` from the imaginary part of the action. -/
def tunnelingProb (imZeta : ℝ) : ℝ := Real.exp (-2 * imZeta)

theorem tunnelingProb_def (imZeta : ℝ) :
    tunnelingProb imZeta = Real.exp (-2 * imZeta) := by
  unfold tunnelingProb; rfl

@[simp]
theorem tunnelingProb_zero : tunnelingProb 0 = 1 := by
  rw [tunnelingProb_def, mul_zero, Real.exp_zero]

/-- Massless imaginary action `Im ζ` for quintessence equation of state `w = -1 / 3`. -/
def imZetaMasslessOneThird (M Ω α : ℝ) : ℝ :=
  2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2)

theorem imZetaMasslessOneThird_def (M Ω α : ℝ) :
    imZetaMasslessOneThird M Ω α =
      2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2) := by
  unfold imZetaMasslessOneThird; rfl

/-- Claimed massless imaginary action for `w = -2 / 3` from the source manuscript. -/
def imZetaMasslessTwoThirdsClaimed (M Ω α : ℝ) : ℝ :=
  (Real.pi / 2) *
    (Ω + (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * M)) / (4 * α))

theorem imZetaMasslessTwoThirdsClaimed_def (M Ω α : ℝ) :
    imZetaMasslessTwoThirdsClaimed M Ω α =
      (Real.pi / 2) *
        (Ω + (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * M)) / (4 * α)) := by
  unfold imZetaMasslessTwoThirdsClaimed; rfl

/-- True massless quarter-circle residue action across the outer horizon `r_+` for `w = -2 / 3`. -/
def imZetaMasslessTwoThirdsTruePlus (M Ω α : ℝ) : ℝ :=
  -(Real.pi / (2 * α)) *
    (Ω + (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * M)) / (4 * α))

theorem imZetaMasslessTwoThirdsTruePlus_def (M Ω α : ℝ) :
    imZetaMasslessTwoThirdsTruePlus M Ω α =
      -(Real.pi / (2 * α)) *
        (Ω + (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * M)) / (4 * α)) := by
  unfold imZetaMasslessTwoThirdsTruePlus; rfl

/-- True massless quarter-circle residue action across the inner horizon `r_-` for `w = -2 / 3`. -/
def imZetaMasslessTwoThirdsTrueMinus (M Ω α : ℝ) : ℝ :=
  (Real.pi / (2 * α)) *
    (-Ω + (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * M)) / (4 * α))

theorem imZetaMasslessTwoThirdsTrueMinus_def (M Ω α : ℝ) :
    imZetaMasslessTwoThirdsTrueMinus M Ω α =
      (Real.pi / (2 * α)) *
        (-Ω + (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * M)) / (4 * α)) := by
  unfold imZetaMasslessTwoThirdsTrueMinus; rfl

/-- Massless imaginary action `Im ζ` for the GUP-deformed Schwarzschild black hole. -/
def imZetaMasslessGUP (M Ω β : ℝ) : ℝ :=
  Real.pi * ((2 * M - 4 * β) * Ω - Ω ^ 2 - 8 * β * Real.log (|Ω - M| / M))

theorem imZetaMasslessGUP_def (M Ω β : ℝ) :
    imZetaMasslessGUP M Ω β =
      Real.pi * ((2 * M - 4 * β) * Ω - Ω ^ 2 - 8 * β * Real.log (|Ω - M| / M)) := by
  unfold imZetaMasslessGUP; rfl

/-- GUP tunneling probability prefactor `A = (|Ω - M| / M) ^ (16 π β)`. -/
def gupScaleFactor (M Ω β : ℝ) : ℝ := (|Ω - M| / M) ^ (16 * Real.pi * β)

theorem gupScaleFactor_def (M Ω β : ℝ) :
    gupScaleFactor M Ω β = (|Ω - M| / M) ^ (16 * Real.pi * β) := by
  unfold gupScaleFactor; rfl

/-- Massive imaginary action `Im ζ` for quintessence equation of state `w = -1 / 3`. -/
def imZetaMassiveOneThird (M Ω m α : ℝ) : ℝ :=
  2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2)

theorem imZetaMassiveOneThird_def (M Ω m α : ℝ) :
    imZetaMassiveOneThird M Ω m α =
      2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) := by
  unfold imZetaMassiveOneThird; rfl

/-- Claimed massive imaginary action for `w = -2 / 3` from the source manuscript. -/
def imZetaMassiveTwoThirdsClaimed (M Ω m α : ℝ) : ℝ :=
  (Real.pi / 2) * ((1 + α * m ^ 2) / 2 *
    ((Ω - m) +
      (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * (M - m))) / (4 * α)))

theorem imZetaMassiveTwoThirdsClaimed_def (M Ω m α : ℝ) :
    imZetaMassiveTwoThirdsClaimed M Ω m α =
      (Real.pi / 2) * ((1 + α * m ^ 2) / 2 *
        ((Ω - m) +
          (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * (M - m))) /
            (4 * α))) := by
  unfold imZetaMassiveTwoThirdsClaimed; rfl

/-- True massive quarter-circle residue action across the outer horizon `r_+` for `w = -2 / 3`. -/
def imZetaMassiveTwoThirdsTruePlus (M Ω m α : ℝ) : ℝ :=
  -(Real.pi / (2 * α)) *
    ((Ω - m) +
      (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * (M - m))) / (4 * α))

theorem imZetaMassiveTwoThirdsTruePlus_def (M Ω m α : ℝ) :
    imZetaMassiveTwoThirdsTruePlus M Ω m α =
      -(Real.pi / (2 * α)) *
        ((Ω - m) +
          (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * (M - m))) /
            (4 * α)) := by
  unfold imZetaMassiveTwoThirdsTruePlus; rfl

/-- True massive quarter-circle residue action across the inner horizon `r_-` for `w = -2 / 3`. -/
def imZetaMassiveTwoThirdsTrueMinus (M Ω m α : ℝ) : ℝ :=
  (Real.pi / (2 * α)) *
    (-(Ω - m) +
      (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * (M - m))) / (4 * α))

theorem imZetaMassiveTwoThirdsTrueMinus_def (M Ω m α : ℝ) :
    imZetaMassiveTwoThirdsTrueMinus M Ω m α =
      (Real.pi / (2 * α)) *
        (-(Ω - m) +
          (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * (M - m))) /
            (4 * α)) := by
  unfold imZetaMassiveTwoThirdsTrueMinus; rfl

/-- Massive imaginary action `Im ζ` for the GUP-deformed Schwarzschild black hole. -/
def imZetaMassiveGUP (M Ω m β : ℝ) : ℝ :=
  Real.pi * ((2 * M - 4 * β) * (Ω - m) - (Ω ^ 2 - m ^ 2) -
    8 * β * Real.log (|Ω - M| / |m - M|))

theorem imZetaMassiveGUP_def (M Ω m β : ℝ) :
    imZetaMassiveGUP M Ω m β =
      Real.pi * ((2 * M - 4 * β) * (Ω - m) - (Ω ^ 2 - m ^ 2) -
        8 * β * Real.log (|Ω - M| / |m - M|)) := by
  unfold imZetaMassiveGUP; rfl

/-- Effective Hawking temperature `T_H = 1 / (2 Im ζ)` from the Boltzmann identification. -/
def hawkingTemp (imZeta : ℝ) : ℝ := 1 / (2 * imZeta)

theorem hawkingTemp_def (imZeta : ℝ) :
    hawkingTemp imZeta = 1 / (2 * imZeta) := by
  unfold hawkingTemp; rfl

/-- Schwarzschild shadow radius `r_sh = 3 √3 M`. -/
def shadowRadiusSchwarzschild (M : ℝ) : ℝ := 3 * Real.sqrt 3 * M

theorem shadowRadiusSchwarzschild_def (M : ℝ) :
    shadowRadiusSchwarzschild M = 3 * Real.sqrt 3 * M := by
  unfold shadowRadiusSchwarzschild; rfl

/-- Geometric-optics limiting absorption cross section `σ_lim = π r_sh ^ 2`. -/
def absorptionCrossSection (rsh : ℝ) : ℝ := Real.pi * rsh ^ 2

theorem absorptionCrossSection_def (rsh : ℝ) :
    absorptionCrossSection rsh = Real.pi * rsh ^ 2 := by
  unfold absorptionCrossSection; rfl

/-- Spectral black hole energy emission rate `d^2 E / (dΩ dt)`. -/
def energyEmissionRate (Ω TH rsh : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * absorptionCrossSection rsh * Ω ^ 3 / (Real.exp (Ω / TH) - 1)

theorem energyEmissionRate_def (Ω TH rsh : ℝ) :
    energyEmissionRate Ω TH rsh =
      2 * Real.pi ^ 2 * absorptionCrossSection rsh * Ω ^ 3 / (Real.exp (Ω / TH) - 1) := by
  unfold energyEmissionRate; rfl

/-- Complexified linearized integrand for the massive tunneling radial integral `I_1`. -/
def massiveI1Integrand (fC : ℂ → ℂ) (m Ω' : ℝ) (z : ℂ) : ℂ :=
  1 / (fC z * (1 - ((m ^ 2 / (2 * Ω' ^ 2) : ℝ) : ℂ) * fC z))

theorem massiveI1Integrand_def (fC : ℂ → ℂ) (m Ω' : ℝ) (z : ℂ) :
    massiveI1Integrand fC m Ω' z =
      1 / (fC z * (1 - ((m ^ 2 / (2 * Ω' ^ 2) : ℝ) : ℂ) * fC z)) := by
  unfold massiveI1Integrand; rfl

/-- Complexified linearized integrand for the massive tunneling radial integral `I_2`. -/
def massiveI2Integrand (fC : ℂ → ℂ) (z : ℂ) : ℂ := (1 - (1 / 2 : ℂ) * fC z) / fC z

theorem massiveI2Integrand_def (fC : ℂ → ℂ) (z : ℂ) :
    massiveI2Integrand fC z = (1 - (1 / 2 : ℂ) * fC z) / fC z := by
  unfold massiveI2Integrand; rfl

end Papers.arxiv_2408_15711

end
