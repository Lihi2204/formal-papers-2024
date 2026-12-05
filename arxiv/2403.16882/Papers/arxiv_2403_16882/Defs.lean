module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Oblapenko, Manuel Torrilhon,
   "Entropy-conservative high-order methods for high-enthalpy gas flows", arXiv:2403.16882 (v1),
   https://arxiv.org/abs/2403.16882v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Flow States, Thermodynamic Closures, Entropies, and Numerical Fluxes for High-Enthalpy Gas Flows

Foundational carriers, thermodynamic relations, entropy pairs, averaging operators, and two-point
entropy-conservative numerical fluxes for two-dimensional single-species inviscid high-enthalpy
compressible Euler gas flows (`arXiv:2403.16882v1`), proved under standard Lean axioms.

## Main declarations

- **2D state vectors and `CompressibleEuler` bridges**: `primVec`, `primDensity`, `primVelX`,
  `primVelY`, `primTemp`, `consVec`, `consDensity`, `consMomX`, `consMomY`, `consEnergy`,
  `consVelX`, `consVelY`, `consSpeedSq`, `specificKineticEnergy`, `consSpecificInternalEnergy`,
  `norm_velocityOfCons_finToCons_sq`, `internalEnergyOfCons_finToCons`.
- **Thermodynamic closure and physical Euler fluxes**: `specificGasConst`, `idealGasPressure`,
  `totalEnergyOfPrim`, `primToCons`, `consToPrim`, `eulerFluxXPrim`, `eulerFluxYPrim`,
  `eulerFluxXCons`, `eulerFluxYCons`.
- **Entropies, entropy variables, entropy fluxes, and flux potentials**: `entropyIntegral`,
  `specificEntropy`, `mathEntropy`, `shiftedMathEntropy`, `shiftedMathEntropyPrim`,
  `shiftedMathEntropyCons`, `entropyVarsPrim`, `entropyVarsCons`, `shiftedEntropyFluxXPrim`,
  `shiftedEntropyFluxYPrim`, `shiftedEntropyFluxXCons`, `shiftedEntropyFluxYCons`,
  `fluxPotentialXPrim`, `fluxPotentialYPrim`, `fluxPotentialXCons`, `fluxPotentialYCons`.
- **Two-point jumps, averages, divided differences, numerical fluxes, and admissible sets**:
  `jump`, `vecJump`, `arithMean`, `geomMean`, `dividedDiff`, `entropySlope`, `energySlope`,
  `pressureAvg`, `ecEnergyFlux`, `ecFluxXPrim`, `ecFluxYPrim`, `ecFluxXCons`, `ecFluxYCons`,
  `exactECFluxXPrim`, `exactECFluxYPrim`, `exactECFluxXCons`, `exactECFluxYCons`,
  `admissiblePrimSet`, `admissibleConsSet`, `admissibleConsSetIoi`.
- **Uniform temperature-grid tabulation carriers**: `tempGridNode`, `tempCellIndex`,
  `uniformLinearInterp`, `tabulatedEntropyCell`, `tabulatedEntropy`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2403.16882v1`):
- Section 2:
  state vectors, ideal gas law, total energy, and physical Euler fluxes.
- Section 3.1:
  `entropyIntegral`, `specificEntropy`, `mathEntropy`, `shiftedMathEntropy` (capturing the omission
  of the constant term $k / m$ stated on line 228), `entropyVarsPrim`, `entropyVarsCons`.
- Section 3.2: flux potentials,
  jump and mean operators, divided differences, pressure average, entropy-conservative numerical
  fluxes, and piecewise-linear tabulated entropy integral.

## Formalization Notes

See `README.md#formalization-notes` for the partial-cell denominator repair in
`\label{eq:eta_compute}` (`tabulatedEntropy`).
-/

public section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2403_16882

noncomputable section

/-! ### 1. Two-Dimensional State Vectors and Bridges to `CompressibleEuler` -/

/-- Primitive state vector $\mathbf{z} = (\rho, v_x, v_y, T)^{\mathrm{T}} \in \mathbb{R}^4$. -/
def primVec (ρ vx vy T : ℝ) : Fin 4 → ℝ := ![ρ, vx, vy, T]
theorem primVec_def (ρ vx vy T : ℝ) : primVec ρ vx vy T = ![ρ, vx, vy, T] := by rfl
@[simp, grind =] theorem primVec_zero (ρ vx vy T : ℝ) : primVec ρ vx vy T 0 = ρ := by rfl
@[simp, grind =] theorem primVec_one (ρ vx vy T : ℝ) : primVec ρ vx vy T 1 = vx := by rfl
@[simp, grind =] theorem primVec_two (ρ vx vy T : ℝ) : primVec ρ vx vy T 2 = vy := by rfl
@[simp, grind =] theorem primVec_three (ρ vx vy T : ℝ) : primVec ρ vx vy T 3 = T := by rfl

@[simp] theorem primVec_eta (z : Fin 4 → ℝ) : primVec (z 0) (z 1) (z 2) (z 3) = z := by
  ext ⟨_ | _ | _ | _ | i, hi⟩ <;> try rfl
  omega

/-- Coordinatewise extensionality on `Fin 4 → ℝ` along indices `0, 1, 2, 3`. -/
theorem fin4_ext {u v : Fin 4 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) : u = v := by
  ext ⟨_ | _ | _ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

/-- Density component $\rho = z_0$ of a primitive state vector $\mathbf{z}$. -/
def primDensity (z : Fin 4 → ℝ) : ℝ := z 0
theorem primDensity_def : primDensity = fun z ↦ z 0 := by rfl
@[simp, grind =] theorem primDensity_apply (z : Fin 4 → ℝ) : primDensity z = z 0 := by rfl

/-- Horizontal velocity component $v_x = z_1$ of a primitive state vector $\mathbf{z}$. -/
def primVelX (z : Fin 4 → ℝ) : ℝ := z 1
theorem primVelX_def : primVelX = fun z ↦ z 1 := by rfl
@[simp, grind =] theorem primVelX_apply (z : Fin 4 → ℝ) : primVelX z = z 1 := by rfl

/-- Vertical velocity component $v_y = z_2$ of a primitive state vector $\mathbf{z}$. -/
def primVelY (z : Fin 4 → ℝ) : ℝ := z 2
theorem primVelY_def : primVelY = fun z ↦ z 2 := by rfl
@[simp, grind =] theorem primVelY_apply (z : Fin 4 → ℝ) : primVelY z = z 2 := by rfl

/-- Temperature component $T = z_3$ of a primitive state vector $\mathbf{z}$. -/
def primTemp (z : Fin 4 → ℝ) : ℝ := z 3
theorem primTemp_def : primTemp = fun z ↦ z 3 := by rfl
@[simp, grind =] theorem primTemp_apply (z : Fin 4 → ℝ) : primTemp z = z 3 := by rfl

/-- Conservative state vector $\mathbf{u} = (\rho, m_x, m_y, E)^{\mathrm{T}} \in \mathbb{R}^4$. -/
def consVec (ρ mx my E : ℝ) : Fin 4 → ℝ := ![ρ, mx, my, E]
theorem consVec_def (ρ mx my E : ℝ) : consVec ρ mx my E = ![ρ, mx, my, E] := by rfl
@[simp, grind =] theorem consVec_zero (ρ mx my E : ℝ) : consVec ρ mx my E 0 = ρ := by rfl
@[simp, grind =] theorem consVec_one (ρ mx my E : ℝ) : consVec ρ mx my E 1 = mx := by rfl
@[simp, grind =] theorem consVec_two (ρ mx my E : ℝ) : consVec ρ mx my E 2 = my := by rfl
@[simp, grind =] theorem consVec_three (ρ mx my E : ℝ) : consVec ρ mx my E 3 = E := by rfl

@[simp] theorem consVec_eta (u : Fin 4 → ℝ) : consVec (u 0) (u 1) (u 2) (u 3) = u := by
  ext ⟨_ | _ | _ | _ | i, hi⟩ <;> try rfl
  omega

/-- Density component $\rho = u_0$ of a conservative state vector $\mathbf{u}$. -/
def consDensity (u : Fin 4 → ℝ) : ℝ := u 0
theorem consDensity_def : consDensity = fun u ↦ u 0 := by rfl
@[simp, grind =] theorem consDensity_apply (u : Fin 4 → ℝ) : consDensity u = u 0 := by rfl

/-- Horizontal momentum density $m_x = u_1$ of a conservative state vector $\mathbf{u}$. -/
def consMomX (u : Fin 4 → ℝ) : ℝ := u 1
theorem consMomX_def : consMomX = fun u ↦ u 1 := by rfl
@[simp, grind =] theorem consMomX_apply (u : Fin 4 → ℝ) : consMomX u = u 1 := by rfl

/-- Vertical momentum density $m_y = u_2$ of a conservative state vector $\mathbf{u}$. -/
def consMomY (u : Fin 4 → ℝ) : ℝ := u 2
theorem consMomY_def : consMomY = fun u ↦ u 2 := by rfl
@[simp, grind =] theorem consMomY_apply (u : Fin 4 → ℝ) : consMomY u = u 2 := by rfl

/-- Total energy density $E = u_3$ of a conservative state vector $\mathbf{u}$. -/
def consEnergy (u : Fin 4 → ℝ) : ℝ := u 3
theorem consEnergy_def : consEnergy = fun u ↦ u 3 := by rfl
@[simp, grind =] theorem consEnergy_apply (u : Fin 4 → ℝ) : consEnergy u = u 3 := by rfl

/-- Horizontal flow velocity $v_x = u_1 / u_0$ of a conservative state $\mathbf{u}$. -/
def consVelX (u : Fin 4 → ℝ) : ℝ := u 1 / u 0
theorem consVelX_def : consVelX = fun u ↦ u 1 / u 0 := by rfl
@[simp, grind =] theorem consVelX_apply (u : Fin 4 → ℝ) : consVelX u = u 1 / u 0 := by rfl

/-- Vertical flow velocity $v_y = u_2 / u_0$ of a conservative state $\mathbf{u}$. -/
def consVelY (u : Fin 4 → ℝ) : ℝ := u 2 / u 0
theorem consVelY_def : consVelY = fun u ↦ u 2 / u 0 := by rfl
@[simp, grind =] theorem consVelY_apply (u : Fin 4 → ℝ) : consVelY u = u 2 / u 0 := by rfl

/-- Squared flow speed $v^2 = v_x^2 + v_y^2$ of a conservative state $\mathbf{u}$. -/
def consSpeedSq (u : Fin 4 → ℝ) : ℝ := consVelX u ^ 2 + consVelY u ^ 2
theorem consSpeedSq_def : consSpeedSq = fun u ↦ consVelX u ^ 2 + consVelY u ^ 2 := by rfl
@[simp, grind =] theorem consSpeedSq_apply (u : Fin 4 → ℝ) :
    consSpeedSq u = consVelX u ^ 2 + consVelY u ^ 2 := by rfl

/-- Specific kinetic energy $(v_x^2 + v_y^2) / 2$ of a two-dimensional velocity $(v_x, v_y)$. -/
def specificKineticEnergy (vx vy : ℝ) : ℝ := (vx ^ 2 + vy ^ 2) / 2
theorem specificKineticEnergy_def :
    specificKineticEnergy = fun vx vy ↦ (vx ^ 2 + vy ^ 2) / 2 := by rfl
@[simp, grind =] theorem specificKineticEnergy_apply (vx vy : ℝ) :
    specificKineticEnergy vx vy = (vx ^ 2 + vy ^ 2) / 2 := by rfl

/-- Specific internal energy $\varepsilon_{\mathrm{int}} = E / \rho - (v_x^2 + v_y^2) / 2$
recovered from a conservative state $\mathbf{u}$. -/
def consSpecificInternalEnergy (u : Fin 4 → ℝ) : ℝ :=
  u 3 / u 0 - (consVelX u ^ 2 + consVelY u ^ 2) / 2
theorem consSpecificInternalEnergy_def :
    consSpecificInternalEnergy = fun u ↦ u 3 / u 0 - (consVelX u ^ 2 + consVelY u ^ 2) / 2 := by
  rfl
@[simp, grind =] theorem consSpecificInternalEnergy_apply (u : Fin 4 → ℝ) :
    consSpecificInternalEnergy u = u 3 / u 0 - (consVelX u ^ 2 + consVelY u ^ 2) / 2 := by rfl

theorem finToCons_two_fst (u : Fin 4 → ℝ) :
    (CompressibleEuler.finToCons (d := 2) u).1 = u 0 := by rfl
theorem finToCons_two_mom_zero (u : Fin 4 → ℝ) :
    (CompressibleEuler.finToCons (d := 2) u).2.1 0 = u 1 := by rfl
theorem finToCons_two_mom_one (u : Fin 4 → ℝ) :
    (CompressibleEuler.finToCons (d := 2) u).2.1 1 = u 2 := by rfl
theorem finToCons_two_energy (u : Fin 4 → ℝ) :
    (CompressibleEuler.finToCons (d := 2) u).2.2 = u 3 := by rfl

theorem velocityOfCons_finToCons_zero (u : Fin 4 → ℝ) :
    CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) u) 0 = consVelX u := by
  simp [CompressibleEuler.velocityOfCons_apply]

theorem velocityOfCons_finToCons_one (u : Fin 4 → ℝ) :
    CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) u) 1 = consVelY u := by
  simp [CompressibleEuler.velocityOfCons_apply]

/-- Squared Euclidean norm of `CompressibleEuler.velocityOfCons` equals $v_x^2 + v_y^2$. -/
theorem norm_velocityOfCons_finToCons_sq (u : Fin 4 → ℝ) :
    ‖CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) u)‖ ^ 2 =
      consVelX u ^ 2 + consVelY u ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, velocityOfCons_finToCons_zero,
    velocityOfCons_finToCons_one, consVelX_apply, consVelY_apply]

/-- For nonzero density, `CompressibleEuler.internalEnergyOfCons` equals $\rho$ times
`consSpecificInternalEnergy`. -/
theorem internalEnergyOfCons_finToCons {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    CompressibleEuler.internalEnergyOfCons (CompressibleEuler.finToCons (d := 2) u) =
      u 0 * consSpecificInternalEnergy u := by
  have hρ' : (CompressibleEuler.finToCons (d := 2) u).1 ≠ 0 := hρ
  rw [CompressibleEuler.internalEnergyOfCons_def,
    CompressibleEuler.kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ',
    norm_velocityOfCons_finToCons_sq, finToCons_two_fst, finToCons_two_energy,
    consSpecificInternalEnergy_apply]
  field_simp [hρ]

/-! ### 2. Thermodynamic Closure and Physical Inviscid Euler Fluxes -/

/-- Specific gas constant $R_{\mathrm{specific}} = k / m$. -/
def specificGasConst (k m : ℝ) : ℝ := k / m
theorem specificGasConst_def : specificGasConst = fun k m ↦ k / m := by rfl
@[simp, grind =] theorem specificGasConst_apply (k m : ℝ) : specificGasConst k m = k / m := by rfl

/-- Ideal gas pressure $p = (\rho / m) k T$. -/
def idealGasPressure (k m ρ T : ℝ) : ℝ := (ρ / m) * k * T
theorem idealGasPressure_def : idealGasPressure = fun k m ρ T ↦ (ρ / m) * k * T := by rfl
@[simp, grind =] theorem idealGasPressure_apply (k m ρ T : ℝ) :
    idealGasPressure k m ρ T = (ρ / m) * k * T := by rfl

/-- Ideal gas pressure rewritten in terms of `specificGasConst`. -/
theorem idealGasPressure_eq_specificGasConst (k m ρ T : ℝ) :
    idealGasPressure k m ρ T = specificGasConst k m * ρ * T := by
  simp only [idealGasPressure_apply, specificGasConst_apply]; ring

/-- Total flow energy density $E = \rho \varepsilon_{\mathrm{int}}(T) +
\rho (v_x^2 + v_y^2) / 2$. -/
def totalEnergyOfPrim (εInt : ℝ → ℝ) (ρ vx vy T : ℝ) : ℝ :=
  ρ * εInt T + ρ * (vx ^ 2 + vy ^ 2) / 2
theorem totalEnergyOfPrim_def (εInt : ℝ → ℝ) :
    totalEnergyOfPrim εInt = fun ρ vx vy T ↦ ρ * εInt T + ρ * (vx ^ 2 + vy ^ 2) / 2 := by rfl
@[simp, grind =] theorem totalEnergyOfPrim_apply (εInt : ℝ → ℝ) (ρ vx vy T : ℝ) :
    totalEnergyOfPrim εInt ρ vx vy T = ρ * εInt T + ρ * (vx ^ 2 + vy ^ 2) / 2 := by rfl

/-- Primitive-to-conservative state map $\mathbf{z} \mapsto
(\rho, \rho v_x, \rho v_y, E)^{\mathrm{T}}$. -/
def primToCons (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  consVec (z 0) (z 0 * z 1) (z 0 * z 2) (totalEnergyOfPrim εInt (z 0) (z 1) (z 2) (z 3))
theorem primToCons_def (εInt : ℝ → ℝ) : primToCons εInt = fun z ↦
    consVec (z 0) (z 0 * z 1) (z 0 * z 2) (totalEnergyOfPrim εInt (z 0) (z 1) (z 2) (z 3)) := by
  rfl
@[simp, grind =] theorem primToCons_zero (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    primToCons εInt z 0 = z 0 := by rfl
@[simp, grind =] theorem primToCons_one (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    primToCons εInt z 1 = z 0 * z 1 := by rfl
@[simp, grind =] theorem primToCons_two (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    primToCons εInt z 2 = z 0 * z 2 := by rfl
@[simp, grind =] theorem primToCons_three (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    primToCons εInt z 3 = totalEnergyOfPrim εInt (z 0) (z 1) (z 2) (z 3) := by rfl

theorem consVelX_primToCons (εInt : ℝ → ℝ) {z : Fin 4 → ℝ} (hρ : z 0 ≠ 0) :
    consVelX (primToCons εInt z) = z 1 := by simp [hρ]
theorem consVelY_primToCons (εInt : ℝ → ℝ) {z : Fin 4 → ℝ} (hρ : z 0 ≠ 0) :
    consVelY (primToCons εInt z) = z 2 := by simp [hρ]

/-- Recovering specific internal energy from `primToCons εInt z` yields `εInt (z 3)` for
`z 0 ≠ 0`. -/
theorem consSpecificInternalEnergy_primToCons (εInt : ℝ → ℝ) {z : Fin 4 → ℝ} (hρ : z 0 ≠ 0) :
    consSpecificInternalEnergy (primToCons εInt z) = εInt (z 3) := by
  simp only [consSpecificInternalEnergy_apply, primToCons_three, primToCons_zero,
    totalEnergyOfPrim_apply, consVelX_primToCons εInt hρ, consVelY_primToCons εInt hρ]
  field_simp [hρ]; ring

/-- Conservative-to-primitive map $\mathbf{u} \mapsto
(\rho, v_x, v_y, T(\varepsilon_{\mathrm{int}}))^{\mathrm{T}}$. -/
def consToPrim (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  primVec (u 0) (consVelX u) (consVelY u) (tempOfEnergy (consSpecificInternalEnergy u))
theorem consToPrim_def (tempOfEnergy : ℝ → ℝ) : consToPrim tempOfEnergy = fun u ↦
    primVec (u 0) (consVelX u) (consVelY u) (tempOfEnergy (consSpecificInternalEnergy u)) := by
  rfl
@[simp, grind =] theorem consToPrim_zero (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    consToPrim tempOfEnergy u 0 = u 0 := by rfl
@[simp, grind =] theorem consToPrim_one (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    consToPrim tempOfEnergy u 1 = consVelX u := by rfl
@[simp, grind =] theorem consToPrim_two (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    consToPrim tempOfEnergy u 2 = consVelY u := by rfl
@[simp, grind =] theorem consToPrim_three (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    consToPrim tempOfEnergy u 3 = tempOfEnergy (consSpecificInternalEnergy u) := by rfl

/-- Left-inverse property `consToPrim tempOfEnergy (primToCons εInt z) = z` for `z 0 ≠ 0`. -/
theorem consToPrim_primToCons {εInt tempOfEnergy : ℝ → ℝ} {z : Fin 4 → ℝ} (hρ : z 0 ≠ 0)
    (hT : tempOfEnergy (εInt (z 3)) = z 3) :
    consToPrim tempOfEnergy (primToCons εInt z) = z := by
  refine fin4_ext (by simp) ?_ ?_ ?_
  · simp only [consToPrim_one, consVelX_primToCons εInt hρ]
  · simp only [consToPrim_two, consVelY_primToCons εInt hρ]
  · simp only [consToPrim_three, consSpecificInternalEnergy_primToCons εInt hρ, hT]

/-- Right-inverse property `primToCons εInt (consToPrim tempOfEnergy u) = u` for `u 0 ≠ 0`. -/
theorem primToCons_consToPrim {εInt tempOfEnergy : ℝ → ℝ} {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0)
    (hE : εInt (tempOfEnergy (consSpecificInternalEnergy u)) = consSpecificInternalEnergy u) :
    primToCons εInt (consToPrim tempOfEnergy u) = u := by
  refine fin4_ext (by simp) ?_ ?_ ?_
  · simp [consVelX_apply, mul_div_cancel₀ _ hρ]
  · simp [consVelY_apply, mul_div_cancel₀ _ hρ]
  · simp only [primToCons_three, consToPrim_zero, consToPrim_one, consToPrim_two,
      consToPrim_three, totalEnergyOfPrim_apply, hE]
    rw [consSpecificInternalEnergy_apply, consVelX_apply, consVelY_apply]
    field_simp [hρ]; ring

/-- Physical inviscid Euler flux $\mathbf{f}_x$ in primitive variables $\mathbf{z}$. -/
def eulerFluxXPrim (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := idealGasPressure k m (z 0) (z 3)
  ![z 0 * z 1, z 0 * z 1 ^ 2 + p, z 0 * z 1 * z 2,
    (totalEnergyOfPrim εInt (z 0) (z 1) (z 2) (z 3) + p) * z 1]
theorem eulerFluxXPrim_def (k m : ℝ) (εInt : ℝ → ℝ) : eulerFluxXPrim k m εInt = fun z ↦
    let p := idealGasPressure k m (z 0) (z 3)
    ![z 0 * z 1, z 0 * z 1 ^ 2 + p, z 0 * z 1 * z 2,
      (totalEnergyOfPrim εInt (z 0) (z 1) (z 2) (z 3) + p) * z 1] := by rfl
@[simp, grind =] theorem eulerFluxXPrim_zero (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    eulerFluxXPrim k m εInt z 0 = z 0 * z 1 := by rfl
@[simp, grind =] theorem eulerFluxXPrim_one (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    eulerFluxXPrim k m εInt z 1 = z 0 * z 1 ^ 2 + idealGasPressure k m (z 0) (z 3) := by rfl
@[simp, grind =] theorem eulerFluxXPrim_two (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    eulerFluxXPrim k m εInt z 2 = z 0 * z 1 * z 2 := by rfl
@[simp, grind =] theorem eulerFluxXPrim_three (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    eulerFluxXPrim k m εInt z 3 =
      (totalEnergyOfPrim εInt (z 0) (z 1) (z 2) (z 3) +
        idealGasPressure k m (z 0) (z 3)) * z 1 := by rfl

/-- Physical inviscid Euler flux $\mathbf{f}_y$ in primitive variables $\mathbf{z}$. -/
def eulerFluxYPrim (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := idealGasPressure k m (z 0) (z 3)
  ![z 0 * z 2, z 0 * z 1 * z 2, z 0 * z 2 ^ 2 + p,
    (totalEnergyOfPrim εInt (z 0) (z 1) (z 2) (z 3) + p) * z 2]
theorem eulerFluxYPrim_def (k m : ℝ) (εInt : ℝ → ℝ) : eulerFluxYPrim k m εInt = fun z ↦
    let p := idealGasPressure k m (z 0) (z 3)
    ![z 0 * z 2, z 0 * z 1 * z 2, z 0 * z 2 ^ 2 + p,
      (totalEnergyOfPrim εInt (z 0) (z 1) (z 2) (z 3) + p) * z 2] := by rfl
@[simp, grind =] theorem eulerFluxYPrim_zero (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    eulerFluxYPrim k m εInt z 0 = z 0 * z 2 := by rfl
@[simp, grind =] theorem eulerFluxYPrim_one (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    eulerFluxYPrim k m εInt z 1 = z 0 * z 1 * z 2 := by rfl
@[simp, grind =] theorem eulerFluxYPrim_two (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    eulerFluxYPrim k m εInt z 2 = z 0 * z 2 ^ 2 + idealGasPressure k m (z 0) (z 3) := by rfl
@[simp, grind =] theorem eulerFluxYPrim_three (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    eulerFluxYPrim k m εInt z 3 =
      (totalEnergyOfPrim εInt (z 0) (z 1) (z 2) (z 3) +
        idealGasPressure k m (z 0) (z 3)) * z 2 := by rfl

/-- Physical inviscid Euler flux $\mathbf{f}_x(\mathbf{u})$ in conservative variables. -/
def eulerFluxXCons (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := idealGasPressure k m (u 0) (tempOfEnergy (consSpecificInternalEnergy u))
  ![u 0 * consVelX u, u 0 * consVelX u ^ 2 + p, u 0 * consVelX u * consVelY u,
    (u 3 + p) * consVelX u]
theorem eulerFluxXCons_def (k m : ℝ) (tempOfEnergy : ℝ → ℝ) :
    eulerFluxXCons k m tempOfEnergy = fun u ↦
      let p := idealGasPressure k m (u 0) (tempOfEnergy (consSpecificInternalEnergy u))
      ![u 0 * consVelX u, u 0 * consVelX u ^ 2 + p, u 0 * consVelX u * consVelY u,
        (u 3 + p) * consVelX u] := by rfl
@[simp, grind =] theorem eulerFluxXCons_zero (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    eulerFluxXCons k m tempOfEnergy u 0 = u 0 * consVelX u := by rfl
@[simp, grind =] theorem eulerFluxXCons_one (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    eulerFluxXCons k m tempOfEnergy u 1 = u 0 * consVelX u ^ 2 +
      idealGasPressure k m (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) := by rfl
@[simp, grind =] theorem eulerFluxXCons_two (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    eulerFluxXCons k m tempOfEnergy u 2 = u 0 * consVelX u * consVelY u := by rfl
@[simp, grind =] theorem eulerFluxXCons_three (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    eulerFluxXCons k m tempOfEnergy u 3 =
      (u 3 + idealGasPressure k m (u 0) (tempOfEnergy (consSpecificInternalEnergy u))) *
        consVelX u := by rfl

/-- Physical inviscid Euler flux $\mathbf{f}_y(\mathbf{u})$ in conservative variables. -/
def eulerFluxYCons (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := idealGasPressure k m (u 0) (tempOfEnergy (consSpecificInternalEnergy u))
  ![u 0 * consVelY u, u 0 * consVelX u * consVelY u, u 0 * consVelY u ^ 2 + p,
    (u 3 + p) * consVelY u]
theorem eulerFluxYCons_def (k m : ℝ) (tempOfEnergy : ℝ → ℝ) :
    eulerFluxYCons k m tempOfEnergy = fun u ↦
      let p := idealGasPressure k m (u 0) (tempOfEnergy (consSpecificInternalEnergy u))
      ![u 0 * consVelY u, u 0 * consVelX u * consVelY u, u 0 * consVelY u ^ 2 + p,
        (u 3 + p) * consVelY u] := by rfl
@[simp, grind =] theorem eulerFluxYCons_zero (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    eulerFluxYCons k m tempOfEnergy u 0 = u 0 * consVelY u := by rfl
@[simp, grind =] theorem eulerFluxYCons_one (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    eulerFluxYCons k m tempOfEnergy u 1 = u 0 * consVelX u * consVelY u := by rfl
@[simp, grind =] theorem eulerFluxYCons_two (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    eulerFluxYCons k m tempOfEnergy u 2 = u 0 * consVelY u ^ 2 +
      idealGasPressure k m (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) := by rfl
@[simp, grind =] theorem eulerFluxYCons_three (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    eulerFluxYCons k m tempOfEnergy u 3 =
      (u 3 + idealGasPressure k m (u 0) (tempOfEnergy (consSpecificInternalEnergy u))) *
        consVelY u := by rfl

/-- Compatibility of `eulerFluxXCons` and `eulerFluxXPrim` under `primToCons`. -/
theorem eulerFluxXCons_primToCons (k m : ℝ) {εInt tempOfEnergy : ℝ → ℝ} {z : Fin 4 → ℝ}
    (hρ : z 0 ≠ 0) (hT : tempOfEnergy (εInt (z 3)) = z 3) :
    eulerFluxXCons k m tempOfEnergy (primToCons εInt z) = eulerFluxXPrim k m εInt z := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp only [eulerFluxXCons_zero, eulerFluxXPrim_zero, primToCons_zero,
      consVelX_primToCons εInt hρ]
  · simp only [eulerFluxXCons_one, eulerFluxXPrim_one, primToCons_zero,
      consVelX_primToCons εInt hρ, consSpecificInternalEnergy_primToCons εInt hρ, hT]
  · simp only [eulerFluxXCons_two, eulerFluxXPrim_two, primToCons_zero,
      consVelX_primToCons εInt hρ, consVelY_primToCons εInt hρ]
  · simp only [eulerFluxXCons_three, eulerFluxXPrim_three, primToCons_zero, primToCons_three,
      consVelX_primToCons εInt hρ, consSpecificInternalEnergy_primToCons εInt hρ, hT]

/-- Compatibility of `eulerFluxYCons` and `eulerFluxYPrim` under `primToCons`. -/
theorem eulerFluxYCons_primToCons (k m : ℝ) {εInt tempOfEnergy : ℝ → ℝ} {z : Fin 4 → ℝ}
    (hρ : z 0 ≠ 0) (hT : tempOfEnergy (εInt (z 3)) = z 3) :
    eulerFluxYCons k m tempOfEnergy (primToCons εInt z) = eulerFluxYPrim k m εInt z := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp only [eulerFluxYCons_zero, eulerFluxYPrim_zero, primToCons_zero,
      consVelY_primToCons εInt hρ]
  · simp only [eulerFluxYCons_one, eulerFluxYPrim_one, primToCons_zero,
      consVelX_primToCons εInt hρ, consVelY_primToCons εInt hρ]
  · simp only [eulerFluxYCons_two, eulerFluxYPrim_two, primToCons_zero,
      consVelY_primToCons εInt hρ, consSpecificInternalEnergy_primToCons εInt hρ, hT]
  · simp only [eulerFluxYCons_three, eulerFluxYPrim_three, primToCons_zero, primToCons_three,
      consVelY_primToCons εInt hρ, consSpecificInternalEnergy_primToCons εInt hρ, hT]

/-! ### 3. Entropy, Entropy Variables, Entropy Fluxes, and Flux Potentials -/

/-- Integral part of specific entropy $\eta(T) = \int_{T_{\mathrm{ref}}}^T (c_v(\tau) / \tau)\,
\mathrm{d}\tau$. -/
def entropyIntegral (cv : ℝ → ℝ) (Tref T : ℝ) : ℝ := ∫ τ in Tref..T, cv τ / τ
theorem entropyIntegral_def (cv : ℝ → ℝ) :
    entropyIntegral cv = fun Tref T ↦ ∫ τ in Tref..T, cv τ / τ := by rfl
@[simp, grind =] theorem entropyIntegral_apply (cv : ℝ → ℝ) (Tref T : ℝ) :
    entropyIntegral cv Tref T = ∫ τ in Tref..T, cv τ / τ := by rfl

/-- Physical specific entropy $s(\rho, T) = \eta(T) - (k / m) \ln \rho$. -/
def specificEntropy (k m : ℝ) (η : ℝ → ℝ) (ρ T : ℝ) : ℝ := η T - (k / m) * Real.log ρ
theorem specificEntropy_def (k m : ℝ) (η : ℝ → ℝ) :
    specificEntropy k m η = fun ρ T ↦ η T - (k / m) * Real.log ρ := by rfl
@[simp, grind =] theorem specificEntropy_apply (k m : ℝ) (η : ℝ → ℝ) (ρ T : ℝ) :
    specificEntropy k m η ρ T = η T - (k / m) * Real.log ρ := by rfl

/-- Mathematical volume entropy $\mathfrak{s}(\rho, T) = -\rho s(\rho, T)$. -/
def mathEntropy (k m : ℝ) (η : ℝ → ℝ) (ρ T : ℝ) : ℝ := -ρ * specificEntropy k m η ρ T
theorem mathEntropy_def (k m : ℝ) (η : ℝ → ℝ) :
    mathEntropy k m η = fun ρ T ↦ -ρ * specificEntropy k m η ρ T := by rfl
@[simp, grind =] theorem mathEntropy_apply (k m : ℝ) (η : ℝ → ℝ) (ρ T : ℝ) :
    mathEntropy k m η ρ T = -ρ * specificEntropy k m η ρ T := by rfl

/-- Shifted mathematical volume entropy $\tilde{\mathfrak{s}}(\rho, T) = \mathfrak{s}(\rho, T) -
(k / m)\rho$, whose gradient in conservative variables equals $\bm{\omega}$. -/
def shiftedMathEntropy (k m : ℝ) (η : ℝ → ℝ) (ρ T : ℝ) : ℝ :=
  mathEntropy k m η ρ T - (k / m) * ρ
theorem shiftedMathEntropy_def (k m : ℝ) (η : ℝ → ℝ) :
    shiftedMathEntropy k m η = fun ρ T ↦ mathEntropy k m η ρ T - (k / m) * ρ := by rfl
@[simp, grind =] theorem shiftedMathEntropy_apply (k m : ℝ) (η : ℝ → ℝ) (ρ T : ℝ) :
    shiftedMathEntropy k m η ρ T = mathEntropy k m η ρ T - (k / m) * ρ := by rfl

/-- Shifted mathematical volume entropy on primitive state vectors $\mathbf{z}$. -/
def shiftedMathEntropyPrim (k m : ℝ) (η : ℝ → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  shiftedMathEntropy k m η (z 0) (z 3)
theorem shiftedMathEntropyPrim_def (k m : ℝ) (η : ℝ → ℝ) :
    shiftedMathEntropyPrim k m η = fun z ↦ shiftedMathEntropy k m η (z 0) (z 3) := by rfl
@[simp, grind =] theorem shiftedMathEntropyPrim_apply (k m : ℝ) (η : ℝ → ℝ) (z : Fin 4 → ℝ) :
    shiftedMathEntropyPrim k m η z = shiftedMathEntropy k m η (z 0) (z 3) := by rfl

/-- Shifted mathematical volume entropy on conservative state vectors $\mathbf{u}$. -/
def shiftedMathEntropyCons (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  shiftedMathEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u))
theorem shiftedMathEntropyCons_def (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) :
    shiftedMathEntropyCons k m η tempOfEnergy = fun u ↦
      shiftedMathEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) := by rfl
@[simp, grind =] theorem shiftedMathEntropyCons_apply (k m : ℝ) (η tempOfEnergy : ℝ → ℝ)
    (u : Fin 4 → ℝ) :
    shiftedMathEntropyCons k m η tempOfEnergy u =
      shiftedMathEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) := by rfl

/-- Entropy variable vector $\bm{\omega}$ in primitive variables $\mathbf{z}$. -/
def entropyVarsPrim (k m : ℝ) (εInt η : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-specificEntropy k m η (z 0) (z 3) + (εInt (z 3) - (z 1 ^ 2 + z 2 ^ 2) / 2) / z 3,
    z 1 / z 3, z 2 / z 3, -1 / z 3]
theorem entropyVarsPrim_def (k m : ℝ) (εInt η : ℝ → ℝ) : entropyVarsPrim k m εInt η = fun z ↦
    ![-specificEntropy k m η (z 0) (z 3) + (εInt (z 3) - (z 1 ^ 2 + z 2 ^ 2) / 2) / z 3,
      z 1 / z 3, z 2 / z 3, -1 / z 3] := by rfl
@[simp, grind =] theorem entropyVarsPrim_zero (k m : ℝ) (εInt η : ℝ → ℝ) (z : Fin 4 → ℝ) :
    entropyVarsPrim k m εInt η z 0 =
      -specificEntropy k m η (z 0) (z 3) + (εInt (z 3) - (z 1 ^ 2 + z 2 ^ 2) / 2) / z 3 := by rfl
@[simp, grind =] theorem entropyVarsPrim_one (k m : ℝ) (εInt η : ℝ → ℝ) (z : Fin 4 → ℝ) :
    entropyVarsPrim k m εInt η z 1 = z 1 / z 3 := by rfl
@[simp, grind =] theorem entropyVarsPrim_two (k m : ℝ) (εInt η : ℝ → ℝ) (z : Fin 4 → ℝ) :
    entropyVarsPrim k m εInt η z 2 = z 2 / z 3 := by rfl
@[simp, grind =] theorem entropyVarsPrim_three (k m : ℝ) (εInt η : ℝ → ℝ) (z : Fin 4 → ℝ) :
    entropyVarsPrim k m εInt η z 3 = -1 / z 3 := by rfl

/-- Entropy variable vector $\bm{\omega}(\mathbf{u})$ in conservative variables. -/
def entropyVarsCons (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let eInt := consSpecificInternalEnergy u; let T := tempOfEnergy eInt
  ![-specificEntropy k m η (u 0) T + (eInt - (consVelX u ^ 2 + consVelY u ^ 2) / 2) / T,
    consVelX u / T, consVelY u / T, -1 / T]
theorem entropyVarsCons_def (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) :
    entropyVarsCons k m η tempOfEnergy = fun u ↦
      let eInt := consSpecificInternalEnergy u; let T := tempOfEnergy eInt
      ![-specificEntropy k m η (u 0) T + (eInt - (consVelX u ^ 2 + consVelY u ^ 2) / 2) / T,
        consVelX u / T, consVelY u / T, -1 / T] := by rfl
@[simp, grind =] theorem entropyVarsCons_zero (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    entropyVarsCons k m η tempOfEnergy u 0 =
      -specificEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) +
        (consSpecificInternalEnergy u - (consVelX u ^ 2 + consVelY u ^ 2) / 2) /
          tempOfEnergy (consSpecificInternalEnergy u) := by rfl
@[simp, grind =] theorem entropyVarsCons_one (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    entropyVarsCons k m η tempOfEnergy u 1 =
      consVelX u / tempOfEnergy (consSpecificInternalEnergy u) := by rfl
@[simp, grind =] theorem entropyVarsCons_two (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) :
    entropyVarsCons k m η tempOfEnergy u 2 =
      consVelY u / tempOfEnergy (consSpecificInternalEnergy u) := by rfl
@[simp, grind =] theorem entropyVarsCons_three (k m : ℝ) (η tempOfEnergy : ℝ → ℝ)
    (u : Fin 4 → ℝ) :
    entropyVarsCons k m η tempOfEnergy u 3 =
      -1 / tempOfEnergy (consSpecificInternalEnergy u) := by rfl

/-- Compatibility of `entropyVarsCons` and `entropyVarsPrim` under `primToCons`. -/
theorem entropyVarsCons_primToCons (k m : ℝ) (εInt η tempOfEnergy : ℝ → ℝ) {z : Fin 4 → ℝ}
    (hρ : z 0 ≠ 0) (hT : tempOfEnergy (εInt (z 3)) = z 3) :
    entropyVarsCons k m η tempOfEnergy (primToCons εInt z) = entropyVarsPrim k m εInt η z := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp only [entropyVarsCons_zero, entropyVarsPrim_zero, primToCons_zero,
      consVelX_primToCons εInt hρ, consVelY_primToCons εInt hρ,
      consSpecificInternalEnergy_primToCons εInt hρ, hT]
  · simp only [entropyVarsCons_one, entropyVarsPrim_one, consVelX_primToCons εInt hρ,
      consSpecificInternalEnergy_primToCons εInt hρ, hT]
  · simp only [entropyVarsCons_two, entropyVarsPrim_two, consVelY_primToCons εInt hρ,
      consSpecificInternalEnergy_primToCons εInt hρ, hT]
  · simp only [entropyVarsCons_three, entropyVarsPrim_three,
      consSpecificInternalEnergy_primToCons εInt hρ, hT]

/-- Compatibility of `entropyVarsPrim` and `entropyVarsCons` under `consToPrim`. -/
theorem entropyVarsPrim_consToPrim (k m : ℝ) (εInt η tempOfEnergy : ℝ → ℝ) {u : Fin 4 → ℝ}
    (hE : εInt (tempOfEnergy (consSpecificInternalEnergy u)) = consSpecificInternalEnergy u) :
    entropyVarsPrim k m εInt η (consToPrim tempOfEnergy u) =
      entropyVarsCons k m η tempOfEnergy u := by
  refine fin4_ext ?_ (by simp) (by simp) (by simp)
  simp only [entropyVarsPrim_zero, entropyVarsCons_zero, consToPrim_zero, consToPrim_one,
    consToPrim_two, consToPrim_three, hE]

/-- Shifted mathematical entropy flux $\tilde{\mathfrak{s}} v_x$ in primitive variables. -/
def shiftedEntropyFluxXPrim (k m : ℝ) (η : ℝ → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  shiftedMathEntropy k m η (z 0) (z 3) * z 1
theorem shiftedEntropyFluxXPrim_def (k m : ℝ) (η : ℝ → ℝ) :
    shiftedEntropyFluxXPrim k m η = fun z ↦ shiftedMathEntropy k m η (z 0) (z 3) * z 1 := by rfl
@[simp, grind =] theorem shiftedEntropyFluxXPrim_apply (k m : ℝ) (η : ℝ → ℝ) (z : Fin 4 → ℝ) :
    shiftedEntropyFluxXPrim k m η z = shiftedMathEntropy k m η (z 0) (z 3) * z 1 := by rfl

/-- Shifted mathematical entropy flux $\tilde{\mathfrak{s}} v_y$ in primitive variables. -/
def shiftedEntropyFluxYPrim (k m : ℝ) (η : ℝ → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  shiftedMathEntropy k m η (z 0) (z 3) * z 2
theorem shiftedEntropyFluxYPrim_def (k m : ℝ) (η : ℝ → ℝ) :
    shiftedEntropyFluxYPrim k m η = fun z ↦ shiftedMathEntropy k m η (z 0) (z 3) * z 2 := by rfl
@[simp, grind =] theorem shiftedEntropyFluxYPrim_apply (k m : ℝ) (η : ℝ → ℝ) (z : Fin 4 → ℝ) :
    shiftedEntropyFluxYPrim k m η z = shiftedMathEntropy k m η (z 0) (z 3) * z 2 := by rfl

/-- Shifted mathematical entropy flux $\tilde{\mathfrak{s}} v_x$ in conservative variables. -/
def shiftedEntropyFluxXCons (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  shiftedMathEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) * consVelX u
theorem shiftedEntropyFluxXCons_def (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) :
    shiftedEntropyFluxXCons k m η tempOfEnergy = fun u ↦
      shiftedMathEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) *
        consVelX u := by rfl
@[simp, grind =] theorem shiftedEntropyFluxXCons_apply (k m : ℝ) (η tempOfEnergy : ℝ → ℝ)
    (u : Fin 4 → ℝ) :
    shiftedEntropyFluxXCons k m η tempOfEnergy u =
      shiftedMathEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) *
        consVelX u := by rfl

/-- Shifted mathematical entropy flux $\tilde{\mathfrak{s}} v_y$ in conservative variables. -/
def shiftedEntropyFluxYCons (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  shiftedMathEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) * consVelY u
theorem shiftedEntropyFluxYCons_def (k m : ℝ) (η tempOfEnergy : ℝ → ℝ) :
    shiftedEntropyFluxYCons k m η tempOfEnergy = fun u ↦
      shiftedMathEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) *
        consVelY u := by rfl
@[simp, grind =] theorem shiftedEntropyFluxYCons_apply (k m : ℝ) (η tempOfEnergy : ℝ → ℝ)
    (u : Fin 4 → ℝ) :
    shiftedEntropyFluxYCons k m η tempOfEnergy u =
      shiftedMathEntropy k m η (u 0) (tempOfEnergy (consSpecificInternalEnergy u)) *
        consVelY u := by rfl

theorem shiftedEntropyFluxXCons_primToCons (k m : ℝ) {εInt η tempOfEnergy : ℝ → ℝ} {z : Fin 4 → ℝ}
    (hρ : z 0 ≠ 0) (hT : tempOfEnergy (εInt (z 3)) = z 3) :
    shiftedEntropyFluxXCons k m η tempOfEnergy (primToCons εInt z) =
      shiftedEntropyFluxXPrim k m η z := by
  simp only [shiftedEntropyFluxXCons_apply, shiftedEntropyFluxXPrim_apply, primToCons_zero,
    consSpecificInternalEnergy_primToCons εInt hρ, hT, consVelX_primToCons εInt hρ]

theorem shiftedEntropyFluxYCons_primToCons (k m : ℝ) {εInt η tempOfEnergy : ℝ → ℝ} {z : Fin 4 → ℝ}
    (hρ : z 0 ≠ 0) (hT : tempOfEnergy (εInt (z 3)) = z 3) :
    shiftedEntropyFluxYCons k m η tempOfEnergy (primToCons εInt z) =
      shiftedEntropyFluxYPrim k m η z := by
  simp only [shiftedEntropyFluxYCons_apply, shiftedEntropyFluxYPrim_apply, primToCons_zero,
    consSpecificInternalEnergy_primToCons εInt hρ, hT, consVelY_primToCons εInt hρ]

/-- Tadmor entropy flux potential $\psi_x = (k / m) \rho v_x$ in primitive variables. -/
def fluxPotentialXPrim (k m : ℝ) (z : Fin 4 → ℝ) : ℝ := (k / m) * z 0 * z 1
theorem fluxPotentialXPrim_def (k m : ℝ) :
    fluxPotentialXPrim k m = fun z ↦ (k / m) * z 0 * z 1 := by rfl
@[simp, grind =] theorem fluxPotentialXPrim_apply (k m : ℝ) (z : Fin 4 → ℝ) :
    fluxPotentialXPrim k m z = (k / m) * z 0 * z 1 := by rfl

/-- Tadmor entropy flux potential $\psi_y = (k / m) \rho v_y$ in primitive variables. -/
def fluxPotentialYPrim (k m : ℝ) (z : Fin 4 → ℝ) : ℝ := (k / m) * z 0 * z 2
theorem fluxPotentialYPrim_def (k m : ℝ) :
    fluxPotentialYPrim k m = fun z ↦ (k / m) * z 0 * z 2 := by rfl
@[simp, grind =] theorem fluxPotentialYPrim_apply (k m : ℝ) (z : Fin 4 → ℝ) :
    fluxPotentialYPrim k m z = (k / m) * z 0 * z 2 := by rfl

/-- Tadmor entropy flux potential $\psi_x = (k / m) m_x$ in conservative variables. -/
def fluxPotentialXCons (k m : ℝ) (u : Fin 4 → ℝ) : ℝ := (k / m) * u 1
theorem fluxPotentialXCons_def (k m : ℝ) :
    fluxPotentialXCons k m = fun u ↦ (k / m) * u 1 := by rfl
@[simp, grind =] theorem fluxPotentialXCons_apply (k m : ℝ) (u : Fin 4 → ℝ) :
    fluxPotentialXCons k m u = (k / m) * u 1 := by rfl

/-- Tadmor entropy flux potential $\psi_y = (k / m) m_y$ in conservative variables. -/
def fluxPotentialYCons (k m : ℝ) (u : Fin 4 → ℝ) : ℝ := (k / m) * u 2
theorem fluxPotentialYCons_def (k m : ℝ) :
    fluxPotentialYCons k m = fun u ↦ (k / m) * u 2 := by rfl
@[simp, grind =] theorem fluxPotentialYCons_apply (k m : ℝ) (u : Fin 4 → ℝ) :
    fluxPotentialYCons k m u = (k / m) * u 2 := by rfl

theorem fluxPotentialXCons_primToCons (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    fluxPotentialXCons k m (primToCons εInt z) = fluxPotentialXPrim k m z := by simp; ring

theorem fluxPotentialYCons_primToCons (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) :
    fluxPotentialYCons k m (primToCons εInt z) = fluxPotentialYPrim k m z := by simp; ring

/-! ### 4. Averaging Operators, Divided Differences, Numerical Fluxes, and Admissible Sets -/

/-- Scalar two-point jump $\llbracket a \rrbracket = a_+ - a_-$. -/
def jump (aL aR : ℝ) : ℝ := aR - aL
theorem jump_def : jump = fun aL aR ↦ aR - aL := by rfl
@[simp, grind =] theorem jump_apply (aL aR : ℝ) : jump aL aR = aR - aL := by rfl

/-- Vector two-point jump $\llbracket \mathbf{v} \rrbracket = \mathbf{v}_+ - \mathbf{v}_-$ on
$\mathbb{R}^4$. -/
def vecJump (vL vR : Fin 4 → ℝ) : Fin 4 → ℝ := vR - vL
theorem vecJump_def : vecJump = fun vL vR ↦ vR - vL := by rfl
@[simp, grind =] theorem vecJump_apply (vL vR : Fin 4 → ℝ) : vecJump vL vR = vR - vL := by rfl

/-- Two-point arithmetic mean $\{\!\{a\}\!\} = (a_- + a_+) / 2$. -/
def arithMean (aL aR : ℝ) : ℝ := (aL + aR) / 2
theorem arithMean_def : arithMean = fun aL aR ↦ (aL + aR) / 2 := by rfl
@[simp, grind =] theorem arithMean_apply (aL aR : ℝ) : arithMean aL aR = (aL + aR) / 2 := by rfl
theorem arithMean_self (a : ℝ) : arithMean a a = a := by simp
theorem arithMean_comm (aL aR : ℝ) : arithMean aL aR = arithMean aR aL := by simp [add_comm]

/-- Two-point geometric mean $\{\!\{a\}\!\}_{\mathrm{geo}} = \sqrt{a_- a_+}$. -/
def geomMean (aL aR : ℝ) : ℝ := Real.sqrt (aL * aR)
theorem geomMean_def : geomMean = fun aL aR ↦ Real.sqrt (aL * aR) := by rfl
@[simp, grind =] theorem geomMean_apply (aL aR : ℝ) :
    geomMean aL aR = Real.sqrt (aL * aR) := by rfl
theorem geomMean_comm (aL aR : ℝ) : geomMean aL aR = geomMean aR aL := by simp [mul_comm]
theorem geomMean_self {a : ℝ} (ha : 0 ≤ a) : geomMean a a = a := by
  rw [geomMean_apply, ← sq, Real.sqrt_sq ha]

/-- For nonnegative arguments, the squared geometric mean equals the product $a_- a_+$. -/
theorem geomMean_sq {aL aR : ℝ} (haL : 0 ≤ aL) (haR : 0 ≤ aR) :
    geomMean aL aR ^ 2 = aL * aR := Real.sq_sqrt (mul_nonneg haL haR)

/-- Two-point divided difference $(f(T_+) - f(T_-)) / (T_+ - T_-)$ with diagonal derivative
fallback $f'(T_-)$ when $T_+ = T_-$. -/
def dividedDiff (f df : ℝ → ℝ) (TL TR : ℝ) : ℝ :=
  if TR = TL then df TL else (f TR - f TL) / (TR - TL)
theorem dividedDiff_def (f df : ℝ → ℝ) :
    dividedDiff f df = fun TL TR ↦ if TR = TL then df TL else (f TR - f TL) / (TR - TL) := by rfl
theorem dividedDiff_apply (f df : ℝ → ℝ) (TL TR : ℝ) :
    dividedDiff f df TL TR = if TR = TL then df TL else (f TR - f TL) / (TR - TL) := by rfl
@[simp, grind =] theorem dividedDiff_self (f df : ℝ → ℝ) (T : ℝ) :
    dividedDiff f df T T = df T := by simp [dividedDiff_apply]
theorem dividedDiff_of_ne (f df : ℝ → ℝ) {TL TR : ℝ} (h : TR ≠ TL) :
    dividedDiff f df TL TR = (f TR - f TL) / (TR - TL) := by simp [dividedDiff_apply, h]

/-- Symmetry of `dividedDiff` across all pairs `(TL, TR)`. -/
theorem dividedDiff_comm (f df : ℝ → ℝ) (TL TR : ℝ) :
    dividedDiff f df TL TR = dividedDiff f df TR TL := by
  by_cases h : TR = TL
  · subst h; rfl
  · rw [dividedDiff_of_ne f df h, dividedDiff_of_ne f df (Ne.symm h),
      ← neg_sub (f TL) (f TR), ← neg_sub TL TR, neg_div_neg_eq]

/-- Exact jump recovery `dividedDiff f df TL TR * jump TL TR = jump (f TL) (f TR)`. -/
theorem dividedDiff_mul_jump (f df : ℝ → ℝ) (TL TR : ℝ) :
    dividedDiff f df TL TR * jump TL TR = jump (f TL) (f TR) := by
  by_cases h : TR = TL
  · subst h; simp
  · rw [dividedDiff_of_ne f df h, jump_apply, jump_apply, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

/-- Exact divided-difference slope $\llbracket \eta(T) \rrbracket / \llbracket T \rrbracket$ with
diagonal value $c_v(T) / T$. -/
def entropySlope (η cv : ℝ → ℝ) (TL TR : ℝ) : ℝ := dividedDiff η (fun T ↦ cv T / T) TL TR
theorem entropySlope_def (η cv : ℝ → ℝ) :
    entropySlope η cv = dividedDiff η (fun T ↦ cv T / T) := by rfl
@[simp, grind =] theorem entropySlope_apply (η cv : ℝ → ℝ) (TL TR : ℝ) :
    entropySlope η cv TL TR = dividedDiff η (fun T ↦ cv T / T) TL TR := by rfl

/-- Exact divided-difference slope $\llbracket \varepsilon_{\mathrm{int}}(T) \rrbracket /
\llbracket T \rrbracket$ with diagonal value $c_v(T)$. -/
def energySlope (εInt cv : ℝ → ℝ) (TL TR : ℝ) : ℝ := dividedDiff εInt cv TL TR
theorem energySlope_def (εInt cv : ℝ → ℝ) : energySlope εInt cv = dividedDiff εInt cv := by rfl
@[simp, grind =] theorem energySlope_apply (εInt cv : ℝ → ℝ) (TL TR : ℝ) :
    energySlope εInt cv TL TR = dividedDiff εInt cv TL TR := by rfl

/-- Consistent two-point ideal-gas pressure approximation
$(k / m) (\{\!\{\rho\}\!\} / \{\!\{1 / T\}\!\})$. -/
def pressureAvg (k m ρL ρR TL TR : ℝ) : ℝ :=
  (k / m) * (arithMean ρL ρR / arithMean (1 / TL) (1 / TR))
theorem pressureAvg_def : pressureAvg = fun k m ρL ρR TL TR ↦
    (k / m) * (arithMean ρL ρR / arithMean (1 / TL) (1 / TR)) := by rfl
@[simp, grind =] theorem pressureAvg_apply (k m ρL ρR TL TR : ℝ) :
    pressureAvg k m ρL ρR TL TR = (k / m) * (arithMean ρL ρR / arithMean (1 / TL) (1 / TR)) := by
  rfl

theorem pressureAvg_comm (k m ρL ρR TL TR : ℝ) :
    pressureAvg k m ρL ρR TL TR = pressureAvg k m ρR ρL TR TL := by
  simp only [pressureAvg_apply, arithMean_comm ρL ρR, arithMean_comm (1 / TL) (1 / TR)]

/-- On identical states with $T \ne 0$, `pressureAvg` reduces to `idealGasPressure`. -/
theorem pressureAvg_self (k m ρ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    pressureAvg k m ρ ρ T T = idealGasPressure k m ρ T := by
  rw [pressureAvg_apply, arithMean_self, arithMean_self, idealGasPressure_apply]
  field_simp [hT]

/-- Common two-point numerical energy flux formula given mass and momentum fluxes `fRho`, `fMx`,
`fMy`, left and right velocities and specific internal energies, temperatures `TL`, `TR`, and
slope values `s1`, `s2`. -/
def ecEnergyFlux (fRho fMx fMy vxL vxR vyL vyR eIntL eIntR TL TR s1 s2 : ℝ) : ℝ :=
  fRho * geomMean TL TR ^ 2 * (s1 - arithMean (1 / TL) (1 / TR) * s2) +
    fRho * (arithMean eIntL eIntR -
      (arithMean (vxL ^ 2) (vxR ^ 2) + arithMean (vyL ^ 2) (vyR ^ 2)) / 2) +
    arithMean vxL vxR * fMx + arithMean vyL vyR * fMy

theorem ecEnergyFlux_def :
    ecEnergyFlux = fun fRho fMx fMy vxL vxR vyL vyR eIntL eIntR TL TR s1 s2 ↦
      fRho * geomMean TL TR ^ 2 * (s1 - arithMean (1 / TL) (1 / TR) * s2) +
        fRho * (arithMean eIntL eIntR -
          (arithMean (vxL ^ 2) (vxR ^ 2) + arithMean (vyL ^ 2) (vyR ^ 2)) / 2) +
        arithMean vxL vxR * fMx + arithMean vyL vyR * fMy := by rfl

@[simp, grind =] theorem ecEnergyFlux_apply
    (fRho fMx fMy vxL vxR vyL vyR eIntL eIntR TL TR s1 s2 : ℝ) :
    ecEnergyFlux fRho fMx fMy vxL vxR vyL vyR eIntL eIntR TL TR s1 s2 =
      fRho * geomMean TL TR ^ 2 * (s1 - arithMean (1 / TL) (1 / TR) * s2) +
        fRho * (arithMean eIntL eIntR -
          (arithMean (vxL ^ 2) (vxR ^ 2) + arithMean (vyL ^ 2) (vyR ^ 2)) / 2) +
        arithMean vxL vxR * fMx + arithMean vyL vyR * fMy := by rfl

/-- Two-point numerical flux $\mathbf{F}^{\mathrm{num},x}$ in primitive variables parameterized by
slope approximations `q1` and `q2`. -/
def ecFluxXPrim (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ) (zL zR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let fRho := Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 1) (zR 1)
  let fMx := fRho * arithMean (zL 1) (zR 1) + pressureAvg k m (zL 0) (zR 0) (zL 3) (zR 3)
  let fMy := fRho * arithMean (zL 2) (zR 2)
  ![fRho, fMx, fMy, ecEnergyFlux fRho fMx fMy (zL 1) (zR 1) (zL 2) (zR 2)
    (εInt (zL 3)) (εInt (zR 3)) (zL 3) (zR 3) (q1 (zL 3) (zR 3)) (q2 (zL 3) (zR 3))]

theorem ecFluxXPrim_def (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ) :
    ecFluxXPrim k m εInt q1 q2 = fun zL zR ↦
      let fRho := Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 1) (zR 1)
      let fMx := fRho * arithMean (zL 1) (zR 1) + pressureAvg k m (zL 0) (zR 0) (zL 3) (zR 3)
      let fMy := fRho * arithMean (zL 2) (zR 2)
      ![fRho, fMx, fMy, ecEnergyFlux fRho fMx fMy (zL 1) (zR 1) (zL 2) (zR 2)
        (εInt (zL 3)) (εInt (zR 3)) (zL 3) (zR 3) (q1 (zL 3) (zR 3)) (q2 (zL 3) (zR 3))] := by rfl

@[simp, grind =] theorem ecFluxXPrim_zero (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : ecFluxXPrim k m εInt q1 q2 zL zR 0 =
      Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 1) (zR 1) := by rfl
@[simp, grind =] theorem ecFluxXPrim_one (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : ecFluxXPrim k m εInt q1 q2 zL zR 1 =
      Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 1) (zR 1) * arithMean (zL 1) (zR 1) +
        pressureAvg k m (zL 0) (zR 0) (zL 3) (zR 3) := by rfl
@[simp, grind =] theorem ecFluxXPrim_two (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : ecFluxXPrim k m εInt q1 q2 zL zR 2 =
      Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 1) (zR 1) * arithMean (zL 2) (zR 2) := by
  rfl
@[simp, grind =] theorem ecFluxXPrim_three (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : ecFluxXPrim k m εInt q1 q2 zL zR 3 =
      let fRho := Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 1) (zR 1)
      ecEnergyFlux fRho (fRho * arithMean (zL 1) (zR 1) +
        pressureAvg k m (zL 0) (zR 0) (zL 3) (zR 3)) (fRho * arithMean (zL 2) (zR 2))
        (zL 1) (zR 1) (zL 2) (zR 2) (εInt (zL 3)) (εInt (zR 3)) (zL 3) (zR 3)
        (q1 (zL 3) (zR 3)) (q2 (zL 3) (zR 3)) := by rfl

/-- Two-point numerical flux $\mathbf{F}^{\mathrm{num},y}$ in primitive variables parameterized by
slope approximations `q1` and `q2`. -/
def ecFluxYPrim (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ) (zL zR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let fRho := Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 2) (zR 2)
  let fMx := fRho * arithMean (zL 1) (zR 1)
  let fMy := fRho * arithMean (zL 2) (zR 2) + pressureAvg k m (zL 0) (zR 0) (zL 3) (zR 3)
  ![fRho, fMx, fMy, ecEnergyFlux fRho fMx fMy (zL 1) (zR 1) (zL 2) (zR 2)
    (εInt (zL 3)) (εInt (zR 3)) (zL 3) (zR 3) (q1 (zL 3) (zR 3)) (q2 (zL 3) (zR 3))]

theorem ecFluxYPrim_def (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ) :
    ecFluxYPrim k m εInt q1 q2 = fun zL zR ↦
      let fRho := Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 2) (zR 2)
      let fMx := fRho * arithMean (zL 1) (zR 1)
      let fMy := fRho * arithMean (zL 2) (zR 2) + pressureAvg k m (zL 0) (zR 0) (zL 3) (zR 3)
      ![fRho, fMx, fMy, ecEnergyFlux fRho fMx fMy (zL 1) (zR 1) (zL 2) (zR 2)
        (εInt (zL 3)) (εInt (zR 3)) (zL 3) (zR 3) (q1 (zL 3) (zR 3)) (q2 (zL 3) (zR 3))] := by rfl

@[simp, grind =] theorem ecFluxYPrim_zero (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : ecFluxYPrim k m εInt q1 q2 zL zR 0 =
      Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 2) (zR 2) := by rfl
@[simp, grind =] theorem ecFluxYPrim_one (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : ecFluxYPrim k m εInt q1 q2 zL zR 1 =
      Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 2) (zR 2) * arithMean (zL 1) (zR 1) := by
  rfl
@[simp, grind =] theorem ecFluxYPrim_two (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : ecFluxYPrim k m εInt q1 q2 zL zR 2 =
      Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 2) (zR 2) * arithMean (zL 2) (zR 2) +
        pressureAvg k m (zL 0) (zR 0) (zL 3) (zR 3) := by rfl
@[simp, grind =] theorem ecFluxYPrim_three (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : ecFluxYPrim k m εInt q1 q2 zL zR 3 =
      let fRho := Real.logarithmicMean (zL 0) (zR 0) * arithMean (zL 2) (zR 2)
      ecEnergyFlux fRho (fRho * arithMean (zL 1) (zR 1))
        (fRho * arithMean (zL 2) (zR 2) + pressureAvg k m (zL 0) (zR 0) (zL 3) (zR 3))
        (zL 1) (zR 1) (zL 2) (zR 2) (εInt (zL 3)) (εInt (zR 3)) (zL 3) (zR 3)
        (q1 (zL 3) (zR 3)) (q2 (zL 3) (zR 3)) := by rfl

/-- Two-point numerical flux $\mathbf{F}^{\mathrm{num},x}(\mathbf{u}_-, \mathbf{u}_+)$ in
conservative variables, computing $\varepsilon_{\mathrm{int},\pm}$ directly from $\mathbf{u}_\pm$.
-/
def ecFluxXCons (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let eIntL := consSpecificInternalEnergy uL; let TL := tempOfEnergy eIntL
  let eIntR := consSpecificInternalEnergy uR; let TR := tempOfEnergy eIntR
  let fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelX uL) (consVelX uR)
  let fMx := fRho * arithMean (consVelX uL) (consVelX uR) + pressureAvg k m (uL 0) (uR 0) TL TR
  let fMy := fRho * arithMean (consVelY uL) (consVelY uR)
  ![fRho, fMx, fMy, ecEnergyFlux fRho fMx fMy (consVelX uL) (consVelX uR)
    (consVelY uL) (consVelY uR) eIntL eIntR TL TR (q1 TL TR) (q2 TL TR)]

theorem ecFluxXCons_def (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ) :
    ecFluxXCons k m tempOfEnergy q1 q2 = fun uL uR ↦
      let eIntL := consSpecificInternalEnergy uL; let TL := tempOfEnergy eIntL
      let eIntR := consSpecificInternalEnergy uR; let TR := tempOfEnergy eIntR
      let fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelX uL) (consVelX uR)
      let fMx := fRho * arithMean (consVelX uL) (consVelX uR) +
        pressureAvg k m (uL 0) (uR 0) TL TR
      let fMy := fRho * arithMean (consVelY uL) (consVelY uR)
      ![fRho, fMx, fMy, ecEnergyFlux fRho fMx fMy (consVelX uL) (consVelX uR)
        (consVelY uL) (consVelY uR) eIntL eIntR TL TR (q1 TL TR) (q2 TL TR)] := by rfl

@[simp, grind =] theorem ecFluxXCons_zero (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : ecFluxXCons k m tempOfEnergy q1 q2 uL uR 0 =
      Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelX uL) (consVelX uR) := by rfl
@[simp, grind =] theorem ecFluxXCons_one (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : ecFluxXCons k m tempOfEnergy q1 q2 uL uR 1 =
      Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelX uL) (consVelX uR) *
          arithMean (consVelX uL) (consVelX uR) +
        pressureAvg k m (uL 0) (uR 0) (tempOfEnergy (consSpecificInternalEnergy uL))
          (tempOfEnergy (consSpecificInternalEnergy uR)) := by rfl
@[simp, grind =] theorem ecFluxXCons_two (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : ecFluxXCons k m tempOfEnergy q1 q2 uL uR 2 =
      Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelX uL) (consVelX uR) *
        arithMean (consVelY uL) (consVelY uR) := by rfl
@[simp, grind =] theorem ecFluxXCons_three (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : ecFluxXCons k m tempOfEnergy q1 q2 uL uR 3 =
      let eIntL := consSpecificInternalEnergy uL; let TL := tempOfEnergy eIntL
      let eIntR := consSpecificInternalEnergy uR; let TR := tempOfEnergy eIntR
      let fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelX uL) (consVelX uR)
      ecEnergyFlux fRho (fRho * arithMean (consVelX uL) (consVelX uR) +
        pressureAvg k m (uL 0) (uR 0) TL TR) (fRho * arithMean (consVelY uL) (consVelY uR))
        (consVelX uL) (consVelX uR) (consVelY uL) (consVelY uR) eIntL eIntR TL TR
        (q1 TL TR) (q2 TL TR) := by rfl

/-- Two-point numerical flux $\mathbf{F}^{\mathrm{num},y}(\mathbf{u}_-, \mathbf{u}_+)$ in
conservative variables. -/
def ecFluxYCons (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let eIntL := consSpecificInternalEnergy uL; let TL := tempOfEnergy eIntL
  let eIntR := consSpecificInternalEnergy uR; let TR := tempOfEnergy eIntR
  let fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelY uL) (consVelY uR)
  let fMx := fRho * arithMean (consVelX uL) (consVelX uR)
  let fMy := fRho * arithMean (consVelY uL) (consVelY uR) + pressureAvg k m (uL 0) (uR 0) TL TR
  ![fRho, fMx, fMy, ecEnergyFlux fRho fMx fMy (consVelX uL) (consVelX uR)
    (consVelY uL) (consVelY uR) eIntL eIntR TL TR (q1 TL TR) (q2 TL TR)]

theorem ecFluxYCons_def (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ) :
    ecFluxYCons k m tempOfEnergy q1 q2 = fun uL uR ↦
      let eIntL := consSpecificInternalEnergy uL; let TL := tempOfEnergy eIntL
      let eIntR := consSpecificInternalEnergy uR; let TR := tempOfEnergy eIntR
      let fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelY uL) (consVelY uR)
      let fMx := fRho * arithMean (consVelX uL) (consVelX uR)
      let fMy := fRho * arithMean (consVelY uL) (consVelY uR) +
        pressureAvg k m (uL 0) (uR 0) TL TR
      ![fRho, fMx, fMy, ecEnergyFlux fRho fMx fMy (consVelX uL) (consVelX uR)
        (consVelY uL) (consVelY uR) eIntL eIntR TL TR (q1 TL TR) (q2 TL TR)] := by rfl

@[simp, grind =] theorem ecFluxYCons_zero (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : ecFluxYCons k m tempOfEnergy q1 q2 uL uR 0 =
      Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelY uL) (consVelY uR) := by rfl
@[simp, grind =] theorem ecFluxYCons_one (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : ecFluxYCons k m tempOfEnergy q1 q2 uL uR 1 =
      Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelY uL) (consVelY uR) *
        arithMean (consVelX uL) (consVelX uR) := by rfl
@[simp, grind =] theorem ecFluxYCons_two (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : ecFluxYCons k m tempOfEnergy q1 q2 uL uR 2 =
      Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelY uL) (consVelY uR) *
          arithMean (consVelY uL) (consVelY uR) +
        pressureAvg k m (uL 0) (uR 0) (tempOfEnergy (consSpecificInternalEnergy uL))
          (tempOfEnergy (consSpecificInternalEnergy uR)) := by rfl
@[simp, grind =] theorem ecFluxYCons_three (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : ecFluxYCons k m tempOfEnergy q1 q2 uL uR 3 =
      let eIntL := consSpecificInternalEnergy uL; let TL := tempOfEnergy eIntL
      let eIntR := consSpecificInternalEnergy uR; let TR := tempOfEnergy eIntR
      let fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelY uL) (consVelY uR)
      ecEnergyFlux fRho (fRho * arithMean (consVelX uL) (consVelX uR))
        (fRho * arithMean (consVelY uL) (consVelY uR) + pressureAvg k m (uL 0) (uR 0) TL TR)
        (consVelX uL) (consVelX uR) (consVelY uL) (consVelY uR) eIntL eIntR TL TR
        (q1 TL TR) (q2 TL TR) := by rfl

/-- Compatibility of `ecFluxXPrim` and `ecFluxXCons` under `consToPrim`. -/
theorem ecFluxXPrim_consToPrim (k m : ℝ) {εInt tempOfEnergy : ℝ → ℝ} (q1 q2 : ℝ → ℝ → ℝ)
    {uL uR : Fin 4 → ℝ}
    (hEL : εInt (tempOfEnergy (consSpecificInternalEnergy uL)) = consSpecificInternalEnergy uL)
    (hER : εInt (tempOfEnergy (consSpecificInternalEnergy uR)) = consSpecificInternalEnergy uR) :
    ecFluxXPrim k m εInt q1 q2 (consToPrim tempOfEnergy uL) (consToPrim tempOfEnergy uR) =
      ecFluxXCons k m tempOfEnergy q1 q2 uL uR := by
  refine fin4_ext (by simp) (by simp) (by simp) ?_
  simp only [ecFluxXPrim_three, ecFluxXCons_three, consToPrim_zero, consToPrim_one,
    consToPrim_two, consToPrim_three, hEL, hER]

/-- Compatibility of `ecFluxYPrim` and `ecFluxYCons` under `consToPrim`. -/
theorem ecFluxYPrim_consToPrim (k m : ℝ) {εInt tempOfEnergy : ℝ → ℝ} (q1 q2 : ℝ → ℝ → ℝ)
    {uL uR : Fin 4 → ℝ}
    (hEL : εInt (tempOfEnergy (consSpecificInternalEnergy uL)) = consSpecificInternalEnergy uL)
    (hER : εInt (tempOfEnergy (consSpecificInternalEnergy uR)) = consSpecificInternalEnergy uR) :
    ecFluxYPrim k m εInt q1 q2 (consToPrim tempOfEnergy uL) (consToPrim tempOfEnergy uR) =
      ecFluxYCons k m tempOfEnergy q1 q2 uL uR := by
  refine fin4_ext (by simp) (by simp) (by simp) ?_
  simp only [ecFluxYPrim_three, ecFluxYCons_three, consToPrim_zero, consToPrim_one,
    consToPrim_two, consToPrim_three, hEL, hER]

/-- Compatibility of `ecFluxXCons` and `ecFluxXPrim` under `primToCons`. -/
theorem ecFluxXCons_primToCons (k m : ℝ) {εInt tempOfEnergy : ℝ → ℝ} (q1 q2 : ℝ → ℝ → ℝ)
    {zL zR : Fin 4 → ℝ} (hρL : zL 0 ≠ 0) (hρR : zR 0 ≠ 0)
    (hTL : tempOfEnergy (εInt (zL 3)) = zL 3) (hTR : tempOfEnergy (εInt (zR 3)) = zR 3) :
    ecFluxXCons k m tempOfEnergy q1 q2 (primToCons εInt zL) (primToCons εInt zR) =
      ecFluxXPrim k m εInt q1 q2 zL zR := by
  rw [← ecFluxXPrim_consToPrim k m q1 q2
      (by rw [consSpecificInternalEnergy_primToCons εInt hρL, hTL])
      (by rw [consSpecificInternalEnergy_primToCons εInt hρR, hTR]),
    consToPrim_primToCons hρL hTL, consToPrim_primToCons hρR hTR]

/-- Compatibility of `ecFluxYCons` and `ecFluxYPrim` under `primToCons`. -/
theorem ecFluxYCons_primToCons (k m : ℝ) {εInt tempOfEnergy : ℝ → ℝ} (q1 q2 : ℝ → ℝ → ℝ)
    {zL zR : Fin 4 → ℝ} (hρL : zL 0 ≠ 0) (hρR : zR 0 ≠ 0)
    (hTL : tempOfEnergy (εInt (zL 3)) = zL 3) (hTR : tempOfEnergy (εInt (zR 3)) = zR 3) :
    ecFluxYCons k m tempOfEnergy q1 q2 (primToCons εInt zL) (primToCons εInt zR) =
      ecFluxYPrim k m εInt q1 q2 zL zR := by
  rw [← ecFluxYPrim_consToPrim k m q1 q2
      (by rw [consSpecificInternalEnergy_primToCons εInt hρL, hTL])
      (by rw [consSpecificInternalEnergy_primToCons εInt hρR, hTR]),
    consToPrim_primToCons hρL hTL, consToPrim_primToCons hρR hTR]

/-- Exact entropy-conservative numerical flux in the $x$ direction in primitive variables. -/
def exactECFluxXPrim (k m : ℝ) (εInt η cv : ℝ → ℝ) (zL zR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ecFluxXPrim k m εInt (entropySlope η cv) (energySlope εInt cv) zL zR
theorem exactECFluxXPrim_def (k m : ℝ) (εInt η cv : ℝ → ℝ) : exactECFluxXPrim k m εInt η cv =
    ecFluxXPrim k m εInt (entropySlope η cv) (energySlope εInt cv) := by rfl
@[simp, grind =] theorem exactECFluxXPrim_apply (k m : ℝ) (εInt η cv : ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : exactECFluxXPrim k m εInt η cv zL zR =
      ecFluxXPrim k m εInt (entropySlope η cv) (energySlope εInt cv) zL zR := by rfl

/-- Exact entropy-conservative numerical flux in the $y$ direction in primitive variables. -/
def exactECFluxYPrim (k m : ℝ) (εInt η cv : ℝ → ℝ) (zL zR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ecFluxYPrim k m εInt (entropySlope η cv) (energySlope εInt cv) zL zR
theorem exactECFluxYPrim_def (k m : ℝ) (εInt η cv : ℝ → ℝ) : exactECFluxYPrim k m εInt η cv =
    ecFluxYPrim k m εInt (entropySlope η cv) (energySlope εInt cv) := by rfl
@[simp, grind =] theorem exactECFluxYPrim_apply (k m : ℝ) (εInt η cv : ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : exactECFluxYPrim k m εInt η cv zL zR =
      ecFluxYPrim k m εInt (entropySlope η cv) (energySlope εInt cv) zL zR := by rfl

/-- Exact entropy-conservative numerical flux in the $x$ direction in conservative variables. -/
def exactECFluxXCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ) (uL uR : Fin 4 → ℝ) :
    Fin 4 → ℝ := ecFluxXCons k m tempOfEnergy (entropySlope η cv) (energySlope εInt cv) uL uR
theorem exactECFluxXCons_def (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ) :
    exactECFluxXCons k m εInt η cv tempOfEnergy =
      ecFluxXCons k m tempOfEnergy (entropySlope η cv) (energySlope εInt cv) := by rfl
@[simp, grind =] theorem exactECFluxXCons_apply (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : exactECFluxXCons k m εInt η cv tempOfEnergy uL uR =
      ecFluxXCons k m tempOfEnergy (entropySlope η cv) (energySlope εInt cv) uL uR := by rfl

/-- Exact entropy-conservative numerical flux in the $y$ direction in conservative variables. -/
def exactECFluxYCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ) (uL uR : Fin 4 → ℝ) :
    Fin 4 → ℝ := ecFluxYCons k m tempOfEnergy (entropySlope η cv) (energySlope εInt cv) uL uR
theorem exactECFluxYCons_def (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ) :
    exactECFluxYCons k m εInt η cv tempOfEnergy =
      ecFluxYCons k m tempOfEnergy (entropySlope η cv) (energySlope εInt cv) := by rfl
@[simp, grind =] theorem exactECFluxYCons_apply (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : exactECFluxYCons k m εInt η cv tempOfEnergy uL uR =
      ecFluxYCons k m tempOfEnergy (entropySlope η cv) (energySlope εInt cv) uL uR := by rfl

/-- Physically admissible primitive state set $\{\mathbf{z} \in \mathbb{R}^4 \mid \rho > 0 \land
T > 0\}$. -/
def admissiblePrimSet : Set (Fin 4 → ℝ) := {z | 0 < z 0 ∧ 0 < z 3}
theorem admissiblePrimSet_def : admissiblePrimSet = {z | 0 < z 0 ∧ 0 < z 3} := by rfl
@[simp, grind =] theorem mem_admissiblePrimSet (z : Fin 4 → ℝ) :
    z ∈ admissiblePrimSet ↔ 0 < z 0 ∧ 0 < z 3 := by rfl

/-- Admissible conservative state set with $\rho > 0$ and $\varepsilon_{\mathrm{int}} \in
(e_{\min}, e_{\max})$. -/
def admissibleConsSet (eMin eMax : ℝ) : Set (Fin 4 → ℝ) :=
  {u | 0 < u 0 ∧ eMin < consSpecificInternalEnergy u ∧ consSpecificInternalEnergy u < eMax}
theorem admissibleConsSet_def (eMin eMax : ℝ) : admissibleConsSet eMin eMax =
    {u | 0 < u 0 ∧ eMin < consSpecificInternalEnergy u ∧
      consSpecificInternalEnergy u < eMax} := by rfl
@[simp, grind =] theorem mem_admissibleConsSet (eMin eMax : ℝ) (u : Fin 4 → ℝ) :
    u ∈ admissibleConsSet eMin eMax ↔ 0 < u 0 ∧
      eMin < consSpecificInternalEnergy u ∧ consSpecificInternalEnergy u < eMax := by rfl

/-- Admissible conservative state set with $\rho > 0$ and
$\varepsilon_{\mathrm{int}} > e_{\min}$. -/
def admissibleConsSetIoi (eMin : ℝ) : Set (Fin 4 → ℝ) :=
  {u | 0 < u 0 ∧ eMin < consSpecificInternalEnergy u}
theorem admissibleConsSetIoi_def (eMin : ℝ) : admissibleConsSetIoi eMin =
    {u | 0 < u 0 ∧ eMin < consSpecificInternalEnergy u} := by rfl
@[simp, grind =] theorem mem_admissibleConsSetIoi (eMin : ℝ) (u : Fin 4 → ℝ) :
    u ∈ admissibleConsSetIoi eMin ↔ 0 < u 0 ∧ eMin < consSpecificInternalEnergy u := by rfl

theorem admissibleConsSet_subset_admissibleConsSetIoi (eMin eMax : ℝ) :
    admissibleConsSet eMin eMax ⊆ admissibleConsSetIoi eMin := fun _ h ↦ ⟨h.1, h.2.1⟩

/-! ### 5. Uniform-Grid Piecewise-Linear Tabulation Carriers -/

/-- Uniform temperature grid node $T_i = T_{\min} + i \Delta T$. -/
def tempGridNode (Tmin ΔT : ℝ) (i : ℕ) : ℝ := Tmin + (i : ℝ) * ΔT
theorem tempGridNode_def (Tmin ΔT : ℝ) :
    tempGridNode Tmin ΔT = fun i : ℕ ↦ Tmin + (i : ℝ) * ΔT := by rfl
@[simp, grind =] theorem tempGridNode_apply (Tmin ΔT : ℝ) (i : ℕ) :
    tempGridNode Tmin ΔT i = Tmin + (i : ℝ) * ΔT := by rfl

/-- Uniform temperature cell index $N = \lfloor (T - T_{\min}) / \Delta T \rfloor_+$ clamped to
`ℕ` via `Nat.floor`. -/
def tempCellIndex (Tmin ΔT T : ℝ) : ℕ := ⌊(T - Tmin) / ΔT⌋₊
theorem tempCellIndex_def (Tmin ΔT : ℝ) :
    tempCellIndex Tmin ΔT = fun T ↦ ⌊(T - Tmin) / ΔT⌋₊ := by rfl
@[simp, grind =] theorem tempCellIndex_apply (Tmin ΔT T : ℝ) :
    tempCellIndex Tmin ΔT T = ⌊(T - Tmin) / ΔT⌋₊ := by rfl

/-- Piecewise-linear interpolant of `f : ℝ → ℝ` over the uniform temperature grid
$T_i = T_{\min} + i \Delta T$. -/
def uniformLinearInterp (f : ℝ → ℝ) (Tmin ΔT T : ℝ) : ℝ :=
  let N := tempCellIndex Tmin ΔT T
  let TN := tempGridNode Tmin ΔT N
  let TNext := tempGridNode Tmin ΔT (N + 1)
  f TN + (f TNext - f TN) * ((T - TN) / ΔT)

theorem uniformLinearInterp_def (f : ℝ → ℝ) (Tmin ΔT : ℝ) :
    uniformLinearInterp f Tmin ΔT = fun T ↦
      let N := tempCellIndex Tmin ΔT T
      let TN := tempGridNode Tmin ΔT N
      let TNext := tempGridNode Tmin ΔT (N + 1)
      f TN + (f TNext - f TN) * ((T - TN) / ΔT) := by rfl

@[simp, grind =] theorem uniformLinearInterp_apply (f : ℝ → ℝ) (Tmin ΔT T : ℝ) :
    uniformLinearInterp f Tmin ΔT T =
      let N := tempCellIndex Tmin ΔT T
      let TN := tempGridNode Tmin ΔT N
      let TNext := tempGridNode Tmin ΔT (N + 1)
      f TN + (f TNext - f TN) * ((T - TN) / ΔT) := by rfl

/-- Exact integral $\eta_i = \int_{T_i}^{T_i + \Delta T} (c_{v,\mathrm{lin}}(\tau) / \tau)\,
\mathrm{d}\tau$ over a single uniform temperature cell $[T_i, T_i + \Delta T]$. -/
def tabulatedEntropyCell (cv0 cv1 Ti ΔT : ℝ) : ℝ :=
  (cv0 - (cv1 - cv0) * Ti / ΔT) * Real.log ((Ti + ΔT) / Ti) + (cv1 - cv0)

theorem tabulatedEntropyCell_def :
    tabulatedEntropyCell = fun cv0 cv1 Ti ΔT ↦
      (cv0 - (cv1 - cv0) * Ti / ΔT) * Real.log ((Ti + ΔT) / Ti) + (cv1 - cv0) := by rfl

@[simp, grind =] theorem tabulatedEntropyCell_apply (cv0 cv1 Ti ΔT : ℝ) :
    tabulatedEntropyCell cv0 cv1 Ti ΔT =
      (cv0 - (cv1 - cv0) * Ti / ΔT) * Real.log ((Ti + ΔT) / Ti) + (cv1 - cv0) := by rfl

/-- Exact closed-form integral $\eta(T) = \int_{T_{\min}}^T (c_{v,\mathrm{lin}}(\tau) / \tau)\,
\mathrm{d}\tau$ of the uniform piecewise-linear interpolant of $c_v$ from $T_{\min}$ to $T$,
using the cell slope $(c_{v,N+1} - c_{v,N}) / \Delta T$ on the partial cell $[T_N, T]$. -/
def tabulatedEntropy (cv : ℝ → ℝ) (Tmin ΔT T : ℝ) : ℝ :=
  let N := tempCellIndex Tmin ΔT T
  let TN := tempGridNode Tmin ΔT N
  let cvN := cv TN
  let cvNext := cv (tempGridNode Tmin ΔT (N + 1))
  let cvT := uniformLinearInterp cv Tmin ΔT T
  (∑ i ∈ Finset.range N,
      tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
        (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT) +
    (cvN - (cvNext - cvN) * TN / ΔT) * Real.log (T / TN) + (cvT - cvN)

theorem tabulatedEntropy_def (cv : ℝ → ℝ) (Tmin ΔT : ℝ) :
    tabulatedEntropy cv Tmin ΔT = fun T ↦
      let N := tempCellIndex Tmin ΔT T
      let TN := tempGridNode Tmin ΔT N
      let cvN := cv TN
      let cvNext := cv (tempGridNode Tmin ΔT (N + 1))
      let cvT := uniformLinearInterp cv Tmin ΔT T
      (∑ i ∈ Finset.range N,
          tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
            (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT) +
        (cvN - (cvNext - cvN) * TN / ΔT) * Real.log (T / TN) + (cvT - cvN) := by rfl

@[simp, grind =] theorem tabulatedEntropy_apply (cv : ℝ → ℝ) (Tmin ΔT T : ℝ) :
    tabulatedEntropy cv Tmin ΔT T =
      let N := tempCellIndex Tmin ΔT T
      let TN := tempGridNode Tmin ΔT N
      let cvN := cv TN
      let cvNext := cv (tempGridNode Tmin ΔT (N + 1))
      let cvT := uniformLinearInterp cv Tmin ΔT T
      (∑ i ∈ Finset.range N,
          tabulatedEntropyCell (cv (tempGridNode Tmin ΔT i))
            (cv (tempGridNode Tmin ΔT (i + 1))) (tempGridNode Tmin ΔT i) ΔT) +
        (cvN - (cvNext - cvN) * TN / ΔT) * Real.log (T / TN) + (cvT - cvN) := by rfl

end

end Papers.arxiv_2403_16882

end
