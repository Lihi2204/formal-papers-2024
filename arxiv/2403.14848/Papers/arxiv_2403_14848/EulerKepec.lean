module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, "Learning WENO
   for Entropy Stable Schemes to Solve Conservation Laws", arXiv:2403.14848,
   https://arxiv.org/abs/2403.14848, DOI: https://doi.org/10.1137/24m1697566. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.Entropy
public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressible Euler Entropy Variables, KEPEC Flux, and Wave-Speed Dissipation

Formalization under standard Lean axioms of the compressible Euler thermodynamic entropy
structure, Chandrashekar's kinetic-energy-preserving and entropy-conservative (KEPEC) two-point
flux, and the Roe and Rusanov wave-speed dissipation operators used in deep sign-preserving WENO
TeCNO schemes:

1. **Multi-dimensional Euler thermodynamics and $\beta = \rho/(2p)$**: connects
   $s = \ln p - \gamma\ln\rho$ (`eulerSpecificEntropy`), $\eta = -\rho s/(\gamma-1)$,
   $E = \rho\|\mathbf{u}\|^2/2 + p/(\gamma-1)$, and `eulerBeta`/`eulerBetaOfCons` to
   `thermoEntropy`, `tadmorEntropy`, and `tadmorEntropyVar` in dimension $d$ and at $\gamma = 7/5$.
2. **Stationary-air counterexample and repaired Fréchet derivative**: evaluates
   $v_1^{\mathrm{inline}} = -\beta\|\mathbf{u}\|^2 - (\gamma-s)/(\gamma-1)$
   (`compiledEulerEntropyVar1`) at $\mathbf{U} = (1, \mathbf{0}, 5/2)$ (`stationaryAirCons`),
   proves $-7/2 \ne +7/2$ and `¬ HasFDerivAt` for general $d$, $d = 1$, and $d = 3$, and proves the
   repaired Fréchet derivative and entropy-flux compatibility theorems in $\beta$-parametrization.
3. **One-dimensional conservative system on $\mathrm{Fin}\,3 \to \mathbb{R}$ and wave speeds**:
   specializes `consToFin` at $d = 1$, proves $\Psi(\bm{u}) = u_1 = \rho\mathrm{u}$, and proves
   positive semidefiniteness of $\mathbf{R}\mathbf{\Lambda}\mathbf{R}^\top$ together with
   componentwise and quadratic-form dominance of Rusanov over Roe wave speeds.
4. **Chandrashekar's 1D KEPEC flux and Tadmor entropy conservation**: proves
   $(\ln b - \ln a)\,\hat{x}(a,b) = b - a$, defines `kepecFlux1D`, and proves consistency, symmetry,
   Jameson kinetic-energy preservation identities, exact Tadmor entropy conservation, entropy
   stability under positive semidefinite dissipation, and a Modified Sod shock-tube witness.

## Main declarations

- `Papers.«arxiv-2403.14848».airGamma`, `Papers.«arxiv-2403.14848».eulerSpecificEntropy`,
  `Papers.«arxiv-2403.14848».eulerBeta`, `Papers.«arxiv-2403.14848».eulerBetaOfCons`,
  `Papers.«arxiv-2403.14848».totalEnergy_eq_kinetic_add_pressure_div`,
  `Papers.«arxiv-2403.14848».tadmorEntropyVar_eq_beta`
- `Papers.«arxiv-2403.14848».compiledEulerEntropyVar1`,
  `Papers.«arxiv-2403.14848».stationaryAirCons`,
  `Papers.«arxiv-2403.14848».not_hasFDerivAt_tadmorEntropy_compiledEulerEntropyVar1`,
  `Papers.«arxiv-2403.14848».hasFDerivAt_tadmorEntropy_beta`,
  `Papers.«arxiv-2403.14848».hasFDerivAt_tadmorEntropyFlux_beta`
- `Papers.«arxiv-2403.14848».euler1DAdmissibleSet`, `Papers.«arxiv-2403.14848».euler1DFlux`,
  `Papers.«arxiv-2403.14848».euler1DEntropyVar`, `Papers.«arxiv-2403.14848».eulerSoundSpeed`,
  `Papers.«arxiv-2403.14848».euler1DRoeWaveSpeeds`,
  `Papers.«arxiv-2403.14848».euler1DRusanovWaveSpeeds`,
  `Papers.«arxiv-2403.14848».posSemidef_scaledEigenDissipation`,
  `Papers.«arxiv-2403.14848».euler1DRoeWaveSpeeds_le_rusanov`
- `Papers.«arxiv-2403.14848».sub_log_mul_logarithmicMean`,
  `Papers.«arxiv-2403.14848».kepecFlux1D`, `Papers.«arxiv-2403.14848».isConsistentFlux_kepecFlux1D`,
  `Papers.«arxiv-2403.14848».isSymmetricFlux_kepecFlux1D`,
  `Papers.«arxiv-2403.14848».kepecFlux1D_jameson_kinetic_energy_balance`,
  `Papers.«arxiv-2403.14848».isEntropyConservativeFlux_kepecFlux1D`,
  `Papers.«arxiv-2403.14848».modSod_tadmor_jump_witness`

## Source correspondence

- `manuscript.tex`, Section 5.3 (`\label{sec:euler}`, lines 575–600): multi-dimensional Euler
  equations, $E = \rho|\mathbf{u}|^2/2 + p/(\gamma-1)$, $\gamma = 1.4$, $s = \ln p - \gamma\ln\rho$,
  $(\eta, \bm{q}) = (-\rho s/(\gamma-1), \eta\mathbf{u}^\top)$, $\beta = \rho/(2p)$, and
  $\bm{v} = \nabla_{\bm{u}}\eta$.
- `manuscript.tex`, Section 5.3 (lines 601–610): Chandrashekar's 1D KEPEC flux.
- `manuscript.tex`, Section 2 (lines 74–113) and Section 5.3 (lines 611–620, 771): flux potential
  $\Psi(\bm{u})$, sound speed $a = \sqrt{\gamma p/\rho}$, Roe and Rusanov wave-speed matrices.
- `manuscript.tex`, Section 5.3 (line 626): 1D Modified Sod initial states.

## Formalization notes

- In `manuscript.tex` (`arXiv:2403.14848`, Section 5.3, line 595), the inline expression for
  $\bm{v} = \nabla_{\bm{u}}\eta$ writes the first component as
  $-\beta|\mathbf{u}|^2 - (\gamma - s)/(\gamma - 1)$ instead of
  $+(\gamma - s)/(\gamma - 1) - \beta|\mathbf{u}|^2$. At $\mathbf{U} = (1, \mathbf{0}, 5/2)$ with
  $\gamma = 7/5$ ($\rho = 1$, $\mathbf{u} = \mathbf{0}$, $p = 1$, $s = 0$),
  $\partial\eta/\partial\rho = +7/2$ whereas the inline formula gives $-7/2$
  (`not_hasFDerivAt_tadmorEntropy_compiledEulerEntropyVar1`).
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace Papers.arxiv_2403_14848

open CompressibleEuler NumericalAnalysis.SummationByParts

/-! ### 1. Multi-Dimensional Euler Thermodynamics and Inverse-Temperature Parameter -/

/-- Diatomic ideal-gas ratio of specific heats $\gamma = 7 / 5 = 1.4$ for air. -/
def airGamma : ℝ := 7 / 5
theorem airGamma_def : airGamma = 7 / 5 := rfl
@[simp, grind =] theorem airGamma_eq : airGamma = 7 / 5 := rfl

/-- The diatomic air specific-heat ratio exceeds $1$. -/
theorem airGamma_gt_one : 1 < airGamma := by rw [airGamma_def]; norm_num
/-- Positivity of `airGamma`. -/
theorem airGamma_pos : 0 < airGamma := by linarith [airGamma_gt_one]

/-- Specific thermodynamic entropy $s(\gamma, \rho, p) = \ln p - \gamma \ln \rho$ at unit reference
density and pressure. -/
def eulerSpecificEntropy (γ ρ p : ℝ) : ℝ := Real.log p - γ * Real.log ρ
theorem eulerSpecificEntropy_def :
    eulerSpecificEntropy = fun γ ρ p ↦ Real.log p - γ * Real.log ρ := rfl
@[simp, grind =] theorem eulerSpecificEntropy_apply (γ ρ p : ℝ) :
    eulerSpecificEntropy γ ρ p = Real.log p - γ * Real.log ρ := rfl

/-- Exact agreement between `eulerSpecificEntropy` and `thermoEntropy` at unit reference state. -/
theorem eulerSpecificEntropy_eq_thermoEntropy (γ ρ p : ℝ) :
    eulerSpecificEntropy γ ρ p = thermoEntropy γ 1 1 ρ p := by
  rw [eulerSpecificEntropy_apply, thermoEntropy_def, div_one, div_one]

/-- Volumetric mathematical entropy $\eta = -\rho s / (\gamma - 1)$ via `eulerSpecificEntropy`. -/
theorem tadmorEntropy_unit_eq_specificEntropy {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    tadmorEntropy γ 1 1 U =
      -U.1 * eulerSpecificEntropy γ U.1 (eulerPressureOfCons γ U) / (γ - 1) := by
  rw [tadmorEntropy_def, eulerSpecificEntropy_eq_thermoEntropy]

/-- Strict convexity of the unit-reference volumetric mathematical entropy $\eta(\mathbf{U})$ on the
admissible conservative state space in arbitrary spatial dimension $d$ for $\gamma > 1$. -/
theorem strictConvexOn_eulerEntropy_unit {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ (eulerAdmissibleSet d) (tadmorEntropy γ 1 1) :=
  strictConvexOn_tadmorEntropy hγ zero_lt_one zero_lt_one

/-- Total energy per unit volume decomposes as
$E = \rho \|\mathbf{u}\|^2 / 2 + p / (\gamma - 1)$ on `eulerAdmissibleSet d` for $\gamma > 1$. -/
theorem totalEnergy_eq_kinetic_add_pressure_div {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    U.2.2 = U.1 * ‖velocityOfCons U‖ ^ 2 / 2 + eulerPressureOfCons γ U / (γ - 1) := by
  have hρ : U.1 ≠ 0 := (mem_eulerAdmissibleSet_iff.mp hU).1.ne'
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hint : internalEnergyOfCons U = eulerPressureOfCons γ U / (γ - 1) := by
    rw [eulerPressureOfCons_eq_mul_internalEnergyOfCons γ U, mul_div_cancel_left₀ _ hγ1]
  rw [totalEnergy_eq_internal_add_kinetic U, hint,
    kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ]; ring

/-- Inverse-temperature thermodynamic parameter $\beta(\rho, p) = \rho / (2p)$. -/
def eulerBeta (ρ p : ℝ) : ℝ := ρ / (2 * p)
theorem eulerBeta_def : eulerBeta = fun ρ p ↦ ρ / (2 * p) := rfl
@[simp, grind =] theorem eulerBeta_apply (ρ p : ℝ) : eulerBeta ρ p = ρ / (2 * p) := rfl

/-- Positivity of `eulerBeta` for positive density and positive pressure. -/
theorem eulerBeta_pos {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) : 0 < eulerBeta ρ p := by
  rw [eulerBeta_apply]; positivity

private lemma two_mul_eulerBeta (ρ p : ℝ) : 2 * eulerBeta ρ p = ρ / p := by
  rw [eulerBeta_apply]
  calc 2 * (ρ / (2 * p)) = (2 * 2⁻¹) * (ρ * p⁻¹) := by simp only [div_eq_mul_inv, mul_inv]; ring
    _ = ρ / p := by rw [show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_mul, ← div_eq_mul_inv]

/-- Pressure recovery $p = \rho / (2\beta)$ from nonzero density and nonzero pressure. -/
theorem pressure_eq_div_two_mul_eulerBeta {ρ p : ℝ} (hρ : ρ ≠ 0) (hp : p ≠ 0) :
    ρ / (2 * eulerBeta ρ p) = p := by rw [eulerBeta_apply]; field_simp [hρ, hp]

/-- Specific entropy $s = -(\gamma - 1)\ln\rho - \ln 2 - \ln\beta$ in terms of $\rho, \beta > 0$. -/
theorem eulerSpecificEntropy_eq_log_rho_beta {γ ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) :
    eulerSpecificEntropy γ ρ p = -(γ - 1) * Real.log ρ - Real.log 2 - Real.log (eulerBeta ρ p) := by
  have h2p : 0 < 2 * p := by positivity
  rw [eulerSpecificEntropy_apply, eulerBeta_apply, Real.log_div hρ.ne' h2p.ne',
    Real.log_mul two_ne_zero hp.ne']; ring

/-- Inverse-temperature parameter $\beta(\mathbf{U}) = \rho / (2p(\mathbf{U}))$ on conservative
states $\mathbf{U} = (\rho, \mathbf{m}, E)$. -/
def eulerBetaOfCons {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  eulerBeta U.1 (eulerPressureOfCons γ U)
theorem eulerBetaOfCons_def {d : ℕ} (γ : ℝ) :
    eulerBetaOfCons (d := d) γ = fun U ↦ eulerBeta U.1 (eulerPressureOfCons γ U) := rfl
@[simp, grind =] theorem eulerBetaOfCons_apply {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerBetaOfCons γ U = eulerBeta U.1 (eulerPressureOfCons γ U) := rfl

/-- Positivity of `eulerBetaOfCons` on `eulerAdmissibleSet d` for $\gamma > 1$. -/
theorem eulerBetaOfCons_pos {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    0 < eulerBetaOfCons γ U :=
  eulerBeta_pos (mem_eulerAdmissibleSet_iff.mp hU).1 (eulerPressureOfCons_pos hγ hU)

/-- Density component $v_1 = (\gamma - s)/(\gamma - 1) - \beta\|\mathbf{u}\|^2$ of
`tadmorEntropyVar`. -/
theorem tadmorEntropyVar_fst_eq_beta {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (tadmorEntropyVar γ 1 1 U).1 =
      (γ - thermoEntropy γ 1 1 U.1 (eulerPressureOfCons γ U)) / (γ - 1) -
        eulerBetaOfCons γ U * ‖velocityOfCons U‖ ^ 2 := by
  rw [tadmorEntropyVar_fst, eulerBetaOfCons_apply, eulerBeta_apply]; ring

/-- Momentum component $\mathbf{v}_{\mathbf{m}} = 2\beta\,\mathbf{u}$ of `tadmorEntropyVar`. -/
theorem tadmorEntropyVar_momentum_eq_beta {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (tadmorEntropyVar γ 1 1 U).2.1 = (2 * eulerBetaOfCons γ U) • velocityOfCons U := by
  rw [tadmorEntropyVar_momentum, eulerBetaOfCons_apply, two_mul_eulerBeta]

/-- Energy component $v_E = -2\beta$ of `tadmorEntropyVar`. -/
theorem tadmorEntropyVar_energy_eq_beta {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (tadmorEntropyVar γ 1 1 U).2.2 = -(2 * eulerBetaOfCons γ U) := by
  rw [tadmorEntropyVar_energy, eulerBetaOfCons_apply, two_mul_eulerBeta]

/-- Full $\beta$-representation of the multi-dimensional entropy variable vector:
$\bm{v}(\mathbf{U}) = \bigl((\gamma - s)/(\gamma - 1) - \beta\|\mathbf{u}\|^2,\;
2\beta\,\mathbf{u},\; -2\beta\bigr)$. -/
theorem tadmorEntropyVar_eq_beta {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    tadmorEntropyVar γ 1 1 U =
      ((γ - thermoEntropy γ 1 1 U.1 (eulerPressureOfCons γ U)) / (γ - 1) -
          eulerBetaOfCons γ U * ‖velocityOfCons U‖ ^ 2,
        (2 * eulerBetaOfCons γ U) • velocityOfCons U, -(2 * eulerBetaOfCons γ U)) :=
  Prod.ext (tadmorEntropyVar_fst_eq_beta γ U)
    (Prod.ext (tadmorEntropyVar_momentum_eq_beta γ U) (tadmorEntropyVar_energy_eq_beta γ U))

/-! ### 2. Stationary-Air Counterexample and Repaired Fréchet Compatibility -/

/-- Inline expression $-\beta\|\mathbf{u}\|^2 - (\gamma - s)/(\gamma - 1)$ for the first component
of the entropy variable vector, carrying a minus sign before $(\gamma - s)/(\gamma - 1)$. -/
def compiledEulerEntropyVar1 {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  -eulerBetaOfCons γ U * ‖velocityOfCons U‖ ^ 2 -
    (γ - thermoEntropy γ 1 1 U.1 (eulerPressureOfCons γ U)) / (γ - 1)
theorem compiledEulerEntropyVar1_def {d : ℕ} (γ : ℝ) :
    compiledEulerEntropyVar1 (d := d) γ = fun U ↦ -eulerBetaOfCons γ U * ‖velocityOfCons U‖ ^ 2 -
      (γ - thermoEntropy γ 1 1 U.1 (eulerPressureOfCons γ U)) / (γ - 1) := rfl
@[simp, grind =] theorem compiledEulerEntropyVar1_apply {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    compiledEulerEntropyVar1 γ U = -eulerBetaOfCons γ U * ‖velocityOfCons U‖ ^ 2 -
      (γ - thermoEntropy γ 1 1 U.1 (eulerPressureOfCons γ U)) / (γ - 1) := rfl

/-- Stationary diatomic air conservative state $\mathbf{U}_{\mathrm{air}} = (1, \mathbf{0}, 5/2)$
in $d$ spatial dimensions ($\rho = 1$, $\mathbf{u} = \mathbf{0}$, $p = 1$ at $\gamma = 7/5$). -/
def stationaryAirCons (d : ℕ) : ℝ × EuclideanSpace ℝ (Fin d) × ℝ := (1, 0, 5 / 2)
theorem stationaryAirCons_def (d : ℕ) :
    stationaryAirCons d = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)), (5 / 2 : ℝ)) := rfl
@[simp, grind =] theorem stationaryAirCons_fst (d : ℕ) : (stationaryAirCons d).1 = 1 := rfl
@[simp, grind =] theorem stationaryAirCons_momentum (d : ℕ) :
    (stationaryAirCons d).2.1 = (0 : EuclideanSpace ℝ (Fin d)) := rfl
@[simp, grind =] theorem stationaryAirCons_energy (d : ℕ) : (stationaryAirCons d).2.2 = 5 / 2 := rfl

/-- The stationary air state belongs to `eulerAdmissibleSet d` in every spatial dimension $d$. -/
theorem stationaryAirCons_mem_admissible (d : ℕ) : stationaryAirCons d ∈ eulerAdmissibleSet d := by
  rw [mem_eulerAdmissibleSet_iff, stationaryAirCons_fst, stationaryAirCons_momentum,
    stationaryAirCons_energy, norm_zero]; norm_num

/-- At $\gamma = 7/5$, `stationaryAirCons d` has unit polytropic pressure $p = 1$. -/
theorem eulerPressureOfCons_stationaryAirCons (d : ℕ) :
    eulerPressureOfCons airGamma (stationaryAirCons d) = 1 := by
  rw [eulerPressureOfCons_def, airGamma_def, stationaryAirCons_fst, stationaryAirCons_momentum,
    stationaryAirCons_energy, norm_zero]; norm_num

private lemma thermoEntropy_stationaryAirCons (d : ℕ) :
    thermoEntropy airGamma 1 1 (stationaryAirCons d).1
      (eulerPressureOfCons airGamma (stationaryAirCons d)) = 0 := by
  rw [stationaryAirCons_fst, eulerPressureOfCons_stationaryAirCons,
    thermoEntropy_self one_ne_zero one_ne_zero]

/-- True first component of $\nabla_{\mathbf{U}}\eta$ at `stationaryAirCons d` equals $+7/2$. -/
theorem tadmorEntropyVar_fst_stationaryAirCons (d : ℕ) :
    (tadmorEntropyVar airGamma 1 1 (stationaryAirCons d)).1 = 7 / 2 := by
  rw [tadmorEntropyVar_fst, thermoEntropy_stationaryAirCons, eulerPressureOfCons_stationaryAirCons,
    stationaryAirCons_def, velocityOfCons_zero_momentum, norm_zero, airGamma_def]; norm_num

/-- Directional Fréchet derivative of $\eta(\mathbf{U})$ along $(1, \mathbf{0}, 0)$ at
`stationaryAirCons d` equals $+7/2$. -/
theorem fderiv_tadmorEntropy_stationaryAirCons_density_dir (d : ℕ) :
    fderiv ℝ (tadmorEntropy airGamma 1 1) (stationaryAirCons d)
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) = 7 / 2 := by
  rw [fderiv_tadmorEntropy airGamma_gt_one zero_lt_one zero_lt_one
      (stationaryAirCons_mem_admissible d),
    consInnerCLM_apply, consInner_mk, tadmorEntropyVar_fst_stationaryAirCons, inner_zero_right]
  ring

/-- In contrast, `compiledEulerEntropyVar1` evaluates to $-7/2$ at `stationaryAirCons d`. -/
theorem compiledEulerEntropyVar1_stationaryAirCons (d : ℕ) :
    compiledEulerEntropyVar1 airGamma (stationaryAirCons d) = -7 / 2 := by
  rw [compiledEulerEntropyVar1_apply, thermoEntropy_stationaryAirCons, stationaryAirCons_def,
    velocityOfCons_zero_momentum, norm_zero, airGamma_def]; norm_num

/-- Counterexample in arbitrary spatial dimension $d$: no vector whose first component is
`compiledEulerEntropyVar1 airGamma (stationaryAirCons d)` represents the Fréchet derivative of
`tadmorEntropy airGamma 1 1` at `stationaryAirCons d`. -/
theorem not_hasFDerivAt_tadmorEntropy_compiledEulerEntropyVar1 (d : ℕ)
    (vMom : EuclideanSpace ℝ (Fin d)) (vE : ℝ) :
    ¬ HasFDerivAt (tadmorEntropy airGamma 1 1)
      (consInnerCLM (compiledEulerEntropyVar1 airGamma (stationaryAirCons d), vMom, vE))
      (stationaryAirCons d) := by
  intro hbad
  have htrue := hasFDerivAt_tadmorEntropy airGamma_gt_one zero_lt_one zero_lt_one
    (stationaryAirCons_mem_admissible d)
  have heq := DFunLike.congr_fun (htrue.unique hbad)
    ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ))
  rw [consInnerCLM_apply, consInnerCLM_apply, consInner_def, consInner_def, inner_zero_right,
    inner_zero_right, tadmorEntropyVar_fst_stationaryAirCons,
    compiledEulerEntropyVar1_stationaryAirCons] at heq; linarith

/-- Specialization of the Fréchet-derivative counterexample to spatial dimension $d = 1$. -/
theorem not_hasFDerivAt_tadmorEntropy_compiledEulerEntropyVar1_dim1 :
    ¬ HasFDerivAt (tadmorEntropy airGamma 1 1)
      (consInnerCLM (compiledEulerEntropyVar1 airGamma (stationaryAirCons 1),
        (2 * eulerBetaOfCons airGamma (stationaryAirCons 1)) • velocityOfCons (stationaryAirCons 1),
        -(2 * eulerBetaOfCons airGamma (stationaryAirCons 1)))) (stationaryAirCons 1) :=
  not_hasFDerivAt_tadmorEntropy_compiledEulerEntropyVar1 1 _ _

/-- Specialization of the Fréchet-derivative counterexample to spatial dimension $d = 3$. -/
theorem not_hasFDerivAt_tadmorEntropy_compiledEulerEntropyVar1_dim3 :
    ¬ HasFDerivAt (tadmorEntropy airGamma 1 1)
      (consInnerCLM (compiledEulerEntropyVar1 airGamma (stationaryAirCons 3),
        (2 * eulerBetaOfCons airGamma (stationaryAirCons 3)) • velocityOfCons (stationaryAirCons 3),
        -(2 * eulerBetaOfCons airGamma (stationaryAirCons 3)))) (stationaryAirCons 3) :=
  not_hasFDerivAt_tadmorEntropy_compiledEulerEntropyVar1 3 _ _

/-- Repaired multivariable Fréchet derivative of $\eta(\mathbf{U}) = -\rho s / (\gamma - 1)$ on
`eulerAdmissibleSet d` in terms of $\beta = \rho / (2p)$ and $s = \ln p - \gamma \ln \rho$. -/
theorem hasFDerivAt_tadmorEntropy_beta {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    HasFDerivAt (tadmorEntropy γ 1 1) (consInnerCLM
      ((γ - eulerSpecificEntropy γ U.1 (eulerPressureOfCons γ U)) / (γ - 1) -
          eulerBetaOfCons γ U * ‖velocityOfCons U‖ ^ 2,
        (2 * eulerBetaOfCons γ U) • velocityOfCons U, -(2 * eulerBetaOfCons γ U))) U := by
  have h := hasFDerivAt_tadmorEntropy hγ zero_lt_one zero_lt_one hU
  rwa [tadmorEntropyVar_eq_beta, ← eulerSpecificEntropy_eq_thermoEntropy] at h

/-- Repaired Fréchet entropy-flux compatibility $\nabla_{\mathbf{U}} q_j =
\bm{v}(\mathbf{U})^\top \nabla_{\mathbf{U}}\mathbf{F}_j(\mathbf{U})$ on `eulerAdmissibleSet d`. -/
theorem hasFDerivAt_tadmorEntropyFlux_beta {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    ∃ DF : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d) × ℝ),
      HasFDerivAt (eulerFlux γ j) DF U ∧ HasFDerivAt (tadmorEntropyFlux γ 1 1 j)
        ((consInnerCLM (tadmorEntropyVar γ 1 1 U)).comp DF) U :=
  hasFDerivAt_tadmorEntropyFlux hγ zero_lt_one zero_lt_one j hU

/-! ### 3. One-Dimensional Conservative System on `Fin 3 → ℝ` and Wave Speeds -/

private lemma fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma norm_sq_euclideanSpace_fin_one (m : EuclideanSpace ℝ (Fin 1)) :
    ‖m‖ ^ 2 = (m 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
    conj_trivial]; ring

private lemma euclideanSpace_single_fin_one_zero :
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have h1 : inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) e = 1 := by
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at h1
  change (1 : ℝ) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 at h1; linarith

/-- Admissible conservative state set
$\Omega_{1\mathrm{D}} = \{\bm{u} \in \mathbb{R}^3 : u_0 > 0 \wedge u_2 - u_1^2/(2u_0) > 0\}$. -/
def euler1DAdmissibleSet : Set (Fin 3 → ℝ) := consToFin (d := 1) '' eulerAdmissibleSet 1
theorem euler1DAdmissibleSet_def :
    euler1DAdmissibleSet = consToFin (d := 1) '' eulerAdmissibleSet 1 := rfl

/-- Equivalence between membership in `euler1DAdmissibleSet` and admissibility of `finToCons u`. -/
theorem mem_euler1DAdmissibleSet_iff_finToCons {u : Fin 3 → ℝ} :
    u ∈ euler1DAdmissibleSet ↔ finToCons (d := 1) u ∈ eulerAdmissibleSet 1 :=
  ⟨fun ⟨_, hU, hEq⟩ ↦ hEq ▸ by simpa using hU,
    fun hu ↦ ⟨finToCons (d := 1) u, hu, consToFin_finToCons u⟩⟩

@[simp, grind =] theorem mem_euler1DAdmissibleSet_iff {u : Fin 3 → ℝ} :
    u ∈ euler1DAdmissibleSet ↔ 0 < u 0 ∧ 0 < u 2 - u 1 ^ 2 / (2 * u 0) := by
  rw [mem_euler1DAdmissibleSet_iff_finToCons, mem_eulerAdmissibleSet_iff, finToCons_fst,
    finToCons_energy, norm_sq_euclideanSpace_fin_one, finToCons_momentum_apply]; rfl

/-- Mass density $\rho(\bm{u}) = u_0$ of a one-dimensional conservative state $\bm{u}$. -/
def euler1DDensity (u : Fin 3 → ℝ) : ℝ := u 0
theorem euler1DDensity_def : euler1DDensity = fun u ↦ u 0 := rfl
@[simp, grind =] theorem euler1DDensity_apply (u : Fin 3 → ℝ) : euler1DDensity u = u 0 := rfl

/-- Fluid velocity $\mathrm{u}(\bm{u}) = u_1 / u_0$ of a one-dimensional conservative state
$\bm{u}$. -/
def euler1DVelocity (u : Fin 3 → ℝ) : ℝ := u 1 / u 0
theorem euler1DVelocity_def : euler1DVelocity = fun u ↦ u 1 / u 0 := rfl
@[simp, grind =] theorem euler1DVelocity_apply (u : Fin 3 → ℝ) :
    euler1DVelocity u = u 1 / u 0 := rfl

/-- Polytropic pressure $p(\bm{u}) = (\gamma - 1)(u_2 - u_1^2 / (2 u_0))$ in 1D. -/
def euler1DPressure (γ : ℝ) (u : Fin 3 → ℝ) : ℝ := (γ - 1) * (u 2 - u 1 ^ 2 / (2 * u 0))
theorem euler1DPressure_def (γ : ℝ) :
    euler1DPressure γ = fun u ↦ (γ - 1) * (u 2 - u 1 ^ 2 / (2 * u 0)) := rfl
@[simp, grind =] theorem euler1DPressure_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DPressure γ u = (γ - 1) * (u 2 - u 1 ^ 2 / (2 * u 0)) := rfl

/-- Bridge from `euler1DPressure` to `eulerPressureOfCons` via `finToCons`. -/
theorem euler1DPressure_eq_eulerPressureOfCons (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DPressure γ u = eulerPressureOfCons γ (finToCons (d := 1) u) := by
  rw [euler1DPressure_apply, eulerPressureOfCons_def, finToCons_fst, finToCons_energy,
    norm_sq_euclideanSpace_fin_one, finToCons_momentum_apply]; rfl

/-- Positivity of `euler1DPressure` on `euler1DAdmissibleSet` for $\gamma > 1$. -/
theorem euler1DPressure_pos {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ} (hu : u ∈ euler1DAdmissibleSet) :
    0 < euler1DPressure γ u := by
  rw [euler1DPressure_eq_eulerPressureOfCons]
  exact eulerPressureOfCons_pos hγ (mem_euler1DAdmissibleSet_iff_finToCons.mp hu)

/-- Inverse-temperature parameter $\beta(\bm{u}) = \rho(\bm{u}) / (2p(\bm{u}))$ in 1D. -/
def euler1DBeta (γ : ℝ) (u : Fin 3 → ℝ) : ℝ := eulerBeta (euler1DDensity u) (euler1DPressure γ u)
theorem euler1DBeta_def (γ : ℝ) :
    euler1DBeta γ = fun u ↦ eulerBeta (euler1DDensity u) (euler1DPressure γ u) := rfl
@[simp, grind =] theorem euler1DBeta_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DBeta γ u = eulerBeta (euler1DDensity u) (euler1DPressure γ u) := rfl

/-- Positivity of `euler1DBeta` on `euler1DAdmissibleSet` for $\gamma > 1$. -/
theorem euler1DBeta_pos {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ} (hu : u ∈ euler1DAdmissibleSet) :
    0 < euler1DBeta γ u :=
  eulerBeta_pos (mem_euler1DAdmissibleSet_iff.mp hu).1 (euler1DPressure_pos hγ hu)

/-- Map from one-dimensional primitive variables $(\rho, \mathrm{u}, p)$ to the conservative state
vector $(\rho,\; \rho\mathrm{u},\; \rho\mathrm{u}^2 / 2 + p / (\gamma - 1))$. -/
def euler1DConsOfPrim (γ ρ vel p : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * vel, ρ * vel ^ 2 / 2 + p / (γ - 1)]
theorem euler1DConsOfPrim_def (γ ρ vel p : ℝ) :
    euler1DConsOfPrim γ ρ vel p = ![ρ, ρ * vel, ρ * vel ^ 2 / 2 + p / (γ - 1)] := rfl
@[simp, grind =] theorem euler1DConsOfPrim_zero (γ ρ vel p : ℝ) :
    euler1DConsOfPrim γ ρ vel p 0 = ρ := rfl
@[simp, grind =] theorem euler1DConsOfPrim_one (γ ρ vel p : ℝ) :
    euler1DConsOfPrim γ ρ vel p 1 = ρ * vel := rfl
@[simp, grind =] theorem euler1DConsOfPrim_two (γ ρ vel p : ℝ) :
    euler1DConsOfPrim γ ρ vel p 2 = ρ * vel ^ 2 / 2 + p / (γ - 1) := rfl

/-- Any primitive state with $\gamma > 1$, $\rho > 0$, and $p > 0$ maps into
`euler1DAdmissibleSet`, recovering $(\rho, \mathrm{u}, p)$ under the primitive projections. -/
theorem euler1DConsOfPrim_mem_admissible {γ ρ vel p : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    euler1DConsOfPrim γ ρ vel p ∈ euler1DAdmissibleSet ∧
      euler1DDensity (euler1DConsOfPrim γ ρ vel p) = ρ ∧
      euler1DVelocity (euler1DConsOfPrim γ ρ vel p) = vel ∧
      euler1DPressure γ (euler1DConsOfPrim γ ρ vel p) = p := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hkin : (ρ * vel) ^ 2 / (2 * ρ) = ρ * vel ^ 2 / 2 := by field_simp [hρ.ne']
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [mem_euler1DAdmissibleSet_iff, euler1DConsOfPrim_zero, euler1DConsOfPrim_one,
      euler1DConsOfPrim_two, hkin]; exact ⟨hρ, by linarith [div_pos hp hγ1]⟩
  · rw [euler1DVelocity_apply, euler1DConsOfPrim_zero, euler1DConsOfPrim_one,
      mul_div_cancel_left₀ _ hρ.ne']
  · rw [euler1DPressure_apply, euler1DConsOfPrim_zero, euler1DConsOfPrim_one,
      euler1DConsOfPrim_two, hkin]; field_simp [hγ1.ne']; ring

/-- One-dimensional physical Euler flux $\bm{f}(\bm{u}) = (u_1,\; p + u_1^2 / u_0,\;
(u_2 + p)(u_1 / u_0))$ on `Fin 3 → ℝ`. -/
def euler1DFlux (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  consToFin (d := 1) (eulerFlux γ (0 : Fin 1) (finToCons (d := 1) u))
theorem euler1DFlux_def (γ : ℝ) :
    euler1DFlux γ = fun u ↦ consToFin (d := 1) (eulerFlux γ (0 : Fin 1) (finToCons (d := 1) u)) :=
  rfl
@[simp, grind =] theorem euler1DFlux_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DFlux γ u = consToFin (d := 1) (eulerFlux γ (0 : Fin 1) (finToCons (d := 1) u)) := rfl

/-- Explicit coordinate formulas for `euler1DFlux`. -/
theorem euler1DFlux_components (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DFlux γ u 0 = u 1 ∧ euler1DFlux γ u 1 = euler1DPressure γ u + (u 1 / u 0) * u 1 ∧
      euler1DFlux γ u 2 = (u 2 + euler1DPressure γ u) * (u 1 / u 0) := by
  have h1 : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  have h2 : (2 : Fin 3) = Fin.last (1 + 1) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [euler1DFlux_apply, consToFin_zero_idx, eulerFlux_fst, finToCons_momentum_apply]; rfl
  · rw [euler1DFlux_apply, h1, consToFin_momentum_idx, eulerFlux_momentum, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, euclideanSpace_single_fin_one_zero, smul_eq_mul,
      smul_eq_mul, mul_one, finToCons_fst, finToCons_momentum_apply,
      ← euler1DPressure_eq_eulerPressureOfCons]
    change u 1 / u 0 * u 1 + euler1DPressure γ u = euler1DPressure γ u + u 1 / u 0 * u 1; ring
  · rw [euler1DFlux_apply, h2, consToFin_last_idx, eulerFlux_energy, finToCons_fst,
      finToCons_energy, finToCons_momentum_apply, ← euler1DPressure_eq_eulerPressureOfCons]; rfl

/-- One-dimensional volumetric mathematical entropy $\eta(\bm{u}) = -\rho s / (\gamma - 1)$. -/
def euler1DEntropy (γ : ℝ) (u : Fin 3 → ℝ) : ℝ := tadmorEntropy γ 1 1 (finToCons (d := 1) u)
theorem euler1DEntropy_def (γ : ℝ) :
    euler1DEntropy γ = fun u ↦ tadmorEntropy γ 1 1 (finToCons (d := 1) u) := rfl
@[simp, grind =] theorem euler1DEntropy_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DEntropy γ u = tadmorEntropy γ 1 1 (finToCons (d := 1) u) := rfl

/-- One-dimensional mathematical entropy flux $q(\bm{u}) = \eta(\bm{u})\,\mathrm{u}(\bm{u})$. -/
def euler1DEntropyFlux (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  tadmorEntropyFlux γ 1 1 (0 : Fin 1) (finToCons (d := 1) u)
theorem euler1DEntropyFlux_def (γ : ℝ) :
    euler1DEntropyFlux γ = fun u ↦ tadmorEntropyFlux γ 1 1 (0 : Fin 1) (finToCons (d := 1) u) := rfl
@[simp, grind =] theorem euler1DEntropyFlux_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DEntropyFlux γ u = tadmorEntropyFlux γ 1 1 (0 : Fin 1) (finToCons (d := 1) u) := rfl

/-- One-dimensional entropy variable vector $\bm{v}(\bm{u}) = \nabla_{\bm{u}}\eta(\bm{u})$. -/
def euler1DEntropyVar (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  consToFin (d := 1) (tadmorEntropyVar γ 1 1 (finToCons (d := 1) u))
theorem euler1DEntropyVar_def (γ : ℝ) :
    euler1DEntropyVar γ =
      fun u ↦ consToFin (d := 1) (tadmorEntropyVar γ 1 1 (finToCons (d := 1) u)) := rfl
@[simp, grind =] theorem euler1DEntropyVar_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DEntropyVar γ u =
      consToFin (d := 1) (tadmorEntropyVar γ 1 1 (finToCons (d := 1) u)) := rfl

/-- Explicit $\beta$-parametrization of the three components of `euler1DEntropyVar`:
$v_0 = (\gamma - s)/(\gamma - 1) - \beta \mathrm{u}^2$, $v_1 = 2\beta \mathrm{u}$,
$v_2 = -2\beta$. -/
theorem euler1DEntropyVar_components (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DEntropyVar γ u 0 =
        (γ - eulerSpecificEntropy γ (euler1DDensity u) (euler1DPressure γ u)) / (γ - 1) -
          euler1DBeta γ u * euler1DVelocity u ^ 2 ∧
      euler1DEntropyVar γ u 1 = 2 * euler1DBeta γ u * euler1DVelocity u ∧
      euler1DEntropyVar γ u 2 = -(2 * euler1DBeta γ u) := by
  have h1 : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  have h2 : (2 : Fin 3) = Fin.last (1 + 1) := rfl
  have hvel : ‖velocityOfCons (finToCons (d := 1) u)‖ ^ 2 = euler1DVelocity u ^ 2 := by
    rw [norm_sq_euclideanSpace_fin_one, velocityOfCons_apply, finToCons_fst,
      finToCons_momentum_apply]; rfl
  have hβ : eulerBetaOfCons γ (finToCons (d := 1) u) = euler1DBeta γ u := by
    rw [eulerBetaOfCons_apply, finToCons_fst, ← euler1DPressure_eq_eulerPressureOfCons]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [euler1DEntropyVar_apply, consToFin_zero_idx, tadmorEntropyVar_fst_eq_beta, hvel, hβ,
      finToCons_fst, ← euler1DPressure_eq_eulerPressureOfCons,
      ← eulerSpecificEntropy_eq_thermoEntropy, euler1DDensity_apply]
  · rw [euler1DEntropyVar_apply, h1, consToFin_momentum_idx, tadmorEntropyVar_momentum_eq_beta,
      PiLp.smul_apply, smul_eq_mul, velocityOfCons_apply, finToCons_fst,
      finToCons_momentum_apply, hβ]; rfl
  · rw [euler1DEntropyVar_apply, h2, consToFin_last_idx, tadmorEntropyVar_energy_eq_beta, hβ]

/-- Exact one-dimensional Tadmor flux potential identity:
$\Psi(\bm{u}) = \bm{v}(\bm{u}) \cdot \bm{f}(\bm{u}) - q(\bm{u}) = u_1 = \rho\mathrm{u}$ for every
$\bm{u} \in \Omega_{1\mathrm{D}}$ and $\gamma > 1$. -/
theorem fluxPotential_euler1DFlux {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ euler1DAdmissibleSet) :
    fluxPotential (euler1DFlux γ) (euler1DEntropyFlux γ) (euler1DEntropyVar γ) u = u 1 := by
  have hu' := mem_euler1DAdmissibleSet_iff_finToCons.mp hu
  have hρ : (finToCons (d := 1) u).1 ≠ 0 := (mem_eulerAdmissibleSet_iff.mp hu').1.ne'
  have hp : eulerPressureOfCons γ (finToCons (d := 1) u) ≠ 0 := (eulerPressureOfCons_pos hγ hu').ne'
  rw [euler1DFlux_def, euler1DEntropyFlux_def, euler1DEntropyVar_def,
    fluxPotential_eulerFlux_eq_tadmorEntropyPotential hγ.ne' (0 : Fin 1) hρ hp,
    tadmorEntropyPotential_def, finToCons_momentum_apply]; rfl

/-- Acoustic sound speed $a(\gamma, \rho, p) = \sqrt{\gamma p / \rho}$ of a polytropic ideal gas. -/
def eulerSoundSpeed (γ ρ p : ℝ) : ℝ := Real.sqrt (γ * p / ρ)
theorem eulerSoundSpeed_def : eulerSoundSpeed = fun γ ρ p ↦ Real.sqrt (γ * p / ρ) := rfl
@[simp, grind =] theorem eulerSoundSpeed_apply (γ ρ p : ℝ) :
    eulerSoundSpeed γ ρ p = Real.sqrt (γ * p / ρ) := rfl

/-- Strict positivity of the acoustic sound speed for $\gamma > 1$, $\rho > 0$, $p > 0$. -/
theorem eulerSoundSpeed_pos {γ ρ p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    0 < eulerSoundSpeed γ ρ p := by
  rw [eulerSoundSpeed_apply]; have hγ0 : 0 < γ := by linarith
  exact Real.sqrt_pos.mpr (by positivity)

/-- Squared sound speed $a^2 = \gamma p / \rho$ for $\gamma \ge 0$, $\rho \ge 0$, $p \ge 0$. -/
theorem eulerSoundSpeed_sq {γ ρ p : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hp : 0 ≤ p) :
    eulerSoundSpeed γ ρ p ^ 2 = γ * p / ρ := Real.sq_sqrt (div_nonneg (mul_nonneg hγ hp) hρ)

/-- Roe-type eigenvalue dissipation diagonal
$\bm{\Lambda}_{\mathrm{Roe}} = (|\mathrm{u} - a|,\; |\mathrm{u}|,\; |\mathrm{u} + a|)$ in 1D. -/
def euler1DRoeWaveSpeeds (γ ρ vel p : ℝ) : Fin 3 → ℝ :=
  ![|vel - eulerSoundSpeed γ ρ p|, |vel|, |vel + eulerSoundSpeed γ ρ p|]
theorem euler1DRoeWaveSpeeds_def (γ ρ vel p : ℝ) :
    euler1DRoeWaveSpeeds γ ρ vel p =
      ![|vel - eulerSoundSpeed γ ρ p|, |vel|, |vel + eulerSoundSpeed γ ρ p|] := rfl
@[simp, grind =] theorem euler1DRoeWaveSpeeds_zero (γ ρ vel p : ℝ) :
    euler1DRoeWaveSpeeds γ ρ vel p 0 = |vel - eulerSoundSpeed γ ρ p| := rfl
@[simp, grind =] theorem euler1DRoeWaveSpeeds_one (γ ρ vel p : ℝ) :
    euler1DRoeWaveSpeeds γ ρ vel p 1 = |vel| := rfl
@[simp, grind =] theorem euler1DRoeWaveSpeeds_two (γ ρ vel p : ℝ) :
    euler1DRoeWaveSpeeds γ ρ vel p 2 = |vel + eulerSoundSpeed γ ρ p| := rfl

/-- Componentwise nonnegativity of `euler1DRoeWaveSpeeds`. -/
theorem euler1DRoeWaveSpeeds_nonneg (γ ρ vel p : ℝ) (m : Fin 3) :
    0 ≤ euler1DRoeWaveSpeeds γ ρ vel p m :=
  fin3_cases (fun k ↦ 0 ≤ euler1DRoeWaveSpeeds γ ρ vel p k)
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) m

/-- Rusanov-type scalar wave-speed dissipation diagonal
$\bm{\Lambda}_{\mathrm{Rus}} = (|\mathrm{u}| + a,\; |\mathrm{u}| + a,\; |\mathrm{u}| + a)$ in 1D. -/
def euler1DRusanovWaveSpeeds (γ ρ vel p : ℝ) : Fin 3 → ℝ :=
  fun _ ↦ |vel| + eulerSoundSpeed γ ρ p
theorem euler1DRusanovWaveSpeeds_def (γ ρ vel p : ℝ) :
    euler1DRusanovWaveSpeeds γ ρ vel p = fun _ ↦ |vel| + eulerSoundSpeed γ ρ p := rfl
@[simp, grind =] theorem euler1DRusanovWaveSpeeds_apply (γ ρ vel p : ℝ) (m : Fin 3) :
    euler1DRusanovWaveSpeeds γ ρ vel p m = |vel| + eulerSoundSpeed γ ρ p := rfl

/-- Componentwise nonnegativity of `euler1DRusanovWaveSpeeds`. -/
theorem euler1DRusanovWaveSpeeds_nonneg (γ ρ vel p : ℝ) (m : Fin 3) :
    0 ≤ euler1DRusanovWaveSpeeds γ ρ vel p m := by
  rw [euler1DRusanovWaveSpeeds_apply, eulerSoundSpeed_apply]; positivity

/-- Componentwise dissipation dominance $\Lambda_{\mathrm{Roe}, m} \le \Lambda_{\mathrm{Rus}, m}$:
Rusanov dissipation dominates Roe dissipation in every characteristic family. -/
theorem euler1DRoeWaveSpeeds_le_rusanov (γ ρ vel p : ℝ) (m : Fin 3) :
    euler1DRoeWaveSpeeds γ ρ vel p m ≤ euler1DRusanovWaveSpeeds γ ρ vel p m := by
  have ha : 0 ≤ eulerSoundSpeed γ ρ p := Real.sqrt_nonneg _
  refine fin3_cases
    (fun k ↦ euler1DRoeWaveSpeeds γ ρ vel p k ≤ euler1DRusanovWaveSpeeds γ ρ vel p k) ?_ ?_ ?_ m
  · rw [euler1DRoeWaveSpeeds_zero, euler1DRusanovWaveSpeeds_apply]
    exact (abs_sub vel (eulerSoundSpeed γ ρ p)).trans (by rw [abs_of_nonneg ha])
  · rw [euler1DRoeWaveSpeeds_one, euler1DRusanovWaveSpeeds_apply]; linarith
  · rw [euler1DRoeWaveSpeeds_two, euler1DRusanovWaveSpeeds_apply]
    exact (abs_add_le vel (eulerSoundSpeed γ ρ p)).trans (by rw [abs_of_nonneg ha])

/-- Strict contact-wave dissipation gap: for every physical gas state ($\gamma > 1$, $\rho > 0$,
$p > 0$), Rusanov dissipation strictly exceeds Roe dissipation on the contact wave ($m = 1$). -/
theorem euler1DRoeWaveSpeeds_lt_rusanov_contact {γ ρ p : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) (vel : ℝ) :
    euler1DRoeWaveSpeeds γ ρ vel p 1 < euler1DRusanovWaveSpeeds γ ρ vel p 1 := by
  rw [euler1DRoeWaveSpeeds_one, euler1DRusanovWaveSpeeds_apply]
  linarith [eulerSoundSpeed_pos hγ hρ hp]

/-- Exact quadratic-form identity for any scaled eigenvector dissipation matrix
$\mathbf{D} = \mathbf{R}\,\mathrm{diag}(\bm{\Lambda})\,\mathbf{R}^\top$. -/
theorem quadForm_scaledEigenDissipation {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (Λ : Fin n → ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((R * Matrix.diagonal Λ * Rᵀ) *ᵥ x) = ∑ m : Fin n, Λ m * ((Rᵀ *ᵥ x) m) ^ 2 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← Matrix.mulVec_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.mulVec_diagonal]; ring

/-- Positive semidefiniteness of $\mathbf{R}\,\mathrm{diag}(\bm{\Lambda})\,\mathbf{R}^\top$ for
every scaling matrix $\mathbf{R}$ and nonnegative wave-speed vector $\bm{\Lambda} \ge 0$. -/
theorem posSemidef_scaledEigenDissipation {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {Λ : Fin n → ℝ} (hΛ : ∀ m : Fin n, 0 ≤ Λ m) :
    (R * Matrix.diagonal Λ * Rᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · simp only [star_trivial, quadForm_scaledEigenDissipation]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΛ m) (sq_nonneg _)

/-- Positive semidefiniteness of the Roe matrix
$\mathbf{R}\,\mathrm{diag}(\bm{\Lambda}_{\mathrm{Roe}})\,\mathbf{R}^\top$. -/
theorem posSemidef_roeDissipation (R : Matrix (Fin 3) (Fin 3) ℝ) (γ ρ vel p : ℝ) :
    (R * Matrix.diagonal (euler1DRoeWaveSpeeds γ ρ vel p) * Rᵀ).PosSemidef :=
  posSemidef_scaledEigenDissipation R (euler1DRoeWaveSpeeds_nonneg γ ρ vel p)

/-- Positive semidefiniteness of the Rusanov matrix
$\mathbf{R}\,\mathrm{diag}(\bm{\Lambda}_{\mathrm{Rus}})\,\mathbf{R}^\top$. -/
theorem posSemidef_rusanovDissipation (R : Matrix (Fin 3) (Fin 3) ℝ) (γ ρ vel p : ℝ) :
    (R * Matrix.diagonal (euler1DRusanovWaveSpeeds γ ρ vel p) * Rᵀ).PosSemidef :=
  posSemidef_scaledEigenDissipation R (euler1DRusanovWaveSpeeds_nonneg γ ρ vel p)

/-- Quadratic-form dissipation dominance of Rusanov over Roe:
$\bm{x}^\top \mathbf{D}_{\mathrm{Roe}} \bm{x} \le \bm{x}^\top \mathbf{D}_{\mathrm{Rus}} \bm{x}$. -/
theorem roeDissipation_quadForm_le_rusanov (R : Matrix (Fin 3) (Fin 3) ℝ)
    (γ ρ vel p : ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ ((R * Matrix.diagonal (euler1DRoeWaveSpeeds γ ρ vel p) * Rᵀ) *ᵥ x) ≤
      x ⬝ᵥ ((R * Matrix.diagonal (euler1DRusanovWaveSpeeds γ ρ vel p) * Rᵀ) *ᵥ x) := by
  rw [quadForm_scaledEigenDissipation, quadForm_scaledEigenDissipation]
  exact Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_right (euler1DRoeWaveSpeeds_le_rusanov γ ρ vel p m) (sq_nonneg _)

/-! ### 4. Chandrashekar's 1D KEPEC Two-Point Flux and Exact Tadmor Entropy Conservation -/

/-- Universal logarithmic-mean jump identity: for all $a > 0$ and $b > 0$,
$(\ln b - \ln a)\,\hat{x}(a, b) = b - a$, covering both $a = b$ and $a \ne b$. -/
theorem sub_log_mul_logarithmicMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log b - Real.log a) * Real.logarithmicMean a b = b - a := by
  by_cases hab : a = b
  · subst hab; rw [Real.logarithmicMean_self ha.le]; ring
  · have hlog : Real.log a - Real.log b ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hab (Real.log_injOn_pos ha hb h)
    rw [Real.logarithmicMean_of_pos_ne ha hb hab]; field_simp [hlog]; ring

/-- Divided form $\ln b - \ln a = (b - a) / \hat{x}(a, b)$ for $a > 0$ and $b > 0$. -/
private lemma sub_log_eq_div_logarithmicMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a = (b - a) / Real.logarithmicMean a b := by
  rw [eq_div_iff (Real.logarithmicMean_pos ha hb).ne']; exact sub_log_mul_logarithmicMean ha hb

/-- Interface pressure average $\tilde{p} = \overline{\rho} / (2\overline{\beta})$ in KEPEC. -/
def kepecPressureTilde (γ : ℝ) (uL uR : Fin 3 → ℝ) : ℝ :=
  ((euler1DDensity uL + euler1DDensity uR) / 2) /
    (2 * ((euler1DBeta γ uL + euler1DBeta γ uR) / 2))
theorem kepecPressureTilde_def (γ : ℝ) :
    kepecPressureTilde γ = fun uL uR ↦ ((euler1DDensity uL + euler1DDensity uR) / 2) /
      (2 * ((euler1DBeta γ uL + euler1DBeta γ uR) / 2)) := rfl
@[simp, grind =] theorem kepecPressureTilde_apply (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    kepecPressureTilde γ uL uR = ((euler1DDensity uL + euler1DDensity uR) / 2) /
      (2 * ((euler1DBeta γ uL + euler1DBeta γ uR) / 2)) := rfl

/-- Symmetry of `kepecPressureTilde` in `(uL, uR)`. -/
theorem kepecPressureTilde_symm (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    kepecPressureTilde γ uL uR = kepecPressureTilde γ uR uL := by
  rw [kepecPressureTilde_apply, kepecPressureTilde_apply, add_comm (euler1DDensity uL),
    add_comm (euler1DBeta γ uL)]

/-- Diagonal consistency of `kepecPressureTilde` on `euler1DAdmissibleSet` for $\gamma > 1$. -/
theorem kepecPressureTilde_self {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ euler1DAdmissibleSet) : kepecPressureTilde γ u u = euler1DPressure γ u := by
  have hρ : euler1DDensity u ≠ 0 := (mem_euler1DAdmissibleSet_iff.mp hu).1.ne'
  have hp : euler1DPressure γ u ≠ 0 := (euler1DPressure_pos hγ hu).ne'
  rw [kepecPressureTilde_apply, add_self_div_two, add_self_div_two, euler1DBeta_apply]
  exact pressure_eq_div_two_mul_eulerBeta hρ hp

/-- Chandrashekar's one-dimensional kinetic-energy-preserving and entropy-conservative (KEPEC)
two-point numerical flux $\bm{f}^{\mathrm{KEPEC}}(u_L, u_R) = (F^\rho, F^m, F^e)$ with
$F^\rho = \hat{\rho}\,\overline{\mathrm{u}}$, $F^m = \tilde{p} + \overline{\mathrm{u}}\,F^\rho$,
and $F^e = \bigl(\frac{1}{2(\gamma - 1)\hat{\beta}} - \frac{1}{2}\overline{\mathrm{u}^2}\bigr)
F^\rho + \overline{\mathrm{u}}\,F^m$. -/
def kepecFlux1D (γ : ℝ) (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ρHat := Real.logarithmicMean (euler1DDensity uL) (euler1DDensity uR)
  let βHat := Real.logarithmicMean (euler1DBeta γ uL) (euler1DBeta γ uR)
  let velBar := (euler1DVelocity uL + euler1DVelocity uR) / 2
  let velSqBar := (euler1DVelocity uL ^ 2 + euler1DVelocity uR ^ 2) / 2
  let Fm := kepecPressureTilde γ uL uR + velBar * (ρHat * velBar)
  ![ρHat * velBar, Fm,
    (1 / (2 * (γ - 1) * βHat) - (1 / 2) * velSqBar) * (ρHat * velBar) + velBar * Fm]
theorem kepecFlux1D_def (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    kepecFlux1D γ uL uR =
      let ρHat := Real.logarithmicMean (euler1DDensity uL) (euler1DDensity uR)
      let βHat := Real.logarithmicMean (euler1DBeta γ uL) (euler1DBeta γ uR)
      let velBar := (euler1DVelocity uL + euler1DVelocity uR) / 2
      let velSqBar := (euler1DVelocity uL ^ 2 + euler1DVelocity uR ^ 2) / 2
      let Fm := kepecPressureTilde γ uL uR + velBar * (ρHat * velBar)
      ![ρHat * velBar, Fm,
        (1 / (2 * (γ - 1) * βHat) - (1 / 2) * velSqBar) * (ρHat * velBar) + velBar * Fm] := rfl
@[simp, grind =] theorem kepecFlux1D_zero (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    kepecFlux1D γ uL uR 0 = Real.logarithmicMean (euler1DDensity uL) (euler1DDensity uR) *
      ((euler1DVelocity uL + euler1DVelocity uR) / 2) := rfl
@[simp, grind =] theorem kepecFlux1D_one (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    kepecFlux1D γ uL uR 1 = kepecPressureTilde γ uL uR +
      ((euler1DVelocity uL + euler1DVelocity uR) / 2) * kepecFlux1D γ uL uR 0 := rfl
@[simp, grind =] theorem kepecFlux1D_two (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    kepecFlux1D γ uL uR 2 =
      (1 / (2 * (γ - 1) * Real.logarithmicMean (euler1DBeta γ uL) (euler1DBeta γ uR)) -
          (1 / 2) * ((euler1DVelocity uL ^ 2 + euler1DVelocity uR ^ 2) / 2)) *
        kepecFlux1D γ uL uR 0 +
      ((euler1DVelocity uL + euler1DVelocity uR) / 2) * kepecFlux1D γ uL uR 1 := rfl

/-- Global symmetry $\bm{f}^{\mathrm{KEPEC}}(u_L, u_R) = \bm{f}^{\mathrm{KEPEC}}(u_R, u_L)$. -/
theorem kepecFlux1D_symm (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    kepecFlux1D γ uL uR = kepecFlux1D γ uR uL := by
  have h0 : kepecFlux1D γ uL uR 0 = kepecFlux1D γ uR uL 0 := by
    rw [kepecFlux1D_zero, kepecFlux1D_zero, Real.logarithmicMean_comm,
      add_comm (euler1DVelocity uL)]
  have h1 : kepecFlux1D γ uL uR 1 = kepecFlux1D γ uR uL 1 := by
    rw [kepecFlux1D_one, kepecFlux1D_one, kepecPressureTilde_symm, h0,
      add_comm (euler1DVelocity uL)]
  ext i
  refine fin3_cases (fun k ↦ kepecFlux1D γ uL uR k = kepecFlux1D γ uR uL k) h0 h1 ?_ i
  rw [kepecFlux1D_two, kepecFlux1D_two, h0, h1, Real.logarithmicMean_comm (euler1DBeta γ uL),
    add_comm (euler1DVelocity uL ^ 2), add_comm (euler1DVelocity uL)]

/-- Symmetry of `kepecFlux1D` on `euler1DAdmissibleSet`. -/
theorem isSymmetricFlux_kepecFlux1D (γ : ℝ) :
    IsSymmetricFlux euler1DAdmissibleSet (kepecFlux1D γ) := by
  rw [isSymmetricFlux_iff]; exact fun uL _ uR _ ↦ kepecFlux1D_symm γ uL uR

/-- Consistency $\bm{f}^{\mathrm{KEPEC}}(\bm{u}, \bm{u}) = \bm{f}(\bm{u})$ on
`euler1DAdmissibleSet` for $\gamma > 1$. -/
theorem isConsistentFlux_kepecFlux1D {γ : ℝ} (hγ : 1 < γ) :
    IsConsistentFlux euler1DAdmissibleSet (euler1DFlux γ) (kepecFlux1D γ) := by
  rw [isConsistentFlux_iff]; intro u hu
  have hρ0 : u 0 ≠ 0 := (mem_euler1DAdmissibleSet_iff.mp hu).1.ne'
  have hρ : 0 < euler1DDensity u := (mem_euler1DAdmissibleSet_iff.mp hu).1
  have hp : 0 < euler1DPressure γ u := euler1DPressure_pos hγ hu
  have hβ : 0 < euler1DBeta γ u := euler1DBeta_pos hγ hu
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rcases euler1DFlux_components γ u with ⟨hf0, hf1, hf2⟩
  have hk0 : kepecFlux1D γ u u 0 = u 1 := by
    rw [kepecFlux1D_zero, Real.logarithmicMean_self hρ.le, add_self_div_two, euler1DDensity_apply,
      euler1DVelocity_apply, mul_div_cancel₀ _ hρ0]
  have hk1 : kepecFlux1D γ u u 1 = euler1DPressure γ u + (u 1 / u 0) * u 1 := by
    rw [kepecFlux1D_one, kepecPressureTilde_self hγ hu, hk0, add_self_div_two,
      euler1DVelocity_apply]
  ext i
  refine fin3_cases (fun k ↦ kepecFlux1D γ u u k = euler1DFlux γ u k)
    (hk0.trans hf0.symm) (hk1.trans hf1.symm) ?_ i
  rw [kepecFlux1D_two, Real.logarithmicMean_self hβ.le, hk0, hk1, hf2, add_self_div_two,
    add_self_div_two, euler1DBeta_apply, eulerBeta_apply, euler1DDensity_apply,
    euler1DVelocity_apply]
  have hu2 : u 2 = euler1DPressure γ u / (γ - 1) + u 1 ^ 2 / (2 * u 0) := by
    rw [euler1DPressure_apply]; field_simp [hγ1]; ring
  rw [hu2]; field_simp [hρ0, hp.ne', hγ1]; ring

/-- Jameson interface kinetic-energy jump balance for `kepecFlux1D`: convective kinetic-energy
jumps cancel across an interface, leaving pure pressure work
$(\mathrm{u}_R - \mathrm{u}_L)\tilde{p}$. -/
theorem kepecFlux1D_jameson_kinetic_energy_balance (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    (euler1DVelocity uR - euler1DVelocity uL) * kepecFlux1D γ uL uR 1 -
        (euler1DVelocity uR ^ 2 / 2 - euler1DVelocity uL ^ 2 / 2) * kepecFlux1D γ uL uR 0 =
      (euler1DVelocity uR - euler1DVelocity uL) * kepecPressureTilde γ uL uR := by
  rw [kepecFlux1D_one]; ring

/-- Averaged Jameson momentum-work identity for `kepecFlux1D`, isolating negative pressure work
$-\tilde{p}\,\overline{\mathrm{u}}$. -/
theorem kepecFlux1D_jameson_avg_momentum_work (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    ((1 / 2) * euler1DVelocity uL * euler1DVelocity uR +
        (1 / 2) * ((euler1DVelocity uL ^ 2 + euler1DVelocity uR ^ 2) / 2)) *
          kepecFlux1D γ uL uR 0 -
        ((euler1DVelocity uL + euler1DVelocity uR) / 2) * kepecFlux1D γ uL uR 1 =
      -kepecPressureTilde γ uL uR * ((euler1DVelocity uL + euler1DVelocity uR) / 2) := by
  rw [kepecFlux1D_one]; ring

/-- Chandrashekar internal-plus-kinetic decomposition of the KEPEC total-energy flux:
$F^e = \bigl(\frac{1}{2(\gamma - 1)\hat{\beta}} + \frac{1}{2}\mathrm{u}_L \mathrm{u}_R\bigr) F^\rho
+ \tilde{p}\,\overline{\mathrm{u}}$. -/
theorem kepecFlux1D_energy_eq_internal_add_kinetic (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    kepecFlux1D γ uL uR 2 =
      (1 / (2 * (γ - 1) * Real.logarithmicMean (euler1DBeta γ uL) (euler1DBeta γ uR)) +
          (1 / 2) * euler1DVelocity uL * euler1DVelocity uR) * kepecFlux1D γ uL uR 0 +
        kepecPressureTilde γ uL uR * ((euler1DVelocity uL + euler1DVelocity uR) / 2) := by
  rw [kepecFlux1D_two, kepecFlux1D_one]; ring

/-- Exact Tadmor entropy-conservation jump identity for Chandrashekar's KEPEC flux on
`euler1DAdmissibleSet`:
$(\bm{v}(u_L) - \bm{v}(u_R)) \cdot \bm{f}^{\mathrm{KEPEC}}(u_L, u_R) = \Psi(u_L) - \Psi(u_R)$. -/
theorem kepecFlux1D_tadmor_jump_eq {γ : ℝ} (hγ : 1 < γ)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ euler1DAdmissibleSet) (huR : uR ∈ euler1DAdmissibleSet) :
    (euler1DEntropyVar γ uL - euler1DEntropyVar γ uR) ⬝ᵥ kepecFlux1D γ uL uR =
      fluxPotential (euler1DFlux γ) (euler1DEntropyFlux γ) (euler1DEntropyVar γ) uL -
        fluxPotential (euler1DFlux γ) (euler1DEntropyFlux γ) (euler1DEntropyVar γ) uR := by
  have hρL0 : uL 0 ≠ 0 := (mem_euler1DAdmissibleSet_iff.mp huL).1.ne'
  have hρR0 : uR 0 ≠ 0 := (mem_euler1DAdmissibleSet_iff.mp huR).1.ne'
  have hρL : 0 < euler1DDensity uL := (mem_euler1DAdmissibleSet_iff.mp huL).1
  have hρR : 0 < euler1DDensity uR := (mem_euler1DAdmissibleSet_iff.mp huR).1
  have hpL := euler1DPressure_pos hγ huL; have hpR := euler1DPressure_pos hγ huR
  have hβL := euler1DBeta_pos hγ huL; have hβR := euler1DBeta_pos hγ huR
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρHat := Real.logarithmicMean_pos hρL hρR; have hβHat := Real.logarithmicMean_pos hβL hβR
  have hβSum : euler1DBeta γ uL + euler1DBeta γ uR ≠ 0 := (add_pos hβL hβR).ne'
  rcases euler1DEntropyVar_components γ uL with ⟨hvL0, hvL1, hvL2⟩
  rcases euler1DEntropyVar_components γ uR with ⟨hvR0, hvR1, hvR2⟩
  have hlog_ρ := sub_log_eq_div_logarithmicMean hρR hρL
  have hlog_β := sub_log_eq_div_logarithmicMean hβR hβL
  rw [Real.logarithmicMean_comm (euler1DDensity uR)] at hlog_ρ
  rw [Real.logarithmicMean_comm (euler1DBeta γ uR)] at hlog_β
  have hs_diff :
      (γ - eulerSpecificEntropy γ (euler1DDensity uL) (euler1DPressure γ uL)) / (γ - 1) -
        (γ - eulerSpecificEntropy γ (euler1DDensity uR) (euler1DPressure γ uR)) / (γ - 1) =
      (euler1DDensity uL - euler1DDensity uR) /
          Real.logarithmicMean (euler1DDensity uL) (euler1DDensity uR) +
        (euler1DBeta γ uL - euler1DBeta γ uR) /
          ((γ - 1) * Real.logarithmicMean (euler1DBeta γ uL) (euler1DBeta γ uR)) := by
    rw [eulerSpecificEntropy_eq_log_rho_beta hρL hpL, eulerSpecificEntropy_eq_log_rho_beta hρR hpR,
      ← euler1DBeta_apply γ uL, ← euler1DBeta_apply γ uR]
    have hlin :
        (γ - (-(γ - 1) * Real.log (euler1DDensity uL) - Real.log 2 -
            Real.log (euler1DBeta γ uL))) / (γ - 1) -
          (γ - (-(γ - 1) * Real.log (euler1DDensity uR) - Real.log 2 -
            Real.log (euler1DBeta γ uR))) / (γ - 1) =
        (Real.log (euler1DDensity uL) - Real.log (euler1DDensity uR)) +
          (Real.log (euler1DBeta γ uL) - Real.log (euler1DBeta γ uR)) / (γ - 1) := by
      field_simp [hγ1]; ring
    rw [hlin, hlog_ρ, hlog_β]; field_simp [hγ1, hβHat.ne']
  have hmL : uL 1 = euler1DDensity uL * euler1DVelocity uL := by
    rw [euler1DDensity_apply, euler1DVelocity_apply, mul_div_cancel₀ _ hρL0]
  have hmR : uR 1 = euler1DDensity uR * euler1DVelocity uR := by
    rw [euler1DDensity_apply, euler1DVelocity_apply, mul_div_cancel₀ _ hρR0]
  rw [fluxPotential_euler1DFlux hγ huL, fluxPotential_euler1DFlux hγ huR, hmL, hmR,
    dotProduct, Fin.sum_univ_three]
  simp only [Pi.sub_apply, hvL0, hvL1, hvL2, hvR0, hvR1, hvR2]
  have hjump0 :
      ((γ - eulerSpecificEntropy γ (euler1DDensity uL) (euler1DPressure γ uL)) / (γ - 1) -
          euler1DBeta γ uL * euler1DVelocity uL ^ 2 -
        ((γ - eulerSpecificEntropy γ (euler1DDensity uR) (euler1DPressure γ uR)) / (γ - 1) -
          euler1DBeta γ uR * euler1DVelocity uR ^ 2)) =
      ((euler1DDensity uL - euler1DDensity uR) /
          Real.logarithmicMean (euler1DDensity uL) (euler1DDensity uR) +
        (euler1DBeta γ uL - euler1DBeta γ uR) /
          ((γ - 1) * Real.logarithmicMean (euler1DBeta γ uL) (euler1DBeta γ uR))) -
        (euler1DBeta γ uL * euler1DVelocity uL ^ 2 -
          euler1DBeta γ uR * euler1DVelocity uR ^ 2) := by linarith [hs_diff]
  rw [hjump0, kepecFlux1D_two, kepecFlux1D_one, kepecFlux1D_zero, kepecPressureTilde_apply]
  field_simp [hγ1, hρHat.ne', hβHat.ne', hβSum]; ring

/-- **Exact Tadmor Entropy Conservation of Chandrashekar's 1D KEPEC Flux**: for every polytropic
adiabatic index $\gamma > 1$, `kepecFlux1D γ` is consistent, symmetric, and entropy-conservative on
`euler1DAdmissibleSet`. -/
theorem isEntropyConservativeFlux_kepecFlux1D {γ : ℝ} (hγ : 1 < γ) :
    IsEntropyConservativeFlux euler1DAdmissibleSet (euler1DFlux γ) (euler1DEntropyFlux γ)
      (euler1DEntropyVar γ) (kepecFlux1D γ) :=
  ⟨isConsistentFlux_kepecFlux1D hγ, isSymmetricFlux_kepecFlux1D γ,
    fun _ huL _ huR ↦ kepecFlux1D_tadmor_jump_eq hγ huL huR⟩

/-- Zero interface entropy production of `kepecFlux1D` across every pair of admissible states. -/
theorem interfaceEntropyProd_kepecFlux1D_eq_zero {γ : ℝ} (hγ : 1 < γ)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ euler1DAdmissibleSet) (huR : uR ∈ euler1DAdmissibleSet) :
    interfaceEntropyProd (euler1DFlux γ) (euler1DEntropyFlux γ) (euler1DEntropyVar γ)
      (kepecFlux1D γ) uL uR = 0 :=
  interfaceEntropyProd_eq_zero_of_isEntropyConservative
    (isEntropyConservativeFlux_kepecFlux1D hγ) huL huR

/-- Augmenting `kepecFlux1D γ` with any positive semidefinite interface dissipation matrix yields
an entropy-stable numerical flux on `euler1DAdmissibleSet`. -/
theorem isEntropyStableFlux_kepecFlux1D_dissipation {γ : ℝ} (hγ : 1 < γ)
    (D : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hD : ∀ uL ∈ euler1DAdmissibleSet, ∀ uR ∈ euler1DAdmissibleSet, (D uL uR).PosSemidef) :
    IsEntropyStableFlux euler1DAdmissibleSet (euler1DFlux γ) (euler1DEntropyFlux γ)
      (euler1DEntropyVar γ) (entropyStableFlux (euler1DEntropyVar γ) (kepecFlux1D γ) D) :=
  isEntropyStableFlux_entropyStableFlux (isEntropyConservativeFlux_kepecFlux1D hγ) hD

/-! ### 5. Modified Sod Shock-Tube Non-Vacuity Witness -/

/-- Left initial conservative state of the 1D Modified Sod shock tube
($(\rho, \mathrm{u}, p) = (1, 3/4, 1)$ at $\gamma = 7/5$). -/
def modSodLeftCons : Fin 3 → ℝ := euler1DConsOfPrim airGamma 1 (3 / 4) 1
theorem modSodLeftCons_def : modSodLeftCons = euler1DConsOfPrim airGamma 1 (3 / 4) 1 := rfl
@[simp, grind =] theorem modSodLeftCons_zero : modSodLeftCons 0 = 1 := rfl
@[simp, grind =] theorem modSodLeftCons_one : modSodLeftCons 1 = 3 / 4 := by
  rw [modSodLeftCons_def, euler1DConsOfPrim_one]; norm_num
@[simp, grind =] theorem modSodLeftCons_two : modSodLeftCons 2 = 89 / 32 := by
  rw [modSodLeftCons_def, euler1DConsOfPrim_two, airGamma_def]; norm_num

/-- Right initial conservative state of the 1D Modified Sod shock tube
($(\rho, \mathrm{u}, p) = (1/8, 0, 1/10)$ at $\gamma = 7/5$). -/
def modSodRightCons : Fin 3 → ℝ := euler1DConsOfPrim airGamma (1 / 8) 0 (1 / 10)
theorem modSodRightCons_def :
    modSodRightCons = euler1DConsOfPrim airGamma (1 / 8) 0 (1 / 10) := rfl
@[simp, grind =] theorem modSodRightCons_zero : modSodRightCons 0 = 1 / 8 := rfl
@[simp, grind =] theorem modSodRightCons_one : modSodRightCons 1 = 0 := by
  rw [modSodRightCons_def, euler1DConsOfPrim_one]; norm_num
@[simp, grind =] theorem modSodRightCons_two : modSodRightCons 2 = 1 / 4 := by
  rw [modSodRightCons_def, euler1DConsOfPrim_two, airGamma_def]; norm_num

/-- Non-vacuity witness on the Modified Sod shock-tube initial discontinuity: both states belong to
`euler1DAdmissibleSet`, they are distinct, and Chandrashekar's `kepecFlux1D` satisfies Tadmor's
exact entropy-conservation jump identity across them with non-zero potential jump $-3/4$. -/
theorem modSod_tadmor_jump_witness :
    modSodLeftCons ∈ euler1DAdmissibleSet ∧ modSodRightCons ∈ euler1DAdmissibleSet ∧
      modSodLeftCons ≠ modSodRightCons ∧
      (euler1DEntropyVar airGamma modSodRightCons - euler1DEntropyVar airGamma modSodLeftCons) ⬝ᵥ
        kepecFlux1D airGamma modSodLeftCons modSodRightCons = -3 / 4 := by
  have hL : modSodLeftCons ∈ euler1DAdmissibleSet :=
    (euler1DConsOfPrim_mem_admissible airGamma_gt_one (by norm_num) (by norm_num)).1
  have hR : modSodRightCons ∈ euler1DAdmissibleSet :=
    (euler1DConsOfPrim_mem_admissible airGamma_gt_one (by norm_num) (by norm_num)).1
  have hne : modSodLeftCons ≠ modSodRightCons := fun heq ↦ by
    have h0 := congr_fun heq 0; rw [modSodLeftCons_zero, modSodRightCons_zero] at h0; norm_num at h0
  have htadmor :=
    (isEntropyConservativeFlux_kepecFlux1D airGamma_gt_one).tadmor_eq_right_sub_left hL hR
  rw [fluxPotential_euler1DFlux airGamma_gt_one hR, fluxPotential_euler1DFlux airGamma_gt_one hL,
    modSodRightCons_one, modSodLeftCons_one] at htadmor
  exact ⟨hL, hR, hne, by linarith⟩

end Papers.arxiv_2403_14848
