module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, David Lee, Kenneth Duru,
   "Thermodynamic consistency and structure-preservation in summation by parts methods for the
   moist compressible Euler equations", arXiv:2411.07562 (v1), https://arxiv.org/abs/2411.07562v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Moist Air Thermodynamics and Thermodynamic Potentials

This module formalizes the equilibrium moist-air thermodynamic model of Ricardo, Lee, and Duru
(`arXiv:2411.07562v1`, Section 2.2, Section 3, Appendix A, and Appendix B) under standard Lean
axioms. Moist air is modeled as a mixture of dry air, water vapour, liquid water, and ice with
constant specific heats, ideal-gas behaviour for the gaseous components, incompressible zero-volume
condensates, and local thermodynamic equilibrium.

## Main declarations

- `MoistThermoConstants`, `MoistThermoConstants.Cpv`, `standardMoistConstants`: thermodynamic
  constants and reference values for dry air, water vapour, liquid water, and ice.
- `dryInternalEnergy`, `vapourInternalEnergy`, `liquidInternalEnergy`, `iceInternalEnergy`:
  specific internal energy potentials $u^j$ for $j \in \{d, v, l, i\}$.
- `dryEntropy`, `vapourEntropy`, `liquidEntropy`, `iceEntropy`: component specific entropies
  $\eta^j(T, \rho, q^j)$ inverting $T = \partial u^j / \partial \eta^j$.
- `dryGibbs`, `vapourGibbs`, `liquidGibbs`, `iceGibbs`: component specific Gibbs potentials
  $g^j = u^j + p^j / (q^j \rho) - \eta^j T$.
- `mixtureCv`, `mixtureR`, `combinedInternalEnergy`, `equilibriumTemperature`: combined specific
  internal energy $u(\rho, \eta, q^d, q^v, q^l, q^i)$ and equilibrium temperature $T$, together
  with all partial derivatives ($\partial u / \partial \eta = T$,
  $\partial u / \partial \rho = p / \rho^2$, $\partial u / \partial q^j = g^j$, and constrained
  phase derivatives $\partial u / \partial q^l = g^l - g^v$,
  $\partial u / \partial q^i = g^i - g^v$).
- `triplePoint_temperature_iff`, `vapourGibbs_T0_eq_zero_iff`: triple-point equilibrium relations.
- `pressure_grad_decomp`: the fundamental pressure-gradient decomposition
  $\rho^{-1} \nabla p = \nabla(h - T\eta - q_w\mu_w) + \eta\nabla T + q_w\nabla\mu_w$.

## Source correspondence

- Section 2.2 (`eq:thermo-derivs`, `eq:pgrad`): `hasFDerivAt_enthalpy`, `pressure_grad_decomp`.
- Section 3.1 (`eq:dry-pot`–`eq:ice-pot`): `dryInternalEnergy`, `vapourInternalEnergy`,
  `liquidInternalEnergy`, `iceInternalEnergy`.
- Appendix A.1 (`eq:dry-ent`–`eq:ice-ent`): `dryEntropy`, `vapourEntropy`, `liquidEntropy`,
  `iceEntropy`, `dryGibbs`, `vapourGibbs`, `liquidGibbs`, `iceGibbs`, and entropy-temperature
  inversions.
- Appendix A.2: `combinedInternalEnergy`, `equilibriumTemperature`, and partial derivatives
  `hasDerivAt_combinedInternalEnergy_*`.
- Appendix A.3: `hasDerivAt_combinedInternalEnergy_constrained_ql`,
  `hasDerivAt_combinedInternalEnergy_constrained_qi`, `triplePoint_temperature_iff`,
  `vapourGibbs_T0_eq_zero_iff`.
- Appendix B (Table 1): `standardMoistConstants`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_07562

noncomputable section

/-! ### Thermodynamic Constants (Appendix B, Table 1) -/

/-- Thermodynamic constants characterizing dry air (`d`), water vapour (`v`), liquid water (`l`),
and ice (`i`) at reference temperature `T0` and reference saturation vapour density `ρv0`. -/
@[ext]
structure MoistThermoConstants where
  /-- Specific gas constant of dry air $R^d$ ($\mathrm{J\,kg^{-1}\,K^{-1}}$). -/
  Rd : ℝ
  /-- Specific gas constant of water vapour $R^v$ ($\mathrm{J\,kg^{-1}\,K^{-1}}$). -/
  Rv : ℝ
  /-- Specific heat capacity of dry air at constant volume $C_v^d$. -/
  Cvd : ℝ
  /-- Specific heat capacity of water vapour at constant volume $C_v^v$. -/
  Cvv : ℝ
  /-- Specific heat capacity of liquid water $C^l$. -/
  Cl : ℝ
  /-- Specific heat capacity of ice $C^i$. -/
  Ci : ℝ
  /-- Specific latent heat of sublimation $L^s_{00}$ at $T = p = 0$. -/
  Ls00 : ℝ
  /-- Specific latent heat of freezing $L^f_{00}$ at $T = p = 0$. -/
  Lf00 : ℝ
  /-- Reference water vapour density $\rho^v_0$ ($\mathrm{kg\,m^{-3}}$). -/
  ρv0 : ℝ
  /-- Reference triple-point temperature $T_0$ ($\mathrm{K}$). -/
  T0 : ℝ
  /-- Positivity of dry-air gas constant. -/
  hRd : 0 < Rd
  /-- Positivity of water-vapour gas constant. -/
  hRv : 0 < Rv
  /-- Positivity of dry-air constant-volume specific heat. -/
  hCvd : 0 < Cvd
  /-- Positivity of water-vapour constant-volume specific heat. -/
  hCvv : 0 < Cvv
  /-- Positivity of liquid-water specific heat. -/
  hCl : 0 < Cl
  /-- Positivity of ice specific heat. -/
  hCi : 0 < Ci
  /-- Positivity of reference water vapour density. -/
  hρv0 : 0 < ρv0
  /-- Positivity of reference temperature. -/
  hT0 : 0 < T0

/-- Specific heat capacity of water vapour at constant pressure $C_p^v = C_v^v + R^v$. -/
def MoistThermoConstants.Cpv (c : MoistThermoConstants) : ℝ :=
  c.Cvv + c.Rv

/-- Unfolding lemma for `MoistThermoConstants.Cpv`. -/
theorem MoistThermoConstants.Cpv_def (c : MoistThermoConstants) :
    c.Cpv = c.Cvv + c.Rv :=
  rfl

/-- Positivity of $C_p^v = C_v^v + R^v$. -/
theorem MoistThermoConstants.hCpv (c : MoistThermoConstants) : 0 < c.Cpv := by
  rw [MoistThermoConstants.Cpv_def]
  linarith [c.hCvv, c.hRv]

/-- Standard moist-air thermodynamic constants from Appendix B, Table 1. -/
def standardMoistConstants : MoistThermoConstants where
  Rd := 287
  Rv := 461
  Cvd := 717
  Cvv := 1424
  Cl := 4186
  Ci := 2106
  Ls00 := 2773633.85
  Lf00 := 902152
  ρv0 := 0.004853
  T0 := 273.15
  hRd := by norm_num
  hRv := by norm_num
  hCvd := by norm_num
  hCvv := by norm_num
  hCl := by norm_num
  hCi := by norm_num
  hρv0 := by norm_num
  hT0 := by norm_num

/-! ### Component Internal Energies (Section 3.1) -/

/-- Specific internal energy $u^d(\rho, \eta^d, q^d)$ of dry air. -/
def dryInternalEnergy (c : MoistThermoConstants) (ρ ηd qd : ℝ) : ℝ :=
  c.Cvd * Real.exp (ηd / c.Cvd) * (qd * ρ) ^ (c.Rd / c.Cvd)

/-- Specific internal energy $u^v(\rho, \eta^v, q^v)$ of water vapour. -/
def vapourInternalEnergy (c : MoistThermoConstants) (ρ ηv qv : ℝ) : ℝ :=
  c.Cvv * c.T0 * Real.exp (ηv / c.Cvv - c.Cpv / c.Cvv - c.Ls00 / (c.Cvv * c.T0)) *
    (qv * ρ / c.ρv0) ^ (c.Rv / c.Cvv) + c.Ls00

/-- Specific internal energy $u^l(\eta^l)$ of liquid water. -/
def liquidInternalEnergy (c : MoistThermoConstants) (ηl : ℝ) : ℝ :=
  c.Cl * c.T0 * Real.exp (ηl / c.Cl - 1 - c.Lf00 / (c.Cl * c.T0)) + c.Lf00

/-- Specific internal energy $u^i(\eta^i)$ of ice. -/
def iceInternalEnergy (c : MoistThermoConstants) (ηi : ℝ) : ℝ :=
  c.Ci * c.T0 * Real.exp (ηi / c.Ci - 1)

/-! ### Component Entropies, Pressures, and Gibbs Potentials (Appendix A.1) -/

/-- Specific entropy $\eta^d(T, \rho, q^d)$ of dry air. -/
def dryEntropy (c : MoistThermoConstants) (T ρ qd : ℝ) : ℝ :=
  c.Cvd * Real.log T - c.Rd * Real.log (qd * ρ)

/-- Specific entropy $\eta^v(T, \rho, q^v)$ of water vapour. -/
def vapourEntropy (c : MoistThermoConstants) (T ρ qv : ℝ) : ℝ :=
  c.Cpv + c.Ls00 / c.T0 + c.Cvv * Real.log (T / c.T0) - c.Rv * Real.log (qv * ρ / c.ρv0)

/-- Specific entropy $\eta^l(T)$ of liquid water. -/
def liquidEntropy (c : MoistThermoConstants) (T : ℝ) : ℝ :=
  c.Cl + c.Lf00 / c.T0 + c.Cl * Real.log (T / c.T0)

/-- Specific entropy $\eta^i(T)$ of ice. -/
def iceEntropy (c : MoistThermoConstants) (T : ℝ) : ℝ :=
  c.Ci + c.Ci * Real.log (T / c.T0)

/-- Ideal-gas partial pressure $p^d = q^d \rho R^d T$ of dry air. -/
def dryPressure (c : MoistThermoConstants) (ρ T qd : ℝ) : ℝ :=
  qd * ρ * c.Rd * T

/-- Ideal-gas partial pressure $p^v = q^v \rho R^v T$ of water vapour. -/
def vapourPressure (c : MoistThermoConstants) (ρ T qv : ℝ) : ℝ :=
  qv * ρ * c.Rv * T

/-- Specific Gibbs potential $g^d(\rho, T, q^d)$ of dry air. -/
def dryGibbs (c : MoistThermoConstants) (ρ T qd : ℝ) : ℝ :=
  (c.Cvd + c.Rd) * T - c.Cvd * T * Real.log T + c.Rd * T * Real.log (qd * ρ)

/-- Specific Gibbs potential $g^v(\rho, T, q^v)$ of water vapour. -/
def vapourGibbs (c : MoistThermoConstants) (ρ T qv : ℝ) : ℝ :=
  -c.Cvv * T * Real.log (T / c.T0) + c.Rv * T * Real.log (qv * ρ / c.ρv0) +
    c.Ls00 * (1 - T / c.T0)

/-- Specific Gibbs potential $g^l(T)$ of liquid water. -/
def liquidGibbs (c : MoistThermoConstants) (T : ℝ) : ℝ :=
  -c.Cl * T * Real.log (T / c.T0) + c.Lf00 * (1 - T / c.T0)

/-- Specific Gibbs potential $g^i(T)$ of ice. -/
def iceGibbs (c : MoistThermoConstants) (T : ℝ) : ℝ :=
  -c.Ci * T * Real.log (T / c.T0)

private lemma exp_sub_mul_log_rpow {r x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp (Real.log x - r * Real.log y) * y ^ r = x := by
  have h1 : Real.log x - r * Real.log y = Real.log x + (-r) * Real.log y := by ring
  rw [h1, Real.exp_add, Real.exp_log hx, mul_comm (-r), ← Real.rpow_def_of_pos hy,
    mul_assoc, ← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma hasDerivAt_affine {a b x : ℝ} :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
  have h := ((hasDerivAt_id x).const_mul a).add_const b
  simpa using h

/-- Evaluating dry-air internal energy at $\eta^d(T, \rho, q^d)$ yields $C_v^d T$. -/
theorem dryInternalEnergy_dryEntropy (c : MoistThermoConstants) {T ρ qd : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hqd : 0 < qd) :
    dryInternalEnergy c ρ (dryEntropy c T ρ qd) qd = c.Cvd * T := by
  have hCvd : c.Cvd ≠ 0 := c.hCvd.ne'
  unfold dryInternalEnergy dryEntropy
  have hexp : (c.Cvd * Real.log T - c.Rd * Real.log (qd * ρ)) / c.Cvd =
      Real.log T - c.Rd / c.Cvd * Real.log (qd * ρ) := by field_simp
  rw [hexp, mul_assoc, exp_sub_mul_log_rpow hT (mul_pos hqd hρ)]

/-- Evaluating water-vapour internal energy at $\eta^v(T, \rho, q^v)$ yields
$C_v^v T + L^s_{00}$. -/
theorem vapourInternalEnergy_vapourEntropy (c : MoistThermoConstants) {T ρ qv : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hqv : 0 < qv) :
    vapourInternalEnergy c ρ (vapourEntropy c T ρ qv) qv = c.Cvv * T + c.Ls00 := by
  have hCvv : c.Cvv ≠ 0 := c.hCvv.ne'
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  unfold vapourInternalEnergy vapourEntropy
  have hexp : (c.Cpv + c.Ls00 / c.T0 + c.Cvv * Real.log (T / c.T0) -
      c.Rv * Real.log (qv * ρ / c.ρv0)) / c.Cvv - c.Cpv / c.Cvv - c.Ls00 / (c.Cvv * c.T0) =
      Real.log (T / c.T0) - c.Rv / c.Cvv * Real.log (qv * ρ / c.ρv0) := by
    field_simp
    ring
  rw [hexp, mul_assoc (c.Cvv * c.T0),
    exp_sub_mul_log_rpow (div_pos hT c.hT0) (div_pos (mul_pos hqv hρ) c.hρv0)]
  have hcancel : c.Cvv * c.T0 * (T / c.T0) = c.Cvv * T := by field_simp
  rw [hcancel]

/-- Evaluating liquid-water internal energy at $\eta^l(T)$ yields $C^l T + L^f_{00}$. -/
theorem liquidInternalEnergy_liquidEntropy (c : MoistThermoConstants) {T : ℝ} (hT : 0 < T) :
    liquidInternalEnergy c (liquidEntropy c T) = c.Cl * T + c.Lf00 := by
  have hCl : c.Cl ≠ 0 := c.hCl.ne'
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  unfold liquidInternalEnergy liquidEntropy
  have hexp : (c.Cl + c.Lf00 / c.T0 + c.Cl * Real.log (T / c.T0)) / c.Cl - 1 -
      c.Lf00 / (c.Cl * c.T0) = Real.log (T / c.T0) := by
    field_simp
    ring
  rw [hexp, Real.exp_log (div_pos hT c.hT0)]
  have hcancel : c.Cl * c.T0 * (T / c.T0) = c.Cl * T := by field_simp
  rw [hcancel]

/-- Evaluating ice internal energy at $\eta^i(T)$ yields $C^i T$. -/
theorem iceInternalEnergy_iceEntropy (c : MoistThermoConstants) {T : ℝ} (hT : 0 < T) :
    iceInternalEnergy c (iceEntropy c T) = c.Ci * T := by
  have hCi : c.Ci ≠ 0 := c.hCi.ne'
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  unfold iceInternalEnergy iceEntropy
  have hexp : (c.Ci + c.Ci * Real.log (T / c.T0)) / c.Ci - 1 = Real.log (T / c.T0) := by
    field_simp
    ring
  rw [hexp, Real.exp_log (div_pos hT c.hT0)]
  have hcancel : c.Ci * c.T0 * (T / c.T0) = c.Ci * T := by field_simp
  rw [hcancel]

/-- Fundamental temperature relation $\partial u^d / \partial \eta^d = T$ at
$\eta^d(T, \rho, q^d)$. -/
theorem hasDerivAt_dryInternalEnergy_entropy (c : MoistThermoConstants) {T ρ qd : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hqd : 0 < qd) :
    HasDerivAt (fun ηd ↦ dryInternalEnergy c ρ ηd qd) T (dryEntropy c T ρ qd) := by
  have hCvd : c.Cvd ≠ 0 := c.hCvd.ne'
  let η0 := dryEntropy c T ρ qd
  let k : ℝ := c.Cvd * (qd * ρ) ^ (c.Rd / c.Cvd)
  have hlin : HasDerivAt (fun ηd : ℝ ↦ (1 / c.Cvd) * ηd + 0) (1 / c.Cvd) η0 := hasDerivAt_affine
  have hexp0 : HasDerivAt (Real.exp ∘ fun ηd : ℝ ↦ (1 / c.Cvd) * ηd + 0)
      (Real.exp ((1 / c.Cvd) * η0 + 0) * (1 / c.Cvd)) η0 :=
    (Real.hasDerivAt_exp ((1 / c.Cvd) * η0 + 0)).comp η0 hlin
  have hexp : HasDerivAt (fun ηd : ℝ ↦ k * Real.exp ((1 / c.Cvd) * ηd + 0))
      (k * (Real.exp ((1 / c.Cvd) * η0 + 0) * (1 / c.Cvd))) η0 :=
    hexp0.const_mul k
  have hval : k * (Real.exp ((1 / c.Cvd) * η0 + 0) * (1 / c.Cvd)) = T := by
    have hu := dryInternalEnergy_dryEntropy c hT hρ hqd
    unfold dryInternalEnergy at hu
    have harg : (1 / c.Cvd) * η0 + 0 = η0 / c.Cvd := by ring
    dsimp [k]
    rw [harg]
    have heq : c.Cvd * (qd * ρ) ^ (c.Rd / c.Cvd) * (Real.exp (η0 / c.Cvd) * (1 / c.Cvd)) =
        (c.Cvd * Real.exp (η0 / c.Cvd) * (qd * ρ) ^ (c.Rd / c.Cvd)) / c.Cvd := by ring
    rw [heq]
    dsimp [η0]
    rw [hu]
    field_simp
  rw [hval] at hexp
  refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ηd ↦ ?_)
  dsimp [k, dryInternalEnergy]
  have harg : (1 / c.Cvd) * ηd + 0 = ηd / c.Cvd := by ring
  rw [harg]
  ring

/-- Fundamental temperature relation $\partial u^v / \partial \eta^v = T$ at
$\eta^v(T, \rho, q^v)$. -/
theorem hasDerivAt_vapourInternalEnergy_entropy (c : MoistThermoConstants) {T ρ qv : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hqv : 0 < qv) :
    HasDerivAt (fun ηv ↦ vapourInternalEnergy c ρ ηv qv) T (vapourEntropy c T ρ qv) := by
  have hCvv : c.Cvv ≠ 0 := c.hCvv.ne'
  let η0 := vapourEntropy c T ρ qv
  let off := -(c.Cpv / c.Cvv + c.Ls00 / (c.Cvv * c.T0))
  let k : ℝ := c.Cvv * c.T0 * (qv * ρ / c.ρv0) ^ (c.Rv / c.Cvv)
  have hlin : HasDerivAt (fun ηv : ℝ ↦ (1 / c.Cvv) * ηv + off) (1 / c.Cvv) η0 := hasDerivAt_affine
  have hexp : HasDerivAt (fun ηv : ℝ ↦ k * Real.exp ((1 / c.Cvv) * ηv + off) + c.Ls00)
      (k * (Real.exp ((1 / c.Cvv) * η0 + off) * (1 / c.Cvv))) η0 :=
    (((Real.hasDerivAt_exp ((1 / c.Cvv) * η0 + off)).comp η0 hlin).const_mul k).add_const _
  have hval : k * (Real.exp ((1 / c.Cvv) * η0 + off) * (1 / c.Cvv)) = T := by
    have hu := vapourInternalEnergy_vapourEntropy c hT hρ hqv
    unfold vapourInternalEnergy at hu
    have harg : (1 / c.Cvv) * η0 + off =
        η0 / c.Cvv - c.Cpv / c.Cvv - c.Ls00 / (c.Cvv * c.T0) := by dsimp [off]; ring
    have hsub : c.Cvv * c.T0 * Real.exp ((1 / c.Cvv) * η0 + off) *
        (qv * ρ / c.ρv0) ^ (c.Rv / c.Cvv) = c.Cvv * T := by
      rw [harg]
      dsimp [η0]
      linarith
    dsimp [k]
    calc
      c.Cvv * c.T0 * (qv * ρ / c.ρv0) ^ (c.Rv / c.Cvv) *
          (Real.exp ((1 / c.Cvv) * η0 + off) * (1 / c.Cvv))
        = (c.Cvv * c.T0 * Real.exp ((1 / c.Cvv) * η0 + off) *
            (qv * ρ / c.ρv0) ^ (c.Rv / c.Cvv)) / c.Cvv := by ring
      _ = (c.Cvv * T) / c.Cvv := by rw [hsub]
      _ = T := by field_simp
  rw [hval] at hexp
  refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ηv ↦ ?_)
  dsimp [k, off, vapourInternalEnergy]
  have harg : (1 / c.Cvv) * ηv + -(c.Cpv / c.Cvv + c.Ls00 / (c.Cvv * c.T0)) =
      ηv / c.Cvv - c.Cpv / c.Cvv - c.Ls00 / (c.Cvv * c.T0) := by ring
  rw [harg]
  ring

/-- Fundamental temperature relation $\partial u^l / \partial \eta^l = T$ at $\eta^l(T)$. -/
theorem hasDerivAt_liquidInternalEnergy_entropy (c : MoistThermoConstants) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun ηl ↦ liquidInternalEnergy c ηl) T (liquidEntropy c T) := by
  have hCl : c.Cl ≠ 0 := c.hCl.ne'
  let η0 := liquidEntropy c T
  let off := -(1 + c.Lf00 / (c.Cl * c.T0))
  have hlin : HasDerivAt (fun ηl : ℝ ↦ (1 / c.Cl) * ηl + off) (1 / c.Cl) η0 := hasDerivAt_affine
  have hexp : HasDerivAt (fun ηl : ℝ ↦ c.Cl * c.T0 * Real.exp ((1 / c.Cl) * ηl + off) + c.Lf00)
      (c.Cl * c.T0 * (Real.exp ((1 / c.Cl) * η0 + off) * (1 / c.Cl))) η0 :=
    (((Real.hasDerivAt_exp ((1 / c.Cl) * η0 + off)).comp η0 hlin).const_mul
      (c.Cl * c.T0)).add_const _
  have hval : c.Cl * c.T0 * (Real.exp ((1 / c.Cl) * η0 + off) * (1 / c.Cl)) = T := by
    have hu := liquidInternalEnergy_liquidEntropy c hT
    unfold liquidInternalEnergy at hu
    have harg : (1 / c.Cl) * η0 + off = η0 / c.Cl - 1 - c.Lf00 / (c.Cl * c.T0) := by
      dsimp [off]; ring
    have hsub : c.Cl * c.T0 * Real.exp ((1 / c.Cl) * η0 + off) = c.Cl * T := by
      rw [harg]
      dsimp [η0]
      linarith
    calc
      c.Cl * c.T0 * (Real.exp ((1 / c.Cl) * η0 + off) * (1 / c.Cl))
        = (c.Cl * c.T0 * Real.exp ((1 / c.Cl) * η0 + off)) / c.Cl := by ring
      _ = (c.Cl * T) / c.Cl := by rw [hsub]
      _ = T := by field_simp
  rw [hval] at hexp
  refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ηl ↦ ?_)
  dsimp [off, liquidInternalEnergy]
  have harg : (1 / c.Cl) * ηl + -(1 + c.Lf00 / (c.Cl * c.T0)) =
      ηl / c.Cl - 1 - c.Lf00 / (c.Cl * c.T0) := by ring
  rw [harg]

/-- Fundamental temperature relation $\partial u^i / \partial \eta^i = T$ at $\eta^i(T)$. -/
theorem hasDerivAt_iceInternalEnergy_entropy (c : MoistThermoConstants) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun ηi ↦ iceInternalEnergy c ηi) T (iceEntropy c T) := by
  have hCi : c.Ci ≠ 0 := c.hCi.ne'
  let η0 := iceEntropy c T
  have hlin : HasDerivAt (fun ηi : ℝ ↦ (1 / c.Ci) * ηi + (-1)) (1 / c.Ci) η0 := hasDerivAt_affine
  have hexp0 : HasDerivAt (Real.exp ∘ fun ηi : ℝ ↦ (1 / c.Ci) * ηi + (-1))
      (Real.exp ((1 / c.Ci) * η0 + (-1)) * (1 / c.Ci)) η0 :=
    (Real.hasDerivAt_exp ((1 / c.Ci) * η0 + (-1))).comp η0 hlin
  have hexp : HasDerivAt (fun ηi : ℝ ↦ c.Ci * c.T0 * Real.exp ((1 / c.Ci) * ηi + (-1)))
      (c.Ci * c.T0 * (Real.exp ((1 / c.Ci) * η0 + (-1)) * (1 / c.Ci))) η0 :=
    hexp0.const_mul (c.Ci * c.T0)
  have hval : c.Ci * c.T0 * (Real.exp ((1 / c.Ci) * η0 + (-1)) * (1 / c.Ci)) = T := by
    have hu := iceInternalEnergy_iceEntropy c hT
    unfold iceInternalEnergy at hu
    have harg : (1 / c.Ci) * η0 + (-1) = η0 / c.Ci - 1 := by ring
    calc
      c.Ci * c.T0 * (Real.exp ((1 / c.Ci) * η0 + (-1)) * (1 / c.Ci))
        = (c.Ci * c.T0 * Real.exp ((1 / c.Ci) * η0 + (-1))) / c.Ci := by ring
      _ = (c.Ci * T) / c.Ci := by rw [harg]; dsimp [η0]; rw [hu]
      _ = T := by field_simp
  rw [hval] at hexp
  refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ηi ↦ ?_)
  dsimp [iceInternalEnergy]
  have harg : (1 / c.Ci) * ηi + (-1) = ηi / c.Ci - 1 := by ring
  rw [harg]

/-- Gibbs potential identity $g^d = u^d + p^d / (q^d \rho) - \eta^d T$ for dry air. -/
theorem dryGibbs_eq_legendre (c : MoistThermoConstants) {ρ T qd : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hqd : 0 < qd) :
    dryGibbs c ρ T qd =
      dryInternalEnergy c ρ (dryEntropy c T ρ qd) qd +
        dryPressure c ρ T qd / (qd * ρ) - dryEntropy c T ρ qd * T := by
  have hqρ : qd * ρ ≠ 0 := (mul_pos hqd hρ).ne'
  rw [dryInternalEnergy_dryEntropy c hT hρ hqd]
  unfold dryGibbs dryPressure dryEntropy
  have hp : qd * ρ * c.Rd * T / (qd * ρ) = c.Rd * T := by field_simp
  rw [hp]
  ring

/-- Gibbs potential identity $g^v = u^v + p^v / (q^v \rho) - \eta^v T$ for water vapour. -/
theorem vapourGibbs_eq_legendre (c : MoistThermoConstants) {ρ T qv : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hqv : 0 < qv) :
    vapourGibbs c ρ T qv =
      vapourInternalEnergy c ρ (vapourEntropy c T ρ qv) qv +
        vapourPressure c ρ T qv / (qv * ρ) - vapourEntropy c T ρ qv * T := by
  have hqρ : qv * ρ ≠ 0 := (mul_pos hqv hρ).ne'
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  rw [vapourInternalEnergy_vapourEntropy c hT hρ hqv]
  unfold vapourGibbs vapourPressure vapourEntropy MoistThermoConstants.Cpv
  have hp : qv * ρ * c.Rv * T / (qv * ρ) = c.Rv * T := by field_simp
  rw [hp]
  field_simp
  ring

/-- Gibbs potential identity $g^l = u^l - \eta^l T$ for liquid water. -/
theorem liquidGibbs_eq_legendre (c : MoistThermoConstants) {T : ℝ} (hT : 0 < T) :
    liquidGibbs c T = liquidInternalEnergy c (liquidEntropy c T) - liquidEntropy c T * T := by
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  rw [liquidInternalEnergy_liquidEntropy c hT]
  unfold liquidGibbs liquidEntropy
  field_simp
  ring

/-- Gibbs potential identity $g^i = u^i - \eta^i T$ for ice. -/
theorem iceGibbs_eq_legendre (c : MoistThermoConstants) {T : ℝ} (hT : 0 < T) :
    iceGibbs c T = iceInternalEnergy c (iceEntropy c T) - iceEntropy c T * T := by
  rw [iceInternalEnergy_iceEntropy c hT]
  unfold iceGibbs iceEntropy
  ring

/-! ### Combined Thermodynamic Potential and Partial Derivatives (Appendix A.2–A.3) -/

/-- Mixture specific heat capacity at constant volume
$C_v^* = q^d C_v^d + q^v C_v^v + q^l C^l + q^i C^i$. -/
def mixtureCv (c : MoistThermoConstants) (qd qv ql qi : ℝ) : ℝ :=
  qd * c.Cvd + qv * c.Cvv + ql * c.Cl + qi * c.Ci

/-- Mixture ideal-gas constant $R^* = q^d R^d + q^v R^v$. -/
def mixtureR (c : MoistThermoConstants) (qd qv : ℝ) : ℝ :=
  qd * c.Rd + qv * c.Rv

/-- Mixture ideal-gas pressure $p = R^* \rho T$. -/
def mixturePressure (c : MoistThermoConstants) (ρ T qd qv : ℝ) : ℝ :=
  mixtureR c qd qv * ρ * T

/-- Reference specific entropy $\eta^d_r = \eta^d(1, 1, 1)$ of dry air. -/
def refDryEntropy (c : MoistThermoConstants) : ℝ :=
  dryEntropy c 1 1 1

/-- Reference specific entropy $\eta^v_r = \eta^v(1, 1, 1)$ of water vapour. -/
def refVapourEntropy (c : MoistThermoConstants) : ℝ :=
  vapourEntropy c 1 1 1

/-- Reference specific entropy $\eta^l_r = \eta^l(1)$ of liquid water. -/
def refLiquidEntropy (c : MoistThermoConstants) : ℝ :=
  liquidEntropy c 1

/-- Reference specific entropy $\eta^i_r = \eta^i(1)$ of ice. -/
def refIceEntropy (c : MoistThermoConstants) : ℝ :=
  iceEntropy c 1

/-- Simplified expression for $\eta^d_r$. -/
theorem refDryEntropy_eq (c : MoistThermoConstants) : refDryEntropy c = 0 := by
  unfold refDryEntropy dryEntropy
  simp

/-- Simplified expression for $\eta^v_r$. -/
theorem refVapourEntropy_eq (c : MoistThermoConstants) :
    refVapourEntropy c =
      c.Cpv + c.Ls00 / c.T0 - c.Cvv * Real.log c.T0 + c.Rv * Real.log c.ρv0 := by
  unfold refVapourEntropy vapourEntropy
  have h1 : (1 : ℝ) / c.T0 = c.T0⁻¹ := one_div c.T0
  have h2 : (1 : ℝ) * 1 / c.ρv0 = c.ρv0⁻¹ := by simp [one_div]
  rw [h1, h2, Real.log_inv, Real.log_inv]
  ring

/-- Simplified expression for $\eta^l_r$. -/
theorem refLiquidEntropy_eq (c : MoistThermoConstants) :
    refLiquidEntropy c = c.Cl + c.Lf00 / c.T0 - c.Cl * Real.log c.T0 := by
  unfold refLiquidEntropy liquidEntropy
  have h1 : (1 : ℝ) / c.T0 = c.T0⁻¹ := one_div c.T0
  rw [h1, Real.log_inv]
  ring

/-- Simplified expression for $\eta^i_r$. -/
theorem refIceEntropy_eq (c : MoistThermoConstants) :
    refIceEntropy c = c.Ci - c.Ci * Real.log c.T0 := by
  unfold refIceEntropy iceEntropy
  have h1 : (1 : ℝ) / c.T0 = c.T0⁻¹ := one_div c.T0
  rw [h1, Real.log_inv]
  ring

/-- Total mixture entropy decomposition (Appendix A.2, Eq. 78):
$\sum_j q^j \eta^j = C_v^* \log T - R^* \log \rho - q^d R^d \log q^d - q^v R^v \log q^v +
\sum_j q^j \eta^j_r$. -/
theorem totalEntropy_eq (c : MoistThermoConstants) {T ρ qd qv : ℝ} (ql qi : ℝ)
    (hT : 0 < T) (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv) :
    qd * dryEntropy c T ρ qd + qv * vapourEntropy c T ρ qv +
      ql * liquidEntropy c T + qi * iceEntropy c T =
    mixtureCv c qd qv ql qi * Real.log T - mixtureR c qd qv * Real.log ρ -
      qd * c.Rd * Real.log qd - qv * c.Rv * Real.log qv +
      (qd * refDryEntropy c + qv * refVapourEntropy c +
        ql * refLiquidEntropy c + qi * refIceEntropy c) := by
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  have hρv0 : c.ρv0 ≠ 0 := c.hρv0.ne'
  rw [refDryEntropy_eq, refVapourEntropy_eq, refLiquidEntropy_eq, refIceEntropy_eq]
  unfold dryEntropy vapourEntropy liquidEntropy iceEntropy mixtureCv mixtureR
  rw [Real.log_mul hqd.ne' hρ.ne', Real.log_div hT.ne' hT0,
    Real.log_div (mul_pos hqv hρ).ne' hρv0, Real.log_mul hqv.ne' hρ.ne']
  ring

/-- Equilibrium temperature $T(\rho, \eta, q^d, q^v, q^l, q^i)$ inferred from total entropy and
density (Appendix A.2). -/
def equilibriumTemperature (c : MoistThermoConstants) (ρ η qd qv ql qi : ℝ) : ℝ :=
  (Real.exp (η - (qd * refDryEntropy c + qv * refVapourEntropy c +
      ql * refLiquidEntropy c + qi * refIceEntropy c)) *
    ρ ^ mixtureR c qd qv * qd ^ (c.Rd * qd) * qv ^ (c.Rv * qv)) ^
    (1 / mixtureCv c qd qv ql qi)

/-- Combined specific internal energy potential $u(\rho, \eta, q^d, q^v, q^l, q^i)$
(Appendix A.2, Eq. 79). -/
def combinedInternalEnergy (c : MoistThermoConstants) (ρ η qd qv ql qi : ℝ) : ℝ :=
  mixtureCv c qd qv ql qi * equilibriumTemperature c ρ η qd qv ql qi +
    qv * c.Ls00 + ql * c.Lf00

/-- Relation $u = C_v^* T + q^v L^s_{00} + q^l L^f_{00}$ between combined internal energy and
equilibrium temperature. -/
theorem combinedInternalEnergy_eq_temperature (c : MoistThermoConstants) (ρ η qd qv ql qi : ℝ) :
    combinedInternalEnergy c ρ η qd qv ql qi =
      mixtureCv c qd qv ql qi * equilibriumTemperature c ρ η qd qv ql qi +
        qv * c.Ls00 + ql * c.Lf00 :=
  rfl

private def logEntropyNumerator (c : MoistThermoConstants) (ρ η qd qv ql qi : ℝ) : ℝ :=
  η - (qd * refDryEntropy c + qv * refVapourEntropy c +
    ql * refLiquidEntropy c + qi * refIceEntropy c) +
  mixtureR c qd qv * Real.log ρ + c.Rd * qd * Real.log qd + c.Rv * qv * Real.log qv

private lemma equilibriumTemperature_eq_exp (c : MoistThermoConstants) {ρ qd qv ql qi : ℝ}
    (η : ℝ) (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv) :
    equilibriumTemperature c ρ η qd qv ql qi =
      Real.exp (logEntropyNumerator c ρ η qd qv ql qi / mixtureCv c qd qv ql qi) := by
  let A := Real.exp (η - (qd * refDryEntropy c + qv * refVapourEntropy c +
      ql * refLiquidEntropy c + qi * refIceEntropy c)) *
    ρ ^ mixtureR c qd qv * qd ^ (c.Rd * qd) * qv ^ (c.Rv * qv)
  have hA : 0 < A :=
    mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hρ _))
      (Real.rpow_pos_of_pos hqd _)) (Real.rpow_pos_of_pos hqv _)
  have hlogA : Real.log A = logEntropyNumerator c ρ η qd qv ql qi := by
    dsimp [A, logEntropyNumerator]
    rw [Real.log_mul (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hρ _))
          (Real.rpow_pos_of_pos hqd _)).ne' (Real.rpow_pos_of_pos hqv _).ne',
      Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hρ _)).ne'
          (Real.rpow_pos_of_pos hqd _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hρ _).ne',
      Real.log_exp, Real.log_rpow hρ, Real.log_rpow hqd, Real.log_rpow hqv]
  unfold equilibriumTemperature
  change A ^ (1 / mixtureCv c qd qv ql qi) = _
  rw [Real.rpow_def_of_pos hA, hlogA, one_div, div_eq_mul_inv]

/-- Positivity of equilibrium temperature for positive density and gas mass fractions. -/
theorem equilibriumTemperature_pos (c : MoistThermoConstants) {ρ qd qv ql qi : ℝ}
    (η : ℝ) (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv) :
    0 < equilibriumTemperature c ρ η qd qv ql qi := by
  rw [equilibriumTemperature_eq_exp c η hρ hqd hqv]
  exact Real.exp_pos _

/-- Evaluating `equilibriumTemperature` at total mixture entropy recovers `T`. -/
theorem equilibriumTemperature_totalEntropy (c : MoistThermoConstants) {T ρ qd qv ql qi : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv)
    (hCv : 0 < mixtureCv c qd qv ql qi) :
    equilibriumTemperature c ρ
        (qd * dryEntropy c T ρ qd + qv * vapourEntropy c T ρ qv +
          ql * liquidEntropy c T + qi * iceEntropy c T)
        qd qv ql qi = T := by
  rw [equilibriumTemperature_eq_exp c _ hρ hqd hqv]
  dsimp [logEntropyNumerator]
  rw [totalEntropy_eq c ql qi hT hρ hqd hqv]
  have hCv_ne : mixtureCv c qd qv ql qi ≠ 0 := hCv.ne'
  have hnum : (mixtureCv c qd qv ql qi * Real.log T - mixtureR c qd qv * Real.log ρ -
      qd * c.Rd * Real.log qd - qv * c.Rv * Real.log qv +
      (qd * refDryEntropy c + qv * refVapourEntropy c +
        ql * refLiquidEntropy c + qi * refIceEntropy c) -
      (qd * refDryEntropy c + qv * refVapourEntropy c +
        ql * refLiquidEntropy c + qi * refIceEntropy c) +
      mixtureR c qd qv * Real.log ρ + c.Rd * qd * Real.log qd + c.Rv * qv * Real.log qv) /
      mixtureCv c qd qv ql qi = Real.log T := by
    field_simp
    ring
  rw [hnum, Real.exp_log hT]

/-- Evaluating `combinedInternalEnergy` at total mixture entropy equals the mass-weighted sum
of component internal energies. -/
theorem combinedInternalEnergy_totalEntropy (c : MoistThermoConstants) {T ρ qd qv ql qi : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv)
    (hCv : 0 < mixtureCv c qd qv ql qi) :
    combinedInternalEnergy c ρ
        (qd * dryEntropy c T ρ qd + qv * vapourEntropy c T ρ qv +
          ql * liquidEntropy c T + qi * iceEntropy c T)
        qd qv ql qi =
      qd * dryInternalEnergy c ρ (dryEntropy c T ρ qd) qd +
        qv * vapourInternalEnergy c ρ (vapourEntropy c T ρ qv) qv +
        ql * liquidInternalEnergy c (liquidEntropy c T) +
        qi * iceInternalEnergy c (iceEntropy c T) := by
  rw [combinedInternalEnergy_eq_temperature,
    equilibriumTemperature_totalEntropy c hT hρ hqd hqv hCv,
    dryInternalEnergy_dryEntropy c hT hρ hqd,
    vapourInternalEnergy_vapourEntropy c hT hρ hqv,
    liquidInternalEnergy_liquidEntropy c hT,
    iceInternalEnergy_iceEntropy c hT]
  unfold mixtureCv
  ring

private lemma hasDerivAt_expRatio_add {C N L : ℝ → ℝ} {C' N' L' x : ℝ}
    (hC : HasDerivAt C C' x) (hN : HasDerivAt N N' x) (hL : HasDerivAt L L' x)
    (hCx : C x ≠ 0) :
    HasDerivAt (fun t ↦ C t * Real.exp (N t / C t) + L t)
      (Real.exp (N x / C x) * (N' + (1 - N x / C x) * C') + L') x := by
  have hdiv : HasDerivAt (fun t ↦ N t / C t) ((N' * C x - N x * C') / (C x) ^ 2) x :=
    hN.div hC hCx
  have hexp : HasDerivAt (fun t ↦ Real.exp (N t / C t))
      (Real.exp (N x / C x) * ((N' * C x - N x * C') / (C x) ^ 2)) x := by
    exact (Real.hasDerivAt_exp (N x / C x)).comp x hdiv
  have hprod : HasDerivAt (fun t ↦ C t * Real.exp (N t / C t) + L t)
      (C' * Real.exp (N x / C x) +
        C x * (Real.exp (N x / C x) * ((N' * C x - N x * C') / (C x) ^ 2)) + L') x :=
    (hC.mul hexp).add hL
  have hval : C' * Real.exp (N x / C x) +
      C x * (Real.exp (N x / C x) * ((N' * C x - N x * C') / (C x) ^ 2)) + L' =
      Real.exp (N x / C x) * (N' + (1 - N x / C x) * C') + L' := by
    field_simp
    ring
  rwa [hval] at hprod

private lemma hasDerivAt_mul_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x := by
  have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
  have hval : 1 * Real.log x + id x * x⁻¹ = Real.log x + 1 := by
    dsimp only [id]
    field_simp
  rw [hval] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_combinedInternalEnergy_along (c : MoistThermoConstants)
    {ρf ηf qdf qvf qlf qif : ℝ → ℝ} {ρ' η' qd' qv' ql' qi' x : ℝ}
    (hρf : HasDerivAt ρf ρ' x) (hηf : HasDerivAt ηf η' x)
    (hqdf : HasDerivAt qdf qd' x) (hqvf : HasDerivAt qvf qv' x)
    (hqlf : HasDerivAt qlf ql' x) (hqif : HasDerivAt qif qi' x)
    (hρ : 0 < ρf x) (hqd : 0 < qdf x) (hqv : 0 < qvf x)
    (hCv : 0 < mixtureCv c (qdf x) (qvf x) (qlf x) (qif x)) :
    let T := equilibriumTemperature c (ρf x) (ηf x) (qdf x) (qvf x) (qlf x) (qif x)
    HasDerivAt (fun t ↦ combinedInternalEnergy c (ρf t) (ηf t) (qdf t) (qvf t) (qlf t) (qif t))
      ((mixturePressure c (ρf x) T (qdf x) (qvf x) / (ρf x) ^ 2) * ρ' +
        T * η' +
        dryGibbs c (ρf x) T (qdf x) * qd' +
        vapourGibbs c (ρf x) T (qvf x) * qv' +
        liquidGibbs c T * ql' +
        iceGibbs c T * qi')
      x := by
  intro T
  have hT_eq : T = Real.exp
      (logEntropyNumerator c (ρf x) (ηf x) (qdf x) (qvf x) (qlf x) (qif x) /
        mixtureCv c (qdf x) (qvf x) (qlf x) (qif x)) :=
    equilibriumTemperature_eq_exp c (ηf x) hρ hqd hqv
  have hlogT : Real.log T =
      logEntropyNumerator c (ρf x) (ηf x) (qdf x) (qvf x) (qlf x) (qif x) /
        mixtureCv c (qdf x) (qvf x) (qlf x) (qif x) := by
    rw [hT_eq, Real.log_exp]
  have hC : HasDerivAt (fun t ↦ mixtureCv c (qdf t) (qvf t) (qlf t) (qif t))
      (qd' * c.Cvd + qv' * c.Cvv + ql' * c.Cl + qi' * c.Ci) x :=
    (((hqdf.mul_const c.Cvd).add (hqvf.mul_const c.Cvv)).add (hqlf.mul_const c.Cl)).add
      (hqif.mul_const c.Ci)
  have hN1 : HasDerivAt (fun t ↦ ηf t - (qdf t * refDryEntropy c + qvf t * refVapourEntropy c +
      qlf t * refLiquidEntropy c + qif t * refIceEntropy c))
      (η' - (qd' * refDryEntropy c + qv' * refVapourEntropy c +
        ql' * refLiquidEntropy c + qi' * refIceEntropy c)) x :=
    hηf.sub ((((hqdf.mul_const _).add (hqvf.mul_const _)).add (hqlf.mul_const _)).add
      (hqif.mul_const _))
  have hlogρ : HasDerivAt (fun t ↦ Real.log (ρf t)) ((ρf x)⁻¹ * ρ') x :=
    (Real.hasDerivAt_log hρ.ne').comp x hρf
  have hN2 : HasDerivAt (fun t ↦ mixtureR c (qdf t) (qvf t) * Real.log (ρf t))
      ((qd' * c.Rd + qv' * c.Rv) * Real.log (ρf x) +
        mixtureR c (qdf x) (qvf x) * ((ρf x)⁻¹ * ρ')) x :=
    ((hqdf.mul_const c.Rd).add (hqvf.mul_const c.Rv)).mul hlogρ
  have hN3 : HasDerivAt (fun t ↦ c.Rd * qdf t * Real.log (qdf t))
      (c.Rd * ((Real.log (qdf x) + 1) * qd')) x := by
    have hm := ((hasDerivAt_mul_log hqd).comp x hqdf).const_mul c.Rd
    refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Function.comp_apply]
    ring
  have hN4 : HasDerivAt (fun t ↦ c.Rv * qvf t * Real.log (qvf t))
      (c.Rv * ((Real.log (qvf x) + 1) * qv')) x := by
    have hm := ((hasDerivAt_mul_log hqv).comp x hqvf).const_mul c.Rv
    refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Function.comp_apply]
    ring
  have hN : HasDerivAt (fun t ↦ logEntropyNumerator c (ρf t) (ηf t) (qdf t) (qvf t) (qlf t) (qif t))
      (η' - (qd' * refDryEntropy c + qv' * refVapourEntropy c +
          ql' * refLiquidEntropy c + qi' * refIceEntropy c) +
        ((qd' * c.Rd + qv' * c.Rv) * Real.log (ρf x) +
          mixtureR c (qdf x) (qvf x) * ((ρf x)⁻¹ * ρ')) +
        c.Rd * ((Real.log (qdf x) + 1) * qd') +
        c.Rv * ((Real.log (qvf x) + 1) * qv')) x := by
    have hs := ((hN1.add hN2).add hN3).add hN4
    refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, logEntropyNumerator]
  have hL : HasDerivAt (fun t ↦ qvf t * c.Ls00 + qlf t * c.Lf00)
      (qv' * c.Ls00 + ql' * c.Lf00) x :=
    (hqvf.mul_const c.Ls00).add (hqlf.mul_const c.Lf00)
  have h := hasDerivAt_expRatio_add hC hN hL hCv.ne'
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  have hρv0 : c.ρv0 ≠ 0 := c.hρv0.ne'
  have hρ_ne : ρf x ≠ 0 := hρ.ne'
  have hval : Real.exp (logEntropyNumerator c (ρf x) (ηf x) (qdf x) (qvf x) (qlf x) (qif x) /
        mixtureCv c (qdf x) (qvf x) (qlf x) (qif x)) *
      (η' - (qd' * refDryEntropy c + qv' * refVapourEntropy c +
          ql' * refLiquidEntropy c + qi' * refIceEntropy c) +
        ((qd' * c.Rd + qv' * c.Rv) * Real.log (ρf x) +
          mixtureR c (qdf x) (qvf x) * ((ρf x)⁻¹ * ρ')) +
        c.Rd * ((Real.log (qdf x) + 1) * qd') +
        c.Rv * ((Real.log (qvf x) + 1) * qv') +
        (1 - logEntropyNumerator c (ρf x) (ηf x) (qdf x) (qvf x) (qlf x) (qif x) /
          mixtureCv c (qdf x) (qvf x) (qlf x) (qif x)) *
          (qd' * c.Cvd + qv' * c.Cvv + ql' * c.Cl + qi' * c.Ci)) +
      (qv' * c.Ls00 + ql' * c.Lf00) =
      (mixturePressure c (ρf x) T (qdf x) (qvf x) / (ρf x) ^ 2) * ρ' +
        T * η' + dryGibbs c (ρf x) T (qdf x) * qd' +
        vapourGibbs c (ρf x) T (qvf x) * qv' + liquidGibbs c T * ql' + iceGibbs c T * qi' := by
    rw [← hT_eq, ← hlogT, refDryEntropy_eq, refVapourEntropy_eq, refLiquidEntropy_eq,
      refIceEntropy_eq]
    unfold mixturePressure dryGibbs vapourGibbs liquidGibbs iceGibbs MoistThermoConstants.Cpv
    rw [Real.log_div (equilibriumTemperature_pos c (ηf x) hρ hqd hqv).ne' hT0,
      Real.log_div (mul_pos hqv hρ).ne' hρv0, Real.log_mul hqd.ne' hρ.ne',
      Real.log_mul hqv.ne' hρ.ne']
    dsimp [T]
    field_simp
    ring
  rw [hval] at h
  refine h.congr_of_eventuallyEq ?_
  have hev1 : ∀ᶠ t in nhds x, 0 < ρf t := hρf.continuousAt.eventually (lt_mem_nhds hρ)
  have hev2 : ∀ᶠ t in nhds x, 0 < qdf t := hqdf.continuousAt.eventually (lt_mem_nhds hqd)
  have hev3 : ∀ᶠ t in nhds x, 0 < qvf t := hqvf.continuousAt.eventually (lt_mem_nhds hqv)
  filter_upwards [hev1, hev2, hev3] with t hρt hqdt hqvt
  rw [combinedInternalEnergy_eq_temperature, equilibriumTemperature_eq_exp c (ηf t) hρt hqdt hqvt]
  ring

/-- Fundamental thermodynamic derivative $(\partial u / \partial \eta)_{\rho, q^j} = T$. -/
theorem hasDerivAt_combinedInternalEnergy_entropy (c : MoistThermoConstants)
    {ρ η qd qv ql qi : ℝ} (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv)
    (hCv : 0 < mixtureCv c qd qv ql qi) :
    HasDerivAt (fun η' ↦ combinedInternalEnergy c ρ η' qd qv ql qi)
      (equilibriumTemperature c ρ η qd qv ql qi) η := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 η := hasDerivAt_id η
  have h := hasDerivAt_combinedInternalEnergy_along c
    (hasDerivAt_const η ρ) hid (hasDerivAt_const η qd) (hasDerivAt_const η qv)
    (hasDerivAt_const η ql) (hasDerivAt_const η qi) hρ hqd hqv hCv
  convert h using 1
  ring

/-- Fundamental thermodynamic derivative
$(\partial u / \partial \rho)_{\eta, q^j} = R^* T / \rho = p / \rho^2$. -/
theorem hasDerivAt_combinedInternalEnergy_density (c : MoistThermoConstants)
    {ρ η qd qv ql qi : ℝ} (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv)
    (hCv : 0 < mixtureCv c qd qv ql qi) :
    HasDerivAt (fun ρ' ↦ combinedInternalEnergy c ρ' η qd qv ql qi)
      (mixturePressure c ρ (equilibriumTemperature c ρ η qd qv ql qi) qd qv / ρ ^ 2) ρ := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 ρ := hasDerivAt_id ρ
  have h := hasDerivAt_combinedInternalEnergy_along c
    hid (hasDerivAt_const ρ η) (hasDerivAt_const ρ qd) (hasDerivAt_const ρ qv)
    (hasDerivAt_const ρ ql) (hasDerivAt_const ρ qi) hρ hqd hqv hCv
  convert h using 1
  ring

/-- Partial derivative $\partial u / \partial q^d = g^d$ of the combined potential. -/
theorem hasDerivAt_combinedInternalEnergy_qd (c : MoistThermoConstants)
    {ρ η qd qv ql qi : ℝ} (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv)
    (hCv : 0 < mixtureCv c qd qv ql qi) :
    HasDerivAt (fun qd' ↦ combinedInternalEnergy c ρ η qd' qv ql qi)
      (dryGibbs c ρ (equilibriumTemperature c ρ η qd qv ql qi) qd) qd := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 qd := hasDerivAt_id qd
  have h := hasDerivAt_combinedInternalEnergy_along c
    (hasDerivAt_const qd ρ) (hasDerivAt_const qd η) hid (hasDerivAt_const qd qv)
    (hasDerivAt_const qd ql) (hasDerivAt_const qd qi) hρ hqd hqv hCv
  convert h using 1
  ring

/-- Partial derivative $\partial u / \partial q^v = g^v$ of the combined potential. -/
theorem hasDerivAt_combinedInternalEnergy_qv (c : MoistThermoConstants)
    {ρ η qd qv ql qi : ℝ} (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv)
    (hCv : 0 < mixtureCv c qd qv ql qi) :
    HasDerivAt (fun qv' ↦ combinedInternalEnergy c ρ η qd qv' ql qi)
      (vapourGibbs c ρ (equilibriumTemperature c ρ η qd qv ql qi) qv) qv := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 qv := hasDerivAt_id qv
  have h := hasDerivAt_combinedInternalEnergy_along c
    (hasDerivAt_const qv ρ) (hasDerivAt_const qv η) (hasDerivAt_const qv qd) hid
    (hasDerivAt_const qv ql) (hasDerivAt_const qv qi) hρ hqd hqv hCv
  convert h using 1
  ring

/-- Partial derivative $\partial u / \partial q^l = g^l$ of the combined potential. -/
theorem hasDerivAt_combinedInternalEnergy_ql (c : MoistThermoConstants)
    {ρ η qd qv ql qi : ℝ} (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv)
    (hCv : 0 < mixtureCv c qd qv ql qi) :
    HasDerivAt (fun ql' ↦ combinedInternalEnergy c ρ η qd qv ql' qi)
      (liquidGibbs c (equilibriumTemperature c ρ η qd qv ql qi)) ql := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 ql := hasDerivAt_id ql
  have h := hasDerivAt_combinedInternalEnergy_along c
    (hasDerivAt_const ql ρ) (hasDerivAt_const ql η) (hasDerivAt_const ql qd)
    (hasDerivAt_const ql qv) hid (hasDerivAt_const ql qi) hρ hqd hqv hCv
  convert h using 1
  ring

/-- Partial derivative $\partial u / \partial q^i = g^i$ of the combined potential. -/
theorem hasDerivAt_combinedInternalEnergy_qi (c : MoistThermoConstants)
    {ρ η qd qv ql qi : ℝ} (hρ : 0 < ρ) (hqd : 0 < qd) (hqv : 0 < qv)
    (hCv : 0 < mixtureCv c qd qv ql qi) :
    HasDerivAt (fun qi' ↦ combinedInternalEnergy c ρ η qd qv ql qi')
      (iceGibbs c (equilibriumTemperature c ρ η qd qv ql qi)) qi := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 qi := hasDerivAt_id qi
  have h := hasDerivAt_combinedInternalEnergy_along c
    (hasDerivAt_const qi ρ) (hasDerivAt_const qi η) (hasDerivAt_const qi qd)
    (hasDerivAt_const qi qv) (hasDerivAt_const qi ql) hid hρ hqd hqv hCv
  convert h using 1
  ring

/-- Constrained phase derivative $\partial u / \partial q^l = g^l - g^v$ along
$q^v = q_w - q^l - q^i$ (Appendix A.3, Eq. 83). -/
theorem hasDerivAt_combinedInternalEnergy_constrained_ql (c : MoistThermoConstants)
    {ρ η qw ql qi : ℝ} (hρ : 0 < ρ) (hqd : 0 < 1 - qw) (hqv : 0 < qw - ql - qi)
    (hCv : 0 < mixtureCv c (1 - qw) (qw - ql - qi) ql qi) :
    HasDerivAt
      (fun ql' ↦ combinedInternalEnergy c ρ η (1 - qw) (qw - ql' - qi) ql' qi)
      (liquidGibbs c (equilibriumTemperature c ρ η (1 - qw) (qw - ql - qi) ql qi) -
        vapourGibbs c ρ (equilibriumTemperature c ρ η (1 - qw) (qw - ql - qi) ql qi)
          (qw - ql - qi))
      ql := by
  have hqv_lin : HasDerivAt (fun ql' ↦ qw - ql' - qi) (-1) ql := by
    have h0 : HasDerivAt (fun ql' : ℝ ↦ (qw - qi) - ql') (0 - 1) ql :=
      (hasDerivAt_const ql (qw - qi)).sub (hasDerivAt_id ql)
    convert h0 using 1
    · ext ql'; ring
    · ring
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 ql := hasDerivAt_id ql
  have h := hasDerivAt_combinedInternalEnergy_along c
    (hasDerivAt_const ql ρ) (hasDerivAt_const ql η) (hasDerivAt_const ql (1 - qw))
    hqv_lin hid (hasDerivAt_const ql qi) hρ hqd hqv hCv
  convert h using 1
  ring

/-- Constrained phase derivative $\partial u / \partial q^i = g^i - g^v$ along
$q^v = q_w - q^l - q^i$ (Appendix A.3, Eq. 84). -/
theorem hasDerivAt_combinedInternalEnergy_constrained_qi (c : MoistThermoConstants)
    {ρ η qw ql qi : ℝ} (hρ : 0 < ρ) (hqd : 0 < 1 - qw) (hqv : 0 < qw - ql - qi)
    (hCv : 0 < mixtureCv c (1 - qw) (qw - ql - qi) ql qi) :
    HasDerivAt
      (fun qi' ↦ combinedInternalEnergy c ρ η (1 - qw) (qw - ql - qi') ql qi')
      (iceGibbs c (equilibriumTemperature c ρ η (1 - qw) (qw - ql - qi) ql qi) -
        vapourGibbs c ρ (equilibriumTemperature c ρ η (1 - qw) (qw - ql - qi) ql qi)
          (qw - ql - qi))
      qi := by
  have hqv_lin : HasDerivAt (fun qi' ↦ qw - ql - qi') (-1) qi := by
    have h0 : HasDerivAt (fun qi' : ℝ ↦ (qw - ql) - qi') (0 - 1) qi :=
      (hasDerivAt_const qi (qw - ql)).sub (hasDerivAt_id qi)
    convert h0 using 1
    ring
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 qi := hasDerivAt_id qi
  have h := hasDerivAt_combinedInternalEnergy_along c
    (hasDerivAt_const qi ρ) (hasDerivAt_const qi η) (hasDerivAt_const qi (1 - qw))
    hqv_lin (hasDerivAt_const qi ql) hid hρ hqd hqv hCv
  convert h using 1
  ring

/-! ### Triple-Point Equilibrium (Appendix A.3.1) -/

/-- At reference temperature $T_0$, liquid water has zero Gibbs potential: $g^l(T_0) = 0$. -/
theorem liquidGibbs_T0 (c : MoistThermoConstants) : liquidGibbs c c.T0 = 0 := by
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  unfold liquidGibbs
  rw [div_self hT0, Real.log_one]
  ring

/-- At reference temperature $T_0$, ice has zero Gibbs potential: $g^i(T_0) = 0$. -/
theorem iceGibbs_T0 (c : MoistThermoConstants) : iceGibbs c c.T0 = 0 := by
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  unfold iceGibbs
  rw [div_self hT0, Real.log_one]
  ring

/-- For $T > 0$, ice Gibbs potential vanishes if and only if $T = T_0$. -/
theorem iceGibbs_eq_zero_iff (c : MoistThermoConstants) {T : ℝ} (hT : 0 < T) :
    iceGibbs c T = 0 ↔ T = c.T0 := by
  unfold iceGibbs
  have hcoeff : -c.Ci * T ≠ 0 := mul_ne_zero (neg_ne_zero.mpr c.hCi.ne') hT.ne'
  have hTT0 : 0 < T / c.T0 := div_pos hT c.hT0
  rw [mul_eq_zero, or_iff_right hcoeff, Real.log_eq_zero]
  constructor
  · intro h
    have hdiv : T / c.T0 = 1 :=
      (h.resolve_left hTT0.ne').resolve_right (by linarith)
    exact (div_eq_one_iff_eq c.hT0.ne').mp hdiv
  · intro hTeq
    subst hTeq
    right; left
    exact div_self c.hT0.ne'

/-- Simultaneous vanishing of liquid and ice Gibbs potentials characterizes $T = T_0$. -/
theorem triplePoint_temperature_iff (c : MoistThermoConstants) {T : ℝ} (hT : 0 < T) :
    (liquidGibbs c T = 0 ∧ iceGibbs c T = 0) ↔ T = c.T0 := by
  constructor
  · intro ⟨_, hi⟩
    exact (iceGibbs_eq_zero_iff c hT).mp hi
  · intro hTeq
    subst hTeq
    exact ⟨liquidGibbs_T0 c, iceGibbs_T0 c⟩

/-- At $T = T_0$, water vapour has zero Gibbs potential if and only if $q^v = \rho^v_0 / \rho$
(Appendix A.3.1). -/
theorem vapourGibbs_T0_eq_zero_iff (c : MoistThermoConstants) {ρ qv : ℝ}
    (hρ : 0 < ρ) (hqv : 0 < qv) :
    vapourGibbs c ρ c.T0 qv = 0 ↔ qv = c.ρv0 / ρ := by
  have hT0 : c.T0 ≠ 0 := c.hT0.ne'
  have hcoeff : c.Rv * c.T0 ≠ 0 := mul_ne_zero c.hRv.ne' hT0
  have harg : 0 < qv * ρ / c.ρv0 := div_pos (mul_pos hqv hρ) c.hρv0
  unfold vapourGibbs
  rw [div_self hT0, Real.log_one]
  have hsimp : -c.Cvv * c.T0 * 0 + c.Rv * c.T0 * Real.log (qv * ρ / c.ρv0) +
      c.Ls00 * (1 - 1) = c.Rv * c.T0 * Real.log (qv * ρ / c.ρv0) := by ring
  rw [hsimp, mul_eq_zero, or_iff_right hcoeff, Real.log_eq_zero]
  constructor
  · intro h
    have h1 : qv * ρ / c.ρv0 = 1 :=
      (h.resolve_left harg.ne').resolve_right (by linarith)
    have h2 : qv * ρ = c.ρv0 := (div_eq_one_iff_eq c.hρv0.ne').mp h1
    exact eq_div_of_mul_eq hρ.ne' h2
  · intro hqv_eq
    right; left
    rw [hqv_eq, div_mul_cancel₀ _ hρ.ne', div_self c.hρv0.ne']

/-- Solving the linear entropy-and-water conservation system at the triple point $T = T_0$
($q_w = q^v + q^l + q^i$, $\eta = \sum_j q^j \eta^j(T_0)$) uniquely determines the liquid and ice
mass fractions $(q^l, q^i)$ whenever $\eta^l(T_0) \ne \eta^i(T_0)$ (Appendix A.3.1). -/
theorem triplePoint_condensate_fractions (c : MoistThermoConstants)
    {ρ η qw qd qv ql qi : ℝ}
    (hdet : liquidEntropy c c.T0 - iceEntropy c c.T0 ≠ 0)
    (hqw : qw = qv + ql + qi)
    (hη : η = qd * dryEntropy c c.T0 ρ qd + qv * vapourEntropy c c.T0 ρ qv +
      ql * liquidEntropy c c.T0 + qi * iceEntropy c c.T0) :
    ql = (η - qd * dryEntropy c c.T0 ρ qd - qv * vapourEntropy c c.T0 ρ qv -
        (qw - qv) * iceEntropy c c.T0) /
      (liquidEntropy c c.T0 - iceEntropy c c.T0) ∧
    qi = (qw - qv) - ql := by
  have hqi : qi = (qw - qv) - ql := by linarith
  have hnum : ql * (liquidEntropy c c.T0 - iceEntropy c c.T0) =
      η - qd * dryEntropy c c.T0 ρ qd - qv * vapourEntropy c c.T0 ρ qv -
        (qw - qv) * iceEntropy c c.T0 := by
    rw [hη, hqw]
    ring
  exact ⟨eq_div_of_mul_eq hdet hnum, hqi⟩

/-! ### Pressure-Gradient Thermodynamic Identity (Section 2.2, Eq. 11) -/

/-- Fréchet derivative of specific enthalpy $h = u + p / \rho$ when
$\nabla u = (p / \rho^2) \nabla \rho + T \nabla \eta + \mu_w \nabla q_w$ and $\rho(x) \ne 0$. -/
theorem hasFDerivAt_enthalpy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u p ρ : E → ℝ} {du dp dρ dη dqw : E →L[ℝ] ℝ} {T_val μw_val : ℝ} {x : E}
    (hu : HasFDerivAt u du x) (hp : HasFDerivAt p dp x) (hρ : HasFDerivAt ρ dρ x)
    (hρ_ne : ρ x ≠ 0)
    (hGibbs : du = (p x / (ρ x) ^ 2) • dρ + T_val • dη + μw_val • dqw) :
    HasFDerivAt (fun y ↦ u y + p y / ρ y)
      ((1 / ρ x) • dp + T_val • dη + μw_val • dqw) x := by
  have hinv : HasFDerivAt (fun y ↦ (ρ y)⁻¹) (-((ρ x) ^ 2)⁻¹ • dρ) x :=
    (hasDerivAt_inv hρ_ne).comp_hasFDerivAt x hρ
  have hdiv : HasFDerivAt (fun y ↦ p y / ρ y)
      (p x • (-((ρ x) ^ 2)⁻¹ • dρ) + (ρ x)⁻¹ • dp) x := by
    refine (hp.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.mul_apply, div_eq_mul_inv]
  have h := hu.add hdiv
  convert h using 1
  ext v
  rw [hGibbs]
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Pressure-gradient thermodynamic decomposition (Section 2.2, Eq. 11):
if $h = u + p / \rho$ and $\nabla u = (p / \rho^2)\nabla \rho + T\nabla \eta + \mu_w\nabla q_w$
with $\rho(x) \ne 0$, then
$$\frac{1}{\rho}\nabla p = \nabla(h - T\eta - q_w\mu_w) + \eta\nabla T + q_w\nabla \mu_w.$$ -/
theorem pressure_grad_decomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u p ρ η qw T μw : E → ℝ} {du dp dρ dη dqw dT dμw : E →L[ℝ] ℝ} {x : E}
    (hu : HasFDerivAt u du x) (hp : HasFDerivAt p dp x) (hρ : HasFDerivAt ρ dρ x)
    (hη : HasFDerivAt η dη x) (hqw : HasFDerivAt qw dqw x)
    (hT : HasFDerivAt T dT x) (hμw : HasFDerivAt μw dμw x)
    (hρ_ne : ρ x ≠ 0)
    (hGibbs : du = (p x / (ρ x) ^ 2) • dρ + T x • dη + μw x • dqw) :
    (1 / ρ x) • fderiv ℝ p x =
      fderiv ℝ (fun y ↦ (u y + p y / ρ y) - T y * η y - qw y * μw y) x +
        η x • fderiv ℝ T x + qw x • fderiv ℝ μw x := by
  have hh := hasFDerivAt_enthalpy hu hp hρ hρ_ne hGibbs
  have hG : HasFDerivAt (fun y ↦ (u y + p y / ρ y) - T y * η y - qw y * μw y)
      ((1 / ρ x) • dp - η x • dT - qw x • dμw) x := by
    have hsub := (hh.sub (hT.mul hη)).sub (hqw.mul hμw)
    convert hsub using 1
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [hG.fderiv, hp.fderiv, hT.fderiv, hμw.fderiv]
  abel

/-! ### Intended-Domain Non-Vacuity Check at the Triple Point -/

/-- Non-vacuity witness on `standardMoistConstants` at $T = T_0 = 273.15\,\mathrm{K}$ and
$\rho = 1\,\mathrm{kg\,m^{-3}}$ with all three water phases present: all three water Gibbs
potentials vanish, `equilibriumTemperature` recovers $T_0$, and the phase-fraction derivatives
$\partial u / \partial q^l = g^l - g^v = 0$ and $\partial u / \partial q^i = g^i - g^v = 0$
are jointly satisfied. -/
theorem triplePoint_standardMoistConstants_nonvacuous :
    let c := standardMoistConstants
    let ρ : ℝ := 1
    let T : ℝ := c.T0
    let qv : ℝ := c.ρv0
    let ql : ℝ := 0.005
    let qi : ℝ := 0.005
    let qw : ℝ := qv + ql + qi
    let qd : ℝ := 1 - qw
    let η : ℝ := qd * dryEntropy c T ρ qd + qv * vapourEntropy c T ρ qv +
      ql * liquidEntropy c T + qi * iceEntropy c T
    0 < ρ ∧ 0 < T ∧ 0 < qd ∧ 0 < qv ∧ 0 < ql ∧ 0 < qi ∧
      qd + qv + ql + qi = 1 ∧
      vapourGibbs c ρ T qv = 0 ∧ liquidGibbs c T = 0 ∧ iceGibbs c T = 0 ∧
      equilibriumTemperature c ρ η qd qv ql qi = T ∧
      HasDerivAt (fun ql' ↦ combinedInternalEnergy c ρ η (1 - qw) (qw - ql' - qi) ql' qi) 0 ql ∧
      HasDerivAt (fun qi' ↦ combinedInternalEnergy c ρ η (1 - qw) (qw - ql - qi') ql qi') 0 qi := by
  intro c ρ T qv ql qi qw qd η
  have hρ : 0 < ρ := by dsimp [ρ]; norm_num
  have hT : 0 < T := c.hT0
  have hqd : 0 < qd := by dsimp [qd, qw, qv, ql, qi, c, standardMoistConstants]; norm_num
  have hqv : 0 < qv := c.hρv0
  have hql : 0 < ql := by dsimp [ql]; norm_num
  have hqi : 0 < qi := by dsimp [qi]; norm_num
  have hsum : qd + qv + ql + qi = 1 := by dsimp [qd, qw]; ring
  have hCv : 0 < mixtureCv c qd qv ql qi := by
    unfold mixtureCv
    have := c.hCvd; have := c.hCvv; have := c.hCl; have := c.hCi
    positivity
  have hgv : vapourGibbs c ρ T qv = 0 :=
    (vapourGibbs_T0_eq_zero_iff c hρ hqv).mpr (by dsimp [qv, ρ]; ring)
  have hgl : liquidGibbs c T = 0 := liquidGibbs_T0 c
  have hgi : iceGibbs c T = 0 := iceGibbs_T0 c
  have hTeq : equilibriumTemperature c ρ η qd qv ql qi = T :=
    equilibriumTemperature_totalEntropy c hT hρ hqd hqv hCv
  have hqd_w : 0 < 1 - qw := hqd
  have hqv_w : 0 < qw - ql - qi := by
    have : qw - ql - qi = qv := by dsimp [qw]; ring
    rwa [this]
  have hCv_w : 0 < mixtureCv c (1 - qw) (qw - ql - qi) ql qi := by
    have h1 : 1 - qw = qd := rfl
    have h2 : qw - ql - qi = qv := by dsimp [qw]; ring
    rw [h1, h2]
    exact hCv
  have hdl := hasDerivAt_combinedInternalEnergy_constrained_ql c (η := η) hρ hqd_w hqv_w hCv_w
  have hdi := hasDerivAt_combinedInternalEnergy_constrained_qi c (η := η) hρ hqd_w hqv_w hCv_w
  have hT_w : equilibriumTemperature c ρ η (1 - qw) (qw - ql - qi) ql qi = T := by
    have h1 : 1 - qw = qd := rfl
    have h2 : qw - ql - qi = qv := by dsimp [qw]; ring
    rw [h1, h2]
    exact hTeq
  have hqv_w_eq : qw - ql - qi = qv := by dsimp [qw]; ring
  rw [hT_w, hqv_w_eq, hgl, hgv, sub_self] at hdl
  rw [hT_w, hqv_w_eq, hgi, hgv, sub_self] at hdi
  exact ⟨hρ, hT, hqd, hqv, hql, hqi, hsum, hgv, hgl, hgi, hTeq, hdl, hdi⟩

end

end Papers.arxiv_2411_07562
