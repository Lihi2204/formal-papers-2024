module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M.
   C. Correia, Michael Grinfeld, "Travelling waves in a dispersion-saturating diffusion
   equation", arXiv:2408.14631, https://arxiv.org/abs/2408.14631. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Travelling Waves in a Dispersion-Saturating Diffusion Equation

Core definitions for the generalized Rosenau-KdV equation, travelling wave reductions, phase-plane
vector fields, linearization eigenvalues, minimal diffusive thresholds, zero-dispersion critical
thresholds, Hadeler-Rothe functionals, and the Cauchy entropy-convergence conjecture.

## Main declarations

- `waveSpeed`, `reactionG`, `maxNegG`, `rosenauFlux`, `twSysField`.
- `IsMonotoneTravellingWaveSol`, `IsMonotoneTravellingWave`, `wavePhaseProfile`, `negPhaseSlope`.
- `linearThreshold`, `chiPlus`, `chiMinus`, `thetaPlus`, `ApproachesMainDirection`,
  `ApproachesSideDirection`, `epsMin`, `epsTilde`, `deltaAlpha`, `IsLinearlyDetermined`,
  `IsNonlinearlyDetermined`.
- `IsZeroDispersionMonotoneTWSol`, `IsZeroDispersionMonotoneTW`, `epsMinZeroDisp`,
  `hadelerRotheH`, `ampMaxA`, `sideApproxMaxIntegral`, `muBound`.
- `IsRosenauKdVCauchySol`, `rosenauKdVCauchyEntropyConjecture`.

## Source correspondence

- `MBCG.tex`,
  `\label{epst}` (arXiv:2408.14631):
  - `(\ref{lambda})`, `(\ref{gv})`: `waveSpeed`, `reactionG`.
  - `(\ref{tw2})`, `(\ref{twsys})`: `IsMonotoneTravellingWaveSol`, `IsMonotoneTravellingWave`,
    `twSysField`.
  - `(\ref{e0})`, `(\ref{eigs})`: `linearThreshold`, `chiPlus`, `chiMinus`, `thetaPlus`.
  - `(\ref{feq})`, `(\ref{epstilde})`: `wavePhaseProfile`, `negPhaseSlope`, `epsMin`, `epsTilde`.
  - `(\ref{tw3})`, `(\ref{emin2})`, `(\ref{S})`: `IsZeroDispersionMonotoneTW`, `epsMinZeroDisp`,
    `hadelerRotheH`, `maxNegG`.
  - Conjecture (`MBCG.tex:1487-1493`), `\label{epst}`: `IsRosenauKdVCauchySol`,
    `rosenauKdVCauchyEntropyConjecture`, `ampMaxA`, `sideApproxMaxIntegral`, `muBound`.

For formalization notes on downstream quantitative statements, see
`Papers/arxiv_2408_14631/README.md`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14631

/-- Rankine-Hugoniot wave speed `\lambda = (f(u_+) - f(u_-)) / (u_+ - u_-)`. -/
noncomputable def waveSpeed (f : ℝ → ℝ) (uPlus uMinus : ℝ) : ℝ :=
  (f uPlus - f uMinus) / (uPlus - uMinus)

theorem waveSpeed_def (f : ℝ → ℝ) (uPlus uMinus : ℝ) :
    waveSpeed f uPlus uMinus = (f uPlus - f uMinus) / (uPlus - uMinus) := by
  unfold waveSpeed; rfl

@[simp, grind =]
theorem waveSpeed_apply (f : ℝ → ℝ) (uPlus uMinus : ℝ) :
    waveSpeed f uPlus uMinus = (f uPlus - f uMinus) / (uPlus - uMinus) := by
  unfold waveSpeed; rfl

/-- Monostable reaction-flux function `g(v) = f(v) - f(u_-) - \lambda (v - u_-)`. -/
noncomputable def reactionG (f : ℝ → ℝ) (uPlus uMinus v : ℝ) : ℝ :=
  f v - f uMinus - waveSpeed f uPlus uMinus * (v - uMinus)

theorem reactionG_def (f : ℝ → ℝ) (uPlus uMinus : ℝ) :
    reactionG f uPlus uMinus =
      fun v ↦ f v - f uMinus - waveSpeed f uPlus uMinus * (v - uMinus) := by
  unfold reactionG; rfl

@[simp, grind =]
theorem reactionG_apply (f : ℝ → ℝ) (uPlus uMinus v : ℝ) :
    reactionG f uPlus uMinus v = f v - f uMinus - waveSpeed f uPlus uMinus * (v - uMinus) := by
  unfold reactionG; rfl

/-- Maximum `S = \max_{v \in [u_+, u_-]} (-g(v))`. -/
noncomputable def maxNegG (f : ℝ → ℝ) (uPlus uMinus : ℝ) : ℝ :=
  sSup ((fun v ↦ -reactionG f uPlus uMinus v) '' Icc uPlus uMinus)

theorem maxNegG_def (f : ℝ → ℝ) (uPlus uMinus : ℝ) :
    maxNegG f uPlus uMinus = sSup ((fun v ↦ -reactionG f uPlus uMinus v) '' Icc uPlus uMinus) := by
  unfold maxNegG; rfl

/-- Saturating gradient nonlinearity `s / (1 + s^2)^\alpha`. -/
noncomputable def rosenauFlux (α s : ℝ) : ℝ :=
  s / (1 + s ^ 2) ^ α

theorem rosenauFlux_def (α : ℝ) : rosenauFlux α = fun s ↦ s / (1 + s ^ 2) ^ α := by
  unfold rosenauFlux; rfl

@[simp, grind =]
theorem rosenauFlux_apply (α s : ℝ) : rosenauFlux α s = s / (1 + s ^ 2) ^ α := by
  unfold rosenauFlux; rfl

/-- Planar phase-plane vector field `v' = w`,
`w' = \delta^{-1} (-\epsilon w / (1 + w^2)^\alpha + g(v))`. -/
noncomputable def twSysField (f : ℝ → ℝ) (uPlus uMinus α δ ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ)

theorem twSysField_def (f : ℝ → ℝ) (uPlus uMinus α δ ε : ℝ) :
    twSysField f uPlus uMinus α δ ε =
      fun p ↦ (p.2, (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ) := by
  unfold twSysField; rfl

@[simp, grind =]
theorem twSysField_apply (f : ℝ → ℝ) (uPlus uMinus α δ ε : ℝ) (p : ℝ × ℝ) :
    twSysField f uPlus uMinus α δ ε p =
      (p.2, (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ) := by
  unfold twSysField; rfl

/-- Predicate expressing that `v : ℝ → ℝ` is a `C^2` monotone decreasing travelling wave
solving the integrated travelling-wave ODE and connecting `u_-` at `-\infty` to `u_+` at
`+\infty`. -/
def IsMonotoneTravellingWaveSol (f : ℝ → ℝ) (uPlus uMinus α δ ε : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 v ∧ Antitone v ∧ Tendsto v atBot (𝓝 uMinus) ∧ Tendsto v atTop (𝓝 uPlus) ∧
    ∀ ζ : ℝ, -ε * deriv v ζ / (1 + deriv v ζ ^ 2) ^ α =
      δ * deriv (deriv v) ζ - reactionG f uPlus uMinus (v ζ)

theorem isMonotoneTravellingWaveSol_def (f : ℝ → ℝ) (uPlus uMinus α δ ε : ℝ) (v : ℝ → ℝ) :
    IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v =
      (ContDiff ℝ 2 v ∧ Antitone v ∧ Tendsto v atBot (𝓝 uMinus) ∧ Tendsto v atTop (𝓝 uPlus) ∧
        ∀ ζ : ℝ, -ε * deriv v ζ / (1 + deriv v ζ ^ 2) ^ α =
          δ * deriv (deriv v) ζ - reactionG f uPlus uMinus (v ζ)) := by
  unfold IsMonotoneTravellingWaveSol; rfl

@[simp, grind =]
theorem isMonotoneTravellingWaveSol_iff {f : ℝ → ℝ} {uPlus uMinus α δ ε : ℝ} {v : ℝ → ℝ} :
    IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v ↔
      ContDiff ℝ 2 v ∧ Antitone v ∧ Tendsto v atBot (𝓝 uMinus) ∧ Tendsto v atTop (𝓝 uPlus) ∧
        ∀ ζ : ℝ, -ε * deriv v ζ / (1 + deriv v ζ ^ 2) ^ α =
          δ * deriv (deriv v) ζ - reactionG f uPlus uMinus (v ζ) := by
  unfold IsMonotoneTravellingWaveSol; rfl

/-- Existence of a monotone travelling wave solution for the generalized Rosenau-KdV ODE. -/
def IsMonotoneTravellingWave (f : ℝ → ℝ) (uPlus uMinus α δ ε : ℝ) : Prop :=
  ∃ v : ℝ → ℝ, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v

theorem isMonotoneTravellingWave_def (f : ℝ → ℝ) (uPlus uMinus α δ ε : ℝ) :
    IsMonotoneTravellingWave f uPlus uMinus α δ ε =
      ∃ v : ℝ → ℝ, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v := by
  unfold IsMonotoneTravellingWave; rfl

@[simp, grind =]
theorem isMonotoneTravellingWave_iff {f : ℝ → ℝ} {uPlus uMinus α δ ε : ℝ} :
    IsMonotoneTravellingWave f uPlus uMinus α δ ε ↔
      ∃ v : ℝ → ℝ, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v := by
  unfold IsMonotoneTravellingWave; rfl

/-- Phase-plane graph `w = W(v)` associated with a travelling wave `v`, taking `deriv v \zeta` at
`v \zeta` and `0` outside `Set.range v`. -/
noncomputable def wavePhaseProfile (v : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if hx : ∃ ζ : ℝ, v ζ = x then deriv v hx.choose else 0

theorem wavePhaseProfile_def (v : ℝ → ℝ) :
    wavePhaseProfile v = fun x ↦ by
      classical
      exact if hx : ∃ ζ : ℝ, v ζ = x then deriv v hx.choose else 0 := by
  unfold wavePhaseProfile; rfl

/-- Positive speed-slope profile `F(v) = -W(v) = -v'`. -/
noncomputable def negPhaseSlope (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -wavePhaseProfile v x

theorem negPhaseSlope_def (v : ℝ → ℝ) : negPhaseSlope v = fun x ↦ -wavePhaseProfile v x := by
  unfold negPhaseSlope; rfl

@[simp, grind =]
theorem negPhaseSlope_apply (v : ℝ → ℝ) (x : ℝ) : negPhaseSlope v x = -wavePhaseProfile v x := by
  unfold negPhaseSlope; rfl

/-- Linear stability threshold `\epsilon_0(\delta) = 2 \sqrt{\delta} \sqrt{-g'(u_+)}`. -/
noncomputable def linearThreshold (f : ℝ → ℝ) (uPlus uMinus δ : ℝ) : ℝ :=
  2 * Real.sqrt δ * Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)

theorem linearThreshold_def (f : ℝ → ℝ) (uPlus uMinus δ : ℝ) :
    linearThreshold f uPlus uMinus δ =
      2 * Real.sqrt δ * Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus) := by
  unfold linearThreshold; rfl

/-- Main-direction eigenvalue `\chi_+` at the equilibrium `(u_+, 0)`. -/
noncomputable def chiPlus (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) : ℝ :=
  (1 / 2) * (-ε / δ + Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ))

theorem chiPlus_def (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) :
    chiPlus f uPlus uMinus δ ε =
      (1 / 2) *
        (-ε / δ + Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ)) := by
  unfold chiPlus; rfl

/-- Side-direction eigenvalue `\chi_-` at the equilibrium `(u_+, 0)`. -/
noncomputable def chiMinus (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) : ℝ :=
  (1 / 2) * (-ε / δ - Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ))

theorem chiMinus_def (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) :
    chiMinus f uPlus uMinus δ ε =
      (1 / 2) *
        (-ε / δ - Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ)) := by
  unfold chiMinus; rfl

/-- Positive unstable eigenvalue `\theta_+` at the saddle `(u_-, 0)`. -/
noncomputable def thetaPlus (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) : ℝ :=
  (1 / 2) * (-ε / δ + Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ))

theorem thetaPlus_def (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) :
    thetaPlus f uPlus uMinus δ ε =
      (1 / 2) *
        (-ε / δ + Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ)) := by
  unfold thetaPlus; rfl

/-- A travelling wave approaches `(u_+, 0)` via the main direction when its asymptotic slope as
`\zeta \to +\infty` equals `\chi_+`. -/
def ApproachesMainDirection (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) (v : ℝ → ℝ) : Prop :=
  Tendsto (fun ζ ↦ deriv v ζ / (v ζ - uPlus)) atTop (𝓝 (chiPlus f uPlus uMinus δ ε))

theorem approachesMainDirection_def (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) (v : ℝ → ℝ) :
    ApproachesMainDirection f uPlus uMinus δ ε v =
      Tendsto (fun ζ ↦ deriv v ζ / (v ζ - uPlus)) atTop (𝓝 (chiPlus f uPlus uMinus δ ε)) := by
  unfold ApproachesMainDirection; rfl

@[simp, grind =]
theorem approachesMainDirection_iff {f : ℝ → ℝ} {uPlus uMinus δ ε : ℝ} {v : ℝ → ℝ} :
    ApproachesMainDirection f uPlus uMinus δ ε v ↔
      Tendsto (fun ζ ↦ deriv v ζ / (v ζ - uPlus)) atTop (𝓝 (chiPlus f uPlus uMinus δ ε)) := by
  unfold ApproachesMainDirection; rfl

/-- A travelling wave approaches `(u_+, 0)` via the side direction when its asymptotic slope as
`\zeta \to +\infty` equals `\chi_-`. -/
def ApproachesSideDirection (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) (v : ℝ → ℝ) : Prop :=
  Tendsto (fun ζ ↦ deriv v ζ / (v ζ - uPlus)) atTop (𝓝 (chiMinus f uPlus uMinus δ ε))

theorem approachesSideDirection_def (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) (v : ℝ → ℝ) :
    ApproachesSideDirection f uPlus uMinus δ ε v =
      Tendsto (fun ζ ↦ deriv v ζ / (v ζ - uPlus)) atTop (𝓝 (chiMinus f uPlus uMinus δ ε)) := by
  unfold ApproachesSideDirection; rfl

@[simp, grind =]
theorem approachesSideDirection_iff {f : ℝ → ℝ} {uPlus uMinus δ ε : ℝ} {v : ℝ → ℝ} :
    ApproachesSideDirection f uPlus uMinus δ ε v ↔
      Tendsto (fun ζ ↦ deriv v ζ / (v ζ - uPlus)) atTop (𝓝 (chiMinus f uPlus uMinus δ ε)) := by
  unfold ApproachesSideDirection; rfl

/-- Minimal diffusion parameter `\epsilon_{\min}(\alpha, \delta)` for existence of monotone
travelling waves. -/
noncomputable def epsMin (f : ℝ → ℝ) (uPlus uMinus α δ : ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ IsMonotoneTravellingWave f uPlus uMinus α δ ε}

theorem epsMin_def (f : ℝ → ℝ) (uPlus uMinus α δ : ℝ) :
    epsMin f uPlus uMinus α δ =
      sInf {ε : ℝ | 0 < ε ∧ IsMonotoneTravellingWave f uPlus uMinus α δ ε} := by
  unfold epsMin; rfl

/-- Global infimum
`\tilde{\epsilon}(\alpha) = \inf_{\delta > 0} \epsilon_{\min}(\alpha, \delta)`. -/
noncomputable def epsTilde (f : ℝ → ℝ) (uPlus uMinus α : ℝ) : ℝ :=
  sInf ((fun δ ↦ epsMin f uPlus uMinus α δ) '' Ioi 0)

theorem epsTilde_def (f : ℝ → ℝ) (uPlus uMinus α : ℝ) :
    epsTilde f uPlus uMinus α = sInf ((fun δ ↦ epsMin f uPlus uMinus α δ) '' Ioi 0) := by
  unfold epsTilde; rfl

/-- Critical linear-determinacy dispersion threshold `\delta_\alpha`: the infimum of `d > 0`
above which `\epsilon_{\min}(\alpha, \delta) = \epsilon_0(\delta)` for all `\delta \ge d`. -/
noncomputable def deltaAlpha (f : ℝ → ℝ) (uPlus uMinus α : ℝ) : ℝ :=
  sInf {d : ℝ | 0 < d ∧ ∀ δ ≥ d, epsMin f uPlus uMinus α δ = linearThreshold f uPlus uMinus δ}

theorem deltaAlpha_def (f : ℝ → ℝ) (uPlus uMinus α : ℝ) :
    deltaAlpha f uPlus uMinus α =
      sInf {d : ℝ | 0 < d ∧
        ∀ δ ≥ d, epsMin f uPlus uMinus α δ = linearThreshold f uPlus uMinus δ} := by
  unfold deltaAlpha; rfl

/-- Linear determinacy: `\epsilon_{\min}(\alpha, \delta) = \epsilon_0(\delta)`. -/
def IsLinearlyDetermined (f : ℝ → ℝ) (uPlus uMinus α δ : ℝ) : Prop :=
  epsMin f uPlus uMinus α δ = linearThreshold f uPlus uMinus δ

theorem isLinearlyDetermined_def (f : ℝ → ℝ) (uPlus uMinus α δ : ℝ) :
    IsLinearlyDetermined f uPlus uMinus α δ =
      (epsMin f uPlus uMinus α δ = linearThreshold f uPlus uMinus δ) := by
  unfold IsLinearlyDetermined; rfl

@[simp, grind =]
theorem isLinearlyDetermined_iff {f : ℝ → ℝ} {uPlus uMinus α δ : ℝ} :
    IsLinearlyDetermined f uPlus uMinus α δ ↔
      epsMin f uPlus uMinus α δ = linearThreshold f uPlus uMinus δ := by
  unfold IsLinearlyDetermined; rfl

/-- Nonlinear determinacy: `\epsilon_{\min}(\alpha, \delta) > \epsilon_0(\delta)`. -/
def IsNonlinearlyDetermined (f : ℝ → ℝ) (uPlus uMinus α δ : ℝ) : Prop :=
  linearThreshold f uPlus uMinus δ < epsMin f uPlus uMinus α δ

theorem isNonlinearlyDetermined_def (f : ℝ → ℝ) (uPlus uMinus α δ : ℝ) :
    IsNonlinearlyDetermined f uPlus uMinus α δ =
      (linearThreshold f uPlus uMinus δ < epsMin f uPlus uMinus α δ) := by
  unfold IsNonlinearlyDetermined; rfl

@[simp, grind =]
theorem isNonlinearlyDetermined_iff {f : ℝ → ℝ} {uPlus uMinus α δ : ℝ} :
    IsNonlinearlyDetermined f uPlus uMinus α δ ↔
      linearThreshold f uPlus uMinus δ < epsMin f uPlus uMinus α δ := by
  unfold IsNonlinearlyDetermined; rfl

/-- Zero-dispersion (`\delta = 0`) monotone travelling wave solving
`-\epsilon v' = -g(v) (1 + (v')^2)^\alpha` with `v` in `C^1`, antitone, connecting `u_-` to
`u_+`. -/
def IsZeroDispersionMonotoneTWSol (f : ℝ → ℝ) (uPlus uMinus α ε : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 v ∧ Antitone v ∧ Tendsto v atBot (𝓝 uMinus) ∧ Tendsto v atTop (𝓝 uPlus) ∧
    ∀ ζ : ℝ, -ε * deriv v ζ = -reactionG f uPlus uMinus (v ζ) * (1 + deriv v ζ ^ 2) ^ α

theorem isZeroDispersionMonotoneTWSol_def (f : ℝ → ℝ) (uPlus uMinus α ε : ℝ) (v : ℝ → ℝ) :
    IsZeroDispersionMonotoneTWSol f uPlus uMinus α ε v =
      (ContDiff ℝ 1 v ∧ Antitone v ∧ Tendsto v atBot (𝓝 uMinus) ∧ Tendsto v atTop (𝓝 uPlus) ∧
        ∀ ζ : ℝ,
          -ε * deriv v ζ = -reactionG f uPlus uMinus (v ζ) * (1 + deriv v ζ ^ 2) ^ α) := by
  unfold IsZeroDispersionMonotoneTWSol; rfl

@[simp, grind =]
theorem isZeroDispersionMonotoneTWSol_iff {f : ℝ → ℝ} {uPlus uMinus α ε : ℝ} {v : ℝ → ℝ} :
    IsZeroDispersionMonotoneTWSol f uPlus uMinus α ε v ↔
      ContDiff ℝ 1 v ∧ Antitone v ∧ Tendsto v atBot (𝓝 uMinus) ∧ Tendsto v atTop (𝓝 uPlus) ∧
        ∀ ζ : ℝ,
          -ε * deriv v ζ = -reactionG f uPlus uMinus (v ζ) * (1 + deriv v ζ ^ 2) ^ α := by
  unfold IsZeroDispersionMonotoneTWSol; rfl

/-- Existence of a zero-dispersion monotone travelling wave for `\delta = 0`. -/
def IsZeroDispersionMonotoneTW (f : ℝ → ℝ) (uPlus uMinus α ε : ℝ) : Prop :=
  ∃ v : ℝ → ℝ, IsZeroDispersionMonotoneTWSol f uPlus uMinus α ε v

theorem isZeroDispersionMonotoneTW_def (f : ℝ → ℝ) (uPlus uMinus α ε : ℝ) :
    IsZeroDispersionMonotoneTW f uPlus uMinus α ε =
      ∃ v : ℝ → ℝ, IsZeroDispersionMonotoneTWSol f uPlus uMinus α ε v := by
  unfold IsZeroDispersionMonotoneTW; rfl

@[simp, grind =]
theorem isZeroDispersionMonotoneTW_iff {f : ℝ → ℝ} {uPlus uMinus α ε : ℝ} :
    IsZeroDispersionMonotoneTW f uPlus uMinus α ε ↔
      ∃ v : ℝ → ℝ, IsZeroDispersionMonotoneTWSol f uPlus uMinus α ε v := by
  unfold IsZeroDispersionMonotoneTW; rfl

/-- Zero-dispersion minimal viscosity `\epsilon_{\min}(\alpha)` for `\delta = 0`. -/
noncomputable def epsMinZeroDisp (f : ℝ → ℝ) (uPlus uMinus α : ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ IsZeroDispersionMonotoneTW f uPlus uMinus α ε}

theorem epsMinZeroDisp_def (f : ℝ → ℝ) (uPlus uMinus α : ℝ) :
    epsMinZeroDisp f uPlus uMinus α =
      sInf {ε : ℝ | 0 < ε ∧ IsZeroDispersionMonotoneTW f uPlus uMinus α ε} := by
  unfold epsMinZeroDisp; rfl

/-- Explicit Hadeler-Rothe threshold
`H(\alpha) = 2^\alpha S (\alpha / (2\alpha - 1))^\alpha \sqrt{2\alpha - 1}`. -/
noncomputable def hadelerRotheH (S α : ℝ) : ℝ :=
  2 ^ α * S * (α / (2 * α - 1)) ^ α * Real.sqrt (2 * α - 1)

theorem hadelerRotheH_def (S α : ℝ) :
    hadelerRotheH S α = 2 ^ α * S * (α / (2 * α - 1)) ^ α * Real.sqrt (2 * α - 1) := by
  unfold hadelerRotheH; rfl

/-- Maximum value `A(\alpha) = (2\alpha)^{-\alpha} (2\alpha - 1)^{\alpha - 1/2}` of
`z \mapsto z / (1 + z^2)^\alpha` on `\mathbb{R}_+`. -/
noncomputable def ampMaxA (α : ℝ) : ℝ :=
  (2 * α) ^ (-α) * (2 * α - 1) ^ (α - 1 / 2)

theorem ampMaxA_def (α : ℝ) :
    ampMaxA α = (2 * α) ^ (-α) * (2 * α - 1) ^ (α - 1 / 2) := by
  unfold ampMaxA; rfl

/-- Supremum `\max_{v \in (u_+, u_-]} (v - u_+)^{-1} \int_{u_+}^v |g(s)| \, ds`. -/
noncomputable def sideApproxMaxIntegral (f : ℝ → ℝ) (uPlus uMinus : ℝ) : ℝ :=
  sSup ((fun v ↦ (1 / (v - uPlus)) * ∫ s in uPlus..v, |reactionG f uPlus uMinus s|) ''
    Ioc uPlus uMinus)

theorem sideApproxMaxIntegral_def (f : ℝ → ℝ) (uPlus uMinus : ℝ) :
    sideApproxMaxIntegral f uPlus uMinus =
      sSup ((fun v ↦ (1 / (v - uPlus)) * ∫ s in uPlus..v, |reactionG f uPlus uMinus s|) ''
        Ioc uPlus uMinus) := by
  unfold sideApproxMaxIntegral; rfl

/-- Lower bound `\mu(\alpha) = A(\alpha)^{-1} \max_{v} (v - u_+)^{-1} \int_{u_+}^v |g|` on
`\tilde{\epsilon}(\alpha)`. -/
noncomputable def muBound (f : ℝ → ℝ) (uPlus uMinus α : ℝ) : ℝ :=
  sideApproxMaxIntegral f uPlus uMinus / ampMaxA α

theorem muBound_def (f : ℝ → ℝ) (uPlus uMinus α : ℝ) :
    muBound f uPlus uMinus α = sideApproxMaxIntegral f uPlus uMinus / ampMaxA α := by
  unfold muBound; rfl

/-- Classical solution of the Cauchy problem for the generalized Rosenau-KdV equation:
`u_t + f(u)_x = \epsilon (u_x / (1 + u_x^2)^\alpha)_x + \delta u_{xxx}` on
`(0, \infty) \times \mathbb{R}` with initial datum `u(0, \cdot) = u_0`. -/
def IsRosenauKdVCauchySol (f : ℝ → ℝ) (α ε δ : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, u 0 x = u₀ x) ∧
    (∀ t > 0, ContDiff ℝ 3 (u t)) ∧
    ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ univ) ∧
    ∀ t > 0, ∀ x : ℝ,
      HasDerivAt (fun s ↦ u s x)
        (-deriv (fun y ↦ f (u t y)) x +
          ε * deriv (fun y ↦ rosenauFlux α (deriv (u t) y)) x +
          δ * iteratedDeriv 3 (u t) x) t

theorem isRosenauKdVCauchySol_def (f : ℝ → ℝ) (α ε δ : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsRosenauKdVCauchySol f α ε δ u₀ u =
      ((∀ x : ℝ, u 0 x = u₀ x) ∧
        (∀ t > 0, ContDiff ℝ 3 (u t)) ∧
        ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ univ) ∧
        ∀ t > 0, ∀ x : ℝ,
          HasDerivAt (fun s ↦ u s x)
            (-deriv (fun y ↦ f (u t y)) x +
              ε * deriv (fun y ↦ rosenauFlux α (deriv (u t) y)) x +
              δ * iteratedDeriv 3 (u t) x) t) := by
  unfold IsRosenauKdVCauchySol; rfl

@[simp, grind =]
theorem isRosenauKdVCauchySol_iff {f : ℝ → ℝ} {α ε δ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsRosenauKdVCauchySol f α ε δ u₀ u ↔
      (∀ x : ℝ, u 0 x = u₀ x) ∧
        (∀ t > 0, ContDiff ℝ 3 (u t)) ∧
        ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ univ) ∧
        ∀ t > 0, ∀ x : ℝ,
          HasDerivAt (fun s ↦ u s x)
            (-deriv (fun y ↦ f (u t y)) x +
              ε * deriv (fun y ↦ rosenauFlux α (deriv (u t) y)) x +
              δ * iteratedDeriv 3 (u t) x) t := by
  unfold IsRosenauKdVCauchySol; rfl

/-- For `C^2` strictly convex fluxes `f'' > 0` and bounded continuous initial data `u_0`,
classical Cauchy solutions of the generalized Rosenau-KdV equation converge in
`L^1_{\mathrm{loc}}` to the Kruzkov entropy solution of `u_t + f(u)_x = 0` when
`0 \le \alpha < 1/2` and `\delta = o(\epsilon^{1 / (1/2 - \alpha)})` as `\epsilon \to 0^+`,
whereas for `\alpha \ge 1/2` there exist bounded continuous initial data and classical Cauchy
solutions failing to converge in `L^1_{\mathrm{loc}}` along every positive vanishing path
(positive `liminf` as `(\epsilon, \delta) \to (0^+, 0^+)`). -/
def rosenauKdVCauchyEntropyConjecture : Prop :=
  ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → (∀ u : ℝ, 0 < iteratedDeriv 2 f u) →
    (∀ (α : ℝ), 0 ≤ α → α < 1 / 2 →
      ∀ (u₀ : ℝ → ℝ), Continuous u₀ → MemLp u₀ ∞ volume →
        ∀ (uEnt : ℝ → ℝ → ℝ), TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ uEnt →
          ∀ (δ : ℝ → ℝ), (∀ ε > 0, 0 < δ ε) →
            Tendsto (fun ε ↦ δ ε / ε ^ (1 / (1 / 2 - α))) (𝓝[>] 0) (𝓝 0) →
            ∀ (u : ℝ → ℝ → ℝ → ℝ),
              (∀ ε > 0, IsRosenauKdVCauchySol f α ε (δ ε) u₀ (u ε)) →
              ∀ t > 0, ∀ K : Set ℝ, IsCompact K →
                Tendsto (fun ε ↦ ∫ x in K, |u ε t x - uEnt t x|) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ (α : ℝ), 1 / 2 ≤ α →
      ∃ u₀ : ℝ → ℝ, Continuous u₀ ∧ MemLp u₀ ∞ volume ∧
        ∃ uEnt : ℝ → ℝ → ℝ, TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ uEnt ∧
        ∃ u : ℝ → ℝ → ℝ → ℝ → ℝ,
          (∀ ε > 0, ∀ δ > 0, IsRosenauKdVCauchySol f α ε δ u₀ (u ε δ)) ∧
          ∃ t > 0, ∃ K : Set ℝ, IsCompact K ∧
            ∃ c > 0, ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
              c ≤ ∫ x in K, |u p.1 p.2 t x - uEnt t x|)

theorem rosenauKdVCauchyEntropyConjecture_def :
    rosenauKdVCauchyEntropyConjecture =
      ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → (∀ u : ℝ, 0 < iteratedDeriv 2 f u) →
        (∀ (α : ℝ), 0 ≤ α → α < 1 / 2 →
          ∀ (u₀ : ℝ → ℝ), Continuous u₀ → MemLp u₀ ∞ volume →
            ∀ (uEnt : ℝ → ℝ → ℝ), TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ uEnt →
              ∀ (δ : ℝ → ℝ), (∀ ε > 0, 0 < δ ε) →
                Tendsto (fun ε ↦ δ ε / ε ^ (1 / (1 / 2 - α))) (𝓝[>] 0) (𝓝 0) →
                ∀ (u : ℝ → ℝ → ℝ → ℝ),
                  (∀ ε > 0, IsRosenauKdVCauchySol f α ε (δ ε) u₀ (u ε)) →
                  ∀ t > 0, ∀ K : Set ℝ, IsCompact K →
                    Tendsto (fun ε ↦ ∫ x in K, |u ε t x - uEnt t x|) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ (α : ℝ), 1 / 2 ≤ α →
          ∃ u₀ : ℝ → ℝ, Continuous u₀ ∧ MemLp u₀ ∞ volume ∧
            ∃ uEnt : ℝ → ℝ → ℝ, TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ uEnt ∧
            ∃ u : ℝ → ℝ → ℝ → ℝ → ℝ,
              (∀ ε > 0, ∀ δ > 0, IsRosenauKdVCauchySol f α ε δ u₀ (u ε δ)) ∧
              ∃ t > 0, ∃ K : Set ℝ, IsCompact K ∧
                ∃ c > 0, ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
                  c ≤ ∫ x in K, |u p.1 p.2 t x - uEnt t x|) := by
  unfold rosenauKdVCauchyEntropyConjecture; rfl

end Papers.arxiv_2408_14631

end
