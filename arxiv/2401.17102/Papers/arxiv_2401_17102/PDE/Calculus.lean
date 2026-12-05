module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicStrip.Basic
public import PaperLib.Analysis.Fourier.PeriodicStrip.Plancherel
public import PaperLib.Analysis.Fourier.PeriodicStrip.Operators
public import Papers.arxiv_2401_17102.SymmODE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Periodic-Strip Differential Operators, Couette Steady State, and Smooth Calculus

This module defines the time and spatial differential operators (`stripDerivT`, `stripDiv`,
`stripCurl`, `stripLaplacian`) and vector $L^2$ norm (`stripVecL2Norm`) on `PeriodicStrip`,
verifies the Couette steady state $(1, (y, 0)^\top, 0)$ for the nonlinear two-fluid and one-fluid
ion and electron Euler–Poisson systems, and establishes the $C^2$ lift calculus, vertical
$L^1 \cap L^2$ envelope integrability, and `stripFourier` derivative/Laplacian identities.

## Main declarations

* `Papers.«arxiv-2401.17102».stripDerivT`, `Papers.«arxiv-2401.17102».stripDiv`,
  `Papers.«arxiv-2401.17102».stripCurl`, `Papers.«arxiv-2401.17102».stripLaplacian`,
  `Papers.«arxiv-2401.17102».stripVecL2Norm`:
  differential operators and vector $L^2$ norm on `PeriodicStrip`.
* `Papers.«arxiv-2401.17102».couetteEta`, `Papers.«arxiv-2401.17102».couetteUx`,
  `Papers.«arxiv-2401.17102».couetteUy`, `Papers.«arxiv-2401.17102».couettePhi`,
  `Papers.«arxiv-2401.17102».couette_satisfies_twoFluid`,
  `Papers.«arxiv-2401.17102».couette_satisfies_electron_nonlinear`,
  `Papers.«arxiv-2401.17102».couette_satisfies_ion_nonlinear`:
  Couette steady state and nonlinear Euler–Poisson verification.
* `Papers.«arxiv-2401.17102».IsStripSmooth2`,
  `Papers.«arxiv-2401.17102».HasLocalVerticalEnvelope`,
  `Papers.«arxiv-2401.17102».HasOrder2VerticalEnvelopes`,
  `Papers.arxiv_2401_17102.stripFourier_neg`,
  `Papers.«arxiv-2401.17102».stripFourier_stripLaplacian_of_smooth`:
  regularity predicates, lift calculus, and strip Fourier derivative/linearity identities.

## Source correspondence

* Section 1 (`\label{se:1}`), eqs. `\eqref{2fluid}`, `\eqref{eepfl:wie}`–`\eqref{eepfl:e0w}`,
  `\eqref{fl:wie}`–`\eqref{fl:e0w}` ↔ Couette steady state and differential operators.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology InnerProductSpace

/-! ### Strip Differential Operators and Couette Steady State -/

section StripOperatorsAndCouette

/-- Time partial derivative `∂_t f(t, q)` on `ℝ × PeriodicStrip`. -/
def stripDerivT (f : ℝ → PeriodicStrip → ℝ) (t : ℝ) (q : PeriodicStrip) : ℝ :=
  deriv (fun τ ↦ f τ q) t

/-- Unfolded formula for `stripDerivT`. -/
theorem stripDerivT_def (f : ℝ → PeriodicStrip → ℝ) :
    stripDerivT f = fun t q ↦ deriv (fun τ ↦ f τ q) t := by rfl

/-- Pointwise evaluation of `stripDerivT`. -/
@[simp, grind =]
theorem stripDerivT_apply (f : ℝ → PeriodicStrip → ℝ) (t : ℝ) (q : PeriodicStrip) :
    stripDerivT f t q = deriv (fun τ ↦ f τ q) t := by rfl

/-- Spatial divergence `∂_x u_x + ∂_y u_y` on `PeriodicStrip`. -/
def stripDiv (ux uy : PeriodicStrip → ℝ) (q : PeriodicStrip) : ℝ :=
  stripDerivX ux q + stripDerivY uy q

/-- Unfolded formula for `stripDiv`. -/
theorem stripDiv_def (ux uy : PeriodicStrip → ℝ) :
    stripDiv ux uy = fun q ↦ stripDerivX ux q + stripDerivY uy q := by rfl

/-- Pointwise evaluation of `stripDiv`. -/
@[simp, grind =]
theorem stripDiv_apply (ux uy : PeriodicStrip → ℝ) (q : PeriodicStrip) :
    stripDiv ux uy q = stripDerivX ux q + stripDerivY uy q := by rfl

/-- Two-dimensional scalar curl `∇^⊥ · u = ∂_x u_y - ∂_y u_x` on `PeriodicStrip`. -/
def stripCurl (ux uy : PeriodicStrip → ℝ) (q : PeriodicStrip) : ℝ :=
  stripDerivX uy q - stripDerivY ux q

/-- Unfolded formula for `stripCurl`. -/
theorem stripCurl_def (ux uy : PeriodicStrip → ℝ) :
    stripCurl ux uy = fun q ↦ stripDerivX uy q - stripDerivY ux q := by rfl

/-- Pointwise evaluation of `stripCurl`. -/
@[simp, grind =]
theorem stripCurl_apply (ux uy : PeriodicStrip → ℝ) (q : PeriodicStrip) :
    stripCurl ux uy q = stripDerivX uy q - stripDerivY ux q := by rfl

/-- Spatial Laplacian `Δ f = ∂_{xx} f + ∂_{yy} f` on `PeriodicStrip`. -/
def stripLaplacian (f : PeriodicStrip → ℝ) (q : PeriodicStrip) : ℝ :=
  stripDerivX (stripDerivX f) q + stripDerivY (stripDerivY f) q

/-- Unfolded formula for `stripLaplacian`. -/
theorem stripLaplacian_def (f : PeriodicStrip → ℝ) :
    stripLaplacian f = fun q ↦ stripDerivX (stripDerivX f) q + stripDerivY (stripDerivY f) q := by
  rfl

/-- Pointwise evaluation of `stripLaplacian`. -/
@[simp, grind =]
theorem stripLaplacian_apply (f : PeriodicStrip → ℝ) (q : PeriodicStrip) :
    stripLaplacian f q = stripDerivX (stripDerivX f) q + stripDerivY (stripDerivY f) q := by rfl

/-- Euclidean `L²(stripVolume)` norm `√(‖v₁‖² + ‖v₂‖²)` for a pair of `Lp ℂ 2 stripVolume`
components. -/
def stripVecL2Norm (v : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) : ℝ :=
  Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)

/-- Unfolded formula for `stripVecL2Norm`. -/
theorem stripVecL2Norm_def (v : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    stripVecL2Norm v = Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by rfl

/-- Pointwise evaluation of `stripVecL2Norm`. -/
@[simp, grind =]
theorem stripVecL2Norm_apply (v : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    stripVecL2Norm v = Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by rfl

/-- Nonnegativity of `stripVecL2Norm`. -/
theorem stripVecL2Norm_nonneg (v : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    0 ≤ stripVecL2Norm v :=
  Real.sqrt_nonneg _

/-- Exact squared norm `stripVecL2Norm v ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2`. -/
theorem stripVecL2Norm_sq (v : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    stripVecL2Norm v ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  rw [stripVecL2Norm_apply, Real.sq_sqrt (by positivity)]

/-- Couette steady-state density `η_s = 1`. -/
def couetteEta (_ : ℝ) (_ : PeriodicStrip) : ℝ := 1

/-- Unfolded formula for `couetteEta`. -/
theorem couetteEta_def : couetteEta = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Pointwise evaluation of `couetteEta`. -/
@[simp, grind =]
theorem couetteEta_apply (t : ℝ) (q : PeriodicStrip) : couetteEta t q = 1 := by rfl

/-- Couette steady-state horizontal velocity `v_s^x(x, y) = y`. -/
def couetteUx (_ : ℝ) (q : PeriodicStrip) : ℝ := q.2

/-- Unfolded formula for `couetteUx`. -/
theorem couetteUx_def : couetteUx = fun _ q ↦ q.2 := by rfl

/-- Pointwise evaluation of `couetteUx`. -/
@[simp, grind =]
theorem couetteUx_apply (t : ℝ) (q : PeriodicStrip) : couetteUx t q = q.2 := by rfl

/-- Couette steady-state vertical velocity `v_s^y = 0`. -/
def couetteUy (_ : ℝ) (_ : PeriodicStrip) : ℝ := 0

/-- Unfolded formula for `couetteUy`. -/
theorem couetteUy_def : couetteUy = fun _ _ ↦ (0 : ℝ) := by rfl

/-- Pointwise evaluation of `couetteUy`. -/
@[simp, grind =]
theorem couetteUy_apply (t : ℝ) (q : PeriodicStrip) : couetteUy t q = 0 := by rfl

/-- Couette steady-state electric potential `φ_s = 0`. -/
def couettePhi (_ : ℝ) (_ : PeriodicStrip) : ℝ := 0

/-- Unfolded formula for `couettePhi`. -/
theorem couettePhi_def : couettePhi = fun _ _ ↦ (0 : ℝ) := by rfl

/-- Pointwise evaluation of `couettePhi`. -/
@[simp, grind =]
theorem couettePhi_apply (t : ℝ) (q : PeriodicStrip) : couettePhi t q = 0 := by rfl

private lemma couette_continuity_vanishes (t : ℝ) (q : PeriodicStrip) :
    stripDerivT couetteEta t q +
      stripDiv (fun q' ↦ couetteEta t q' * couetteUx t q')
        (fun q' ↦ couetteEta t q' * couetteUy t q') q = 0 := by
  simp [stripDerivT_apply, stripDiv_apply, stripDerivX_apply, stripDerivY_apply,
    couetteEta_apply, couetteUx_apply, couetteUy_apply]

private lemma couette_advection_x_vanishes (t : ℝ) (q : PeriodicStrip) :
    stripDerivT couetteUx t q + couetteUx t q * stripDerivX (couetteUx t) q +
      couetteUy t q * stripDerivY (couetteUx t) q = 0 := by
  simp [stripDerivT_apply, stripDerivX_apply, couetteUx_apply, couetteUy_apply]

private lemma couette_advection_y_vanishes (t : ℝ) (q : PeriodicStrip) :
    stripDerivT couetteUy t q + couetteUx t q * stripDerivX (couetteUy t) q +
      couetteUy t q * stripDerivY (couetteUy t) q = 0 := by
  simp [stripDerivT_apply, stripDerivX_apply, stripDerivY_apply, couetteUy_apply]

/-- The Couette steady state `(1, (y, 0)^⊤, 0)` satisfies the nonlinear two-fluid Euler–Poisson
system for arbitrary fluid masses, temperatures, charge, and barotropic pressures. -/
theorem couette_satisfies_twoFluid (mPos mNeg TPos TNeg e : ℝ) (pPos pNeg : ℝ → ℝ)
    (t : ℝ) (q : PeriodicStrip) :
    (stripDerivT couetteEta t q +
        stripDiv (fun q' ↦ couetteEta t q' * couetteUx t q')
          (fun q' ↦ couetteEta t q' * couetteUy t q') q = 0) ∧
      (couetteEta t q * mPos * (stripDerivT couetteUx t q +
          couetteUx t q * stripDerivX (couetteUx t) q +
          couetteUy t q * stripDerivY (couetteUx t) q) +
          TPos * stripDerivX (fun q' ↦ pPos (couetteEta t q')) q =
        -e * couetteEta t q * stripDerivX (couettePhi t) q) ∧
      (couetteEta t q * mPos * (stripDerivT couetteUy t q +
          couetteUx t q * stripDerivX (couetteUy t) q +
          couetteUy t q * stripDerivY (couetteUy t) q) +
          TPos * stripDerivY (fun q' ↦ pPos (couetteEta t q')) q =
        -e * couetteEta t q * stripDerivY (couettePhi t) q) ∧
      (stripDerivT couetteEta t q +
        stripDiv (fun q' ↦ couetteEta t q' * couetteUx t q')
          (fun q' ↦ couetteEta t q' * couetteUy t q') q = 0) ∧
      (couetteEta t q * mNeg * (stripDerivT couetteUx t q +
          couetteUx t q * stripDerivX (couetteUx t) q +
          couetteUy t q * stripDerivY (couetteUx t) q) +
          TNeg * stripDerivX (fun q' ↦ pNeg (couetteEta t q')) q =
        e * couetteEta t q * stripDerivX (couettePhi t) q) ∧
      (couetteEta t q * mNeg * (stripDerivT couetteUy t q +
          couetteUx t q * stripDerivX (couetteUy t) q +
          couetteUy t q * stripDerivY (couetteUy t) q) +
          TNeg * stripDerivY (fun q' ↦ pNeg (couetteEta t q')) q =
        e * couetteEta t q * stripDerivY (couettePhi t) q) ∧
      (-stripLaplacian (couettePhi t) q =
        4 * Real.pi * e * (couetteEta t q - couetteEta t q)) := by
  refine ⟨couette_continuity_vanishes t q, ?_, ?_, couette_continuity_vanishes t q, ?_, ?_, ?_⟩
  · rw [couette_advection_x_vanishes t q]
    simp [stripDerivX_apply, couetteEta_apply, couettePhi_apply]
  · rw [couette_advection_y_vanishes t q]
    simp [stripDerivY_apply, couetteEta_apply, couettePhi_apply]
  · rw [couette_advection_x_vanishes t q]
    simp [stripDerivX_apply, couetteEta_apply, couettePhi_apply]
  · rw [couette_advection_y_vanishes t q]
    simp [stripDerivY_apply, couetteEta_apply, couettePhi_apply]
  · simp [stripLaplacian_apply, stripDerivX_apply, stripDerivY_apply, couettePhi_apply]

/-- The Couette steady state `(1, (y, 0)^⊤, 0)` satisfies the nonlinear one-fluid electron
Euler–Poisson system for any barotropic electron pressure law `pNeg`. -/
theorem couette_satisfies_electron_nonlinear (p : ElectronParams) (pNeg : ℝ → ℝ)
    (t : ℝ) (q : PeriodicStrip) :
    (stripDerivT couetteEta t q +
        stripDiv (fun q' ↦ couetteEta t q' * couetteUx t q')
          (fun q' ↦ couetteEta t q' * couetteUy t q') q = 0) ∧
      (couetteEta t q * (stripDerivT couetteUx t q +
          couetteUx t q * stripDerivX (couetteUx t) q +
          couetteUy t q * stripDerivY (couetteUx t) q) +
          (1 / p.m_neg) * stripDerivX (fun q' ↦ pNeg (couetteEta t q')) q =
        (p.e / p.m_neg) * couetteEta t q * stripDerivX (couettePhi t) q) ∧
      (couetteEta t q * (stripDerivT couetteUy t q +
          couetteUx t q * stripDerivX (couetteUy t) q +
          couetteUy t q * stripDerivY (couetteUy t) q) +
          (1 / p.m_neg) * stripDerivY (fun q' ↦ pNeg (couetteEta t q')) q =
        (p.e / p.m_neg) * couetteEta t q * stripDerivY (couettePhi t) q) ∧
      (stripLaplacian (couettePhi t) q =
        4 * Real.pi * p.e * couetteEta t q - 4 * Real.pi * p.e) := by
  refine ⟨couette_continuity_vanishes t q, ?_, ?_, ?_⟩
  · rw [couette_advection_x_vanishes t q]
    simp [stripDerivX_apply, couetteEta_apply, couettePhi_apply]
  · rw [couette_advection_y_vanishes t q]
    simp [stripDerivY_apply, couetteEta_apply, couettePhi_apply]
  · simp [stripLaplacian_apply, stripDerivX_apply, stripDerivY_apply,
      couettePhi_apply, couetteEta_apply]

/-- The Couette steady state `(1, (y, 0)^⊤, 0)` satisfies the nonlinear one-fluid ion
Euler–Poisson system with Boltzmann electron relation. -/
theorem couette_satisfies_ion_nonlinear (p : IonParams) (t : ℝ) (q : PeriodicStrip) :
    (stripDerivT couetteEta t q +
        stripDiv (fun q' ↦ couetteEta t q' * couetteUx t q')
          (fun q' ↦ couetteEta t q' * couetteUy t q') q = 0) ∧
      (couetteEta t q * (stripDerivT couetteUx t q +
          couetteUx t q * stripDerivX (couetteUx t) q +
          couetteUy t q * stripDerivY (couetteUx t) q) +
          (p.T_pos / p.m_pos) * stripDerivX (couetteEta t) q =
        -(p.e / p.m_pos) * couetteEta t q * stripDerivX (couettePhi t) q) ∧
      (couetteEta t q * (stripDerivT couetteUy t q +
          couetteUx t q * stripDerivX (couetteUy t) q +
          couetteUy t q * stripDerivY (couetteUy t) q) +
          (p.T_pos / p.m_pos) * stripDerivY (couetteEta t) q =
        -(p.e / p.m_pos) * couetteEta t q * stripDerivY (couettePhi t) q) ∧
      (stripLaplacian (couettePhi t) q =
        4 * Real.pi * p.e * (Real.exp ((p.e / p.T_neg) * couettePhi t q) - couetteEta t q)) := by
  refine ⟨couette_continuity_vanishes t q, ?_, ?_, ?_⟩
  · rw [couette_advection_x_vanishes t q]
    simp [stripDerivX_apply, couetteEta_apply, couettePhi_apply]
  · rw [couette_advection_y_vanishes t q]
    simp [stripDerivY_apply, couetteEta_apply, couettePhi_apply]
  · simp [stripLaplacian_apply, stripDerivX_apply, stripDerivY_apply,
      couettePhi_apply, couetteEta_apply]

end StripOperatorsAndCouette

/-! ### Regularity Predicates, Smooth Lift Calculus, and Shared PDE–Fourier Infrastructure -/

section RegularityAndSharedCore

/-- Joint `C²` smoothness on `ℝ × ℝ × ℝ` after pulling back `(t, x, y)` to
`(t, ((x : AddCircle (2π)), y))`. -/
def IsStripSmooth2 (f : ℝ → PeriodicStrip → ℝ) : Prop :=
  ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 ((q.2.1 : AddCircle (2 * Real.pi)), q.2.2))

/-- Definitional unfolding of `IsStripSmooth2`. -/
theorem IsStripSmooth2_def (f : ℝ → PeriodicStrip → ℝ) :
    IsStripSmooth2 f ↔
      ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 ((q.2.1 : AddCircle (2 * Real.pi)), q.2.2)) :=
  Iff.rfl

/-- Local-in-time vertical `L¹(ℝ) ∩ L²(ℝ)` domination envelope for `f : ℝ → PeriodicStrip → ℝ`. -/
def HasLocalVerticalEnvelope (f : ℝ → PeriodicStrip → ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b →
    ∃ g : ℝ → ℝ, Integrable g volume ∧ MemLp g 2 volume ∧
      ∀ t ∈ Set.Icc a b, ∀ q : PeriodicStrip, |f t q| ≤ g q.2

/-- Definitional unfolding of `HasLocalVerticalEnvelope`. -/
theorem HasLocalVerticalEnvelope_def (f : ℝ → PeriodicStrip → ℝ) :
    HasLocalVerticalEnvelope f ↔
      ∀ a b : ℝ, a ≤ b →
        ∃ g : ℝ → ℝ, Integrable g volume ∧ MemLp g 2 volume ∧
          ∀ t ∈ Set.Icc a b, ∀ q : PeriodicStrip, |f t q| ≤ g q.2 :=
  Iff.rfl

/-- Local-in-time vertical envelopes for `f` together with its spatial partials
`∂_x f`, `∂_y f`, `∂_{xx} f`, and `∂_{yy} f`. -/
def HasOrder2VerticalEnvelopes (f : ℝ → PeriodicStrip → ℝ) : Prop :=
  HasLocalVerticalEnvelope f ∧
    HasLocalVerticalEnvelope (fun t ↦ stripDerivX (f t)) ∧
    HasLocalVerticalEnvelope (fun t ↦ stripDerivY (f t)) ∧
    HasLocalVerticalEnvelope (fun t ↦ stripDerivX (stripDerivX (f t))) ∧
    HasLocalVerticalEnvelope (fun t ↦ stripDerivY (stripDerivY (f t)))

/-- Definitional unfolding of `HasOrder2VerticalEnvelopes`. -/
theorem HasOrder2VerticalEnvelopes_def (f : ℝ → PeriodicStrip → ℝ) :
    HasOrder2VerticalEnvelopes f ↔
      HasLocalVerticalEnvelope f ∧
        HasLocalVerticalEnvelope (fun t ↦ stripDerivX (f t)) ∧
        HasLocalVerticalEnvelope (fun t ↦ stripDerivY (f t)) ∧
        HasLocalVerticalEnvelope (fun t ↦ stripDerivX (stripDerivX (f t))) ∧
        HasLocalVerticalEnvelope (fun t ↦ stripDerivY (stripDerivY (f t))) :=
  Iff.rfl

/-- Componentwise equivalence for `HasOrder2VerticalEnvelopes`. -/
theorem HasOrder2VerticalEnvelopes_iff (f : ℝ → PeriodicStrip → ℝ) :
    HasOrder2VerticalEnvelopes f ↔
      HasLocalVerticalEnvelope f ∧
        HasLocalVerticalEnvelope (fun t ↦ stripDerivX (f t)) ∧
        HasLocalVerticalEnvelope (fun t ↦ stripDerivY (f t)) ∧
        HasLocalVerticalEnvelope (fun t ↦ stripDerivX (stripDerivX (f t))) ∧
        HasLocalVerticalEnvelope (fun t ↦ stripDerivY (stripDerivY (f t))) :=
  Iff.rfl

/-- Vertical domination envelope on compact time intervals from `HasLocalVerticalEnvelope`. -/
theorem HasLocalVerticalEnvelope.bound {f : ℝ → PeriodicStrip → ℝ} (hf : HasLocalVerticalEnvelope f)
    (a b : ℝ) (hab : a ≤ b) :
    ∃ g : ℝ → ℝ, Integrable g volume ∧ MemLp g 2 volume ∧
      ∀ t ∈ Set.Icc a b, ∀ q : PeriodicStrip, |f t q| ≤ g q.2 :=
  hf a b hab

/-- Zeroth-order local vertical envelope extracted from `HasOrder2VerticalEnvelopes`. -/
theorem HasOrder2VerticalEnvelopes.env0 {f : ℝ → PeriodicStrip → ℝ}
    (hf : HasOrder2VerticalEnvelopes f) : HasLocalVerticalEnvelope f := hf.1

/-- Horizontal-derivative envelope extracted from `HasOrder2VerticalEnvelopes`. -/
theorem HasOrder2VerticalEnvelopes.envX {f : ℝ → PeriodicStrip → ℝ}
    (hf : HasOrder2VerticalEnvelopes f) :
    HasLocalVerticalEnvelope (fun t ↦ stripDerivX (f t)) := hf.2.1

/-- Vertical-derivative envelope extracted from `HasOrder2VerticalEnvelopes`. -/
theorem HasOrder2VerticalEnvelopes.envY {f : ℝ → PeriodicStrip → ℝ}
    (hf : HasOrder2VerticalEnvelopes f) :
    HasLocalVerticalEnvelope (fun t ↦ stripDerivY (f t)) := hf.2.2.1

/-- Second horizontal-derivative envelope extracted from `HasOrder2VerticalEnvelopes`. -/
theorem HasOrder2VerticalEnvelopes.envXX {f : ℝ → PeriodicStrip → ℝ}
    (hf : HasOrder2VerticalEnvelopes f) :
    HasLocalVerticalEnvelope (fun t ↦ stripDerivX (stripDerivX (f t))) := hf.2.2.2.1

/-- Second vertical-derivative envelope extracted from `HasOrder2VerticalEnvelopes`. -/
theorem HasOrder2VerticalEnvelopes.envYY {f : ℝ → PeriodicStrip → ℝ}
    (hf : HasOrder2VerticalEnvelopes f) :
    HasLocalVerticalEnvelope (fun t ↦ stripDerivY (stripDerivY (f t))) := hf.2.2.2.2

/-- The zero function has a local vertical envelope. -/
theorem hasLocalVerticalEnvelope_zero :
    HasLocalVerticalEnvelope (fun _ _ ↦ (0 : ℝ)) := by
  intro a b _
  refine ⟨0, integrable_zero _ _ _, MemLp.zero, fun _ _ _ ↦ by simp⟩

/-- Local vertical envelopes are preserved under negation. -/
theorem hasLocalVerticalEnvelope_neg {f : ℝ → PeriodicStrip → ℝ}
    (hf : HasLocalVerticalEnvelope f) :
    HasLocalVerticalEnvelope (fun t q ↦ -f t q) := by
  intro a b hab
  rcases hf a b hab with ⟨g, hg1, hg2, hle⟩
  refine ⟨g, hg1, hg2, fun t ht q ↦ ?_⟩
  simpa [abs_neg] using hle t ht q

/-- Local vertical envelopes are preserved under scalar multiplication. -/
theorem hasLocalVerticalEnvelope_const_mul (c : ℝ) {f : ℝ → PeriodicStrip → ℝ}
    (hf : HasLocalVerticalEnvelope f) :
    HasLocalVerticalEnvelope (fun t q ↦ c * f t q) := by
  intro a b hab
  rcases hf a b hab with ⟨g, hg1, hg2, hle⟩
  refine ⟨fun y ↦ |c| * g y, hg1.const_mul |c|, hg2.const_mul |c|, fun t ht q ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hle t ht q) (abs_nonneg c)

/-- Local vertical envelopes are preserved under pointwise addition. -/
theorem hasLocalVerticalEnvelope_add {f₁ f₂ : ℝ → PeriodicStrip → ℝ}
    (h₁ : HasLocalVerticalEnvelope f₁) (h₂ : HasLocalVerticalEnvelope f₂) :
    HasLocalVerticalEnvelope (fun t q ↦ f₁ t q + f₂ t q) := by
  intro a b hab
  rcases h₁ a b hab with ⟨g₁, hg₁1, hg₁2, hle₁⟩
  rcases h₂ a b hab with ⟨g₂, hg₂1, hg₂2, hle₂⟩
  refine ⟨fun y ↦ g₁ y + g₂ y, hg₁1.add hg₂1, hg₁2.add hg₂2, fun t ht q ↦ ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hle₁ t ht q) (hle₂ t ht q))

/-- Local vertical envelopes are preserved under pointwise subtraction. -/
theorem hasLocalVerticalEnvelope_sub {f₁ f₂ : ℝ → PeriodicStrip → ℝ}
    (h₁ : HasLocalVerticalEnvelope f₁) (h₂ : HasLocalVerticalEnvelope f₂) :
    HasLocalVerticalEnvelope (fun t q ↦ f₁ t q - f₂ t q) := by
  simpa only [sub_eq_add_neg] using
    hasLocalVerticalEnvelope_add h₁ (hasLocalVerticalEnvelope_neg h₂)

/-- The zero function has order-2 vertical envelopes. -/
theorem hasOrder2VerticalEnvelopes_zero :
    HasOrder2VerticalEnvelopes (fun _ _ ↦ (0 : ℝ)) := by
  have hx0 : (fun (_ : ℝ) ↦ stripDerivX (fun _ : PeriodicStrip ↦ (0 : ℝ))) = fun _ _ ↦ 0 := by
    ext t q; simp [stripDerivX_apply]
  have hy0 : (fun (_ : ℝ) ↦ stripDerivY (fun _ : PeriodicStrip ↦ (0 : ℝ))) = fun _ _ ↦ 0 := by
    ext t q; simp [stripDerivY_apply]
  have hxx0 : (fun (_ : ℝ) ↦ stripDerivX (stripDerivX (fun _ : PeriodicStrip ↦ (0 : ℝ)))) =
      fun _ _ ↦ 0 := by
    ext t q; simp [stripDerivX_apply]
  have hyy0 : (fun (_ : ℝ) ↦ stripDerivY (stripDerivY (fun _ : PeriodicStrip ↦ (0 : ℝ)))) =
      fun _ _ ↦ 0 := by
    ext t q; simp [stripDerivY_apply]
  refine ⟨hasLocalVerticalEnvelope_zero, ?_, ?_, ?_, ?_⟩
  · rw [hx0]; exact hasLocalVerticalEnvelope_zero
  · rw [hy0]; exact hasLocalVerticalEnvelope_zero
  · rw [hxx0]; exact hasLocalVerticalEnvelope_zero
  · rw [hyy0]; exact hasLocalVerticalEnvelope_zero

/-- Lift of `f : ℝ → PeriodicStrip → ℝ` to `ℝ × ℝ × ℝ`. -/
def stripLift3 (f : ℝ → PeriodicStrip → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  f q.1 ((q.2.1 : AddCircle (2 * Real.pi)), q.2.2)

/-- Definitional unfolding of `stripLift3`. -/
theorem stripLift3_def (f : ℝ → PeriodicStrip → ℝ) :
    stripLift3 f = fun q : ℝ × ℝ × ℝ ↦
      f q.1 ((q.2.1 : AddCircle (2 * Real.pi)), q.2.2) := by rfl

/-- Pointwise evaluation of `stripLift3`. -/
@[simp, grind =]
theorem stripLift3_apply (f : ℝ → PeriodicStrip → ℝ) (q : ℝ × ℝ × ℝ) :
    stripLift3 f q = f q.1 ((q.2.1 : AddCircle (2 * Real.pi)), q.2.2) := by rfl

private lemma stripQuotientMap3 :
    Topology.IsQuotientMap
      (fun q : ℝ × ℝ × ℝ ↦ (q.1, ((q.2.1 : AddCircle (2 * Real.pi)), q.2.2))) :=
  (IsOpenMap.id.prodMap ((QuotientAddGroup.isOpenMap_coe
      (N := AddSubgroup.zmultiples (2 * Real.pi))).prodMap IsOpenMap.id)).isQuotientMap
    (continuous_id.prodMap ((AddCircle.continuous_mk' _).prodMap continuous_id))
    (fun ⟨t, x, y⟩ ↦ ⟨(t, Quotient.out x, y), by simp⟩)

/-- Smoothness of `stripLift3 f` from `IsStripSmooth2 f`. -/
theorem isStripSmooth2_lift3 {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f) :
    ContDiff ℝ 2 (stripLift3 f) := hf

/-- `C¹` lift regularity extracted from `IsStripSmooth2`. -/
theorem IsStripSmooth2.lift3_contDiff1 {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f) :
    ContDiff ℝ 1 (stripLift3 f) :=
  hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)

/-- Time-slice continuity from continuity of `stripLift3 f`. -/
theorem continuous_time_of_continuous_lift3 {f : ℝ → PeriodicStrip → ℝ}
    (hc : Continuous (stripLift3 f)) (t : ℝ) : Continuous (f t) := by
  have hcont : Continuous (fun q : ℝ × PeriodicStrip ↦ f q.1 q.2) :=
    stripQuotientMap3.continuous_iff.2 hc
  exact hcont.comp (continuous_const.prodMk continuous_id)

/-- Quotient-representative induction on `PeriodicStrip`. -/
theorem strip_induction (p : PeriodicStrip) :
    ∃ x y : ℝ, p = ((x : AddCircle (2 * Real.pi)), y) :=
  ⟨Quotient.out p.1, p.2, by simp⟩

/-- Unit time vector `(1, 0, 0)` in `ℝ × ℝ × ℝ`. -/
def eT : ℝ × ℝ × ℝ := (1, 0, 0)

/-- Definitional value of `eT`. -/
theorem eT_def : eT = (1, 0, 0) := by rfl

/-- Unit horizontal vector `(0, 1, 0)` in `ℝ × ℝ × ℝ`. -/
def eX : ℝ × ℝ × ℝ := (0, 1, 0)

/-- Definitional value of `eX`. -/
theorem eX_def : eX = (0, 1, 0) := by rfl

/-- Unit vertical vector `(0, 0, 1)` in `ℝ × ℝ × ℝ`. -/
def eY : ℝ × ℝ × ℝ := (0, 0, 1)

/-- Definitional value of `eY`. -/
theorem eY_def : eY = (0, 0, 1) := by rfl

private lemma hasDerivAt_t_line (t x y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (τ, (x, y))) eT t :=
  ((hasDerivAt_id t).hasFDerivAt.prodMk
    (hasDerivAt_const t (x, y)).hasFDerivAt).hasDerivAt.congr_deriv (by ext <;> simp [eT])

private lemma hasDerivAt_x_line (t x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (t, (x + s, y))) eX 0 :=
  ((hasDerivAt_const (0 : ℝ) t).hasFDerivAt.prodMk
    ((((hasDerivAt_id (0 : ℝ)).const_add x).hasFDerivAt).prodMk
      (hasDerivAt_const (0 : ℝ) y).hasFDerivAt)).hasDerivAt.congr_deriv
    (by ext <;> simp [eX])

private lemma hasDerivAt_y_line (t x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ (t, (x, y'))) eY y :=
  ((hasDerivAt_const y t).hasFDerivAt.prodMk
    ((hasDerivAt_const y x).hasFDerivAt.prodMk
      (hasDerivAt_id y).hasFDerivAt)).hasDerivAt.congr_deriv (by ext <;> simp [eY])

/-- `stripDerivT` expressed via `fderiv` of `stripLift3`. -/
theorem stripDerivT_lift3 {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f)
    (t x y : ℝ) :
    stripDerivT f t ((x : AddCircle (2 * Real.pi)), y) = fderiv ℝ (stripLift3 f) (t, x, y) eT := by
  have hd := ((hf.contDiffAt (x := (t, x, y))).differentiableAt
    two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_t_line t x y)
  exact hd.deriv

/-- `stripDerivX` expressed via `fderiv` of `stripLift3`. -/
theorem stripDerivX_lift3_of1 {f : ℝ → PeriodicStrip → ℝ}
    (hf : ContDiff ℝ 1 (stripLift3 f)) (t x y : ℝ) :
    stripDerivX (f t) ((x : AddCircle (2 * Real.pi)), y) =
      fderiv ℝ (stripLift3 f) (t, x, y) eX := by
  have hcomp := ((hf.contDiffAt (x := (t, (x + 0, y)))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_x_line t x y)
  have hfun : (fun s : ℝ ↦ f t ((x : AddCircle (2 * Real.pi)) + (s : AddCircle (2 * Real.pi)), y)) =
      stripLift3 f ∘ fun s : ℝ ↦ (t, (x + s, y)) := by
    ext s; simp [stripLift3, QuotientAddGroup.mk_add]
  rw [stripDerivX_apply, hfun]
  simpa using hcomp.deriv

/-- `stripDerivX` expressed via `fderiv` of `stripLift3`. -/
theorem stripDerivX_lift3 {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f)
    (t x y : ℝ) :
    stripDerivX (f t) ((x : AddCircle (2 * Real.pi)), y) =
      fderiv ℝ (stripLift3 f) (t, x, y) eX :=
  stripDerivX_lift3_of1 (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) t x y

/-- `stripDerivY` expressed via `fderiv` of `stripLift3`. -/
theorem stripDerivY_lift3_of1 {f : ℝ → PeriodicStrip → ℝ}
    (hf : ContDiff ℝ 1 (stripLift3 f)) (t x y : ℝ) :
    stripDerivY (f t) ((x : AddCircle (2 * Real.pi)), y) =
      fderiv ℝ (stripLift3 f) (t, x, y) eY := by
  have hd := ((hf.contDiffAt (x := (t, x, y))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_y_line t x y)
  exact hd.deriv

/-- `stripDerivY` expressed via `fderiv` of `stripLift3`. -/
theorem stripDerivY_lift3 {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f)
    (t x y : ℝ) :
    stripDerivY (f t) ((x : AddCircle (2 * Real.pi)), y) =
      fderiv ℝ (stripLift3 f) (t, x, y) eY :=
  stripDerivY_lift3_of1 (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) t x y

/-- `C¹` regularity of directional derivatives of `stripLift3 f`. -/
theorem contDiff1_lift3_deriv {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f)
    (v : ℝ × ℝ × ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (stripLift3 f) q v) :=
  (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private lemma contDiff1_lift3_stripDerivX {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f) :
    ContDiff ℝ 1 (stripLift3 (fun t ↦ stripDerivX (f t))) := by
  have heq : stripLift3 (fun t ↦ stripDerivX (f t)) = fun q ↦ fderiv ℝ (stripLift3 f) q eX := by
    ext ⟨t, x, y⟩; exact stripDerivX_lift3 hf t x y
  rw [heq]; exact contDiff1_lift3_deriv hf eX

private lemma contDiff1_lift3_stripDerivY {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f) :
    ContDiff ℝ 1 (stripLift3 (fun t ↦ stripDerivY (f t))) := by
  have heq : stripLift3 (fun t ↦ stripDerivY (f t)) = fun q ↦ fderiv ℝ (stripLift3 f) q eY := by
    ext ⟨t, x, y⟩; exact stripDerivY_lift3 hf t x y
  rw [heq]; exact contDiff1_lift3_deriv hf eY

/-- Second `x`-partial expressed via iterated `fderiv` of `stripLift3`. -/
theorem stripDerivXX_lift3 {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f)
    (t x y : ℝ) :
    stripDerivX (stripDerivX (f t)) ((x : AddCircle (2 * Real.pi)), y) =
      fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 f) z eX) (t, x, y) eX := by
  rw [stripDerivX_lift3_of1 (contDiff1_lift3_stripDerivX hf) t x y]
  have heq : stripLift3 (fun τ ↦ stripDerivX (f τ)) =
      fun z ↦ fderiv ℝ (stripLift3 f) z eX := by
    ext ⟨τ, x', y'⟩; exact stripDerivX_lift3 hf τ x' y'
  rw [heq]

/-- Second `y`-partial expressed via iterated `fderiv` of `stripLift3`. -/
theorem stripDerivYY_lift3 {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f)
    (t x y : ℝ) :
    stripDerivY (stripDerivY (f t)) ((x : AddCircle (2 * Real.pi)), y) =
      fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 f) z eY) (t, x, y) eY := by
  rw [stripDerivY_lift3_of1 (contDiff1_lift3_stripDerivY hf) t x y]
  have heq : stripLift3 (fun τ ↦ stripDerivY (f τ)) =
      fun z ↦ fderiv ℝ (stripLift3 f) z eY := by
    ext ⟨τ, x', y'⟩; exact stripDerivY_lift3 hf τ x' y'
  rw [heq]

private lemma contDiff1_x_of_contDiff1_lift3 {f : ℝ → PeriodicStrip → ℝ}
    (hf : ContDiff ℝ 1 (stripLift3 f)) (t y : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ ↦ ((stripLift (f t) x y : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))

private lemma contDiff1_y_of_contDiff1_lift3 {f : ℝ → PeriodicStrip → ℝ}
    (hf : ContDiff ℝ 1 (stripLift3 f)) (t : ℝ) (x : AddCircle (2 * Real.pi)) :
    ContDiff ℝ 1 (fun y : ℝ ↦ (f t (x, y) : ℂ)) := by
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep x
  have hfun : (fun y : ℝ ↦ (f t (x, y) : ℂ)) = fun y ↦ (stripLift3 f (t, x₀, y) : ℂ) := by
    ext y; simp [stripLift3, hx₀]
  rw [hfun]
  exact Complex.ofRealCLM.contDiff.comp
    (hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))

/-- Continuity of each time slice of an `IsStripSmooth2` function. -/
theorem continuous_of_isStripSmooth2 {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f)
    (t : ℝ) : Continuous (f t) :=
  continuous_time_of_continuous_lift3 hf.continuous t

/-- Continuity of `∂_x f(t)` for `IsStripSmooth2 f`. -/
theorem continuous_stripDerivX_of_smooth2 {f : ℝ → PeriodicStrip → ℝ}
    (hf : IsStripSmooth2 f) (t : ℝ) : Continuous (stripDerivX (f t)) :=
  continuous_time_of_continuous_lift3 (contDiff1_lift3_stripDerivX hf).continuous t

/-- Continuity of `∂_y f(t)` for `IsStripSmooth2 f`. -/
theorem continuous_stripDerivY_of_smooth2 {f : ℝ → PeriodicStrip → ℝ}
    (hf : IsStripSmooth2 f) (t : ℝ) : Continuous (stripDerivY (f t)) :=
  continuous_time_of_continuous_lift3 (contDiff1_lift3_stripDerivY hf).continuous t

/-- Continuity of `∂_{xx} f(t)` for `IsStripSmooth2 f`. -/
theorem continuous_stripDerivXX_of_smooth2 {f : ℝ → PeriodicStrip → ℝ}
    (hf : IsStripSmooth2 f) (t : ℝ) : Continuous (stripDerivX (stripDerivX (f t))) := by
  refine continuous_time_of_continuous_lift3 (f := fun τ ↦ stripDerivX (stripDerivX (f τ))) ?_ t
  have heq : stripLift3 (fun τ ↦ stripDerivX (stripDerivX (f τ))) =
      fun q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 f) z eX) q eX := by
    ext ⟨τ, x, y⟩; exact stripDerivXX_lift3 hf τ x y
  rw [heq]
  exact (((contDiff1_lift3_deriv hf eX).fderiv_right (m := 0) le_rfl).clm_apply
    contDiff_const).continuous

/-- Continuity of `∂_{yy} f(t)` for `IsStripSmooth2 f`. -/
theorem continuous_stripDerivYY_of_smooth2 {f : ℝ → PeriodicStrip → ℝ}
    (hf : IsStripSmooth2 f) (t : ℝ) : Continuous (stripDerivY (stripDerivY (f t))) := by
  refine continuous_time_of_continuous_lift3 (f := fun τ ↦ stripDerivY (stripDerivY (f τ))) ?_ t
  have heq : stripLift3 (fun τ ↦ stripDerivY (stripDerivY (f τ))) =
      fun q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 f) z eY) q eY := by
    ext ⟨τ, x, y⟩; exact stripDerivYY_lift3 hf τ x y
  rw [heq]
  exact (((contDiff1_lift3_deriv hf eY).fderiv_right (m := 0) le_rfl).clm_apply
    contDiff_const).continuous

/-- Continuity of `Δ f(t)` for `IsStripSmooth2 f`. -/
theorem continuous_stripLaplacian_of_smooth2 {f : ℝ → PeriodicStrip → ℝ}
    (hf : IsStripSmooth2 f) (t : ℝ) : Continuous (stripLaplacian (f t)) :=
  (continuous_stripDerivXX_of_smooth2 hf t).add (continuous_stripDerivYY_of_smooth2 hf t)

private lemma integrable_real_stripVolume {f : PeriodicStrip → ℝ}
    (hc : Continuous f) {g : ℝ → ℝ} (hg : Integrable g volume)
    (hle : ∀ q : PeriodicStrip, |f q| ≤ g q.2) :
    Integrable (fun q : PeriodicStrip ↦ (f q : ℂ)) stripVolume := by
  rw [integrable_stripVolume_iff_haar, stripHaar_def]
  exact (hg.comp_snd (μ := @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)).mono'
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
    (.of_forall fun q ↦ by simpa [Complex.norm_real] using hle q)

private lemma memLp_real_stripVolume {f : PeriodicStrip → ℝ}
    (hc : Continuous f) {g : ℝ → ℝ} (hg : MemLp g 2 volume)
    (hle : ∀ q : PeriodicStrip, |f q| ≤ g q.2) :
    MemLp (fun q : PeriodicStrip ↦ (f q : ℂ)) 2 stripVolume := by
  rw [memLp_stripVolume_iff_haar, stripHaar_def]
  have hmeas : AEStronglyMeasurable (fun q : PeriodicStrip ↦ (f q : ℂ))
      ((@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩).prod (volume : Measure ℝ)) :=
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hg2 := ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).comp_snd
    (μ := @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
  refine hg2.mono' (hmeas.norm.pow 2) (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((hle q).trans (le_abs_self _)) 2

/-- `L¹(stripVolume)` integrability from continuity and a local vertical envelope. -/
theorem integrable_of_envelope {f : ℝ → PeriodicStrip → ℝ}
    (hf_cont : ∀ t, Continuous (f t)) (hf_env : HasLocalVerticalEnvelope f) (t : ℝ) :
    Integrable (fun q : PeriodicStrip ↦ (f t q : ℂ)) stripVolume := by
  rcases hf_env t t le_rfl with ⟨g, hg1, _, hle⟩
  exact integrable_real_stripVolume (hf_cont t) hg1 (hle t (Set.left_mem_Icc.2 le_rfl))

/-- `L²(stripVolume)` membership from continuity and a local vertical envelope. -/
theorem memLp_of_envelope {f : ℝ → PeriodicStrip → ℝ}
    (hf_cont : ∀ t, Continuous (f t)) (hf_env : HasLocalVerticalEnvelope f) (t : ℝ) :
    MemLp (fun q : PeriodicStrip ↦ (f t q : ℂ)) 2 stripVolume := by
  rcases hf_env t t le_rfl with ⟨g, _, hg2, hle⟩
  exact memLp_real_stripVolume (hf_cont t) hg2 (hle t (Set.left_mem_Icc.2 le_rfl))

/-- Vertical slice `L¹(ℝ)` integrability from continuity and a local vertical envelope. -/
theorem integrable_slice_of_envelope {f : ℝ → PeriodicStrip → ℝ}
    (hf_cont : ∀ t, Continuous (f t)) (hf_env : HasLocalVerticalEnvelope f)
    (t : ℝ) (x : AddCircle (2 * Real.pi)) :
    Integrable (fun y : ℝ ↦ (f t (x, y) : ℂ)) volume := by
  rcases hf_env t t le_rfl with ⟨g, hg1, _, hle⟩
  have hc : Continuous (fun y : ℝ ↦ (f t (x, y) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hf_cont t).comp (continuous_const.prodMk continuous_id))
  refine hg1.mono' hc.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  simpa [Complex.norm_real] using hle t (Set.left_mem_Icc.2 le_rfl) (x, y)

private lemma stripDerivX_ofReal {f : PeriodicStrip → ℝ}
    (hdiff : ∀ x y : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ stripLift f (x + s) y) 0)
    (q : PeriodicStrip) :
    stripDerivX (fun p ↦ (f p : ℂ)) q = ((stripDerivX f q : ℝ) : ℂ) := by
  obtain ⟨x, y, rfl⟩ := strip_induction q
  have hfun : (fun s : ℝ ↦ f ((x : AddCircle (2 * Real.pi)) + (s : AddCircle (2 * Real.pi)), y)) =
      fun s ↦ stripLift f (x + s) y := by
    ext s; simp [stripLift_apply, QuotientAddGroup.mk_add]
  have hd0 : HasDerivAt (fun s : ℝ ↦ stripLift f (x + s) y)
      (stripDerivX f ((x : AddCircle (2 * Real.pi)), y)) 0 := by
    rw [stripDerivX_apply, hfun]; exact (hdiff x y).hasDerivAt
  simpa [stripDerivX_apply, hfun] using hd0.ofReal_comp.deriv

private lemma stripDerivY_ofReal {f : PeriodicStrip → ℝ}
    (hdiff : ∀ x : AddCircle (2 * Real.pi), ∀ y : ℝ,
      DifferentiableAt ℝ (fun y' : ℝ ↦ f (x, y')) y)
    (q : PeriodicStrip) :
    stripDerivY (fun p ↦ (f p : ℂ)) q = ((stripDerivY f q : ℝ) : ℂ) := by
  simpa [stripDerivY_apply] using (hdiff q.1 q.2).hasDerivAt.ofReal_comp.deriv

/-- Additivity of `stripFourier`. -/
theorem stripFourier_add {f₁ f₂ : PeriodicStrip → ℂ}
    (h₁ : Integrable f₁ stripVolume) (h₂ : Integrable f₂ stripVolume) (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ f₁ q + f₂ q) k ξ = stripFourier f₁ k ξ + stripFourier f₂ k ξ := by
  have hker : ∀ (h : PeriodicStrip → ℂ), Integrable h stripVolume →
      Integrable (fun p : PeriodicStrip ↦
        _root_.fourier (-k) p.1 * (Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) * h p))
        stripVolume := by
    intro h hh
    have hc : Continuous (fun p : PeriodicStrip ↦
        _root_.fourier (-k) p.1 * Complex.exp (-(p.2 * ξ : ℂ) * Complex.I)) :=
      ((_root_.fourier (-k)).continuous.comp continuous_fst).mul (by fun_prop)
    refine (hh.bdd_mul (c := 1) hc.aestronglyMeasurable (.of_forall fun p ↦ ?_)).congr
      (.of_forall fun p ↦ by simp [mul_assoc])
    rw [norm_mul, _root_.fourier_apply, Circle.norm_coe, one_mul,
      show -(p.2 * ξ : ℂ) * Complex.I = ((-(p.2 * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [stripFourier_apply, stripFourier_apply, stripFourier_apply]
  simp_rw [smul_eq_mul, mul_add]
  rw [integral_add (hker f₁ h₁) (hker f₂ h₂), mul_add]

/-- Scalar multiplication homogeneity of `stripFourier`. -/
theorem stripFourier_const_mul (c : ℂ) {f : PeriodicStrip → ℂ} (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ c * f q) k ξ = c * stripFourier f k ξ := by
  rw [stripFourier_apply, stripFourier_apply]
  simp_rw [smul_eq_mul]
  have hmul : (fun p : PeriodicStrip ↦
      _root_.fourier (-k) p.1 * (Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) * (c * f p))) =
      fun p ↦ c * (_root_.fourier (-k) p.1 *
        (Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) * f p)) := by
    ext p; ring
  rw [hmul, integral_const_mul c]; ring

/-- Negation linearity of `stripFourier`. -/
theorem stripFourier_neg {f : PeriodicStrip → ℂ} (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ -f q) k ξ = -stripFourier f k ξ := by
  simpa using stripFourier_const_mul (-1 : ℂ) (f := f) k ξ

/-- Subtraction linearity of `stripFourier`. -/
theorem stripFourier_sub {f₁ f₂ : PeriodicStrip → ℂ}
    (h₁ : Integrable f₁ stripVolume) (h₂ : Integrable f₂ stripVolume) (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ f₁ q - f₂ q) k ξ = stripFourier f₁ k ξ - stripFourier f₂ k ξ := by
  have hsub : (fun q ↦ f₁ q - f₂ q) = fun q ↦ f₁ q + (-f₂) q := by
    ext q; simp [sub_eq_add_neg]
  have hneg : stripFourier (-f₂) k ξ = -stripFourier f₂ k ξ := by
    simpa [Pi.neg_apply] using stripFourier_neg (f := f₂) k ξ
  rw [hsub, stripFourier_add h₁ h₂.neg k ξ, hneg, sub_eq_add_neg]

/-- `stripFourier` multiplier identity for `∂_x` of a `C¹` function. -/
theorem stripFourier_stripDerivX_of_contDiff1 {f : ℝ → PeriodicStrip → ℝ}
    (hf1 : ContDiff ℝ 1 (stripLift3 f))
    (hf_int : ∀ t, Integrable (fun q ↦ (f t q : ℂ)) stripVolume)
    (hfx_int : ∀ t, Integrable (fun q ↦ ((stripDerivX (f t) q : ℝ) : ℂ)) stripVolume)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ ((stripDerivX (f t) q : ℝ) : ℂ)) k ξ =
      Complex.I * (k : ℂ) * stripFourier (fun q ↦ (f t q : ℂ)) k ξ := by
  have hdiff : ∀ x y : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ stripLift (f t) (x + s) y) 0 := fun x y ↦
    (hf1.comp (contDiff_const.prodMk ((contDiff_const.add contDiff_id).prodMk
      contDiff_const))).differentiable one_ne_zero 0
  have heq : (fun q : PeriodicStrip ↦ ((stripDerivX (f t) q : ℝ) : ℂ)) =
      stripDerivX (fun q : PeriodicStrip ↦ (f t q : ℂ)) := by
    ext q; exact (stripDerivX_ofReal hdiff q).symm
  rw [heq]
  exact stripFourier_stripDerivX (hf_int t) (by rw [← heq]; exact hfx_int t)
    (fun y ↦ contDiff1_x_of_contDiff1_lift3 hf1 t y) k ξ

private lemma diffAt_y_of_contDiff1_lift3 {f : ℝ → PeriodicStrip → ℝ}
    (hf1 : ContDiff ℝ 1 (stripLift3 f)) (t : ℝ) (x : AddCircle (2 * Real.pi)) (y : ℝ) :
    DifferentiableAt ℝ (fun y' : ℝ ↦ f t (x, y')) y := by
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep x
  have hfun : (fun y' : ℝ ↦ f t (x, y')) = fun y' ↦ stripLift3 f (t, x₀, y') := by
    ext y'; simp [stripLift3, hx₀]
  rw [hfun]
  exact (hf1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
    one_ne_zero y

/-- `stripFourier` multiplier identity for `∂_y` of a `C¹` function. -/
theorem stripFourier_stripDerivY_of_contDiff1 {f : ℝ → PeriodicStrip → ℝ}
    (hf1 : ContDiff ℝ 1 (stripLift3 f))
    (hf_int : ∀ t, Integrable (fun q ↦ (f t q : ℂ)) stripVolume)
    (hfy_int : ∀ t, Integrable (fun q ↦ ((stripDerivY (f t) q : ℝ) : ℂ)) stripVolume)
    (hf_slice : ∀ t x, Integrable (fun y ↦ (f t (x, y) : ℂ)) volume)
    (hfy_slice : ∀ t x, Integrable (fun y ↦ ((stripDerivY (f t) (x, y) : ℝ) : ℂ)) volume)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ ((stripDerivY (f t) q : ℝ) : ℂ)) k ξ =
      Complex.I * (ξ : ℂ) * stripFourier (fun q ↦ (f t q : ℂ)) k ξ := by
  have heq : (fun q : PeriodicStrip ↦ ((stripDerivY (f t) q : ℝ) : ℂ)) =
      stripDerivY (fun q : PeriodicStrip ↦ (f t q : ℂ)) := by
    ext q; exact (stripDerivY_ofReal (diffAt_y_of_contDiff1_lift3 hf1 t) q).symm
  rw [heq]
  exact stripFourier_stripDerivY (hf_int t) (by rw [← heq]; exact hfy_int t)
    (fun x ↦ ⟨contDiff1_y_of_contDiff1_lift3 hf1 t x, hf_slice t x,
      by rw [← heq]; exact hfy_slice t x⟩) k ξ

/-- `stripFourier` multiplier identity `-(k² + ξ²)` for `Δ f(t)`. -/
theorem stripFourier_stripLaplacian_of_smooth {f : ℝ → PeriodicStrip → ℝ}
    (hf : IsStripSmooth2 f) (henv : HasOrder2VerticalEnvelopes f)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ (stripLaplacian (f t) q : ℂ)) k ξ =
      -(((k : ℝ) ^ 2 + ξ ^ 2 : ℝ) : ℂ) * stripFourier (fun q ↦ (f t q : ℂ)) k ξ := by
  have hf1 : ContDiff ℝ 1 (stripLift3 f) := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hfx1 := contDiff1_lift3_stripDerivX hf
  have hfy1 := contDiff1_lift3_stripDerivY hf
  have hc0 := continuous_of_isStripSmooth2 hf
  have hcx := continuous_stripDerivX_of_smooth2 hf
  have hcy := continuous_stripDerivY_of_smooth2 hf
  have hi0 := integrable_of_envelope hc0 henv.1
  have hix := integrable_of_envelope hcx henv.2.1
  have hiy := integrable_of_envelope hcy henv.2.2.1
  have hixx := integrable_of_envelope (continuous_stripDerivXX_of_smooth2 hf) henv.2.2.2.1
  have hiyy := integrable_of_envelope (continuous_stripDerivYY_of_smooth2 hf) henv.2.2.2.2
  have hsy := integrable_slice_of_envelope hcy henv.2.2.1
  have hsyy := integrable_slice_of_envelope (continuous_stripDerivYY_of_smooth2 hf) henv.2.2.2.2
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hxx : stripFourier (fun q ↦ ((stripDerivX (stripDerivX (f t)) q : ℝ) : ℂ)) k ξ =
      -((k : ℂ) ^ 2) * stripFourier (fun q ↦ (f t q : ℂ)) k ξ := by
    rw [stripFourier_stripDerivX_of_contDiff1 hfx1 hix hixx t k ξ,
      stripFourier_stripDerivX_of_contDiff1 hf1 hi0 hix t k ξ]
    calc Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * stripFourier (fun q ↦ (f t q : ℂ)) k ξ)
        = (Complex.I * Complex.I) * (k : ℂ) ^ 2 * stripFourier (fun q ↦ (f t q : ℂ)) k ξ := by
          ring
      _ = -((k : ℂ) ^ 2) * stripFourier (fun q ↦ (f t q : ℂ)) k ξ := by rw [hI2]; ring
  have hyy : stripFourier (fun q ↦ ((stripDerivY (stripDerivY (f t)) q : ℝ) : ℂ)) k ξ =
      -((ξ : ℂ) ^ 2) * stripFourier (fun q ↦ (f t q : ℂ)) k ξ := by
    rw [stripFourier_stripDerivY_of_contDiff1 hfy1 hiy hiyy hsy hsyy t k ξ,
      stripFourier_stripDerivY_of_contDiff1 hf1 hi0 hiy
        (integrable_slice_of_envelope hc0 henv.1) hsy t k ξ]
    calc Complex.I * (ξ : ℂ) * (Complex.I * (ξ : ℂ) * stripFourier (fun q ↦ (f t q : ℂ)) k ξ)
        = (Complex.I * Complex.I) * (ξ : ℂ) ^ 2 * stripFourier (fun q ↦ (f t q : ℂ)) k ξ := by
          ring
      _ = -((ξ : ℂ) ^ 2) * stripFourier (fun q ↦ (f t q : ℂ)) k ξ := by rw [hI2]; ring
  have hadd : (fun q : PeriodicStrip ↦ (stripLaplacian (f t) q : ℂ)) =
      fun q ↦ ((stripDerivX (stripDerivX (f t)) q : ℝ) : ℂ) +
        ((stripDerivY (stripDerivY (f t)) q : ℝ) : ℂ) := by
    ext q; rw [stripLaplacian_apply, Complex.ofReal_add]
  rw [hadd, stripFourier_add (hixx t) (hiyy t) k ξ, hxx, hyy]
  push_cast; ring


end RegularityAndSharedCore

end Papers.arxiv_2401_17102
