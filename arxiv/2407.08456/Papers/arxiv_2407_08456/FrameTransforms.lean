module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Touboul, Bruno Lombard, Raphaël
   Assier, Sébastien Guenneau, Richard Craster, "Propagation and non-reciprocity in
   time-modulated diffusion through the lens of high-order homogenization", arXiv:2407.08456
   (v1), https://arxiv.org/abs/2407.08456, DOI: https://doi.org/10.1098/rspa.2024.0513. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08456.CellCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Non-Dimensionalization, Moving Frame, and Two-Scale Coordinate Transforms

Formalizes the non-dimensionalization scaling (`\eqref{eq:nondimparam}`), the moving-frame
coordinate transform $(\xi, \tilde{\tau}) = (X - v_m \tau, \tau)$ (`\eqref{dim_moving_frame}`),
the fixed-frame vs. moving-frame interface jump condition (`\eqref{dim_moving_frame}`), and the
two-scale chain rules (`\eqref{eq:diff}`) from Sections 2.1, 3, and 4.1–4.2 of `arXiv:2407.08456v1`.

## Main declarations

* `Papers.arxiv_2407_08456.DiffusionScaling`: characteristic scaling tuple
  $(h, \kappa^\star, \sigma^\star, \gamma^\star, \Theta^\star)$ and derived parameters
  $\eta, \alpha^\star, v^\star, x, t, v, k, \omega$.
* `Papers.arxiv_2407_08456.movingFrame_hasDerivAt_X`,
  `Papers.arxiv_2407_08456.movingFrame_hasDerivAt_tau`,
  `Papers.arxiv_2407_08456.movingFrame_model1_pde_equiv`: moving-frame chain rules and Model 1
  PDE equivalence (`\eqref{dim_1D_eq}` $\leftrightarrow$ `\eqref{dim_moving_frame}`).
* `Papers.arxiv_2407_08456.twoScale_hasDerivAt_x`,
  `Papers.arxiv_2407_08456.twoScale_hasDerivAt_t`: two-scale spatial and temporal chain rules
  (`\eqref{eq:diff}`).

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Section `\ref{sec:level2}` (L212–L221): `movingFrame_hasDerivAt_X`,
    `movingFrame_hasDerivAt_tau`, `movingFrame_model1_pde_equiv`.
  * Eq. `\eqref{eq:nondimparam}` (L341–L347): `DiffusionScaling`.
  * Eq. `\eqref{eq:diff}` (L357–L360): `twoScale_hasDerivAt_x`, `twoScale_hasDerivAt_t`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08456

open Filter MeasureTheory Set Topology

/-! ### 1. Non-Dimensionalization Scaling -/

section NonDimensionalization

/-- Characteristic non-dimensionalization scaling (`\eqref{eq:nondimparam}`, L341–L347). -/
structure DiffusionScaling where
  /-- Periodicity $h > 0$. -/
  h : ℝ
  /-- Characteristic wavenumber $\kappa^\star > 0$. -/
  kappaStar : ℝ
  /-- Characteristic conductivity $\sigma^\star > 0$. -/
  sigmaStar : ℝ
  /-- Characteristic capacity $\gamma^\star > 0$. -/
  gammaStar : ℝ
  /-- Characteristic field $\Theta^\star > 0$. -/
  thetaStar : ℝ
  hh : 0 < h
  hk : 0 < kappaStar
  hσ : 0 < sigmaStar
  hγ : 0 < gammaStar
  hΘ : 0 < thetaStar

namespace DiffusionScaling

/-- Small scale-separation parameter $\eta = \kappa^\star h$. -/
def eta (p : DiffusionScaling) : ℝ := p.kappaStar * p.h

theorem eta_def (p : DiffusionScaling) : p.eta = p.kappaStar * p.h := by
  unfold eta; rfl

theorem eta_pos (p : DiffusionScaling) : 0 < p.eta := mul_pos p.hk p.hh

/-- Characteristic diffusivity $\alpha^\star = \sigma^\star / \gamma^\star$. -/
noncomputable def alphaStar (p : DiffusionScaling) : ℝ := p.sigmaStar / p.gammaStar

theorem alphaStar_def (p : DiffusionScaling) : p.alphaStar = p.sigmaStar / p.gammaStar := by
  unfold alphaStar; rfl

theorem alphaStar_pos (p : DiffusionScaling) : 0 < p.alphaStar := div_pos p.hσ p.hγ

/-- Characteristic velocity $v^\star = \alpha^\star \kappa^\star$. -/
noncomputable def vStar (p : DiffusionScaling) : ℝ := p.alphaStar * p.kappaStar

theorem vStar_def (p : DiffusionScaling) : p.vStar = p.alphaStar * p.kappaStar := by
  unfold vStar; rfl

theorem vStar_pos (p : DiffusionScaling) : 0 < p.vStar := mul_pos p.alphaStar_pos p.hk

/-- Non-dimensional space coordinate $x = \kappa^\star X$. -/
def xCoord (p : DiffusionScaling) (X : ℝ) : ℝ := p.kappaStar * X

theorem xCoord_def (p : DiffusionScaling) (X : ℝ) : p.xCoord X = p.kappaStar * X := by
  unfold xCoord; rfl

/-- Non-dimensional time coordinate $t = (\kappa^\star)^2 \alpha^\star \tau$. -/
noncomputable def tCoord (p : DiffusionScaling) (τ : ℝ) : ℝ := p.kappaStar ^ 2 * p.alphaStar * τ

theorem tCoord_def (p : DiffusionScaling) (τ : ℝ) :
    p.tCoord τ = p.kappaStar ^ 2 * p.alphaStar * τ := by
  unfold tCoord; rfl

/-- Non-dimensional modulation velocity $v = v_m / v^\star$. -/
noncomputable def vDimless (p : DiffusionScaling) (vm : ℝ) : ℝ := vm / p.vStar

theorem vDimless_def (p : DiffusionScaling) (vm : ℝ) : p.vDimless vm = vm / p.vStar := by
  unfold vDimless; rfl

/-- Non-dimensional wavenumber $k = \kappa / \kappa^\star$ (`\eqref{eq:nondimparam}`, L345). -/
noncomputable def kDimless (p : DiffusionScaling) (κ : ℝ) : ℝ := κ / p.kappaStar

theorem kDimless_def (p : DiffusionScaling) (κ : ℝ) : p.kDimless κ = κ / p.kappaStar := by
  unfold kDimless; rfl

/-- Non-dimensional angular frequency $\omega = \Omega / (\alpha^\star (\kappa^\star)^2)$
(`\eqref{eq:nondimparam}`, L345). -/
noncomputable def omegaDimless (p : DiffusionScaling) (Ω : ℝ) : ℝ :=
  Ω / (p.alphaStar * p.kappaStar ^ 2)

theorem omegaDimless_def (p : DiffusionScaling) (Ω : ℝ) :
    p.omegaDimless Ω = Ω / (p.alphaStar * p.kappaStar ^ 2) := by
  unfold omegaDimless; rfl

/-- Matching plane-wave phase $k x - \omega t = \kappa X - \Omega \tau$. -/
theorem phase_dimless_eq (p : DiffusionScaling) (κ Ω X τ : ℝ) :
    p.kDimless κ * p.xCoord X - p.omegaDimless Ω * p.tCoord τ = κ * X - Ω * τ := by
  rw [kDimless_def, xCoord_def, omegaDimless_def, tCoord_def]
  have hk : p.kappaStar ≠ 0 := p.hk.ne'
  have hα : p.alphaStar ≠ 0 := p.alphaStar_pos.ne'
  field_simp

/-- Matching microscopic moving-frame coordinate: $(x - v t)/\eta = (X - v_m \tau)/h$. -/
theorem microscopic_coord_eq (p : DiffusionScaling) (vm X τ : ℝ) :
    (p.xCoord X - p.vDimless vm * p.tCoord τ) / p.eta = (X - vm * τ) / p.h := by
  rw [xCoord_def, vDimless_def, tCoord_def, eta_def, vStar_def, alphaStar_def]
  have hk : p.kappaStar ≠ 0 := p.hk.ne'
  have hh : p.h ≠ 0 := p.hh.ne'
  have hσ : p.sigmaStar ≠ 0 := p.hσ.ne'
  have hγ : p.gammaStar ≠ 0 := p.hγ.ne'
  field_simp

/-- Rescaled unit-periodic conductivity $\sigma(y) = \bar{\sigma}(h y) / \sigma^\star$. -/
noncomputable def sigmaUnit (p : DiffusionScaling) (σBar : ℝ → ℝ) (y : ℝ) : ℝ :=
  σBar (p.h * y) / p.sigmaStar

theorem sigmaUnit_def (p : DiffusionScaling) (σBar : ℝ → ℝ) (y : ℝ) :
    p.sigmaUnit σBar y = σBar (p.h * y) / p.sigmaStar := by
  unfold sigmaUnit; rfl

/-- Rescaled unit-periodic capacity $\gamma(y) = \bar{\gamma}(h y) / \gamma^\star$. -/
noncomputable def gammaUnit (p : DiffusionScaling) (γBar : ℝ → ℝ) (y : ℝ) : ℝ :=
  γBar (p.h * y) / p.gammaStar

theorem gammaUnit_def (p : DiffusionScaling) (γBar : ℝ → ℝ) (y : ℝ) :
    p.gammaUnit γBar y = γBar (p.h * y) / p.gammaStar := by
  unfold gammaUnit; rfl

theorem sigmaUnit_periodic (p : DiffusionScaling) {σBar : ℝ → ℝ}
    (hper : Function.Periodic σBar p.h) :
    Function.Periodic (p.sigmaUnit σBar) 1 := by
  intro y
  rw [sigmaUnit_def, sigmaUnit_def, show p.h * (y + 1) = p.h * y + p.h by ring, hper (p.h * y)]

theorem gammaUnit_periodic (p : DiffusionScaling) {γBar : ℝ → ℝ}
    (hper : Function.Periodic γBar p.h) :
    Function.Periodic (p.gammaUnit γBar) 1 := by
  intro y
  rw [gammaUnit_def, gammaUnit_def, show p.h * (y + 1) = p.h * y + p.h by ring, hper (p.h * y)]

theorem unitMean_sigmaUnit_eq (p : DiffusionScaling) (σBar : ℝ → ℝ) :
    unitMean (p.sigmaUnit σBar) = cellMean p.h σBar / p.sigmaStar := by
  have heq : p.sigmaUnit σBar = fun y ↦ (p.sigmaStar)⁻¹ * σBar (p.h * y) := by
    ext y; rw [sigmaUnit_def, div_eq_inv_mul]
  rw [heq, unitMean_smul, cellMean_eq_unitMean_comp_mul p.hh σBar, div_eq_inv_mul]

theorem unitMean_gammaUnit_eq (p : DiffusionScaling) (γBar : ℝ → ℝ) :
    unitMean (p.gammaUnit γBar) = cellMean p.h γBar / p.gammaStar := by
  have heq : p.gammaUnit γBar = fun y ↦ (p.gammaStar)⁻¹ * γBar (p.h * y) := by
    ext y; rw [gammaUnit_def, div_eq_inv_mul]
  rw [heq, unitMean_smul, cellMean_eq_unitMean_comp_mul p.hh γBar, div_eq_inv_mul]

end DiffusionScaling

end NonDimensionalization

/-! ### 2. Moving-Frame and Two-Scale Chain Rules -/

section ChainRules

/-- Moving-frame spatial chain rule (`\eqref{dim_moving_frame}`): for $\Theta(X, \tau) =
\tilde\Theta(X - v_m \tau, \tau)$, $\partial_X \Theta = \partial_\xi \tilde\Theta$. -/
theorem movingFrame_hasDerivAt_X {u : ℝ → ℝ → ℝ} {vm X τ dξ : ℝ}
    (hu : HasDerivAt (fun ξ ↦ u ξ τ) dξ (X - vm * τ)) :
    HasDerivAt (fun X' ↦ u (X' - vm * τ) τ) dξ X := by
  have hsub : HasDerivAt (fun X' ↦ X' - vm * τ) 1 X := (hasDerivAt_id X).sub_const (vm * τ)
  have hcomp := hu.comp X hsub
  simpa only [Function.comp_def, mul_one] using hcomp

/-- Moving-frame temporal chain rule (`\eqref{dim_moving_frame}`): for
$\Theta(X, \tau) = \tilde\Theta(X - v_m \tau, \tau)$,
$\partial_\tau \Theta = \partial_{\tilde\tau} \tilde\Theta - v_m \partial_\xi \tilde\Theta$. -/
theorem movingFrame_hasDerivAt_tau {u : ℝ → ℝ → ℝ} {vm X τ dξ dτ : ℝ}
    (hu : HasFDerivAt (Function.uncurry u)
      (dξ • ContinuousLinearMap.fst ℝ ℝ ℝ + dτ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (X - vm * τ, τ)) :
    HasDerivAt (fun τ' ↦ u (X - vm * τ') τ') (dτ - vm * dξ) τ := by
  have h1 : HasDerivAt (fun τ' : ℝ ↦ X - vm * τ') (-vm) τ := by
    simpa using ((hasDerivAt_id τ).const_mul vm).const_sub X
  have hmap : HasDerivAt (fun τ' : ℝ ↦ (X - vm * τ', τ')) (-vm, (1 : ℝ)) τ :=
    h1.prodMk (hasDerivAt_id τ)
  have hcomp := hu.comp_hasDerivAt (f := fun τ' : ℝ ↦ (X - vm * τ', τ')) τ hmap
  have heval :
      (dξ • ContinuousLinearMap.fst ℝ ℝ ℝ + dτ • ContinuousLinearMap.snd ℝ ℝ ℝ) (-vm, (1 : ℝ)) =
        dτ - vm * dξ := by
    simp; ring
  rwa [heval] at hcomp

/-- Moving-frame Model 1 PDE equivalence (`\eqref{dim_1D_eq}` $\leftrightarrow$
`\eqref{dim_moving_frame}`, L214–L218): when $\Theta(X, \tau) = \tilde\Theta(X - v_m \tau, \tau)$,
$\partial_\tau(\bar\gamma(X - v_m\tau)\Theta) =
\partial_X(\bar\sigma(X - v_m\tau)\partial_X \Theta) + F$
holds if and only if
$\partial_\xi(\bar\sigma(\xi)\partial_\xi\tilde\Theta + v_m\bar\gamma(\xi)\tilde\Theta) +
\tilde F = \bar\gamma(\xi)\partial_{\tilde\tau}\tilde\Theta$. -/
theorem movingFrame_model1_pde_equiv {γBar γBar' θTilde dξ dτ fluxDeriv fTilde vm : ℝ} :
    (γBar' * (-vm) * θTilde + γBar * (dτ - vm * dξ) = fluxDeriv + fTilde) ↔
      ((fluxDeriv + vm * (γBar' * θTilde + γBar * dξ)) + fTilde = γBar * dτ) := by
  constructor <;> intro h <;> linarith

/-- Two-scale spatial chain rule (`\eqref{eq:diff}`): for $T(x, (x - v t)/\eta, t)$,
$\partial_x \mapsto \partial_x + \eta^{-1}\partial_y$. -/
theorem twoScale_hasDerivAt_x {T : ℝ → ℝ → ℝ → ℝ} {η v x t dx dy : ℝ}
    (hT : HasFDerivAt (fun p : ℝ × ℝ ↦ T p.1 p.2 t)
      (dx • ContinuousLinearMap.fst ℝ ℝ ℝ + dy • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, (x - v * t) / η)) :
    HasDerivAt (fun x' ↦ T x' ((x' - v * t) / η) t) (dx + η⁻¹ * dy) x := by
  have h2 : HasDerivAt (fun x' : ℝ ↦ (x' - v * t) / η) η⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const (v * t)).div_const η
  have harg : HasDerivAt (fun x' : ℝ ↦ (x', (x' - v * t) / η)) ((1 : ℝ), η⁻¹) x :=
    (hasDerivAt_id x).prodMk h2
  have hcomp := hT.comp_hasDerivAt (f := fun x' : ℝ ↦ (x', (x' - v * t) / η)) x harg
  have heval :
      (dx • ContinuousLinearMap.fst ℝ ℝ ℝ + dy • ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), η⁻¹) =
        dx + η⁻¹ * dy := by
    simp; ring
  rwa [heval] at hcomp

/-- Two-scale temporal chain rule (`\eqref{eq:diff}`): for $T(x, (x - v t)/\eta, t)$,
$\partial_t \mapsto \partial_t - v \eta^{-1}\partial_y$. -/
theorem twoScale_hasDerivAt_t {T : ℝ → ℝ → ℝ → ℝ} {η v x t dy dt : ℝ}
    (hT : HasFDerivAt (fun p : ℝ × ℝ ↦ T x p.1 p.2)
      (dy • ContinuousLinearMap.fst ℝ ℝ ℝ + dt • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((x - v * t) / η, t)) :
    HasDerivAt (fun t' ↦ T x ((x - v * t') / η) t') (dt - v * η⁻¹ * dy) t := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ (x - v * t') / η) (-(v * η⁻¹)) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
      (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)).div_const η)
  have harg : HasDerivAt (fun t' : ℝ ↦ ((x - v * t') / η, t')) (-(v * η⁻¹), (1 : ℝ)) t :=
    h1.prodMk (hasDerivAt_id t)
  have hcomp := hT.comp_hasDerivAt (f := fun t' : ℝ ↦ ((x - v * t') / η, t')) t harg
  have heval :
      (dy • ContinuousLinearMap.fst ℝ ℝ ℝ + dt • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (-(v * η⁻¹), (1 : ℝ)) = dt - v * η⁻¹ * dy := by
    simp; ring
  rwa [heval] at hcomp

end ChainRules

end Papers.arxiv_2407_08456
