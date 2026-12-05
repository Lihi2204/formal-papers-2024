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

public import Papers.arxiv_2401_17102.PDE.Lagrangian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Shared Linearized PDE-to-Fourier, Zero-Mean, Helmholtz, and Duhamel Core

This module provides the unified PDE-to-Fourier, zero-$x$-mean conservation, sheared Plancherel /
Helmholtz norm-squared, and symmetrized Duhamel variation-of-constants theorems shared between the
linearized ion and electron Euler–Poisson systems near Couette flow.

## Main declarations

* `Papers.«arxiv-2401.17102».fourierLagEta_hasDerivAt_shared`,
  `Papers.«arxiv-2401.17102».fourierLagOmega_hasDerivAt_shared`,
  `Papers.«arxiv-2401.17102».fourierLagEta_add_omega_shared`,
  `Papers.«arxiv-2401.17102».fourierLagPsi_hasDerivAt_ne_zero_shared`:
  sheared Fourier mode dynamics and vorticity-density conservation.
* `Papers.«arxiv-2401.17102».zero_x_mean_shared`,
  `Papers.«arxiv-2401.17102».helmholtz_plancherel_shared`,
  `Papers.«arxiv-2401.17102».symmVec_duhamel_shared`:
  zero-$x$-mean persistence, Helmholtz norm formulas, and symmetrized Duhamel representation.

## Source correspondence

* Sections 3–4 (`\label{se:3}`, `\label{se:4}`), shared Lagrangian/Fourier/Duhamel reductions.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology InnerProductSpace

/-! ### Shared Linearized PDE-to-Fourier and Duhamel Core -/

section SharedLinearizedCore

/-- Order-2 vertical envelopes imply a local vertical envelope for `stripCurl`. -/
theorem hasLocalVerticalEnvelope_stripCurl {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : HasOrder2VerticalEnvelopes ux) (huy : HasOrder2VerticalEnvelopes uy) :
    HasLocalVerticalEnvelope (fun t q ↦ stripCurl (ux t) (uy t) q) := by
  simp_rw [stripCurl_apply]
  exact hasLocalVerticalEnvelope_sub huy.envX hux.envY

/-- Order-2 vertical envelopes imply a local vertical envelope for `stripDiv`. -/
theorem hasLocalVerticalEnvelope_stripDiv {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : HasOrder2VerticalEnvelopes ux) (huy : HasOrder2VerticalEnvelopes uy) :
    HasLocalVerticalEnvelope (fun t q ↦ stripDiv (ux t) (uy t) q) := by
  simp_rw [stripDiv_apply]
  exact hasLocalVerticalEnvelope_add hux.envX huy.envY

/-- Order-2 vertical envelopes imply a local vertical envelope for `stripLaplacian`. -/
theorem hasLocalVerticalEnvelope_stripLaplacian {f : ℝ → PeriodicStrip → ℝ}
    (hf : HasOrder2VerticalEnvelopes f) :
    HasLocalVerticalEnvelope (fun t q ↦ stripLaplacian (f t) q) := by
  simp_rw [stripLaplacian_apply]
  exact hasLocalVerticalEnvelope_add hf.envXX hf.envYY

/-- Continuity of `stripCurl (ux t) (uy t)` for `IsStripSmooth2` fields. -/
theorem continuous_stripCurl_of_smooth2 {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy) (t : ℝ) :
    Continuous (stripCurl (ux t) (uy t)) := by
  rw [stripCurl_def]
  exact (continuous_stripDerivX_of_smooth2 huy t).sub (continuous_stripDerivY_of_smooth2 hux t)

/-- Continuity of `stripDiv (ux t) (uy t)` for `IsStripSmooth2` fields. -/
theorem continuous_stripDiv_of_smooth2 {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy) (t : ℝ) :
    Continuous (stripDiv (ux t) (uy t)) := by
  rw [stripDiv_def]
  exact (continuous_stripDerivX_of_smooth2 hux t).add (continuous_stripDerivY_of_smooth2 huy t)

/-- Fourier multiplier formula for `stripCurl` of `IsStripSmooth2` fields. -/
theorem stripFourier_stripCurl_of_smooth2 {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) k ξ =
      Complex.I * (k : ℂ) * stripFourier (fun q ↦ (uy t q : ℂ)) k ξ -
        Complex.I * (ξ : ℂ) * stripFourier (fun q ↦ (ux t q : ℂ)) k ξ := by
  have hux1 := hux.lift3_contDiff1
  have huy1 := huy.lift3_contDiff1
  have heq : (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) =
      fun q ↦ ((stripDerivX (uy t) q : ℝ) : ℂ) - ((stripDerivY (ux t) q : ℝ) : ℂ) := by
    ext q; rw [stripCurl_apply, Complex.ofReal_sub]
  rw [heq, stripFourier_sub (integrable_of_envelope (continuous_stripDerivX_of_smooth2 huy)
      huy_env.envX t) (integrable_of_envelope (continuous_stripDerivY_of_smooth2 hux)
      hux_env.envY t) k ξ,
    stripFourier_stripDerivX_of_contDiff1 huy1
      (integrable_of_envelope (continuous_of_isStripSmooth2 huy) huy_env.env0)
      (integrable_of_envelope (continuous_stripDerivX_of_smooth2 huy) huy_env.envX) t k ξ,
    stripFourier_stripDerivY_of_contDiff1 hux1
      (integrable_of_envelope (continuous_of_isStripSmooth2 hux) hux_env.env0)
      (integrable_of_envelope (continuous_stripDerivY_of_smooth2 hux) hux_env.envY)
      (integrable_slice_of_envelope (continuous_of_isStripSmooth2 hux) hux_env.env0)
      (integrable_slice_of_envelope (continuous_stripDerivY_of_smooth2 hux) hux_env.envY)
      t k ξ]

/-- Fourier multiplier formula for `stripDiv` of `IsStripSmooth2` fields. -/
theorem stripFourier_stripDiv_of_smooth2 {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) k ξ =
      Complex.I * (k : ℂ) * stripFourier (fun q ↦ (ux t q : ℂ)) k ξ +
        Complex.I * (ξ : ℂ) * stripFourier (fun q ↦ (uy t q : ℂ)) k ξ := by
  have hux1 := hux.lift3_contDiff1
  have huy1 := huy.lift3_contDiff1
  have heq : (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) =
      fun q ↦ ((stripDerivX (ux t) q : ℝ) : ℂ) + ((stripDerivY (uy t) q : ℝ) : ℂ) := by
    ext q; rw [stripDiv_apply, Complex.ofReal_add]
  rw [heq, stripFourier_add (integrable_of_envelope (continuous_stripDerivX_of_smooth2 hux)
      hux_env.envX t) (integrable_of_envelope (continuous_stripDerivY_of_smooth2 huy)
      huy_env.envY t) k ξ,
    stripFourier_stripDerivX_of_contDiff1 hux1
      (integrable_of_envelope (continuous_of_isStripSmooth2 hux) hux_env.env0)
      (integrable_of_envelope (continuous_stripDerivX_of_smooth2 hux) hux_env.envX) t k ξ,
    stripFourier_stripDerivY_of_contDiff1 huy1
      (integrable_of_envelope (continuous_of_isStripSmooth2 huy) huy_env.env0)
      (integrable_of_envelope (continuous_stripDerivY_of_smooth2 huy) huy_env.envY)
      (integrable_slice_of_envelope (continuous_of_isStripSmooth2 huy) huy_env.env0)
      (integrable_slice_of_envelope (continuous_stripDerivY_of_smooth2 huy) huy_env.envY)
      t k ξ]

/-- Shared continuity-equation derivative `∂_t η̂ = -ψ̂` in sheared Fourier variables. -/
theorem fourierLagEta_hasDerivAt_shared {eta ux uy : ℝ → PeriodicStrip → ℝ}
    (heta : IsStripSmooth2 eta) (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta_env : HasOrder2VerticalEnvelopes eta)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (heq_eta : ∀ t q,
      stripDerivT eta t q + q.2 * stripDerivX (eta t) q + stripDiv (ux t) (uy t) q = 0)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ stripFourier (fun q ↦ (eta τ (stripShear τ q) : ℂ)) k ξ)
      (-(stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ)) t := by
  let g : ℝ → PeriodicStrip → ℝ := fun τ q ↦ -(stripDiv (ux τ) (uy τ) q)
  have hg_cont : ∀ τ, Continuous (g τ) := fun τ ↦ (continuous_stripDiv_of_smooth2 hux huy τ).neg
  have hg_env : HasLocalVerticalEnvelope g := by
    have h := hasLocalVerticalEnvelope_const_mul (-1)
      (hasLocalVerticalEnvelope_stripDiv hux_env huy_env)
    simpa only [neg_one_mul] using h
  have hd := hasDerivAt_stripFourier_lag (continuous_of_isStripSmooth2 heta) hg_cont
    heta_env.env0 hg_env (hasDerivAt_lagEta_of_pde heta heq_eta) t k ξ
  refine hd.congr_deriv ?_
  have hneg : (fun q : PeriodicStrip ↦ (g t (stripShear t q) : ℂ)) =
      fun q ↦ -(stripDiv (ux t) (uy t) (stripShear t q) : ℂ) := by
    ext q; simp [g]
  rw [hneg, stripFourier_neg]

/-- Shared vorticity-equation derivative `∂_t ω̂ = ψ̂` in sheared Fourier variables. -/
theorem fourierLagOmega_hasDerivAt_shared {ux uy eta phi : ℝ → PeriodicStrip → ℝ}
    {cEta cPhi : ℝ} (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    HasDerivAt
      (fun τ ↦ stripFourier (fun q ↦ (stripCurl (ux τ) (uy τ) (stripShear τ q) : ℂ)) k ξ)
      (stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ) t :=
  hasDerivAt_stripFourier_lag (continuous_stripCurl_of_smooth2 hux huy)
    (continuous_stripDiv_of_smooth2 hux huy)
    (hasLocalVerticalEnvelope_stripCurl hux_env huy_env)
    (hasLocalVerticalEnvelope_stripDiv hux_env huy_env)
    (hasDerivAt_lagOmega_of_pde hux huy heta hphi heq_ux heq_uy) t k ξ

/-- Shared conservation of `ω̂(t) + η̂(t)` in sheared Fourier variables. -/
theorem fourierLagEta_add_omega_shared {ux uy eta phi : ℝ → PeriodicStrip → ℝ}
    {cEta cPhi : ℝ} (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (heta_env : HasOrder2VerticalEnvelopes eta)
    (heq_eta : ∀ t q,
      stripDerivT eta t q + q.2 * stripDerivX (eta t) q + stripDiv (ux t) (uy t) q = 0)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ)) k ξ +
        stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ =
      stripFourier (fun q ↦ (stripCurl (ux 0) (uy 0) (stripShear 0 q) : ℂ)) k ξ +
        stripFourier (fun q ↦ (eta 0 (stripShear 0 q) : ℂ)) k ξ := by
  let F1 : ℝ → ℂ := fun τ ↦
    stripFourier (fun q ↦ (stripCurl (ux τ) (uy τ) (stripShear τ q) : ℂ)) k ξ
  let F2 : ℝ → ℂ := fun τ ↦ stripFourier (fun q ↦ (eta τ (stripShear τ q) : ℂ)) k ξ
  have h1 := fourierLagOmega_hasDerivAt_shared hux huy heta hphi hux_env huy_env heq_ux heq_uy
  have h2 := fourierLagEta_hasDerivAt_shared heta hux huy heta_env hux_env huy_env heq_eta
  have hd : ∀ τ, HasDerivAt (F1 + F2) 0 τ := fun τ ↦
    ((h1 τ k ξ).add (h2 τ k ξ)).congr_deriv (add_neg_cancel _)
  exact is_const_of_deriv_eq_zero (fun σ ↦ (hd σ).differentiableAt) (fun σ ↦ (hd σ).deriv) t 0

/-- Shared raw sheared Fourier time derivative of `ψ̂`. -/
theorem fourierLagPsi_hasDerivAt_rhs_shared {ux uy eta phi : ℝ → PeriodicStrip → ℝ}
    {cEta cPhi : ℝ} (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (heta_env : HasOrder2VerticalEnvelopes eta) (hphi_env : HasOrder2VerticalEnvelopes phi)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    HasDerivAt
      (fun τ ↦ stripFourier (fun q ↦ (stripDiv (ux τ) (uy τ) (stripShear τ q) : ℂ)) k ξ)
      (-2 * Complex.I * (k : ℂ) *
          stripFourier (fun q ↦ (uy t q : ℂ)) k (ξ - (k : ℝ) * t) +
        (cEta * (stripAlpha t k ξ : ℂ)) *
          stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ +
        (cPhi * (stripAlpha t k ξ : ℂ)) *
          stripFourier (fun q ↦ (phi t (stripShear t q) : ℂ)) k ξ) t := by
  let g : ℝ → PeriodicStrip → ℝ := fun τ q ↦
    -2 * stripDerivX (uy τ) q - cEta * stripLaplacian (eta τ) q - cPhi * stripLaplacian (phi τ) q
  have hg_cont : ∀ τ, Continuous (g τ) := fun τ ↦
    (((continuous_stripDerivX_of_smooth2 huy τ).const_mul (-2)).sub
      ((continuous_stripLaplacian_of_smooth2 heta τ).const_mul cEta)).sub
      ((continuous_stripLaplacian_of_smooth2 hphi τ).const_mul cPhi)
  have hg_env : HasLocalVerticalEnvelope g :=
    hasLocalVerticalEnvelope_sub
      (hasLocalVerticalEnvelope_sub (hasLocalVerticalEnvelope_const_mul (-2) huy_env.envX)
        (hasLocalVerticalEnvelope_const_mul cEta
          (hasLocalVerticalEnvelope_stripLaplacian heta_env)))
      (hasLocalVerticalEnvelope_const_mul cPhi (hasLocalVerticalEnvelope_stripLaplacian hphi_env))
  have hd := hasDerivAt_stripFourier_lag (continuous_stripDiv_of_smooth2 hux huy) hg_cont
    (hasLocalVerticalEnvelope_stripDiv hux_env huy_env) hg_env
    (hasDerivAt_lagPsi_of_pde hux huy heta hphi heq_ux heq_uy) t k ξ
  refine hd.congr_deriv ?_
  have hg_int := integrable_of_envelope hg_cont hg_env t
  change stripFourier (stripShearPullback t (fun q ↦ (g t q : ℂ))) k ξ = _
  rw [stripFourier_stripShearPullback hg_int t k ξ]
  set ξ' := ξ - (k : ℝ) * t
  let f1 : PeriodicStrip → ℂ := fun q ↦ (-2 : ℂ) * ((stripDerivX (uy t) q : ℝ) : ℂ)
  let f2 : PeriodicStrip → ℂ := fun q ↦ (cEta : ℂ) * (stripLaplacian (eta t) q : ℂ)
  let f3 : PeriodicStrip → ℂ := fun q ↦ (cPhi : ℂ) * (stripLaplacian (phi t) q : ℂ)
  have h1 : (fun q : PeriodicStrip ↦ (g t q : ℂ)) = fun q ↦ (f1 - f2) q - f3 q := by
    ext q; simp only [g, f1, f2, f3, Pi.sub_apply]; push_cast; ring
  have hi_ux := integrable_of_envelope (continuous_stripDerivX_of_smooth2 huy) huy_env.envX t
  have hi_lη := integrable_of_envelope (continuous_stripLaplacian_of_smooth2 heta)
    (hasLocalVerticalEnvelope_stripLaplacian heta_env) t
  have hi_lφ := integrable_of_envelope (continuous_stripLaplacian_of_smooth2 hphi)
    (hasLocalVerticalEnvelope_stripLaplacian hphi_env) t
  have hi1 : Integrable f1 stripVolume := hi_ux.const_mul (-2 : ℂ)
  have hi2 : Integrable f2 stripVolume := hi_lη.const_mul (cEta : ℂ)
  have hi3 : Integrable f3 stripVolume := hi_lφ.const_mul (cPhi : ℂ)
  rw [h1, stripFourier_sub (hi1.sub hi2) hi3]
  change stripFourier (fun q ↦ f1 q - f2 q) k ξ' - stripFourier f3 k ξ' = _
  rw [stripFourier_sub hi1 hi2]
  simp only [f1, f2, f3]
  rw [stripFourier_const_mul (-2 : ℂ), stripFourier_const_mul (cEta : ℂ),
    stripFourier_const_mul (cPhi : ℂ),
    stripFourier_stripDerivX_of_contDiff1 (huy.lift3_contDiff1)
      (integrable_of_envelope (continuous_of_isStripSmooth2 huy) huy_env.env0)
      (integrable_of_envelope (continuous_stripDerivX_of_smooth2 huy) huy_env.envX) t k ξ',
    stripFourier_stripLaplacian_of_smooth heta heta_env t k ξ',
    stripFourier_stripLaplacian_of_smooth hphi hphi_env t k ξ']
  have hη_pb : stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ =
      stripFourier (fun q ↦ (eta t q : ℂ)) k ξ' :=
    stripFourier_stripShearPullback
      (integrable_of_envelope (continuous_of_isStripSmooth2 heta) heta_env.env0 t) t k ξ
  have hφ_pb : stripFourier (fun q ↦ (phi t (stripShear t q) : ℂ)) k ξ =
      stripFourier (fun q ↦ (phi t q : ℂ)) k ξ' :=
    stripFourier_stripShearPullback
      (integrable_of_envelope (continuous_of_isStripSmooth2 hphi) hphi_env.env0 t) t k ξ
  rw [hη_pb, hφ_pb, stripAlpha_apply]
  dsimp only [ξ']; push_cast; ring

/-- Shared sheared Fourier divergence ODE for `k ≠ 0`. -/
theorem fourierLagPsi_hasDerivAt_ne_zero_shared {ux uy eta phi : ℝ → PeriodicStrip → ℝ}
    {cEta cPhi : ℝ} (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (heta_env : HasOrder2VerticalEnvelopes eta) (hphi_env : HasOrder2VerticalEnvelopes phi)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (t : ℝ) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    HasDerivAt
      (fun τ ↦ stripFourier (fun q ↦ (stripDiv (ux τ) (uy τ) (stripShear τ q) : ℂ)) k ξ)
      (((-2 * (k : ℝ) ^ 2 / stripAlpha t k ξ : ℝ) : ℂ) *
          stripFourier (fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ)) k ξ +
        ((-2 * (k : ℝ) * (ξ - (k : ℝ) * t) / stripAlpha t k ξ : ℝ) : ℂ) *
          stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ +
        (cEta * (stripAlpha t k ξ : ℂ)) *
          stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ +
        (cPhi * (stripAlpha t k ξ : ℂ)) *
          stripFourier (fun q ↦ (phi t (stripShear t q) : ℂ)) k ξ) t := by
  refine (fourierLagPsi_hasDerivAt_rhs_shared hux huy heta hphi hux_env huy_env heta_env hphi_env
    heq_ux heq_uy t k ξ).congr_deriv ?_
  set ξ' := ξ - (k : ℝ) * t
  have hα_pos : 0 < stripAlpha t k ξ := stripAlpha_pos t hk ξ
  have hα_ne : (stripAlpha t k ξ : ℂ) ≠ 0 := by exact_mod_cast hα_pos.ne'
  have hhelm := helmholtz_algebraic_relation hux huy hux_env huy_env t k ξ'
  rw [← stripAlpha_apply t k ξ] at hhelm
  have hω_pb : stripFourier (fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ)) k ξ =
      stripFourier (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) k ξ' :=
    stripFourier_stripShearPullback (integrable_of_envelope
      (continuous_stripCurl_of_smooth2 hux huy)
      (hasLocalVerticalEnvelope_stripCurl hux_env huy_env) t) t k ξ
  have hψ_pb : stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ =
      stripFourier (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) k ξ' :=
    stripFourier_stripShearPullback (integrable_of_envelope
      (continuous_stripDiv_of_smooth2 hux huy)
      (hasLocalVerticalEnvelope_stripDiv hux_env huy_env) t) t k ξ
  rw [hω_pb, hψ_pb]
  have huy_eq : stripFourier (fun q ↦ (uy t q : ℂ)) k ξ' =
      -((Complex.I * (k : ℂ) * stripFourier (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) k ξ' +
        Complex.I * (ξ' : ℂ) * stripFourier (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) k ξ') /
        (stripAlpha t k ξ : ℂ)) := by
    apply eq_neg_of_add_eq_zero_left
    have := congrArg (· / (stripAlpha t k ξ : ℂ)) hhelm
    field_simp [hα_ne] at this ⊢
    linear_combination -this
  have hsub_u : -2 * Complex.I * (k : ℂ) * stripFourier (fun q ↦ (uy t q : ℂ)) k ξ' =
      ((-2 * (k : ℝ) ^ 2 / stripAlpha t k ξ : ℝ) : ℂ) *
          stripFourier (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) k ξ' +
        ((-2 * (k : ℝ) * ξ' / stripAlpha t k ξ : ℝ) : ℂ) *
          stripFourier (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) k ξ' := by
    rw [huy_eq]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc -2 * Complex.I * (k : ℂ) * (-((Complex.I * (k : ℂ) *
            stripFourier (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) k ξ' +
          Complex.I * (ξ' : ℂ) * stripFourier (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) k ξ') /
          (stripAlpha t k ξ : ℂ)))
        = 2 * (Complex.I * Complex.I) * (k : ℂ) ^ 2 / (stripAlpha t k ξ : ℂ) *
            stripFourier (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) k ξ' +
          2 * (Complex.I * Complex.I) * (k : ℂ) * (ξ' : ℂ) / (stripAlpha t k ξ : ℂ) *
            stripFourier (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) k ξ' := by ring
      _ = _ := by rw [hI2]; push_cast; ring
  rw [hsub_u]

/-- Shared persistence of zero-$x$-mean across all `t : ℝ`. -/
theorem zero_x_mean_shared {eta ux uy phi : ℝ → PeriodicStrip → ℝ}
    {cEta cPhi : ℝ} (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (heta_env : HasOrder2VerticalEnvelopes eta)
    (heq_eta : ∀ t q,
      stripDerivT eta t q + q.2 * stripDerivX (eta t) q + stripDiv (ux t) (uy t) q = 0)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (eta 0 q : ℂ)) y = 0)
    (havg_ux : ∀ y : ℝ, stripXAvg (fun q ↦ (ux 0 q : ℂ)) y = 0)
    (havg_uy : ∀ y : ℝ, stripXAvg (fun q ↦ (uy 0 q : ℂ)) y = 0)
    {C : ℝ → ℝ} (hC : ∀ ξ, 0 ≤ C ξ)
    (hpsi0 : ∀ τ ξ, HasDerivAt
      (fun σ ↦ stripFourier (fun q ↦ (stripDiv (ux σ) (uy σ) (stripShear σ q) : ℂ)) 0 ξ)
      ((C ξ : ℂ) * stripFourier (fun q ↦ (eta τ (stripShear τ q) : ℂ)) 0 ξ) τ) :
    (∀ t ξ, stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) 0 ξ = 0 ∧
      stripFourier (fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ)) 0 ξ = 0 ∧
      stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) 0 ξ = 0) ∧
    (∀ t, IsStripZeroXMean ((memLp_of_envelope (continuous_of_isStripSmooth2 heta)
        heta_env.env0 t).toLp (fun q ↦ (eta t q : ℂ))) ∧
      IsStripZeroXMean ((memLp_of_envelope (continuous_of_isStripSmooth2 hux)
        hux_env.env0 t).toLp (fun q ↦ (ux t q : ℂ))) ∧
      IsStripZeroXMean ((memLp_of_envelope (continuous_of_isStripSmooth2 huy)
        huy_env.env0 t).toLp (fun q ↦ (uy t q : ℂ)))) := by
  have hf_zero_at0 : ∀ (f : PeriodicStrip → ℂ), Integrable f stripVolume →
      (∀ y, stripXAvg f y = 0) → ∀ ξ, stripFourier f 0 ξ = 0 := fun f hf havg ξ ↦ by
    rw [stripFourier_eq_bochnerFourier_stripCircleCoeff hf 0 ξ,
      show (fun y : ℝ ↦ stripCircleCoeff (fun x ↦ f (x, y)) 0) = 0 from funext havg,
      bochnerFourier_zero, mul_zero]
  have hη_i := integrable_of_envelope (continuous_of_isStripSmooth2 heta) heta_env.env0
  have hux_i := integrable_of_envelope (continuous_of_isStripSmooth2 hux) hux_env.env0
  have huy_i := integrable_of_envelope (continuous_of_isStripSmooth2 huy) huy_env.env0
  have h0_init : ∀ ξ, stripFourier (fun q ↦ (eta 0 (stripShear 0 q) : ℂ)) 0 ξ = 0 ∧
      stripFourier (fun q ↦ (stripCurl (ux 0) (uy 0) (stripShear 0 q) : ℂ)) 0 ξ = 0 ∧
      stripFourier (fun q ↦ (stripDiv (ux 0) (uy 0) (stripShear 0 q) : ℂ)) 0 ξ = 0 := fun ξ ↦ by
    simp_rw [stripShear_zero]
    have hη0 := hf_zero_at0 _ (hη_i 0) havg_eta ξ
    have hx0 := hf_zero_at0 _ (hux_i 0) havg_ux ξ
    have hy0 := hf_zero_at0 _ (huy_i 0) havg_uy ξ
    have hω0 : stripFourier (fun q ↦ (stripCurl (ux 0) (uy 0) q : ℂ)) 0 ξ = 0 := by
      rw [stripFourier_stripCurl_of_smooth2 hux huy hux_env huy_env 0 0 ξ, hx0, hy0]; simp
    have hψ0 : stripFourier (fun q ↦ (stripDiv (ux 0) (uy 0) q : ℂ)) 0 ξ = 0 := by
      rw [stripFourier_stripDiv_of_smooth2 hux huy hux_env huy_env 0 0 ξ, hx0, hy0]; simp
    exact ⟨hη0, hω0, hψ0⟩
  have h_lag_zero : ∀ t ξ, stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) 0 ξ = 0 ∧
      stripFourier (fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ)) 0 ξ = 0 ∧
      stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) 0 ξ = 0 := by
    intro t ξ
    have hη_d := fun τ ↦ fourierLagEta_hasDerivAt_shared heta hux huy heta_env hux_env huy_env
      heq_eta τ 0 ξ
    obtain ⟨hηt, hψt⟩ := complex_harmonic_vanishing (hC ξ) (h0_init ξ).1 (h0_init ξ).2.2
      hη_d (fun τ ↦ hpsi0 τ ξ) t
    have hcons := fourierLagEta_add_omega_shared hux huy heta hphi hux_env huy_env heta_env
      heq_eta heq_ux heq_uy t 0 ξ
    rw [hηt, (h0_init ξ).1, (h0_init ξ).2.1, add_zero, zero_add] at hcons
    exact ⟨hηt, hcons, hψt⟩
  refine ⟨h_lag_zero, fun t ↦ ?_⟩
  have hη_eul : ∀ ξ, stripFourier (fun q ↦ (eta t q : ℂ)) 0 ξ = 0 := fun ξ ↦ by
    have hpb := stripFourier_stripShearPullback (hη_i t) t 0 ξ
    have heq : stripShearPullback t (fun q ↦ (eta t q : ℂ)) =
        fun q ↦ (eta t (stripShear t q) : ℂ) :=
      funext fun q ↦ stripShearPullback_apply t _ q
    rw [heq, Int.cast_zero, zero_mul, sub_zero, (h_lag_zero t ξ).1] at hpb
    exact hpb.symm
  have hω_eul : ∀ ξ, stripFourier (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) 0 ξ = 0 := fun ξ ↦ by
    have hi := integrable_of_envelope (continuous_stripCurl_of_smooth2 hux huy)
      (hasLocalVerticalEnvelope_stripCurl hux_env huy_env) t
    have hpb := stripFourier_stripShearPullback hi t 0 ξ
    have heq : stripShearPullback t (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) =
        fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ) :=
      funext fun q ↦ stripShearPullback_apply t _ q
    rw [heq, Int.cast_zero, zero_mul, sub_zero, (h_lag_zero t ξ).2.1] at hpb
    exact hpb.symm
  have hψ_eul : ∀ ξ, stripFourier (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) 0 ξ = 0 := fun ξ ↦ by
    have hi := integrable_of_envelope (continuous_stripDiv_of_smooth2 hux huy)
      (hasLocalVerticalEnvelope_stripDiv hux_env huy_env) t
    have hpb := stripFourier_stripShearPullback hi t 0 ξ
    have heq : stripShearPullback t (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) =
        fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ) :=
      funext fun q ↦ stripShearPullback_apply t _ q
    rw [heq, Int.cast_zero, zero_mul, sub_zero, (h_lag_zero t ξ).2.2] at hpb
    exact hpb.symm
  have hne0_ae : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := ae_iff.mpr
    (by rw [show ({ξ : ℝ | ¬ξ ≠ 0} : Set ℝ) = {0} by ext; simp]; exact measure_singleton 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [isStripZeroXMean_def]
    filter_upwards [ae_stripFreqMeasure_iff.mp ((hη_i t).coeFn_stripPlancherelEquiv_toLp
      (memLp_of_envelope (continuous_of_isStripSmooth2 heta) heta_env.env0 t)) 0] with ξ hξ
    rw [hξ, hη_eul ξ]
  · rw [isStripZeroXMean_def]
    filter_upwards [ae_stripFreqMeasure_iff.mp ((hux_i t).coeFn_stripPlancherelEquiv_toLp
      (memLp_of_envelope (continuous_of_isStripSmooth2 hux) hux_env.env0 t)) 0,
      hne0_ae] with ξ hξ hne
    rw [hξ]
    have h0 := hω_eul ξ
    rw [stripFourier_stripCurl_of_smooth2 hux huy hux_env huy_env t 0 ξ] at h0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero,
      Complex.I_ne_zero, Complex.ofReal_eq_zero, hne, false_or] at h0
    exact h0
  · rw [isStripZeroXMean_def]
    filter_upwards [ae_stripFreqMeasure_iff.mp ((huy_i t).coeFn_stripPlancherelEquiv_toLp
      (memLp_of_envelope (continuous_of_isStripSmooth2 huy) huy_env.env0 t)) 0,
      hne0_ae] with ξ hξ hne
    rw [hξ]
    have h0 := hψ_eul ξ
    rw [stripFourier_stripDiv_of_smooth2 hux huy hux_env huy_env t 0 ξ] at h0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, mul_eq_zero,
      Complex.I_ne_zero, Complex.ofReal_eq_zero, hne, false_or] at h0
    exact h0

private lemma integrable_weighted_sq_of_bound {a b ψ : PeriodicStripFreq → ℂ}
    {w : PeriodicStripFreq → ℝ}
    (ha : Integrable (fun q ↦ ‖a q‖ ^ 2) stripFreqMeasure)
    (hb : Integrable (fun q ↦ ‖b q‖ ^ 2) stripFreqMeasure)
    (hw_meas : AEStronglyMeasurable w stripFreqMeasure)
    (hψ_meas : AEStronglyMeasurable ψ stripFreqMeasure)
    (hw_nonneg : ∀ q, 0 ≤ w q)
    (hle : ∀ᵐ q ∂stripFreqMeasure, w q * ‖ψ q‖ ^ 2 ≤ 2 * ‖a q‖ ^ 2 + 2 * ‖b q‖ ^ 2) :
    Integrable (fun q ↦ w q * ‖ψ q‖ ^ 2) stripFreqMeasure := by
  refine ((ha.const_mul 2).add (hb.const_mul 2)).mono'
    (hw_meas.mul (hψ_meas.norm.pow 2)) ?_
  filter_upwards [hle] with q hq
  rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg q) (sq_nonneg _))]
  exact hq

private lemma helmholtz_weight_bound {a b w x y : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hw : 0 ≤ w)
    (h1 : w * a ≤ 1) (h2 : w * b ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    w * (2 * a * x + 2 * b * y) ≤ 2 * x + 2 * y := by
  have t1 : w * (2 * a * x) = 2 * (w * a) * x := by ring
  have t2 : w * (2 * b * y) = 2 * (w * b) * y := by ring
  have h1' : 2 * (w * a) ≤ 2 := by linarith
  have h2' : 2 * (w * b) ≤ 2 := by linarith
  rw [mul_add, t1, t2]
  exact add_le_add (mul_le_mul_of_nonneg_right h1' hx) (mul_le_mul_of_nonneg_right h2' hy)

private lemma helmholtz_sq_div_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a / (a + b) ^ 2) * a ≤ 1 := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    simp [ha0]
  · rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hpos)]
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

private lemma helmholtz_off_div_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a / (a + b) ^ 2) * b ≤ 1 := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    simp [ha0]
  · rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hpos)]
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

private lemma helmholtz_inv_mul_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b)⁻¹ * a ≤ 1 := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    simp [ha0]
  · rw [inv_mul_eq_div, div_le_one hpos]; linarith

/-- Shared sheared Plancherel norm-squared formulas for Helmholtz components and `η`. -/
theorem helmholtz_plancherel_shared {eta ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy) (heta : IsStripSmooth2 eta)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (heta_env : HasOrder2VerticalEnvelopes eta) (t : ℝ) :
    let u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume :=
      ((memLp_of_envelope (continuous_of_isStripSmooth2 hux) hux_env.env0 t).toLp _,
        (memLp_of_envelope (continuous_of_isStripSmooth2 huy) huy_env.env0 t).toLp _)
    let ηLp := (memLp_of_envelope (continuous_of_isStripSmooth2 heta) heta_env.env0 t).toLp
      (fun q ↦ (eta t q : ℂ))
    ‖(stripHelmholtzQ u).1‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
          ‖stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ‖ ^ 2 ∧
      ‖(stripHelmholtzQ u).2‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        ((ξ - (k : ℝ) * t) ^ 2 / (stripAlpha t k ξ) ^ 2) *
          ‖stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ‖ ^ 2 ∧
      ‖(stripHelmholtzQ u).1‖ ^ 2 + ‖(stripHelmholtzQ u).2‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        (stripAlpha t k ξ)⁻¹ *
          ‖stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ‖ ^ 2 ∧
      ‖(stripHelmholtzP u).1‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        ((ξ - (k : ℝ) * t) ^ 2 / (stripAlpha t k ξ) ^ 2) *
          ‖stripFourier (fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ)) k ξ‖ ^ 2 ∧
      ‖(stripHelmholtzP u).2‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
          ‖stripFourier (fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ)) k ξ‖ ^ 2 ∧
      ‖(stripHelmholtzP u).1‖ ^ 2 + ‖(stripHelmholtzP u).2‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        (stripAlpha t k ξ)⁻¹ *
          ‖stripFourier (fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ)) k ξ‖ ^ 2 ∧
      ‖ηLp‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        ‖stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ‖ ^ 2 := by
  intro u ηLp
  have hux1 := integrable_of_envelope (continuous_of_isStripSmooth2 hux) hux_env.env0 t
  have hux2 := memLp_of_envelope (continuous_of_isStripSmooth2 hux) hux_env.env0 t
  have huy1 := integrable_of_envelope (continuous_of_isStripSmooth2 huy) huy_env.env0 t
  have huy2 := memLp_of_envelope (continuous_of_isStripSmooth2 huy) huy_env.env0 t
  have hη1 := integrable_of_envelope (continuous_of_isStripSmooth2 heta) heta_env.env0 t
  have hη2 := memLp_of_envelope (continuous_of_isStripSmooth2 heta) heta_env.env0 t
  have hω1 := integrable_of_envelope (continuous_stripCurl_of_smooth2 hux huy)
    (hasLocalVerticalEnvelope_stripCurl hux_env huy_env) t
  have hω2 := memLp_of_envelope (continuous_stripCurl_of_smooth2 hux huy)
    (hasLocalVerticalEnvelope_stripCurl hux_env huy_env) t
  have hψ1 := integrable_of_envelope (continuous_stripDiv_of_smooth2 hux huy)
    (hasLocalVerticalEnvelope_stripDiv hux_env huy_env) t
  have hψ2 := memLp_of_envelope (continuous_stripDiv_of_smooth2 hux huy)
    (hasLocalVerticalEnvelope_stripDiv hux_env huy_env) t
  have hdiv : (⇑(stripPlancherelEquiv (hψ2.toLp _)) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ Complex.I * (q.1 : ℂ) * stripPlancherelEquiv u.1 q +
        Complex.I * (q.2 : ℂ) * stripPlancherelEquiv u.2 q := by
    filter_upwards [hψ1.coeFn_stripPlancherelEquiv_toLp hψ2,
      hux1.coeFn_stripPlancherelEquiv_toLp hux2,
      huy1.coeFn_stripPlancherelEquiv_toLp huy2] with q hqψ hqx hqy
    dsimp only [u] at hqx hqy ⊢
    rw [hqψ, hqx, hqy, stripFourier_stripDiv_of_smooth2 hux huy hux_env huy_env t q.1 q.2]
  have hcurl : (⇑(stripPlancherelEquiv (hω2.toLp _)) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ -Complex.I * (q.2 : ℂ) * stripPlancherelEquiv u.1 q +
        Complex.I * (q.1 : ℂ) * stripPlancherelEquiv u.2 q := by
    filter_upwards [hω1.coeFn_stripPlancherelEquiv_toLp hω2,
      hux1.coeFn_stripPlancherelEquiv_toLp hux2,
      huy1.coeFn_stripPlancherelEquiv_toLp huy2] with q hqω hqx hqy
    dsimp only [u] at hqx hqy ⊢
    rw [hqω, hqx, hqy, stripFourier_stripCurl_of_smooth2 hux huy hux_env huy_env t q.1 q.2]; ring
  obtain ⟨hQ1, hQ2, hQsum, _⟩ := stripHelmholtzQ_eq_div hdiv
  obtain ⟨hP1, hP2, hPsum⟩ := stripHelmholtzP_eq_curl hcurl
  have ha_int : Integrable (fun q : PeriodicStripFreq ↦
      ‖stripPlancherelEquiv u.1 q‖ ^ 2) stripFreqMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hb_int : Integrable (fun q : PeriodicStripFreq ↦
      ‖stripPlancherelEquiv u.2 q‖ ^ 2) stripFreqMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have haesm_w : ∀ f : PeriodicStripFreq → ℝ, (∀ k : ℤ, Measurable (fun ξ : ℝ ↦ f (k, ξ))) →
      AEStronglyMeasurable f stripFreqMeasure := fun f hf ↦ by
    rw [stripFreqMeasure_eq_sum, aestronglyMeasurable_sum_measure_iff]
    intro k; rw [(measurableEmbedding_prodMk_left k).aestronglyMeasurable_map_iff]
    exact (hf k).aestronglyMeasurable
  have hcs_sq : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y ↦ by
    calc ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by gcongr; exact norm_add_le x y
      _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hdiv_le : ∀ᵐ q ∂stripFreqMeasure,
      ‖stripPlancherelEquiv (hψ2.toLp _) q‖ ^ 2 ≤
        2 * (q.1 : ℝ) ^ 2 * ‖stripPlancherelEquiv u.1 q‖ ^ 2 +
          2 * q.2 ^ 2 * ‖stripPlancherelEquiv u.2 q‖ ^ 2 := by
    filter_upwards [hdiv] with q hq
    rw [hq]
    have h1 := hcs_sq (Complex.I * (q.1 : ℂ) * stripPlancherelEquiv u.1 q)
      (Complex.I * (q.2 : ℂ) * stripPlancherelEquiv u.2 q)
    simpa [norm_mul, mul_pow, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_intCast,
      Real.norm_eq_abs, sq_abs, mul_assoc] using h1
  have hcurl_le : ∀ᵐ q ∂stripFreqMeasure,
      ‖stripPlancherelEquiv (hω2.toLp _) q‖ ^ 2 ≤
        2 * q.2 ^ 2 * ‖stripPlancherelEquiv u.1 q‖ ^ 2 +
          2 * (q.1 : ℝ) ^ 2 * ‖stripPlancherelEquiv u.2 q‖ ^ 2 := by
    filter_upwards [hcurl] with q hq
    rw [hq]
    have h1 := hcs_sq (-Complex.I * (q.2 : ℂ) * stripPlancherelEquiv u.1 q)
      (Complex.I * (q.1 : ℂ) * stripPlancherelEquiv u.2 q)
    simpa [norm_mul, mul_pow, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_intCast, Real.norm_eq_abs, sq_abs, mul_assoc] using h1
  have h_wQ1 : Integrable (fun q : PeriodicStripFreq ↦
      ((q.1 : ℝ) ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) *
        ‖stripPlancherelEquiv (hψ2.toLp _) q‖ ^ 2) stripFreqMeasure := by
    refine integrable_weighted_sq_of_bound ha_int hb_int (haesm_w _ fun k ↦ by fun_prop)
      (Lp.aestronglyMeasurable _) (fun q ↦ by positivity) ?_
    filter_upwards [hdiv_le] with q hq
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans (helmholtz_weight_bound
      (sq_nonneg _) (sq_nonneg _) (by positivity)
      (helmholtz_sq_div_le_one (sq_nonneg _) (sq_nonneg _))
      (helmholtz_off_div_le_one (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _) (sq_nonneg _))
  have h_wQ2 : Integrable (fun q : PeriodicStripFreq ↦
      (q.2 ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) *
        ‖stripPlancherelEquiv (hψ2.toLp _) q‖ ^ 2) stripFreqMeasure := by
    refine integrable_weighted_sq_of_bound ha_int hb_int (haesm_w _ fun k ↦ by fun_prop)
      (Lp.aestronglyMeasurable _) (fun q ↦ by positivity) ?_
    filter_upwards [hdiv_le] with q hq
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans (helmholtz_weight_bound
      (sq_nonneg _) (sq_nonneg _) (by positivity)
      (by rw [add_comm ((q.1 : ℝ) ^ 2)]; exact helmholtz_off_div_le_one (sq_nonneg _) (sq_nonneg _))
      (by rw [add_comm ((q.1 : ℝ) ^ 2)]; exact helmholtz_sq_div_le_one (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _) (sq_nonneg _))
  have h_wQs : Integrable (fun q : PeriodicStripFreq ↦
      ((q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹ *
        ‖stripPlancherelEquiv (hψ2.toLp _) q‖ ^ 2) stripFreqMeasure := by
    refine integrable_weighted_sq_of_bound ha_int hb_int (haesm_w _ fun k ↦ by fun_prop)
      (Lp.aestronglyMeasurable _) (fun q ↦ by positivity) ?_
    filter_upwards [hdiv_le] with q hq
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans (helmholtz_weight_bound
      (sq_nonneg _) (sq_nonneg _) (by positivity)
      (helmholtz_inv_mul_le_one (sq_nonneg _) (sq_nonneg _))
      (by rw [add_comm ((q.1 : ℝ) ^ 2)]; exact helmholtz_inv_mul_le_one (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _) (sq_nonneg _))
  have h_wP1 : Integrable (fun q : PeriodicStripFreq ↦
      (q.2 ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) *
        ‖stripPlancherelEquiv (hω2.toLp _) q‖ ^ 2) stripFreqMeasure := by
    refine integrable_weighted_sq_of_bound ha_int hb_int (haesm_w _ fun k ↦ by fun_prop)
      (Lp.aestronglyMeasurable _) (fun q ↦ by positivity) ?_
    filter_upwards [hcurl_le] with q hq
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans (helmholtz_weight_bound
      (sq_nonneg _) (sq_nonneg _) (by positivity)
      (by rw [add_comm ((q.1 : ℝ) ^ 2)]; exact helmholtz_sq_div_le_one (sq_nonneg _) (sq_nonneg _))
      (by rw [add_comm ((q.1 : ℝ) ^ 2)]; exact helmholtz_off_div_le_one (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _) (sq_nonneg _))
  have h_wP2 : Integrable (fun q : PeriodicStripFreq ↦
      ((q.1 : ℝ) ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) *
        ‖stripPlancherelEquiv (hω2.toLp _) q‖ ^ 2) stripFreqMeasure := by
    refine integrable_weighted_sq_of_bound ha_int hb_int (haesm_w _ fun k ↦ by fun_prop)
      (Lp.aestronglyMeasurable _) (fun q ↦ by positivity) ?_
    filter_upwards [hcurl_le] with q hq
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans (helmholtz_weight_bound
      (sq_nonneg _) (sq_nonneg _) (by positivity)
      (helmholtz_off_div_le_one (sq_nonneg _) (sq_nonneg _))
      (helmholtz_sq_div_le_one (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _) (sq_nonneg _))
  have h_wPs : Integrable (fun q : PeriodicStripFreq ↦
      ((q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹ *
        ‖stripPlancherelEquiv (hω2.toLp _) q‖ ^ 2) stripFreqMeasure := by
    refine integrable_weighted_sq_of_bound ha_int hb_int (haesm_w _ fun k ↦ by fun_prop)
      (Lp.aestronglyMeasurable _) (fun q ↦ by positivity) ?_
    filter_upwards [hcurl_le] with q hq
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans (helmholtz_weight_bound
      (sq_nonneg _) (sq_nonneg _) (by positivity)
      (by rw [add_comm ((q.1 : ℝ) ^ 2)]; exact helmholtz_inv_mul_le_one (sq_nonneg _) (sq_nonneg _))
      (helmholtz_inv_mul_le_one (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _) (sq_nonneg _))
  have h_wη : Integrable (fun q : PeriodicStripFreq ↦
      (1 : ℝ) * ‖stripPlancherelEquiv ηLp q‖ ^ 2) stripFreqMeasure := by
    simpa using (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hη_norm : ‖ηLp‖ ^ 2 = ∫ q : PeriodicStripFreq,
      (1 : ℝ) * ‖stripPlancherelEquiv ηLp q‖ ^ 2 ∂stripFreqMeasure := by
    rw [← norm_stripPlancherelEquiv]
    have hre : ‖stripPlancherelEquiv ηLp‖ ^ 2 =
        RCLike.re ⟪stripPlancherelEquiv ηLp, stripPlancherelEquiv ηLp⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only; rw [one_mul, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hQ1' := shifted_plancherel_tsum_integral hψ1 hψ2
    (fun q ↦ (q.1 : ℝ) ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) h_wQ1 t
  have hQ2' := shifted_plancherel_tsum_integral hψ1 hψ2
    (fun q ↦ q.2 ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) h_wQ2 t
  have hQs' := shifted_plancherel_tsum_integral hψ1 hψ2
    (fun q ↦ ((q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹) h_wQs t
  have hP1' := shifted_plancherel_tsum_integral hω1 hω2
    (fun q ↦ q.2 ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) h_wP1 t
  have hP2' := shifted_plancherel_tsum_integral hω1 hω2
    (fun q ↦ (q.1 : ℝ) ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) h_wP2 t
  have hPs' := shifted_plancherel_tsum_integral hω1 hω2
    (fun q ↦ ((q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹) h_wPs t
  have hη' := shifted_plancherel_tsum_integral hη1 hη2 (fun _ ↦ (1 : ℝ)) h_wη t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ1, hQ1']; refine tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [stripAlpha_apply, stripShearPullback_def]
  · rw [hQ2, hQ2']; refine tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [stripAlpha_apply, stripShearPullback_def]
  · rw [hQsum, hQs']; refine tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [stripAlpha_apply, stripShearPullback_def]
  · rw [hP1, hP1']; refine tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [stripAlpha_apply, stripShearPullback_def]
  · rw [hP2, hP2']; refine tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [stripAlpha_apply, stripShearPullback_def]
  · rw [hPsum, hPs']; refine tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [stripAlpha_apply, stripShearPullback_def]
  · rw [hη_norm, hη']; refine tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [one_mul, stripShearPullback_def]

private lemma continuous_stripAlpha_rpow (k : ℤ) (hk : k ≠ 0) (ξ r : ℝ) :
    Continuous (fun t ↦ (stripAlpha t k ξ) ^ r) :=
  (continuous_stripAlpha k ξ).rpow continuous_const fun t ↦ Or.inl (stripAlpha_pos t hk ξ).ne'

private lemma continuous_ionForcingVec (k : ℤ) (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (ionForcingVec k ξ) := by
  have heq : ionForcingVec k ξ = fun t ↦
      ((0 : ℂ), ((-(2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ (7 / 4 : ℝ)) : ℝ) : ℂ)) := by
    funext t; rw [ionForcingVec_apply]; push_cast; rfl
  have hc : Continuous (fun t ↦ -(2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ (7 / 4 : ℝ))) :=
    ((continuous_const : Continuous fun _ : ℝ ↦ 2 * (k : ℝ) ^ 2).div
      (continuous_stripAlpha_rpow k hk ξ (7 / 4))
      fun t ↦ (Real.rpow_pos_of_pos (stripAlpha_pos t hk ξ) _).ne').neg
  rw [heq]
  exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ)).prodMk
    (Complex.continuous_ofReal.comp hc)

/-- Power identity `√x * x^{-1/4} = x * x^{-3/4}` for `0 < x`. -/
theorem rpow_sqrt_mul_neg_quarter {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * x ^ (-(1 / 4 : ℝ)) = x * x ^ (-(3 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
  nth_rw 2 [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  norm_num

/-- Power identity `x^{-1/4} / (x * √x) = x^{-3/4} / x` for `0 < x`. -/
theorem rpow_neg_quarter_div_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 4 : ℝ)) / (x * Real.sqrt x) = x ^ (-(3 / 4 : ℝ)) / x := by
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, div_eq_mul_inv (x ^ (-(3 / 4 : ℝ))) x, mul_inv,
    ← Real.rpow_neg hx.le, ← Real.rpow_neg_one x, ← Real.rpow_add hx, ← Real.rpow_add hx,
    ← Real.rpow_add hx]
  norm_num

/-- Shared symmetrized ODE and Duhamel formula for `k ≠ 0`. -/
theorem symmVec_duhamel_shared {eta ux uy phi : ℝ → PeriodicStrip → ℝ}
    {cEta cPhi c : ℝ} (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (heta_env : HasOrder2VerticalEnvelopes eta) (hphi_env : HasOrder2VerticalEnvelopes phi)
    (heq_eta : ∀ t q,
      stripDerivT eta t q + q.2 * stripDerivX (eta t) q + stripDiv (ux t) (uy t) q = 0)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) {m pfn : ℝ → ℝ}
    (hm_cont : Continuous m) (hp_cont : Continuous pfn)
    (hm_eq : ∀ t, m t = Real.sqrt c * Real.sqrt (stripAlpha t k ξ))
    (hp_eq : ∀ t, (pfn t : ℂ) * ((Real.sqrt c : ℂ) *
        ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ) =
      ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        ((2 * (k : ℝ) ^ 2 / stripAlpha t k ξ + cEta * stripAlpha t k ξ : ℝ) *
            stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ +
          (cPhi * stripAlpha t k ξ : ℝ) *
            stripFourier (fun q ↦ (phi t (stripShear t q) : ℂ)) k ξ)) :
    let v : ℝ → ℂ × ℂ := fun t ↦
      ((Real.sqrt c : ℂ) * ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ,
        ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
          stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ)
    let z₀ : ℂ :=
      stripFourier (fun q ↦ (stripCurl (ux 0) (uy 0) (stripShear 0 q) : ℂ)) k ξ +
        stripFourier (fun q ↦ (eta 0 (stripShear 0 q) : ℂ)) k ξ
    (∀ t, HasDerivAt v (symmGeneratorCLM (ionH k ξ) m pfn t (v t) + z₀ • ionForcingVec k ξ t) t) ∧
    (∀ t, v t = symmPropagator (ionH k ξ) m pfn t 0 (v 0) +
      z₀ • ∫ τ in (0 : ℝ)..t, symmPropagator (ionH k ξ) m pfn t τ (ionForcingVec k ξ τ)) := by
  intro v z₀
  have hh_cont : Continuous (ionH k ξ) := by
    have heq : ionH k ξ = fun t ↦ (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) / (4 * stripAlpha t k ξ) :=
      funext fun t ↦ ionH_apply k ξ t
    have hnum : Continuous (fun t : ℝ ↦ -2 * (k : ℝ) * (ξ - (k : ℝ) * t)) := by fun_prop
    rw [heq]
    exact hnum.div ((continuous_const : Continuous fun _ : ℝ ↦ (4 : ℝ)).mul
      (continuous_stripAlpha k ξ)) fun t ↦ mul_ne_zero (by norm_num) (stripAlpha_pos t hk ξ).ne'
  have hv_deriv : ∀ t, HasDerivAt v
      (symmGeneratorCLM (ionH k ξ) m pfn t (v t) + z₀ • ionForcingVec k ξ t) t := by
    intro t
    have hα_pos := stripAlpha_pos t hk ξ
    have hα_d : HasDerivAt (fun τ ↦ stripAlpha τ k ξ) (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) t := by
      have h1 : HasDerivAt (fun τ ↦ ξ - (k : ℝ) * τ) (-(k : ℝ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).const_sub ξ
      simpa [stripAlpha_apply, mul_comm, mul_assoc, mul_left_comm] using
        ((h1.pow 2).const_add ((k : ℝ) ^ 2)).congr_deriv (by ring)
    have h14_d : HasDerivAt (fun τ ↦ (stripAlpha τ k ξ) ^ (-(1 / 4 : ℝ)))
        (-(ionH k ξ t) * (stripAlpha t k ξ) ^ (-(1 / 4 : ℝ))) t := by
      refine (hα_d.rpow_const (Or.inl hα_pos.ne')).congr_deriv ?_
      have hr : (stripAlpha t k ξ) ^ (-(1 / 4 : ℝ) - 1) =
          (stripAlpha t k ξ) ^ (-(1 / 4 : ℝ)) / stripAlpha t k ξ := by
        rw [Real.rpow_sub hα_pos, Real.rpow_one]
      rw [hr, ionH_apply]; ring
    have h34_d : HasDerivAt (fun τ ↦ (stripAlpha τ k ξ) ^ (-(3 / 4 : ℝ)))
        ((-3 * ionH k ξ t) * (stripAlpha t k ξ) ^ (-(3 / 4 : ℝ))) t := by
      refine (hα_d.rpow_const (Or.inl hα_pos.ne')).congr_deriv ?_
      have hr : (stripAlpha t k ξ) ^ (-(3 / 4 : ℝ) - 1) =
          (stripAlpha t k ξ) ^ (-(3 / 4 : ℝ)) / stripAlpha t k ξ := by
        rw [Real.rpow_sub hα_pos, Real.rpow_one]
      rw [hr, ionH_apply]; ring
    have hη_d := fourierLagEta_hasDerivAt_shared heta hux huy heta_env hux_env huy_env heq_eta t k ξ
    have hψ_d := fourierLagPsi_hasDerivAt_ne_zero_shared hux huy heta hphi hux_env huy_env
      heta_env hphi_env heq_ux heq_uy t hk ξ
    have hd1 : HasDerivAt (fun τ ↦ (v τ).1)
        ((symmGeneratorCLM (ionH k ξ) m pfn t (v t) + z₀ • ionForcingVec k ξ t).1) t := by
      refine ((h14_d.ofReal_comp.const_mul (Real.sqrt c : ℂ)).mul hη_d).congr_deriv ?_
      have hsq_rpow : (Real.sqrt (stripAlpha t k ξ) : ℂ) *
          ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) =
          ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow]
        norm_cast
        rw [← Real.rpow_add hα_pos]
        norm_num
      simp only [symmGeneratorCLM_apply, Prod.fst_add, Prod.smul_mk, smul_eq_mul,
        ionForcingVec_apply, mul_zero, add_zero, hm_eq t, v]
      push_cast
      calc (Real.sqrt c : ℂ) * (-(ionH k ξ t : ℂ) *
              ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) *
              stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ +
            (Real.sqrt c : ℂ) * ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
              -stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ
          = -(ionH k ξ t : ℂ) * ((Real.sqrt c : ℂ) *
                ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
                stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ) -
              ((Real.sqrt c : ℂ) * ((Real.sqrt (stripAlpha t k ξ) : ℂ) *
                ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ))) *
                stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ := by
              rw [hsq_rpow]; ring
        _ = _ := by ring
    have hd2 : HasDerivAt (fun τ ↦ (v τ).2)
        ((symmGeneratorCLM (ionH k ξ) m pfn t (v t) + z₀ • ionForcingVec k ξ t).2) t := by
      refine (h34_d.ofReal_comp.mul hψ_d).congr_deriv ?_
      have hcons := fourierLagEta_add_omega_shared hux huy heta hphi hux_env huy_env heta_env
        heq_eta heq_ux heq_uy t k ξ
      have hω_eq : stripFourier (fun q ↦ (stripCurl (ux t) (uy t) (stripShear t q) : ℂ)) k ξ =
          z₀ - stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ :=
        eq_sub_of_add_eq hcons
      have hr74 : (stripAlpha t k ξ) ^ (-(3 / 4 : ℝ)) / stripAlpha t k ξ =
          ((stripAlpha t k ξ) ^ (7 / 4 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hα_pos.le]
        nth_rw 2 [← Real.rpow_one (stripAlpha t k ξ)]
        rw [← Real.rpow_sub hα_pos]
        norm_num
      have hh4 : (-2 * (k : ℝ) * (ξ - (k : ℝ) * t) / stripAlpha t k ξ : ℝ) =
          4 * ionH k ξ t := by
        rw [ionH_apply]; ring
      simp only [symmGeneratorCLM_apply, Prod.snd_add, Prod.smul_mk, smul_eq_mul,
        ionForcingVec_apply, v]
      rw [hω_eq]
      have hsub : ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
          ((-2 * (k : ℝ) ^ 2 / stripAlpha t k ξ : ℝ) : ℂ) * z₀ =
          z₀ * -(((2 * (k : ℝ) ^ 2 / stripAlpha t k ξ ^ (7 / 4 : ℝ) : ℝ) : ℂ)) := by
        have hsub_r : (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) * (-2 * (k : ℝ) ^ 2 / stripAlpha t k ξ) =
            -(2 * (k : ℝ) ^ 2 / stripAlpha t k ξ ^ (7 / 4 : ℝ)) := by
          calc (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) * (-2 * (k : ℝ) ^ 2 / stripAlpha t k ξ)
              = -2 * (k : ℝ) ^ 2 * (stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) / stripAlpha t k ξ) := by
                  ring
            _ = -2 * (k : ℝ) ^ 2 * ((stripAlpha t k ξ) ^ (7 / 4 : ℝ))⁻¹ := by rw [hr74]
            _ = _ := by rw [div_eq_mul_inv]; ring
        have hc := congrArg (fun r : ℝ ↦ (r : ℂ) * z₀) hsub_r
        push_cast at hc ⊢
        linear_combination hc
      have hre1 : ((-3 * ionH k ξ t : ℝ) : ℂ) *
          ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
          stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ +
          ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
            (((-2 * (k : ℝ) * (ξ - (k : ℝ) * t) / stripAlpha t k ξ : ℝ) : ℂ) *
            stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ) =
          (ionH k ξ t : ℂ) * (((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
            stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ) := by
        rw [hh4]; push_cast; ring
      have hp_re := hp_eq t
      calc ((-3 * ionH k ξ t * stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
              stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ +
            ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
              (((-2 * (k : ℝ) ^ 2 / stripAlpha t k ξ : ℝ) : ℂ) *
                  (z₀ - stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ) +
                ((-2 * (k : ℝ) * (ξ - (k : ℝ) * t) / stripAlpha t k ξ : ℝ) : ℂ) *
                  stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ +
                (cEta * (stripAlpha t k ξ : ℂ)) *
                  stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ +
                (cPhi * (stripAlpha t k ξ : ℂ)) *
                  stripFourier (fun q ↦ (phi t (stripShear t q) : ℂ)) k ξ)
          = (((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
              ((-2 * (k : ℝ) ^ 2 / stripAlpha t k ξ : ℝ) : ℂ) * z₀) +
            (((-3 * ionH k ξ t : ℝ) : ℂ) * ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
                stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ +
              ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
                (((-2 * (k : ℝ) * (ξ - (k : ℝ) * t) / stripAlpha t k ξ : ℝ) : ℂ) *
                  stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ)) +
            ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
              ((2 * (k : ℝ) ^ 2 / stripAlpha t k ξ + cEta * stripAlpha t k ξ : ℝ) *
                  stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ +
                (cPhi * stripAlpha t k ξ : ℝ) *
                  stripFourier (fun q ↦ (phi t (stripShear t q) : ℂ)) k ξ) := by
            push_cast; ring
        _ = z₀ * -(((2 * (k : ℝ) ^ 2 / stripAlpha t k ξ ^ (7 / 4 : ℝ) : ℝ) : ℂ)) +
            (ionH k ξ t : ℂ) * (((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
              stripFourier (fun q ↦ (stripDiv (ux t) (uy t) (stripShear t q) : ℂ)) k ξ) +
            ((pfn t : ℂ) * ((Real.sqrt c : ℂ) * ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
              stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) k ξ)) := by
            rw [hsub, hre1, hp_re]
        _ = _ := by ring
    exact hd1.prodMk hd2
  refine ⟨hv_deriv, fun t ↦ ?_⟩
  have hgen := continuous_symmGeneratorCLM hh_cont hm_cont hp_cont
  have hf_cont : Continuous (fun τ ↦ z₀ • ionForcingVec k ξ τ) :=
    (continuous_const : Continuous fun _ : ℝ ↦ z₀).smul (continuous_ionForcingVec k hk ξ)
  have hvoc := TauCeti.eq_linearPropagator_apply_add_integral hgen hf_cont (w := v) (t₀ := 0)
    (x₀ := v 0) rfl hv_deriv t
  have hint_i : IntervalIntegrable
      (fun τ ↦ symmPropagator (ionH k ξ) m pfn t τ (ionForcingVec k ξ τ)) volume 0 t := by
    have hc : Continuous (fun τ ↦ symmPropagator (ionH k ξ) m pfn t τ (ionForcingVec k ξ τ)) := by
      simp_rw [symmPropagator_def]
      exact ((TauCeti.continuous_linearPropagator hgen).comp
        (continuous_const.prodMk continuous_id)).clm_apply (continuous_ionForcingVec k hk ξ)
    exact hc.intervalIntegrable 0 t
  rw [hvoc, ← symmPropagator_def,
    ← intervalIntegral_symmPropagator_smul_complex _ _ _ hh_cont hm_cont hp_cont t 0 t z₀ hint_i]
  congr 1; simp_rw [symmPropagator_def]

end SharedLinearizedCore


end Papers.arxiv_2401_17102
