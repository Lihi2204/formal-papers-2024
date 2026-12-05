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

public import Papers.arxiv_2401_17102.PDE.SharedCore

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linearized Electron Euler–Poisson System near Couette Flow

This module defines `ElectronLinearizedSolution`, constructs its nontrivial steady-shear witness
`ElectronLinearizedSolution.steadyShear`, and derives the Poisson Fourier relation,
zero-$x$-mean persistence, sheared Helmholtz norm-squared formulas, and symmetrized Duhamel
representation for `k ≠ 0`.

## Main declarations

* `Papers.«arxiv-2401.17102».ElectronLinearizedSolution`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.steadyShear`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.steadyShear_nondegenerate`:
  solution structure and nontrivial steady-shear witness.
* `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.fourierLagPhi_eq`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.zero_x_mean_modes`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.symmVec_hasDerivAt`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.symmVec_duhamel`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.helmholtz_normSq_formulas`:
  Poisson relation, zero-mean persistence, Duhamel formula, and Helmholtz norms.

* Section 4 (`\label{se:4}`), eqs. `\eqref{eepfl:pit}`–`\eqref{eepeq:srt}` ↔
  `ElectronLinearizedSolution` sheared Fourier and Duhamel equations.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology

/-! ### Linearized Electron Euler–Poisson System -/

section ElectronSolution

/-- Smooth decaying solution `(η_-, u_-, φ)` to the linearized electron Euler–Poisson system
around Couette flow on `PeriodicStrip`. -/
structure ElectronLinearizedSolution (p : ElectronParams) where
  /-- Perturbed electron density `η_-(t, x, y)`. -/
  eta : ℝ → PeriodicStrip → ℝ
  /-- Perturbed electron horizontal velocity `u_-^x(t, x, y)`. -/
  ux : ℝ → PeriodicStrip → ℝ
  /-- Perturbed electron vertical velocity `u_-^y(t, x, y)`. -/
  uy : ℝ → PeriodicStrip → ℝ
  /-- Perturbed electric potential `φ(t, x, y)`. -/
  phi : ℝ → PeriodicStrip → ℝ
  /-- Joint `C²` smoothness of `η_-`. -/
  eta_smooth : IsStripSmooth2 eta
  /-- Joint `C²` smoothness of `u_-^x`. -/
  ux_smooth : IsStripSmooth2 ux
  /-- Joint `C²` smoothness of `u_-^y`. -/
  uy_smooth : IsStripSmooth2 uy
  /-- Joint `C²` smoothness of `φ`. -/
  phi_smooth : IsStripSmooth2 phi
  /-- Local-in-time vertical `L¹ ∩ L²` envelopes up to order 2 for `η_-`. -/
  eta_env : HasOrder2VerticalEnvelopes eta
  /-- Local-in-time vertical `L¹ ∩ L²` envelopes up to order 2 for `u_-^x`. -/
  ux_env : HasOrder2VerticalEnvelopes ux
  /-- Local-in-time vertical `L¹ ∩ L²` envelopes up to order 2 for `u_-^y`. -/
  uy_env : HasOrder2VerticalEnvelopes uy
  /-- Local-in-time vertical `L¹ ∩ L²` envelopes up to order 2 for `φ`. -/
  phi_env : HasOrder2VerticalEnvelopes phi
  /-- Linearized electron continuity equation `∂_t η_- + y ∂_x η_- + ∇·u_- = 0`. -/
  eq_eta : ∀ t q,
    stripDerivT eta t q + q.2 * stripDerivX (eta t) q + stripDiv (ux t) (uy t) q = 0
  /-- Linearized electron horizontal momentum equation. -/
  eq_ux : ∀ t q,
    stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      (1 / p.m_neg) * stripDerivX (eta t) q =
      (p.e / p.m_neg) * stripDerivX (phi t) q
  /-- Linearized electron vertical momentum equation. -/
  eq_uy : ∀ t q,
    stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      (1 / p.m_neg) * stripDerivY (eta t) q =
      (p.e / p.m_neg) * stripDerivY (phi t) q
  /-- Linearized Poisson equation `Δ φ = 4π e η_-`. -/
  eq_phi : ∀ t q,
    stripLaplacian (phi t) q = 4 * Real.pi * p.e * eta t q

namespace ElectronLinearizedSolution

/-- Canonical non-degenerate steady shear solution `(0, (e^{-y²}, 0)^⊤, 0)` of the linearized
electron Euler–Poisson system around Couette flow. -/
def steadyShear (p : ElectronParams) : ElectronLinearizedSolution p where
  eta := fun _ _ ↦ 0
  ux := fun _ q ↦ Real.exp (-(q.2 ^ 2))
  uy := fun _ _ ↦ 0
  phi := fun _ _ ↦ 0
  eta_smooth := smooth2_zero
  ux_smooth := gaussianY_smooth2
  uy_smooth := smooth2_zero
  phi_smooth := smooth2_zero
  eta_env := hasOrder2VerticalEnvelopes_zero
  ux_env := gaussianY_order2_env
  uy_env := hasOrder2VerticalEnvelopes_zero
  phi_env := hasOrder2VerticalEnvelopes_zero
  eq_eta := fun t q ↦ by
    simp [stripDerivT_apply, stripDiv_apply, stripDerivX_apply, stripDerivY_apply]
  eq_ux := fun t q ↦ by
    simp [stripDerivT_apply, stripDerivX_apply]
  eq_uy := fun t q ↦ by
    simp [stripDerivT_apply, stripDerivX_apply, stripDerivY_apply]
  eq_phi := fun t q ↦ by
    simp [stripLaplacian_apply, stripDerivX_apply, stripDerivY_apply]

/-- The steady shear witness `ElectronLinearizedSolution.steadyShear p` is non-degenerate at
`(0, 0)`. -/
theorem steadyShear_nondegenerate (p : ElectronParams) :
    (steadyShear p).ux 0 ((0 : AddCircle (2 * Real.pi)), 0) ≠ 0 := by
  simp [steadyShear]

/-- Sheared Lagrangian Fourier mode of the perturbed electron density `η_-`. -/
def fourierLagEta {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  stripFourier (fun q ↦ (s.eta t (stripShear t q) : ℂ)) k ξ

theorem fourierLagEta_def {p : ElectronParams} (s : ElectronLinearizedSolution p) :
    s.fourierLagEta = fun t k ξ ↦
      stripFourier (fun q ↦ (s.eta t (stripShear t q) : ℂ)) k ξ := by rfl

@[simp, grind =]
theorem fourierLagEta_apply {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagEta t k ξ = stripFourier (fun q ↦ (s.eta t (stripShear t q) : ℂ)) k ξ := by rfl

/-- Sheared Lagrangian Fourier mode of the perturbed electron vorticity `ω_- = ∇×u_-`. -/
def fourierLagOmega {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  stripFourier (fun q ↦ (stripCurl (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ

theorem fourierLagOmega_def {p : ElectronParams} (s : ElectronLinearizedSolution p) :
    s.fourierLagOmega = fun t k ξ ↦
      stripFourier (fun q ↦ (stripCurl (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ := by rfl

@[simp, grind =]
theorem fourierLagOmega_apply {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagOmega t k ξ =
      stripFourier (fun q ↦ (stripCurl (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ := by rfl

/-- Sheared Lagrangian Fourier mode of the perturbed electron divergence `ψ_- = ∇·u_-`. -/
def fourierLagPsi {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  stripFourier (fun q ↦ (stripDiv (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ

theorem fourierLagPsi_def {p : ElectronParams} (s : ElectronLinearizedSolution p) :
    s.fourierLagPsi = fun t k ξ ↦
      stripFourier (fun q ↦ (stripDiv (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ := by rfl

@[simp, grind =]
theorem fourierLagPsi_apply {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagPsi t k ξ =
      stripFourier (fun q ↦ (stripDiv (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ := by rfl

/-- Sheared Lagrangian Fourier mode of the electric potential `φ`. -/
def fourierLagPhi {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  stripFourier (fun q ↦ (s.phi t (stripShear t q) : ℂ)) k ξ

theorem fourierLagPhi_def {p : ElectronParams} (s : ElectronLinearizedSolution p) :
    s.fourierLagPhi = fun t k ξ ↦
      stripFourier (fun q ↦ (s.phi t (stripShear t q) : ℂ)) k ξ := by rfl

@[simp, grind =]
theorem fourierLagPhi_apply {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagPhi t k ξ = stripFourier (fun q ↦ (s.phi t (stripShear t q) : ℂ)) k ξ := by rfl

/-- `L²(stripVolume)` class of `η_-(t)`. -/
def etaLp {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    Lp ℂ 2 stripVolume :=
  (memLp_of_envelope (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t).toLp
    (fun q ↦ (s.eta t q : ℂ))

/-- Unfolded formula for `ElectronLinearizedSolution.etaLp`. -/
theorem etaLp_def {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    s.etaLp t =
      (memLp_of_envelope (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t).toLp
        (fun q ↦ (s.eta t q : ℂ)) := by rfl

/-- `L²(stripVolume)` class of `u_-^x(t)`. -/
def uxLp {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    Lp ℂ 2 stripVolume :=
  (memLp_of_envelope (continuous_of_isStripSmooth2 s.ux_smooth) s.ux_env.env0 t).toLp
    (fun q ↦ (s.ux t q : ℂ))

/-- Unfolded formula for `ElectronLinearizedSolution.uxLp`. -/
theorem uxLp_def {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    s.uxLp t =
      (memLp_of_envelope (continuous_of_isStripSmooth2 s.ux_smooth) s.ux_env.env0 t).toLp
        (fun q ↦ (s.ux t q : ℂ)) := by rfl

/-- `L²(stripVolume)` class of `u_-^y(t)`. -/
def uyLp {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    Lp ℂ 2 stripVolume :=
  (memLp_of_envelope (continuous_of_isStripSmooth2 s.uy_smooth) s.uy_env.env0 t).toLp
    (fun q ↦ (s.uy t q : ℂ))

/-- Unfolded formula for `ElectronLinearizedSolution.uyLp`. -/
theorem uyLp_def {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    s.uyLp t =
      (memLp_of_envelope (continuous_of_isStripSmooth2 s.uy_smooth) s.uy_env.env0 t).toLp
        (fun q ↦ (s.uy t q : ℂ)) := by rfl

/-- `L²(stripVolume)` class of `φ(t)`. -/
def phiLp {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    Lp ℂ 2 stripVolume :=
  (memLp_of_envelope (continuous_of_isStripSmooth2 s.phi_smooth) s.phi_env.env0 t).toLp
    (fun q ↦ (s.phi t q : ℂ))

/-- Unfolded formula for `ElectronLinearizedSolution.phiLp`. -/
theorem phiLp_def {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    s.phiLp t =
      (memLp_of_envelope (continuous_of_isStripSmooth2 s.phi_smooth) s.phi_env.env0 t).toLp
        (fun q ↦ (s.phi t q : ℂ)) := by rfl

/-- Solenoidal (div-free) Helmholtz component `P u_-(t)` in `L² × L²`. -/
def helmholtzP {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume :=
  stripHelmholtzP (s.uxLp t, s.uyLp t)

/-- Unfolded formula for `ElectronLinearizedSolution.helmholtzP`. -/
theorem helmholtzP_def {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    s.helmholtzP t = stripHelmholtzP (s.uxLp t, s.uyLp t) := by rfl

/-- Irrotational (curl-free) Helmholtz component `Q u_-(t)` in `L² × L²`. -/
def helmholtzQ {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume :=
  stripHelmholtzQ (s.uxLp t, s.uyLp t)

/-- Unfolded formula for `ElectronLinearizedSolution.helmholtzQ`. -/
theorem helmholtzQ_def {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    s.helmholtzQ t = stripHelmholtzQ (s.uxLp t, s.uyLp t) := by rfl

/-- Symmetrized electron unknown `(a_-(t), b_-(t)) = (√(1/m_-) α^{-1/4} η̂_-, α^{-3/4} ψ̂_-)`
in sheared Lagrangian Fourier coordinates. -/
def symmVec {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (k : ℤ) (ξ t : ℝ) : ℂ × ℂ :=
  ((Real.sqrt (1 / p.m_neg) : ℂ) *
      ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagEta t k ξ,
    ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagPsi t k ξ)

theorem symmVec_def {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (k : ℤ) (ξ t : ℝ) :
    s.symmVec k ξ t =
      ((Real.sqrt (1 / p.m_neg) : ℂ) *
          ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagEta t k ξ,
        ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagPsi t k ξ) := by rfl

@[simp, grind =]
theorem symmVec_apply {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (k : ℤ) (ξ t : ℝ) :
    s.symmVec k ξ t =
      ((Real.sqrt (1 / p.m_neg) : ℂ) *
          ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagEta t k ξ,
        ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagPsi t k ξ) := by rfl

/-- Fourier relation `-α φ̂ = 4π e η̂_-` for the linearized electron Poisson equation. -/
theorem fourierLagPhi_eq {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    -(stripAlpha t k ξ : ℂ) * s.fourierLagPhi t k ξ =
      ((4 * Real.pi * p.e : ℝ) : ℂ) * s.fourierLagEta t k ξ := by
  have hφ_pb := stripFourier_stripShearPullback
    (integrable_of_envelope (continuous_of_isStripSmooth2 s.phi_smooth) s.phi_env.env0 t) t k ξ
  have hη_pb := stripFourier_stripShearPullback
    (integrable_of_envelope (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t) t k ξ
  have heq : (fun q : PeriodicStrip ↦ (stripLaplacian (s.phi t) q : ℂ)) =
      fun q ↦ (4 * Real.pi * p.e : ℂ) * (s.eta t q : ℂ) := by
    ext q; rw [s.eq_phi t q]; push_cast; ring
  have hfour := congrArg (fun f ↦ stripFourier f k (ξ - (k : ℝ) * t)) heq
  rw [stripFourier_stripLaplacian_of_smooth s.phi_smooth s.phi_env t k (ξ - (k : ℝ) * t),
    stripFourier_const_mul] at hfour
  rw [fourierLagPhi_apply, fourierLagEta_apply]
  rw [show stripFourier (fun q ↦ (s.phi t (stripShear t q) : ℂ)) k ξ =
      stripFourier (fun q ↦ (s.phi t q : ℂ)) k (ξ - (k : ℝ) * t) from hφ_pb,
    show stripFourier (fun q ↦ (s.eta t (stripShear t q) : ℂ)) k ξ =
      stripFourier (fun q ↦ (s.eta t q : ℂ)) k (ξ - (k : ℝ) * t) from hη_pb]
  rw [← stripAlpha_apply t k ξ] at hfour
  push_cast
  linear_combination hfour

private lemma electron_eq_ux_neg {p : ElectronParams} (s : ElectronLinearizedSolution p) :
    ∀ t q, stripDerivT s.ux t q + q.2 * stripDerivX (s.ux t) q + s.uy t q +
      (1 / p.m_neg) * stripDerivX (s.eta t) q = -(-(p.e / p.m_neg)) * stripDerivX (s.phi t) q :=
  fun t q ↦ by simpa only [neg_neg] using s.eq_ux t q

private lemma electron_eq_uy_neg {p : ElectronParams} (s : ElectronLinearizedSolution p) :
    ∀ t q, stripDerivT s.uy t q + q.2 * stripDerivX (s.uy t) q +
      (1 / p.m_neg) * stripDerivY (s.eta t) q = -(-(p.e / p.m_neg)) * stripDerivY (s.phi t) q :=
  fun t q ↦ by simpa only [neg_neg] using s.eq_uy t q

/-- Continuity equation in sheared Fourier coordinates: `∂_t η̂_- = -ψ̂_-`. -/
theorem fourierLagEta_hasDerivAt {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ s.fourierLagEta τ k ξ) (-s.fourierLagPsi t k ξ) t :=
  fourierLagEta_hasDerivAt_shared s.eta_smooth s.ux_smooth s.uy_smooth
    s.eta_env s.ux_env s.uy_env s.eq_eta t k ξ

/-- Vorticity equation in sheared Fourier coordinates: `∂_t ω̂_- = ψ̂_-`. -/
theorem fourierLagOmega_hasDerivAt {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ s.fourierLagOmega τ k ξ) (s.fourierLagPsi t k ξ) t :=
  fourierLagOmega_hasDerivAt_shared s.ux_smooth s.uy_smooth s.eta_smooth s.phi_smooth
    s.ux_env s.uy_env (electron_eq_ux_neg s) (electron_eq_uy_neg s) t k ξ

/-- Conservation of `ω̂_-(t) + η̂_-(t)` along the linearized electron dynamics. -/
theorem fourierLagEta_add_omega_eq {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagOmega t k ξ + s.fourierLagEta t k ξ =
      s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ :=
  fourierLagEta_add_omega_shared s.ux_smooth s.uy_smooth s.eta_smooth s.phi_smooth
    s.ux_env s.uy_env s.eta_env s.eq_eta (electron_eq_ux_neg s) (electron_eq_uy_neg s) t k ξ

/-- Divergence equation in sheared Fourier coordinates for `k ≠ 0`. -/
theorem fourierLagPsi_hasDerivAt {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (t : ℝ) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ s.fourierLagPsi τ k ξ)
      (((-2 * (k : ℝ) ^ 2 / stripAlpha t k ξ : ℝ) : ℂ) * s.fourierLagOmega t k ξ +
        ((-2 * (k : ℝ) * (ξ - (k : ℝ) * t) / stripAlpha t k ξ : ℝ) : ℂ) *
          s.fourierLagPsi t k ξ +
        ((1 / p.m_neg * stripAlpha t k ξ : ℝ) : ℂ) * s.fourierLagEta t k ξ -
        ((p.e / p.m_neg * stripAlpha t k ξ : ℝ) : ℂ) * s.fourierLagPhi t k ξ) t := by
  have h := fourierLagPsi_hasDerivAt_ne_zero_shared s.ux_smooth s.uy_smooth s.eta_smooth
    s.phi_smooth s.ux_env s.uy_env s.eta_env s.phi_env (electron_eq_ux_neg s)
    (electron_eq_uy_neg s) t hk ξ
  refine h.congr_deriv ?_
  rw [← fourierLagEta_apply s t k ξ, ← fourierLagOmega_apply s t k ξ,
    ← fourierLagPsi_apply s t k ξ, ← fourierLagPhi_apply s t k ξ]
  push_cast; ring

/-- Persistence of zero-$x$-mean for linearized electron Euler–Poisson solutions: vanishing initial
$x$-means of `η_-`, `u_-^x`, `u_-^y` imply vanishing of the `k = 0` Fourier modes and
`IsStripZeroXMean` for all `t : ℝ`. -/
theorem zero_x_mean_modes {p : ElectronParams} (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_ux : ∀ y : ℝ, stripXAvg (fun q ↦ (s.ux 0 q : ℂ)) y = 0)
    (havg_uy : ∀ y : ℝ, stripXAvg (fun q ↦ (s.uy 0 q : ℂ)) y = 0) :
    (∀ t ξ, s.fourierLagEta t 0 ξ = 0 ∧ s.fourierLagOmega t 0 ξ = 0 ∧
      s.fourierLagPsi t 0 ξ = 0) ∧
    (∀ t, IsStripZeroXMean (s.etaLp t) ∧ IsStripZeroXMean (s.uxLp t) ∧
      IsStripZeroXMean (s.uyLp t) ∧ IsStripZeroXMean (s.phiLp t)) := by
  let C : ℝ → ℝ := fun ξ ↦ (1 / p.m_neg) * ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.m_neg
  have hC : ∀ ξ, 0 ≤ C ξ := fun ξ ↦ by
    have hm := p.hm_neg.le; have hpi := Real.pi_pos.le
    dsimp [C]; positivity
  have hpsi0 : ∀ τ ξ, HasDerivAt (fun σ ↦ s.fourierLagPsi σ 0 ξ)
      ((C ξ : ℂ) * s.fourierLagEta τ 0 ξ) τ := by
    intro τ ξ
    refine (fourierLagPsi_hasDerivAt_rhs_shared s.ux_smooth s.uy_smooth s.eta_smooth s.phi_smooth
      s.ux_env s.uy_env s.eta_env s.phi_env (electron_eq_ux_neg s) (electron_eq_uy_neg s)
      τ 0 ξ).congr_deriv ?_
    have hφ := s.fourierLagPhi_eq τ 0 ξ
    have hα0 : stripAlpha τ 0 ξ = ξ ^ 2 := by simp [stripAlpha_apply]
    rw [hα0] at hφ ⊢
    simp only [C, Int.cast_zero, mul_zero, zero_mul, zero_add]
    have hm := p.hm_neg.ne'
    have hφ_sub : ((-(p.e / p.m_neg) * (ξ ^ 2 : ℝ) : ℝ) : ℂ) * s.fourierLagPhi τ 0 ξ =
        ((4 * Real.pi * p.e ^ 2 / p.m_neg : ℝ) : ℂ) * s.fourierLagEta τ 0 ξ := by
      push_cast
      calc -(p.e / p.m_neg : ℂ) * (ξ : ℂ) ^ 2 * s.fourierLagPhi τ 0 ξ
          = (p.e / p.m_neg : ℂ) * (-(ξ : ℂ) ^ 2 * s.fourierLagPhi τ 0 ξ) := by ring
        _ = (p.e / p.m_neg : ℂ) * (((4 * Real.pi * p.e : ℝ) : ℂ) * s.fourierLagEta τ 0 ξ) := by
          rw [← show -((ξ : ℂ) ^ 2) * s.fourierLagPhi τ 0 ξ =
            ((4 * Real.pi * p.e : ℝ) : ℂ) * s.fourierLagEta τ 0 ξ from by
            simpa using hφ]
        _ = _ := by push_cast; ring
    rw [← fourierLagEta_apply s τ 0 ξ, ← fourierLagPhi_apply s τ 0 ξ]
    push_cast at hφ_sub ⊢
    linear_combination hφ_sub
  obtain ⟨h_lag, h_lp⟩ := zero_x_mean_shared s.ux_smooth s.uy_smooth s.eta_smooth s.phi_smooth
    s.ux_env s.uy_env s.eta_env s.eq_eta (electron_eq_ux_neg s) (electron_eq_uy_neg s)
    havg_eta havg_ux havg_uy hC hpsi0
  refine ⟨h_lag, fun t ↦ ?_⟩
  obtain ⟨hη_lp, hux_lp, huy_lp⟩ := h_lp t
  refine ⟨hη_lp, hux_lp, huy_lp, ?_⟩
  rw [isStripZeroXMean_def]
  have hφ_i := integrable_of_envelope (continuous_of_isStripSmooth2 s.phi_smooth) s.phi_env.env0 t
  have hφ_2 := memLp_of_envelope (continuous_of_isStripSmooth2 s.phi_smooth) s.phi_env.env0 t
  have hne0_ae : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := ae_iff.mpr
    (by rw [show ({ξ : ℝ | ¬ξ ≠ 0} : Set ℝ) = {0} by ext; simp]; exact measure_singleton 0)
  filter_upwards [ae_stripFreqMeasure_iff.mp (hφ_i.coeFn_stripPlancherelEquiv_toLp hφ_2) 0,
    hne0_ae] with ξ hξ hne
  rw [show s.phiLp t = hφ_2.toLp (fun q ↦ (s.phi t q : ℂ)) from rfl, hξ]
  have hφ_eq := s.fourierLagPhi_eq t 0 ξ
  have hη0 := (h_lag t ξ).1
  have hφ_pb : stripFourier (fun q ↦ (s.phi t (stripShear t q) : ℂ)) 0 ξ =
      stripFourier (fun q ↦ (s.phi t q : ℂ)) 0 ξ := by
    have h := stripFourier_stripShearPullback hφ_i t 0 ξ
    simpa [stripShearPullback_def, stripShearPullback_apply] using h
  rw [fourierLagEta_apply, hη0, mul_zero, fourierLagPhi_apply, hφ_pb, stripAlpha_apply,
    Int.cast_zero, zero_mul, sub_zero, zero_pow two_ne_zero, zero_add] at hφ_eq
  exact (mul_eq_zero.mp hφ_eq).resolve_left (neg_ne_zero.mpr (by exact_mod_cast pow_ne_zero 2 hne))

private lemma electron_hp_eq (p : ElectronParams) (s : ElectronLinearizedSolution p) (t : ℝ)
    {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    (electronP p k ξ t : ℂ) * ((Real.sqrt (1 / p.m_neg) : ℂ) *
        ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagEta t k ξ) =
      ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        ((2 * (k : ℝ) ^ 2 / stripAlpha t k ξ + 1 / p.m_neg * stripAlpha t k ξ : ℝ) *
            s.fourierLagEta t k ξ +
          (-(p.e / p.m_neg) * stripAlpha t k ξ : ℝ) * s.fourierLagPhi t k ξ) := by
  have hα := stripAlpha_pos t hk ξ
  have hm := p.hm_neg
  have hφ := s.fourierLagPhi_eq t k ξ
  have hφ_term : (-(p.e / p.m_neg) * stripAlpha t k ξ : ℂ) * s.fourierLagPhi t k ξ =
      ((4 * Real.pi * p.e ^ 2 / p.m_neg : ℝ) : ℂ) * s.fourierLagEta t k ξ := by
    calc (-(p.e / p.m_neg) * stripAlpha t k ξ : ℂ) * s.fourierLagPhi t k ξ
        = (p.e / p.m_neg : ℂ) * (-(stripAlpha t k ξ : ℂ) * s.fourierLagPhi t k ξ) := by ring
      _ = (p.e / p.m_neg : ℂ) * (((4 * Real.pi * p.e : ℝ) : ℂ) * s.fourierLagEta t k ξ) := by
        rw [hφ]
      _ = _ := by push_cast; ring
  have hsq1 : Real.sqrt (1 / p.m_neg) / Real.sqrt p.m_neg = 1 / p.m_neg := by
    rw [← Real.sqrt_div (one_div_nonneg.2 hm.le)]
    have : (1 / p.m_neg) / p.m_neg = (1 / p.m_neg) ^ 2 := by field_simp [hm.ne']
    rw [this, Real.sqrt_sq (one_div_nonneg.2 hm.le)]
  have hsq2 : Real.sqrt p.m_neg * Real.sqrt (1 / p.m_neg) = 1 := by
    rw [← Real.sqrt_mul hm.le, mul_one_div_cancel hm.ne', Real.sqrt_one]
  have hsq3 : Real.sqrt (1 / p.m_neg) * Real.sqrt (1 / p.m_neg) = 1 / p.m_neg :=
    Real.mul_self_sqrt (one_div_nonneg.2 hm.le)
  have hr0 : (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) / Real.sqrt (stripAlpha t k ξ) =
      stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hα.le, ← Real.rpow_add hα]
    norm_num
  have hr1 := rpow_sqrt_mul_neg_quarter hα
  have hr2 := rpow_neg_quarter_div_mul_sqrt hα
  have hlhs : electronP p k ξ t * Real.sqrt (1 / p.m_neg) *
      (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) =
      (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) *
        (2 * (k : ℝ) ^ 2 / stripAlpha t k ξ + 1 / p.m_neg * stripAlpha t k ξ +
          4 * Real.pi * p.e ^ 2 / p.m_neg) := by
    rw [electronP_apply]
    have h1 : (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ)) *
          Real.sqrt (1 / p.m_neg) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) =
        (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) * (4 * Real.pi * p.e ^ 2 / p.m_neg) := by
      calc _ = 4 * Real.pi * p.e ^ 2 * (Real.sqrt (1 / p.m_neg) / Real.sqrt p.m_neg) *
            ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) / Real.sqrt (stripAlpha t k ξ)) := by ring
        _ = 4 * Real.pi * p.e ^ 2 * (1 / p.m_neg) * (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) := by
          rw [hsq1, hr0]
        _ = _ := by ring
    have h2 : (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) /
          (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) *
          Real.sqrt (1 / p.m_neg) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) =
        (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) * (2 * (k : ℝ) ^ 2 / stripAlpha t k ξ) := by
      calc _ = (Real.sqrt p.m_neg * Real.sqrt (1 / p.m_neg)) * (2 * (k : ℝ) ^ 2) *
            ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) /
              (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) := by ring
        _ = 1 * (2 * (k : ℝ) ^ 2) *
            ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) / stripAlpha t k ξ) := by rw [hsq2, hr2]
        _ = _ := by ring
    have h3 : Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) *
          Real.sqrt (1 / p.m_neg) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) =
        (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) * (1 / p.m_neg * stripAlpha t k ξ) := by
      calc _ = (Real.sqrt (1 / p.m_neg) * Real.sqrt (1 / p.m_neg)) *
            (Real.sqrt (stripAlpha t k ξ) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ)))) := by ring
        _ = (1 / p.m_neg) * (stripAlpha t k ξ * (stripAlpha t k ξ ^ (-(3 / 4 : ℝ)))) := by
          rw [hsq3, hr1]
        _ = _ := by ring
    calc _ = (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ)) *
          Real.sqrt (1 / p.m_neg) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) +
          (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) /
          (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) *
          Real.sqrt (1 / p.m_neg) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) +
          Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) *
          Real.sqrt (1 / p.m_neg) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) := by ring
      _ = _ := by rw [h1, h2, h3]; ring
  have hlhsC := congrArg (fun r : ℝ ↦ (r : ℂ) * s.fourierLagEta t k ξ) hlhs
  rw [electronP_apply] at hlhsC ⊢
  push_cast at hlhsC hφ_term ⊢
  rw [hφ_term]
  linear_combination hlhsC

private lemma continuous_electronM (p : ElectronParams) {k : ℤ} (_hk : k ≠ 0) (ξ : ℝ) :
    Continuous (electronM p k ξ) := by
  have heq : electronM p k ξ = fun t ↦ Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) :=
    funext fun t ↦ electronM_apply p k ξ t
  rw [heq]
  exact (continuous_const : Continuous fun _ : ℝ ↦ Real.sqrt (1 / p.m_neg)).mul
    (continuous_stripAlpha k ξ).sqrt

private lemma continuous_electronP (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (electronP p k ξ) := by
  have heq : electronP p k ξ = fun t ↦
      (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ)) +
        (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) /
          (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) +
        Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) :=
    funext fun t ↦ electronP_apply p k ξ t
  rw [heq]
  have hα := continuous_stripAlpha k ξ
  have hsq : Continuous (fun t ↦ Real.sqrt (stripAlpha t k ξ)) := hα.sqrt
  have hm := p.hm_neg
  have h1 : Continuous (fun t ↦ (4 * Real.pi * p.e ^ 2) /
      (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ))) :=
    continuous_const.div (continuous_const.mul hsq) fun t ↦
      mul_ne_zero (Real.sqrt_pos.2 hm).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne'
  have h2 : Continuous (fun t ↦ (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) /
      (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) :=
    continuous_const.div (hα.mul hsq) fun t ↦
      mul_ne_zero (stripAlpha_pos t hk ξ).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne'
  exact (h1.add h2).add
    ((continuous_const : Continuous fun _ : ℝ ↦ Real.sqrt (1 / p.m_neg)).mul hsq)

/-- Symmetrized electron ODE in sheared Fourier coordinates for `k ≠ 0`. -/
theorem symmVec_hasDerivAt {p : ElectronParams} (s : ElectronLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    HasDerivAt (fun τ ↦ s.symmVec k ξ τ)
      (electronLMat p k ξ t (s.symmVec k ξ t) +
        (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) • electronForcingVec k ξ t) t := by
  have hm_c := continuous_electronM p hk ξ
  have hp_c := continuous_electronP p hk ξ
  have hh_eq : ionH k ξ = electronH k ξ :=
    funext fun τ ↦ by rw [ionH_apply, electronH_apply]
  have h := (symmVec_duhamel_shared (c := 1 / p.m_neg) s.ux_smooth s.uy_smooth
    s.eta_smooth s.phi_smooth s.ux_env s.uy_env s.eta_env s.phi_env s.eq_eta
    (electron_eq_ux_neg s) (electron_eq_uy_neg s) hk ξ hm_c hp_c
    (fun τ ↦ electronM_apply p k ξ τ) (fun τ ↦ electron_hp_eq p s τ hk ξ)).1 t
  rw [hh_eq] at h
  simpa only [symmVec, fourierLagEta, fourierLagOmega, fourierLagPsi, stripShear_zero,
    electronLMat_def, electronForcingVec_def] using h

/-- Duhamel variation-of-constants representation for `s.symmVec k ξ t` when `k ≠ 0`. -/
theorem symmVec_duhamel {p : ElectronParams} (s : ElectronLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    s.symmVec k ξ t =
      electronPropagator p k ξ t 0 (s.symmVec k ξ 0) +
        (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) •
          ∫ τ in (0 : ℝ)..t, electronPropagator p k ξ t τ (electronForcingVec k ξ τ) := by
  have hm_c := continuous_electronM p hk ξ
  have hp_c := continuous_electronP p hk ξ
  have hh_eq : ionH k ξ = electronH k ξ :=
    funext fun τ ↦ by rw [ionH_apply, electronH_apply]
  have h := (symmVec_duhamel_shared (c := 1 / p.m_neg) s.ux_smooth s.uy_smooth
    s.eta_smooth s.phi_smooth s.ux_env s.uy_env s.eta_env s.phi_env s.eq_eta
    (electron_eq_ux_neg s) (electron_eq_uy_neg s) hk ξ hm_c hp_c
    (fun τ ↦ electronM_apply p k ξ τ) (fun τ ↦ electron_hp_eq p s τ hk ξ)).2 t
  rw [hh_eq] at h
  simpa only [symmVec, fourierLagEta, fourierLagOmega, fourierLagPsi, stripShear_zero,
    electronPropagator_def, electronForcingVec_def] using h

/-- Exact sheared Plancherel norm-squared formulas for the Helmholtz components `(P u_-, Q u_-)`
and density `η_-` of a linearized electron Euler–Poisson solution. -/
theorem helmholtz_normSq_formulas {p : ElectronParams} (s : ElectronLinearizedSolution p) (t : ℝ) :
    ‖(s.helmholtzQ t).1‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) * ‖s.fourierLagPsi t k ξ‖ ^ 2 ∧
      ‖(s.helmholtzQ t).2‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        ((ξ - (k : ℝ) * t) ^ 2 / (stripAlpha t k ξ) ^ 2) * ‖s.fourierLagPsi t k ξ‖ ^ 2 ∧
      ‖(s.helmholtzQ t).1‖ ^ 2 + ‖(s.helmholtzQ t).2‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        (stripAlpha t k ξ)⁻¹ * ‖s.fourierLagPsi t k ξ‖ ^ 2 ∧
      ‖(s.helmholtzP t).1‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        ((ξ - (k : ℝ) * t) ^ 2 / (stripAlpha t k ξ) ^ 2) * ‖s.fourierLagOmega t k ξ‖ ^ 2 ∧
      ‖(s.helmholtzP t).2‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) * ‖s.fourierLagOmega t k ξ‖ ^ 2 ∧
      ‖(s.helmholtzP t).1‖ ^ 2 + ‖(s.helmholtzP t).2‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
        (stripAlpha t k ξ)⁻¹ * ‖s.fourierLagOmega t k ξ‖ ^ 2 ∧
      ‖s.etaLp t‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ, ‖s.fourierLagEta t k ξ‖ ^ 2 :=
  helmholtz_plancherel_shared s.ux_smooth s.uy_smooth s.eta_smooth
    s.ux_env s.uy_env s.eta_env t

end ElectronLinearizedSolution

end ElectronSolution

end Papers.arxiv_2401_17102
