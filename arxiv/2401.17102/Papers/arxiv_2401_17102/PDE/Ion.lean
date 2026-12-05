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
# Linearized Ion Euler–Poisson System near Couette Flow

This module defines `IonLinearizedSolution`, constructs its nontrivial steady-shear witness
`IonLinearizedSolution.steadyShear`, and derives the Boltzmann–Poisson Fourier relation,
zero-$x$-mean persistence, sheared Helmholtz norm-squared formulas, and symmetrized Duhamel
representation for `k ≠ 0`.

## Main declarations

* `Papers.«arxiv-2401.17102».IonLinearizedSolution`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.steadyShear`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.steadyShear_nondegenerate`:
  solution structure and nontrivial steady-shear witness.
* `Papers.«arxiv-2401.17102».IonLinearizedSolution.fourierLagPhi_eq`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.zero_x_mean_modes`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.symmVec_hasDerivAt`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.symmVec_duhamel`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.helmholtz_normSq_formulas`:
  Boltzmann–Poisson relation, zero-mean persistence, Duhamel formula, and Helmholtz norms.

* Section 3 (`\label{se:3}`), eqs. `\eqref{fl:pit}`–`\eqref{eq:srt}` ↔ `IonLinearizedSolution`
  sheared Fourier and Duhamel equations.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology

/-! ### Linearized Ion Euler–Poisson System -/

section IonSolution

/-- Smooth decaying solution `(η_+, u_+, φ)` to the linearized ion Euler–Poisson system
around Couette flow on `PeriodicStrip`. -/
structure IonLinearizedSolution (p : IonParams) where
  /-- Perturbed ion density `η_+(t, x, y)`. -/
  eta : ℝ → PeriodicStrip → ℝ
  /-- Perturbed ion horizontal velocity `u_+^x(t, x, y)`. -/
  ux : ℝ → PeriodicStrip → ℝ
  /-- Perturbed ion vertical velocity `u_+^y(t, x, y)`. -/
  uy : ℝ → PeriodicStrip → ℝ
  /-- Perturbed electric potential `φ(t, x, y)`. -/
  phi : ℝ → PeriodicStrip → ℝ
  /-- Joint `C²` smoothness of `η_+`. -/
  eta_smooth : IsStripSmooth2 eta
  /-- Joint `C²` smoothness of `u_+^x`. -/
  ux_smooth : IsStripSmooth2 ux
  /-- Joint `C²` smoothness of `u_+^y`. -/
  uy_smooth : IsStripSmooth2 uy
  /-- Joint `C²` smoothness of `φ`. -/
  phi_smooth : IsStripSmooth2 phi
  /-- Local-in-time vertical `L¹ ∩ L²` envelopes up to order 2 for `η_+`. -/
  eta_env : HasOrder2VerticalEnvelopes eta
  /-- Local-in-time vertical `L¹ ∩ L²` envelopes up to order 2 for `u_+^x`. -/
  ux_env : HasOrder2VerticalEnvelopes ux
  /-- Local-in-time vertical `L¹ ∩ L²` envelopes up to order 2 for `u_+^y`. -/
  uy_env : HasOrder2VerticalEnvelopes uy
  /-- Local-in-time vertical `L¹ ∩ L²` envelopes up to order 2 for `φ`. -/
  phi_env : HasOrder2VerticalEnvelopes phi
  /-- Linearized ion continuity equation `∂_t η_+ + y ∂_x η_+ + ∇·u_+ = 0`. -/
  eq_eta : ∀ t q,
    stripDerivT eta t q + q.2 * stripDerivX (eta t) q + stripDiv (ux t) (uy t) q = 0
  /-- Linearized ion horizontal momentum equation. -/
  eq_ux : ∀ t q,
    stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      (p.T_pos / p.m_pos) * stripDerivX (eta t) q =
      -(p.e / p.m_pos) * stripDerivX (phi t) q
  /-- Linearized ion vertical momentum equation. -/
  eq_uy : ∀ t q,
    stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      (p.T_pos / p.m_pos) * stripDerivY (eta t) q =
      -(p.e / p.m_pos) * stripDerivY (phi t) q
  /-- Linearized Boltzmann–Poisson equation `Δ φ = 4π e ((e / T_-) φ - η_+)`. -/
  eq_phi : ∀ t q,
    stripLaplacian (phi t) q = 4 * Real.pi * p.e * ((p.e / p.T_neg) * phi t q - eta t q)


namespace IonLinearizedSolution

/-- Canonical non-degenerate steady shear solution `(0, (e^{-y²}, 0)^⊤, 0)` of the linearized
ion Euler–Poisson system around Couette flow. -/
def steadyShear (p : IonParams) : IonLinearizedSolution p where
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

/-- The steady shear witness `IonLinearizedSolution.steadyShear p` is non-degenerate at `(0, 0)`. -/
theorem steadyShear_nondegenerate (p : IonParams) :
    (steadyShear p).ux 0 ((0 : AddCircle (2 * Real.pi)), 0) ≠ 0 := by
  simp [steadyShear]

/-- Sheared Lagrangian Fourier mode of the perturbed ion density `η_+`. -/
def fourierLagEta {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  stripFourier (fun q ↦ (s.eta t (stripShear t q) : ℂ)) k ξ

theorem fourierLagEta_def {p : IonParams} (s : IonLinearizedSolution p) :
    s.fourierLagEta = fun t k ξ ↦
      stripFourier (fun q ↦ (s.eta t (stripShear t q) : ℂ)) k ξ := by rfl

@[simp, grind =]
theorem fourierLagEta_apply {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagEta t k ξ = stripFourier (fun q ↦ (s.eta t (stripShear t q) : ℂ)) k ξ := by rfl

/-- Sheared Lagrangian Fourier mode of the perturbed ion vorticity `ω_+ = ∇×u_+`. -/
def fourierLagOmega {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  stripFourier (fun q ↦ (stripCurl (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ

theorem fourierLagOmega_def {p : IonParams} (s : IonLinearizedSolution p) :
    s.fourierLagOmega = fun t k ξ ↦
      stripFourier (fun q ↦ (stripCurl (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ := by rfl

@[simp, grind =]
theorem fourierLagOmega_apply {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagOmega t k ξ =
      stripFourier (fun q ↦ (stripCurl (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ := by rfl

/-- Sheared Lagrangian Fourier mode of the perturbed ion divergence `ψ_+ = ∇·u_+`. -/
def fourierLagPsi {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  stripFourier (fun q ↦ (stripDiv (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ

theorem fourierLagPsi_def {p : IonParams} (s : IonLinearizedSolution p) :
    s.fourierLagPsi = fun t k ξ ↦
      stripFourier (fun q ↦ (stripDiv (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ := by rfl

@[simp, grind =]
theorem fourierLagPsi_apply {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagPsi t k ξ =
      stripFourier (fun q ↦ (stripDiv (s.ux t) (s.uy t) (stripShear t q) : ℂ)) k ξ := by rfl

/-- Sheared Lagrangian Fourier mode of the electric potential `φ`. -/
def fourierLagPhi {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  stripFourier (fun q ↦ (s.phi t (stripShear t q) : ℂ)) k ξ

theorem fourierLagPhi_def {p : IonParams} (s : IonLinearizedSolution p) :
    s.fourierLagPhi = fun t k ξ ↦
      stripFourier (fun q ↦ (s.phi t (stripShear t q) : ℂ)) k ξ := by rfl

@[simp, grind =]
theorem fourierLagPhi_apply {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagPhi t k ξ = stripFourier (fun q ↦ (s.phi t (stripShear t q) : ℂ)) k ξ := by rfl

/-- `L²(stripVolume)` class of `η_+(t)`. -/
def etaLp {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) : Lp ℂ 2 stripVolume :=
  (memLp_of_envelope (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t).toLp
    (fun q ↦ (s.eta t q : ℂ))

/-- Unfolded formula for `IonLinearizedSolution.etaLp`. -/
theorem etaLp_def {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) :
    s.etaLp t =
      (memLp_of_envelope (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t).toLp
        (fun q ↦ (s.eta t q : ℂ)) := by rfl

/-- `L²(stripVolume)` class of `u_+^x(t)`. -/
def uxLp {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) : Lp ℂ 2 stripVolume :=
  (memLp_of_envelope (continuous_of_isStripSmooth2 s.ux_smooth) s.ux_env.env0 t).toLp
    (fun q ↦ (s.ux t q : ℂ))

/-- Unfolded formula for `IonLinearizedSolution.uxLp`. -/
theorem uxLp_def {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) :
    s.uxLp t =
      (memLp_of_envelope (continuous_of_isStripSmooth2 s.ux_smooth) s.ux_env.env0 t).toLp
        (fun q ↦ (s.ux t q : ℂ)) := by rfl

/-- `L²(stripVolume)` class of `u_+^y(t)`. -/
def uyLp {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) : Lp ℂ 2 stripVolume :=
  (memLp_of_envelope (continuous_of_isStripSmooth2 s.uy_smooth) s.uy_env.env0 t).toLp
    (fun q ↦ (s.uy t q : ℂ))

/-- Unfolded formula for `IonLinearizedSolution.uyLp`. -/
theorem uyLp_def {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) :
    s.uyLp t =
      (memLp_of_envelope (continuous_of_isStripSmooth2 s.uy_smooth) s.uy_env.env0 t).toLp
        (fun q ↦ (s.uy t q : ℂ)) := by rfl

/-- `L²(stripVolume)` class of `φ(t)`. -/
def phiLp {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) : Lp ℂ 2 stripVolume :=
  (memLp_of_envelope (continuous_of_isStripSmooth2 s.phi_smooth) s.phi_env.env0 t).toLp
    (fun q ↦ (s.phi t q : ℂ))

/-- Unfolded formula for `IonLinearizedSolution.phiLp`. -/
theorem phiLp_def {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) :
    s.phiLp t =
      (memLp_of_envelope (continuous_of_isStripSmooth2 s.phi_smooth) s.phi_env.env0 t).toLp
        (fun q ↦ (s.phi t q : ℂ)) := by rfl

/-- Solenoidal (div-free) Helmholtz component `P u_+(t)` in `L² × L²`. -/
def helmholtzP {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) :
    Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume :=
  stripHelmholtzP (s.uxLp t, s.uyLp t)

/-- Unfolded formula for `IonLinearizedSolution.helmholtzP`. -/
theorem helmholtzP_def {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) :
    s.helmholtzP t = stripHelmholtzP (s.uxLp t, s.uyLp t) := by rfl

/-- Irrotational (curl-free) Helmholtz component `Q u_+(t)` in `L² × L²`. -/
def helmholtzQ {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) :
    Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume :=
  stripHelmholtzQ (s.uxLp t, s.uyLp t)

/-- Unfolded formula for `IonLinearizedSolution.helmholtzQ`. -/
theorem helmholtzQ_def {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) :
    s.helmholtzQ t = stripHelmholtzQ (s.uxLp t, s.uyLp t) := by rfl

/-- Symmetrized ion unknown `(a_+(t), b_+(t)) = (√(T_+/m_+) α^{-1/4} η̂_+, α^{-3/4} ψ̂_+)`
in sheared Lagrangian Fourier coordinates. -/
def symmVec {p : IonParams} (s : IonLinearizedSolution p) (k : ℤ) (ξ t : ℝ) : ℂ × ℂ :=
  ((Real.sqrt (p.T_pos / p.m_pos) : ℂ) *
      ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagEta t k ξ,
    ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagPsi t k ξ)

theorem symmVec_def {p : IonParams} (s : IonLinearizedSolution p) (k : ℤ) (ξ t : ℝ) :
    s.symmVec k ξ t =
      ((Real.sqrt (p.T_pos / p.m_pos) : ℂ) *
          ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagEta t k ξ,
        ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagPsi t k ξ) := by rfl

@[simp, grind =]
theorem symmVec_apply {p : IonParams} (s : IonLinearizedSolution p) (k : ℤ) (ξ t : ℝ) :
    s.symmVec k ξ t =
      ((Real.sqrt (p.T_pos / p.m_pos) : ℂ) *
          ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagEta t k ξ,
        ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagPsi t k ξ) := by rfl

/-- Fourier relation `(α + 4π e² / T_-) φ̂ = 4π e η̂_+` for the linearized Boltzmann–Poisson
equation. -/
theorem fourierLagPhi_eq {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) (k : ℤ) (ξ : ℝ) :
    ((stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg : ℝ) : ℂ) * s.fourierLagPhi t k ξ =
      ((4 * Real.pi * p.e : ℝ) : ℂ) * s.fourierLagEta t k ξ := by
  have hφ_pb := stripFourier_stripShearPullback
    (integrable_of_envelope (continuous_of_isStripSmooth2 s.phi_smooth) s.phi_env.env0 t) t k ξ
  have hη_pb := stripFourier_stripShearPullback
    (integrable_of_envelope (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t) t k ξ
  have hl_pb := stripFourier_stripShearPullback
    (integrable_of_envelope (continuous_stripLaplacian_of_smooth2 s.phi_smooth)
      (hasLocalVerticalEnvelope_stripLaplacian s.phi_env) t) t k ξ
  have heq : (fun q : PeriodicStrip ↦ (stripLaplacian (s.phi t) q : ℂ)) =
      fun q ↦ (4 * Real.pi * p.e ^ 2 / p.T_neg : ℂ) * (s.phi t q : ℂ) -
        (4 * Real.pi * p.e : ℂ) * (s.eta t q : ℂ) := by
    ext q; rw [s.eq_phi t q]; push_cast; field_simp [p.hT_neg.ne']
  have hfour := congrArg (fun f ↦ stripFourier f k (ξ - (k : ℝ) * t)) heq
  rw [stripFourier_stripLaplacian_of_smooth s.phi_smooth s.phi_env t k (ξ - (k : ℝ) * t),
    stripFourier_sub
      ((integrable_of_envelope (continuous_of_isStripSmooth2 s.phi_smooth)
        s.phi_env.env0 t).const_mul _)
      ((integrable_of_envelope (continuous_of_isStripSmooth2 s.eta_smooth)
        s.eta_env.env0 t).const_mul _),
    stripFourier_const_mul, stripFourier_const_mul] at hfour
  rw [fourierLagPhi_apply, fourierLagEta_apply]
  change _ = _
  rw [show stripFourier (fun q ↦ (s.phi t (stripShear t q) : ℂ)) k ξ =
      stripFourier (fun q ↦ (s.phi t q : ℂ)) k (ξ - (k : ℝ) * t) from hφ_pb,
    show stripFourier (fun q ↦ (s.eta t (stripShear t q) : ℂ)) k ξ =
      stripFourier (fun q ↦ (s.eta t q : ℂ)) k (ξ - (k : ℝ) * t) from hη_pb]
  rw [← stripAlpha_apply t k ξ] at hfour
  push_cast
  linear_combination -hfour

/-- Continuity equation in sheared Fourier coordinates: `∂_t η̂_+ = -ψ̂_+`. -/
theorem fourierLagEta_hasDerivAt {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ s.fourierLagEta τ k ξ) (-s.fourierLagPsi t k ξ) t :=
  fourierLagEta_hasDerivAt_shared s.eta_smooth s.ux_smooth s.uy_smooth
    s.eta_env s.ux_env s.uy_env s.eq_eta t k ξ

/-- Vorticity equation in sheared Fourier coordinates: `∂_t ω̂_+ = ψ̂_+`. -/
theorem fourierLagOmega_hasDerivAt {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ s.fourierLagOmega τ k ξ) (s.fourierLagPsi t k ξ) t :=
  fourierLagOmega_hasDerivAt_shared s.ux_smooth s.uy_smooth s.eta_smooth s.phi_smooth
    s.ux_env s.uy_env s.eq_ux s.eq_uy t k ξ

/-- Conservation of `ω̂_+(t) + η̂_+(t)` along the linearized ion dynamics. -/
theorem fourierLagEta_add_omega_eq {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    s.fourierLagOmega t k ξ + s.fourierLagEta t k ξ =
      s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ :=
  fourierLagEta_add_omega_shared s.ux_smooth s.uy_smooth s.eta_smooth s.phi_smooth
    s.ux_env s.uy_env s.eta_env s.eq_eta s.eq_ux s.eq_uy t k ξ

/-- Divergence equation in sheared Fourier coordinates for `k ≠ 0`. -/
theorem fourierLagPsi_hasDerivAt {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ s.fourierLagPsi τ k ξ)
      (((-2 * (k : ℝ) ^ 2 / stripAlpha t k ξ : ℝ) : ℂ) * s.fourierLagOmega t k ξ +
        ((-2 * (k : ℝ) * (ξ - (k : ℝ) * t) / stripAlpha t k ξ : ℝ) : ℂ) *
          s.fourierLagPsi t k ξ +
        ((p.T_pos / p.m_pos * stripAlpha t k ξ : ℝ) : ℂ) * s.fourierLagEta t k ξ +
        ((p.e / p.m_pos * stripAlpha t k ξ : ℝ) : ℂ) * s.fourierLagPhi t k ξ) t := by
  simpa [Complex.ofReal_mul] using
    fourierLagPsi_hasDerivAt_ne_zero_shared s.ux_smooth s.uy_smooth s.eta_smooth s.phi_smooth
      s.ux_env s.uy_env s.eta_env s.phi_env s.eq_ux s.eq_uy t hk ξ

/-- Persistence of zero-$x$-mean for linearized ion Euler–Poisson solutions: vanishing initial
$x$-means of `η_+`, `u_+^x`, `u_+^y` imply vanishing of the `k = 0` Fourier modes and
`IsStripZeroXMean` for all `t : ℝ`. -/
theorem zero_x_mean_modes {p : IonParams} (s : IonLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_ux : ∀ y : ℝ, stripXAvg (fun q ↦ (s.ux 0 q : ℂ)) y = 0)
    (havg_uy : ∀ y : ℝ, stripXAvg (fun q ↦ (s.uy 0 q : ℂ)) y = 0) :
    (∀ t ξ, s.fourierLagEta t 0 ξ = 0 ∧ s.fourierLagOmega t 0 ξ = 0 ∧
      s.fourierLagPsi t 0 ξ = 0) ∧
    (∀ t, IsStripZeroXMean (s.etaLp t) ∧ IsStripZeroXMean (s.uxLp t) ∧
      IsStripZeroXMean (s.uyLp t) ∧ IsStripZeroXMean (s.phiLp t)) := by
  let C : ℝ → ℝ := fun ξ ↦
    (p.T_pos / p.m_pos) * ξ ^ 2 +
      (4 * Real.pi * p.e ^ 2 / p.m_pos) * ξ ^ 2 / (ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg)
  have hC : ∀ ξ, 0 ≤ C ξ := fun ξ ↦ by
    have hT := p.hT_pos.le; have hm := p.hm_pos.le; have hTn := p.hT_neg.le
    have hpi := Real.pi_pos.le
    dsimp [C]; positivity
  have hpsi0 : ∀ τ ξ, HasDerivAt (fun σ ↦ s.fourierLagPsi σ 0 ξ)
      ((C ξ : ℂ) * s.fourierLagEta τ 0 ξ) τ := by
    intro τ ξ
    refine (fourierLagPsi_hasDerivAt_rhs_shared s.ux_smooth s.uy_smooth s.eta_smooth s.phi_smooth
      s.ux_env s.uy_env s.eta_env s.phi_env s.eq_ux s.eq_uy τ 0 ξ).congr_deriv ?_
    have hφ := s.fourierLagPhi_eq τ 0 ξ
    have hα0 : stripAlpha τ 0 ξ = ξ ^ 2 := by simp [stripAlpha_apply]
    rw [hα0] at hφ ⊢
    rcases eq_or_ne p.e 0 with he | he
    · simp [C, he]
    · have hTn := p.hT_neg; have hpi := Real.pi_pos
      have hm := p.hm_pos
      have hden_pos : 0 < ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg := by positivity
      have hden_ne : ((ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hden_pos.ne'
      have hφ_sol : s.fourierLagPhi τ 0 ξ =
          ((4 * Real.pi * p.e / (ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg) : ℝ) : ℂ) *
            s.fourierLagEta τ 0 ξ := by
        apply eq_of_sub_eq_zero
        have hm0 : ((ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg : ℝ) : ℂ) *
            (s.fourierLagPhi τ 0 ξ -
              ((4 * Real.pi * p.e / (ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg) : ℝ) : ℂ) *
                s.fourierLagEta τ 0 ξ) = 0 := by
          rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul,
            mul_div_cancel₀ _ hden_pos.ne']
          linear_combination hφ
        exact (mul_eq_zero.mp hm0).resolve_left hden_ne
      rw [← fourierLagEta_apply s τ 0 ξ, ← fourierLagPhi_apply s τ 0 ξ, hφ_sol]
      simp only [C, Int.cast_zero, mul_zero, zero_mul, zero_add]
      push_cast; field_simp [hden_ne]
  obtain ⟨h_lag, h_lp⟩ := zero_x_mean_shared s.ux_smooth s.uy_smooth s.eta_smooth s.phi_smooth
    s.ux_env s.uy_env s.eta_env s.eq_eta s.eq_ux s.eq_uy havg_eta havg_ux havg_uy hC hpsi0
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
    Int.cast_zero, zero_pow two_ne_zero, zero_add, zero_mul, sub_zero] at hφ_eq
  have hTn := p.hT_neg; have hpi := Real.pi_pos.le
  have hpos : 0 < ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg := by positivity
  exact (mul_eq_zero.mp hφ_eq).resolve_left (by exact_mod_cast hpos.ne')

private lemma ion_hp_eq (p : IonParams) (s : IonLinearizedSolution p) (t : ℝ) {k : ℤ}
    (hk : k ≠ 0) (ξ : ℝ) :
    (ionP p k ξ t : ℂ) * ((Real.sqrt (p.T_pos / p.m_pos) : ℂ) *
        ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagEta t k ξ) =
      ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        ((2 * (k : ℝ) ^ 2 / stripAlpha t k ξ + p.T_pos / p.m_pos * stripAlpha t k ξ : ℝ) *
            s.fourierLagEta t k ξ +
          (p.e / p.m_pos * stripAlpha t k ξ : ℝ) * s.fourierLagPhi t k ξ) := by
  have hα := stripAlpha_pos t hk ξ
  have hT := p.hT_pos; have hTn := p.hT_neg; have hm := p.hm_pos
  have hpi := Real.pi_pos.le
  have hden_pos : 0 < stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg := by positivity
  have hden_ne : ((stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  have hφ := s.fourierLagPhi_eq t k ξ
  have hφ_sol : s.fourierLagPhi t k ξ =
      ((4 * Real.pi * p.e / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg) : ℝ) : ℂ) *
        s.fourierLagEta t k ξ := by
    apply eq_of_sub_eq_zero
    have hm0 : ((stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg : ℝ) : ℂ) *
        (s.fourierLagPhi t k ξ -
          ((4 * Real.pi * p.e / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg) : ℝ) : ℂ) *
            s.fourierLagEta t k ξ) = 0 := by
      rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ hden_pos.ne']
      linear_combination hφ
    exact (mul_eq_zero.mp hm0).resolve_left hden_ne
  rw [hφ_sol, ionP_apply]
  have hsq1 : Real.sqrt (p.T_pos / p.m_pos) / Real.sqrt (p.m_pos * p.T_pos) = 1 / p.m_pos := by
    rw [← Real.sqrt_div (div_nonneg hT.le hm.le)]
    have : (p.T_pos / p.m_pos) / (p.m_pos * p.T_pos) = (1 / p.m_pos) ^ 2 := by
      field_simp [hT.ne', hm.ne']
    rw [this, Real.sqrt_sq (one_div_nonneg.2 hm.le)]
  have hsq2 : Real.sqrt (p.m_pos / p.T_pos) * Real.sqrt (p.T_pos / p.m_pos) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hm.le hT.le)]
    have : (p.m_pos / p.T_pos) * (p.T_pos / p.m_pos) = 1 := by field_simp [hT.ne', hm.ne']
    rw [this, Real.sqrt_one]
  have hsq3 : Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (p.T_pos / p.m_pos) = p.T_pos / p.m_pos :=
    Real.mul_self_sqrt (div_nonneg hT.le hm.le)
  have hr1 := rpow_sqrt_mul_neg_quarter hα
  have hr2 := rpow_neg_quarter_div_mul_sqrt hα
  have hlhs : ionP p k ξ t * Real.sqrt (p.T_pos / p.m_pos) *
      (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) =
      (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) *
        (2 * (k : ℝ) ^ 2 / stripAlpha t k ξ + p.T_pos / p.m_pos * stripAlpha t k ξ +
          (p.e / p.m_pos * stripAlpha t k ξ) *
            (4 * Real.pi * p.e / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg))) := by
    rw [ionP_apply]
    have h1 : (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) *
          Real.sqrt (p.T_pos / p.m_pos) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) =
        (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) * ((p.e / p.m_pos * stripAlpha t k ξ) *
          (4 * Real.pi * p.e / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg))) := by
      calc _ = 4 * Real.pi * p.e ^ 2 *
            (Real.sqrt (p.T_pos / p.m_pos) / Real.sqrt (p.m_pos * p.T_pos)) *
            (Real.sqrt (stripAlpha t k ξ) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ)))) /
            (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg) := by ring
        _ = 4 * Real.pi * p.e ^ 2 * (1 / p.m_pos) *
            (stripAlpha t k ξ * (stripAlpha t k ξ ^ (-(3 / 4 : ℝ)))) /
            (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg) := by rw [hsq1, hr1]
        _ = _ := by ring
    have h2 : Real.sqrt (p.m_pos / p.T_pos) *
          (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) *
          Real.sqrt (p.T_pos / p.m_pos) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) =
        (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) * (2 * (k : ℝ) ^ 2 / stripAlpha t k ξ) := by
      calc _ = (Real.sqrt (p.m_pos / p.T_pos) * Real.sqrt (p.T_pos / p.m_pos)) *
            (2 * (k : ℝ) ^ 2) * ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) /
              (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) := by ring
        _ = 1 * (2 * (k : ℝ) ^ 2) *
            ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) / stripAlpha t k ξ) := by rw [hsq2, hr2]
        _ = _ := by ring
    have h3 : Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) *
          Real.sqrt (p.T_pos / p.m_pos) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) =
        (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) * (p.T_pos / p.m_pos * stripAlpha t k ξ) := by
      calc _ = (Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (p.T_pos / p.m_pos)) *
            (Real.sqrt (stripAlpha t k ξ) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ)))) := by ring
        _ = (p.T_pos / p.m_pos) * (stripAlpha t k ξ * (stripAlpha t k ξ ^ (-(3 / 4 : ℝ)))) := by
          rw [hsq3, hr1]
        _ = _ := by ring
    calc _ = (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) *
          Real.sqrt (p.T_pos / p.m_pos) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) +
          Real.sqrt (p.m_pos / p.T_pos) *
          (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) *
          Real.sqrt (p.T_pos / p.m_pos) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) +
          Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) *
          Real.sqrt (p.T_pos / p.m_pos) * (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) := by ring
      _ = _ := by rw [h1, h2, h3]; ring
  have hlhsC := congrArg (fun r : ℝ ↦ (r : ℂ) * s.fourierLagEta t k ξ) hlhs
  rw [ionP_apply] at hlhsC
  push_cast at hlhsC ⊢
  linear_combination hlhsC

private lemma continuous_ionM (p : IonParams) {k : ℤ} (_hk : k ≠ 0) (ξ : ℝ) :
    Continuous (ionM p k ξ) := by
  have heq : ionM p k ξ = fun t ↦ Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) :=
    funext fun t ↦ ionM_apply p k ξ t
  rw [heq]
  exact (continuous_const : Continuous fun _ : ℝ ↦ Real.sqrt (p.T_pos / p.m_pos)).mul
    (continuous_stripAlpha k ξ).sqrt

private lemma continuous_ionP (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (ionP p k ξ) := by
  have heq : ionP p k ξ = fun t ↦
      (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
        Real.sqrt (p.m_pos / p.T_pos) *
          (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) +
        Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) :=
    funext fun t ↦ ionP_apply p k ξ t
  rw [heq]
  have hα := continuous_stripAlpha k ξ
  have hsq : Continuous (fun t ↦ Real.sqrt (stripAlpha t k ξ)) := hα.sqrt
  have hT := p.hT_neg
  have h1 : Continuous (fun t ↦ Real.sqrt (stripAlpha t k ξ) /
      (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) :=
    hsq.div (hα.add continuous_const) fun t ↦ by
      have := stripAlpha_pos t hk ξ; have := Real.pi_pos.le; positivity
  have h2 : Continuous (fun t ↦ 2 * (k : ℝ) ^ 2 /
      (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) :=
    continuous_const.div (hα.mul hsq) fun t ↦
      mul_ne_zero (stripAlpha_pos t hk ξ).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne'
  exact (((continuous_const : Continuous fun _ : ℝ ↦
      4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)).mul h1).add
    ((continuous_const : Continuous fun _ : ℝ ↦
      Real.sqrt (p.m_pos / p.T_pos)).mul h2)).add
    ((continuous_const : Continuous fun _ : ℝ ↦ Real.sqrt (p.T_pos / p.m_pos)).mul hsq)

/-- Symmetrized ion ODE in sheared Fourier coordinates for `k ≠ 0`. -/
theorem symmVec_hasDerivAt {p : IonParams} (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    HasDerivAt (fun τ ↦ s.symmVec k ξ τ)
      (ionLMat p k ξ t (s.symmVec k ξ t) +
        (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) • ionForcingVec k ξ t) t := by
  have hm_c := continuous_ionM p hk ξ
  have hp_c := continuous_ionP p hk ξ
  have h := (symmVec_duhamel_shared (c := p.T_pos / p.m_pos) s.ux_smooth s.uy_smooth
    s.eta_smooth s.phi_smooth s.ux_env s.uy_env s.eta_env s.phi_env s.eq_eta s.eq_ux s.eq_uy
    hk ξ hm_c hp_c (fun τ ↦ ionM_apply p k ξ τ) (fun τ ↦ ion_hp_eq p s τ hk ξ)).1 t
  simpa only [symmVec, fourierLagEta, fourierLagOmega, fourierLagPsi, stripShear_zero,
    ionLMat_def] using h

/-- Duhamel variation-of-constants representation for `s.symmVec k ξ t` when `k ≠ 0`. -/
theorem symmVec_duhamel {p : IonParams} (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    s.symmVec k ξ t =
      ionPropagator p k ξ t 0 (s.symmVec k ξ 0) +
        (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) •
          ∫ τ in (0 : ℝ)..t, ionPropagator p k ξ t τ (ionForcingVec k ξ τ) := by
  have hm_c := continuous_ionM p hk ξ
  have hp_c := continuous_ionP p hk ξ
  have h := (symmVec_duhamel_shared (c := p.T_pos / p.m_pos) s.ux_smooth s.uy_smooth
    s.eta_smooth s.phi_smooth s.ux_env s.uy_env s.eta_env s.phi_env s.eq_eta s.eq_ux s.eq_uy
    hk ξ hm_c hp_c (fun τ ↦ ionM_apply p k ξ τ) (fun τ ↦ ion_hp_eq p s τ hk ξ)).2 t
  simpa only [symmVec, fourierLagEta, fourierLagOmega, fourierLagPsi, stripShear_zero,
    ionPropagator_def] using h

/-- Exact sheared Plancherel norm-squared formulas for the Helmholtz components `(P u_+, Q u_+)`
and density `η_+` of a linearized ion Euler–Poisson solution. -/
theorem helmholtz_normSq_formulas {p : IonParams} (s : IonLinearizedSolution p) (t : ℝ) :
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

end IonLinearizedSolution

end IonSolution


end Papers.arxiv_2401_17102
