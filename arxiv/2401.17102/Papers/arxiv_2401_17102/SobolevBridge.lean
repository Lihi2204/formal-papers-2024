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

public import Papers.arxiv_2401_17102.SobolevBridge.Algebra

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-Mean Initial-Data Bridge, `k = 0` Dynamics, Potential Plancherel, and Symbol Bounds

This module connects periodic-strip initial-data and $k = 0$ dynamics (`stripInitEtaC`,
`stripInitDivC`, `stripInitOmegaC`, `stripInitSumC`, physical $x$-mean conservation, $k = 0$
second-order wave / Klein–Gordon ODEs, and zero-$x$-mean persistence), sheared continuity and
potential Plancherel norm-squared formulas, and pointwise sheared symbol inequalities for
`IonLinearizedSolution` and `ElectronLinearizedSolution` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.17102».stripInitEtaC`, `Papers.«arxiv-2401.17102».stripInitDivC`,
  `Papers.«arxiv-2401.17102».stripInitOmegaC`, `Papers.«arxiv-2401.17102».stripInitSumC`,
  `Papers.«arxiv-2401.17102».stripXAvg_ux_uy_eq_zero_of_div_curl`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.zero_x_mean_of_div_curl`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.zero_x_mean_of_div_curl`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.stripXAvg_eta_add_omega_eq`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.stripXAvg_eta_add_omega_eq`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.fourierLagEta_zero_secondDeriv`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.fourierLagEta_zero_secondDeriv`:
  initial-data Fourier wrappers, physical $x$-mean conservation, $k = 0$ wave / Klein–Gordon ODEs,
  and zero-$x$-mean persistence.
* `Papers.«arxiv-2401.17102».IonLinearizedSolution.continuous_fourierLagEta`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.continuous_fourierLagOmega`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.continuous_fourierLagPsi`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.continuous_fourierLagEta`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.continuous_fourierLagOmega`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.continuous_fourierLagPsi`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.phiLp_normSq_eq`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.phiLp_normSq_eq`:
  frequency-slice continuity and Plancherel $L^2$ norm-squared formulas for the electric potential.
* `Papers.«arxiv-2401.17102».one_le_stripAlpha`,
  `Papers.«arxiv-2401.17102».inv_sqrt_stripAlpha_le`,
  `Papers.«arxiv-2401.17102».inv_stripAlpha_le`,
  `Papers.«arxiv-2401.17102».sq_div_stripAlpha_sq_le`,
  `Papers.«arxiv-2401.17102».sq_div_stripAlpha_three_halves_le`,
  `Papers.«arxiv-2401.17102».sub_sq_div_stripAlpha_sq_le`,
  `Papers.«arxiv-2401.17102».sub_sq_div_stripAlpha_three_halves_le`,
  `Papers.«arxiv-2401.17102».inv_stripAlpha_sq_mul_sqrt_le`,
  `Papers.«arxiv-2401.17102».sqrt_stripAlpha_le`,
  `Papers.«arxiv-2401.17102».sqrt_stripAlpha_ge`,
  `Papers.«arxiv-2401.17102».stripBracket_le_sqrt_stripAlpha_zero`,
  `Papers.«arxiv-2401.17102».stripBracket₂_le_sqrt_two_mul_sqrt_stripAlpha_zero`,
  `Papers.«arxiv-2401.17102».stripAlpha_zero_rpow_neg_half_le`,
  `Papers.«arxiv-2401.17102».stripAlpha_zero_rpow_neg_three_halves_le`,
  `Papers.«arxiv-2401.17102».stripAlpha_zero_rpow_neg_half_ge`,
  `Papers.«arxiv-2401.17102».stripAlpha_zero_rpow_neg_three_halves_ge`,
  `Papers.«arxiv-2401.17102».tsum_integral_mono_of_nonneg`:
  pointwise sheared symbol inequalities and $\mathbb{Z} \times \mathbb{R}$ comparison.

## Source correspondence

* Section 1 (`\label{se:1}`), `\eqref{eq:ain}`, `\eqref{eq:ptt}`, `\eqref{eq:in0}`,
  `\eqref{eepeq:ain}`, `\eqref{eepeq:ptt}`, `\eqref{eepeq:in0}` ↔ initial-data Fourier bridge,
  physical $x$-mean conservation, and $k = 0$ wave / Klein–Gordon ODEs.
* Sections 3–4 (`\label{se:3}`, `\label{se:4}`) ↔ Plancherel potential formulas and sheared
  symbol bounds.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology InnerProductSpace

/-! ### Initial-Data Wrappers, `x`-Mean Conservation, `k = 0` ODEs, and Zero-Mean Bridge -/

section ZeroMeanInitialData

/-- Complex-valued initial density `η(0, q)` on `PeriodicStrip`. -/
def stripInitEtaC (eta : ℝ → PeriodicStrip → ℝ) (q : PeriodicStrip) : ℂ := (eta 0 q : ℂ)

/-- Definitional unfolding of `stripInitEtaC`. -/
theorem stripInitEtaC_def (eta : ℝ → PeriodicStrip → ℝ) :
    stripInitEtaC eta = fun q ↦ (eta 0 q : ℂ) := by rfl

/-- Pointwise evaluation of `stripInitEtaC`. -/
@[simp, grind =]
theorem stripInitEtaC_apply (eta : ℝ → PeriodicStrip → ℝ) (q : PeriodicStrip) :
    stripInitEtaC eta q = (eta 0 q : ℂ) := by rfl

/-- Complex-valued initial divergence `(∇·u)(0, q)` on `PeriodicStrip`. -/
def stripInitDivC (ux uy : ℝ → PeriodicStrip → ℝ) (q : PeriodicStrip) : ℂ :=
  (stripDiv (ux 0) (uy 0) q : ℂ)

/-- Definitional unfolding of `stripInitDivC`. -/
theorem stripInitDivC_def (ux uy : ℝ → PeriodicStrip → ℝ) :
    stripInitDivC ux uy = fun q ↦ (stripDiv (ux 0) (uy 0) q : ℂ) := by rfl

/-- Pointwise evaluation of `stripInitDivC`. -/
@[simp, grind =]
theorem stripInitDivC_apply (ux uy : ℝ → PeriodicStrip → ℝ) (q : PeriodicStrip) :
    stripInitDivC ux uy q = (stripDiv (ux 0) (uy 0) q : ℂ) := by rfl

/-- Complex-valued initial vorticity `(∇^⊥·u)(0, q)` on `PeriodicStrip`. -/
def stripInitOmegaC (ux uy : ℝ → PeriodicStrip → ℝ) (q : PeriodicStrip) : ℂ :=
  (stripCurl (ux 0) (uy 0) q : ℂ)

/-- Definitional unfolding of `stripInitOmegaC`. -/
theorem stripInitOmegaC_def (ux uy : ℝ → PeriodicStrip → ℝ) :
    stripInitOmegaC ux uy = fun q ↦ (stripCurl (ux 0) (uy 0) q : ℂ) := by rfl

/-- Pointwise evaluation of `stripInitOmegaC`. -/
@[simp, grind =]
theorem stripInitOmegaC_apply (ux uy : ℝ → PeriodicStrip → ℝ) (q : PeriodicStrip) :
    stripInitOmegaC ux uy q = (stripCurl (ux 0) (uy 0) q : ℂ) := by rfl

/-- Complex-valued initial sum `η(0, q) + (∇^⊥·u)(0, q)` on `PeriodicStrip`. -/
def stripInitSumC (eta ux uy : ℝ → PeriodicStrip → ℝ) (q : PeriodicStrip) : ℂ :=
  (eta 0 q + stripCurl (ux 0) (uy 0) q : ℂ)

/-- Definitional unfolding of `stripInitSumC`. -/
theorem stripInitSumC_def (eta ux uy : ℝ → PeriodicStrip → ℝ) :
    stripInitSumC eta ux uy = fun q ↦ (eta 0 q + stripCurl (ux 0) (uy 0) q : ℂ) := by rfl

/-- Pointwise evaluation of `stripInitSumC`. -/
@[simp, grind =]
theorem stripInitSumC_apply (eta ux uy : ℝ → PeriodicStrip → ℝ) (q : PeriodicStrip) :
    stripInitSumC eta ux uy q = (eta 0 q + stripCurl (ux 0) (uy 0) q : ℂ) := by rfl

private lemma stripInitSumC_eq_add (eta ux uy : ℝ → PeriodicStrip → ℝ) :
    stripInitSumC eta ux uy = fun q ↦ stripInitEtaC eta q + stripInitOmegaC ux uy q := by
  ext q; simp [stripInitSumC_apply]

/-- `L¹(stripVolume)` integrability of `stripInitEtaC`. -/
theorem integrable_stripInitEtaC {eta : ℝ → PeriodicStrip → ℝ}
    (heta : IsStripSmooth2 eta) (heta_env : HasOrder2VerticalEnvelopes eta) :
    Integrable (stripInitEtaC eta) stripVolume :=
  integrable_of_envelope (continuous_of_isStripSmooth2 heta) heta_env.env0 0

/-- `L²(stripVolume)` membership of `stripInitEtaC`. -/
theorem memLp_stripInitEtaC {eta : ℝ → PeriodicStrip → ℝ}
    (heta : IsStripSmooth2 eta) (heta_env : HasOrder2VerticalEnvelopes eta) :
    MemLp (stripInitEtaC eta) 2 stripVolume :=
  memLp_of_envelope (continuous_of_isStripSmooth2 heta) heta_env.env0 0

/-- `L¹(stripVolume)` integrability of `stripInitDivC`. -/
theorem integrable_stripInitDivC {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy) :
    Integrable (stripInitDivC ux uy) stripVolume :=
  integrable_of_envelope (continuous_stripDiv_of_smooth2 hux huy)
    (hasLocalVerticalEnvelope_stripDiv hux_env huy_env) 0

/-- `L²(stripVolume)` membership of `stripInitDivC`. -/
theorem memLp_stripInitDivC {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy) :
    MemLp (stripInitDivC ux uy) 2 stripVolume :=
  memLp_of_envelope (continuous_stripDiv_of_smooth2 hux huy)
    (hasLocalVerticalEnvelope_stripDiv hux_env huy_env) 0

/-- `L¹(stripVolume)` integrability of `stripInitOmegaC`. -/
theorem integrable_stripInitOmegaC {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy) :
    Integrable (stripInitOmegaC ux uy) stripVolume :=
  integrable_of_envelope (continuous_stripCurl_of_smooth2 hux huy)
    (hasLocalVerticalEnvelope_stripCurl hux_env huy_env) 0

/-- `L²(stripVolume)` membership of `stripInitOmegaC`. -/
theorem memLp_stripInitOmegaC {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy) :
    MemLp (stripInitOmegaC ux uy) 2 stripVolume :=
  memLp_of_envelope (continuous_stripCurl_of_smooth2 hux huy)
    (hasLocalVerticalEnvelope_stripCurl hux_env huy_env) 0

/-- `L¹(stripVolume)` integrability of `stripInitSumC`. -/
theorem integrable_stripInitSumC {eta ux uy : ℝ → PeriodicStrip → ℝ}
    (heta : IsStripSmooth2 eta) (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta_env : HasOrder2VerticalEnvelopes eta)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy) :
    Integrable (stripInitSumC eta ux uy) stripVolume := by
  rw [stripInitSumC_eq_add]
  exact (integrable_stripInitEtaC heta heta_env).add
    (integrable_stripInitOmegaC hux huy hux_env huy_env)

/-- `L²(stripVolume)` membership of `stripInitSumC`. -/
theorem memLp_stripInitSumC {eta ux uy : ℝ → PeriodicStrip → ℝ}
    (heta : IsStripSmooth2 eta) (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta_env : HasOrder2VerticalEnvelopes eta)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy) :
    MemLp (stripInitSumC eta ux uy) 2 stripVolume := by
  rw [stripInitSumC_eq_add]
  exact (memLp_stripInitEtaC heta heta_env).add (memLp_stripInitOmegaC hux huy hux_env huy_env)

private lemma stripFourier_init_lag_eq (f : PeriodicStrip → ℝ) (k : ℤ) (ξ : ℝ) :
    stripFourier (fun q ↦ (f q : ℂ)) k ξ =
      stripFourier (fun q ↦ (f (stripShear 0 q) : ℂ)) k ξ := by simp_rw [stripShear_zero]

/-- Fourier identification of `stripInitEtaC` for `IonLinearizedSolution` at `t = 0`. -/
theorem IonLinearizedSolution.stripFourier_stripInitEtaC {p : IonParams}
    (s : IonLinearizedSolution p) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripInitEtaC s.eta) k ξ = s.fourierLagEta 0 k ξ := by
  rw [IonLinearizedSolution.fourierLagEta_apply, stripInitEtaC_def]
  exact stripFourier_init_lag_eq ..

/-- Fourier identification of `stripInitDivC` for `IonLinearizedSolution` at `t = 0`. -/
theorem IonLinearizedSolution.stripFourier_stripInitDivC {p : IonParams}
    (s : IonLinearizedSolution p) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripInitDivC s.ux s.uy) k ξ = s.fourierLagPsi 0 k ξ := by
  rw [IonLinearizedSolution.fourierLagPsi_apply, stripInitDivC_def]
  exact stripFourier_init_lag_eq ..

/-- Fourier identification of `stripInitOmegaC` for `IonLinearizedSolution` at `t = 0`. -/
theorem IonLinearizedSolution.stripFourier_stripInitOmegaC {p : IonParams}
    (s : IonLinearizedSolution p) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripInitOmegaC s.ux s.uy) k ξ = s.fourierLagOmega 0 k ξ := by
  rw [IonLinearizedSolution.fourierLagOmega_apply, stripInitOmegaC_def]
  exact stripFourier_init_lag_eq ..

/-- Fourier identification of `stripInitSumC` for `IonLinearizedSolution` at `t = 0`. -/
theorem IonLinearizedSolution.stripFourier_stripInitSumC {p : IonParams}
    (s : IonLinearizedSolution p) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripInitSumC s.eta s.ux s.uy) k ξ =
      s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ := by
  rw [stripInitSumC_eq_add, stripFourier_add (integrable_stripInitEtaC s.eta_smooth s.eta_env)
      (integrable_stripInitOmegaC s.ux_smooth s.uy_smooth s.ux_env s.uy_env),
    s.stripFourier_stripInitEtaC, s.stripFourier_stripInitOmegaC, add_comm]

/-- Fourier identification of `stripInitEtaC` for `ElectronLinearizedSolution` at `t = 0`. -/
theorem ElectronLinearizedSolution.stripFourier_stripInitEtaC {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripInitEtaC s.eta) k ξ = s.fourierLagEta 0 k ξ := by
  rw [ElectronLinearizedSolution.fourierLagEta_apply, stripInitEtaC_def]
  exact stripFourier_init_lag_eq ..

/-- Fourier identification of `stripInitDivC` for `ElectronLinearizedSolution` at `t = 0`. -/
theorem ElectronLinearizedSolution.stripFourier_stripInitDivC {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripInitDivC s.ux s.uy) k ξ = s.fourierLagPsi 0 k ξ := by
  rw [ElectronLinearizedSolution.fourierLagPsi_apply, stripInitDivC_def]
  exact stripFourier_init_lag_eq ..

/-- Fourier identification of `stripInitOmegaC` for `ElectronLinearizedSolution` at `t = 0`. -/
theorem ElectronLinearizedSolution.stripFourier_stripInitOmegaC {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripInitOmegaC s.ux s.uy) k ξ = s.fourierLagOmega 0 k ξ := by
  rw [ElectronLinearizedSolution.fourierLagOmega_apply, stripInitOmegaC_def]
  exact stripFourier_init_lag_eq ..

/-- Fourier identification of `stripInitSumC` for `ElectronLinearizedSolution` at `t = 0`. -/
theorem ElectronLinearizedSolution.stripFourier_stripInitSumC {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripInitSumC s.eta s.ux s.uy) k ξ =
      s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ := by
  rw [stripInitSumC_eq_add, stripFourier_add (integrable_stripInitEtaC s.eta_smooth s.eta_env)
      (integrable_stripInitOmegaC s.ux_smooth s.uy_smooth s.ux_env s.uy_env),
    s.stripFourier_stripInitEtaC, s.stripFourier_stripInitOmegaC, add_comm]

private lemma stripXAvg_eq_integral_haar (f : PeriodicStrip → ℂ) (y : ℝ) :
    stripXAvg f y =
      ∫ x : AddCircle (2 * Real.pi), f (x, y)
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  rw [stripXAvg_apply, stripCircleCoeff_apply]; simp only [neg_zero, _root_.fourier_zero, one_mul]

private lemma integrable_circle_of_cont {f : PeriodicStrip → ℝ} (hf : Continuous f) (y : ℝ) :
    Integrable (fun x : AddCircle (2 * Real.pi) ↦ (f (x, y) : ℂ))
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact (Complex.continuous_ofReal.comp
    (hf.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private lemma stripXAvg_add_ofReal {f g : PeriodicStrip → ℝ}
    (hf : Continuous f) (hg : Continuous g) (y : ℝ) :
    stripXAvg (fun q ↦ (f q + g q : ℂ)) y =
      stripXAvg (fun q ↦ (f q : ℂ)) y + stripXAvg (fun q ↦ (g q : ℂ)) y := by
  rw [stripXAvg_eq_integral_haar, stripXAvg_eq_integral_haar, stripXAvg_eq_integral_haar]
  simpa [Complex.ofReal_add] using
    integral_add (integrable_circle_of_cont hf y) (integrable_circle_of_cont hg y)

private lemma stripXAvg_sub_ofReal {f g : PeriodicStrip → ℝ}
    (hf : Continuous f) (hg : Continuous g) (y : ℝ) :
    stripXAvg (fun q ↦ (f q - g q : ℂ)) y =
      stripXAvg (fun q ↦ (f q : ℂ)) y - stripXAvg (fun q ↦ (g q : ℂ)) y := by
  rw [stripXAvg_eq_integral_haar, stripXAvg_eq_integral_haar, stripXAvg_eq_integral_haar]
  simpa [Complex.ofReal_sub] using
    integral_sub (integrable_circle_of_cont hf y) (integrable_circle_of_cont hg y)

private lemma stripXAvg_stripDerivX_eq_zero_of1 {f : ℝ → PeriodicStrip → ℝ}
    (hf1 : ContDiff ℝ 1 (stripLift3 f)) (t y : ℝ) :
    stripXAvg (fun q ↦ ((stripDerivX (f t) q : ℝ) : ℂ)) y = 0 := by
  let h : AddCircle (2 * Real.pi) → ℂ := fun x ↦ (f t (x, y) : ℂ)
  have hh_eq : (fun x : ℝ ↦ h (x : AddCircle (2 * Real.pi))) =
      fun x : ℝ ↦ (stripLift3 f (t, x, y) : ℂ) := by ext x; simp [h, stripLift3_apply]
  have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ h (x : AddCircle (2 * Real.pi))) := by
    rw [hh_eq]; exact Complex.ofRealCLM.contDiff.comp
      (hf1.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
  have heq : (fun x : AddCircle (2 * Real.pi) ↦ ((stripDerivX (f t) (x, y) : ℝ) : ℂ)) =
      fun x ↦ deriv (fun s : ℝ ↦ h (x + (s : AddCircle (2 * Real.pi)))) 0 := by
    ext x; obtain ⟨x₀, rfl⟩ := Quotient.exists_rep x
    have hfun : (fun s : ℝ ↦ f t ((x₀ : AddCircle (2 * Real.pi)) +
          (s : AddCircle (2 * Real.pi)), y)) = fun s ↦ stripLift3 f (t, x₀ + s, y) := by
      ext s; simp [stripLift3_apply, QuotientAddGroup.mk_add]
    have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ stripLift3 f (t, x₀ + s, y)) 0 :=
      (hf1.comp (contDiff_const.prodMk ((contDiff_const.add contDiff_id).prodMk
        contDiff_const))).differentiable one_ne_zero 0
    have hd : HasDerivAt (fun s : ℝ ↦ h ((x₀ : AddCircle (2 * Real.pi)) +
          (s : AddCircle (2 * Real.pi))))
        ((stripDerivX (f t) ((x₀ : AddCircle (2 * Real.pi)), y) : ℝ) : ℂ) 0 := by
      dsimp only [h]; rw [stripDerivX_apply, hfun]; simpa [hfun] using hdiff.hasDerivAt.ofReal_comp
    exact hd.deriv.symm
  rw [stripXAvg_apply, heq]; exact stripCircleCoeff_deriv_zero hcd

private lemma exists_max_on_strip_strip {f : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ f p.1 p.2)) (t : ℝ) :
    ∃ C : ℝ, ∀ σ ∈ Set.Icc (t - 1) (t + 1), ∀ x : AddCircle (2 * Real.pi), f σ x ≤ C := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_Icc (a := t - 1) (b := t + 1) |>.prod
    isCompact_univ).exists_isMaxOn
    (⟨(t, 0), ⟨by linarith, by linarith⟩, Set.mem_univ _⟩) hf.continuousOn
  exact ⟨f p₀.1 p₀.2, fun σ hσ x ↦ hp₀_max (Set.mk_mem_prod hσ (Set.mem_univ x))⟩

private lemma hasDerivAt_stripXAvg {f : ℝ → PeriodicStrip → ℝ} (hf : IsStripSmooth2 f) (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ stripXAvg (fun q ↦ (f 0 q : ℂ)) y')
      (stripXAvg (fun q ↦ ((stripDerivY (f 0) q : ℝ) : ℂ)) y) y := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let μ := (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
  let F : ℝ → AddCircle (2 * Real.pi) → ℂ := fun y' x ↦ (f 0 (x, y') : ℂ)
  let F' : ℝ → AddCircle (2 * Real.pi) → ℂ := fun y' x ↦ ((stripDerivY (f 0) (x, y') : ℝ) : ℂ)
  have hf1 := hf.lift3_contDiff1; have hc0 := continuous_of_isStripSmooth2 hf 0
  have hcy := continuous_stripDerivY_of_smooth2 hf 0
  have hcF' : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ‖F' p.1 p.2‖) :=
    (Complex.continuous_ofReal.comp (hcy.comp (continuous_snd.prodMk continuous_fst))).norm
  obtain ⟨C, hC⟩ := exists_max_on_strip_strip (f := fun σ x ↦ ‖F' σ x‖) hcF' y
  have h_diff : ∀ᵐ x ∂μ, ∀ y' ∈ Set.Ioo (y - 1) (y + 1),
      HasDerivAt (fun σ ↦ F σ x) (F' y' x) y' := .of_forall fun x y' _ ↦ by
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep x
    have hfun : (fun σ : ℝ ↦ f 0 ((x₀ : AddCircle (2 * Real.pi)), σ)) =
        fun σ ↦ stripLift3 f (0, x₀, σ) := by ext σ; simp [stripLift3_apply]
    have hdiff : DifferentiableAt ℝ (fun σ : ℝ ↦ stripLift3 f (0, x₀, σ)) y' :=
      (hf1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
        one_ne_zero y'
    have hd : HasDerivAt (fun σ ↦ F σ (x₀ : AddCircle (2 * Real.pi)))
        ((deriv (fun σ : ℝ ↦ f 0 ((x₀ : AddCircle (2 * Real.pi)), σ)) y' : ℝ) : ℂ) y' := by
      dsimp only [F]; rw [hfun]; simpa [hfun] using hdiff.hasDerivAt.ofReal_comp
    simpa [F', stripDerivY_apply] using hd
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℂ) (μ := μ)
    (F := F) (F' := F') (x₀ := y) (s := Set.Ioo (y - 1) (y + 1)) (bound := fun _ ↦ C)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (.of_forall fun y' ↦ (integrable_circle_of_cont hc0 y').aestronglyMeasurable)
    (integrable_circle_of_cont hc0 y) (integrable_circle_of_cont hcy y).aestronglyMeasurable
    (.of_forall fun x y' hy' ↦ hC y' ⟨hy'.1.le, hy'.2.le⟩ x) (integrable_const C) h_diff).2
  have hlhs : (fun y' : ℝ ↦ ∫ x : AddCircle (2 * Real.pi), F y' x ∂μ) =
      fun y' : ℝ ↦ stripXAvg (fun q ↦ (f 0 q : ℂ)) y' := by
    ext y'; exact (stripXAvg_eq_integral_haar (fun q ↦ (f 0 q : ℂ)) y').symm
  have hrhs : (∫ x : AddCircle (2 * Real.pi), F' y x ∂μ) =
      stripXAvg (fun q ↦ ((stripDerivY (f 0) q : ℝ) : ℂ)) y :=
    (stripXAvg_eq_integral_haar (fun q ↦ ((stripDerivY (f 0) q : ℝ) : ℂ)) y).symm
  rwa [hlhs, hrhs] at hint

private lemma stripXAvg_eq_zero_of_stripDerivY_eq_zero {f : ℝ → PeriodicStrip → ℝ}
    (hf : IsStripSmooth2 f) (henv : HasOrder2VerticalEnvelopes f)
    (hdy : ∀ y : ℝ, stripXAvg (fun q ↦ ((stripDerivY (f 0) q : ℝ) : ℂ)) y = 0)
    (y : ℝ) : stripXAvg (fun q ↦ (f 0 q : ℂ)) y = 0 := by
  let g : ℝ → ℂ := fun y' ↦ stripXAvg (fun q ↦ (f 0 q : ℂ)) y'
  have hd : ∀ y' : ℝ, HasDerivAt g 0 y' := fun y' ↦
    (hasDerivAt_stripXAvg hf y').congr_deriv (hdy y')
  have hconst : ∀ y' : ℝ, g y' = g 0 := fun y' ↦
    is_const_of_deriv_eq_zero (fun σ ↦ (hd σ).differentiableAt) (fun σ ↦ (hd σ).deriv) y' 0
  have hint : Integrable (fun _ : ℝ ↦ g 0) volume :=
    ((integrable_of_envelope (continuous_of_isStripSmooth2 hf) henv.env0 0).stripCircleCoeff
      0).congr (.of_forall hconst)
  have hc0 : g 0 = 0 := (integrable_const_iff.mp hint).resolve_right
    (fun hvol ↦ absurd Real.volume_univ hvol.measure_univ_lt_top.ne)
  change g y = 0; rw [hconst y, hc0]

/-- Vanishing `x`-averages of `ψ = ∇ · u` and `ω = ∇^⊥ · u` at `t = 0` force vanishing
`x`-averages of both velocity components `u_x(0)` and `u_y(0)`. -/
theorem stripXAvg_ux_uy_eq_zero_of_div_curl {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (ux 0) (uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (ux 0) (uy 0) q : ℂ)) y = 0) :
    (∀ y : ℝ, stripXAvg (fun q ↦ (ux 0 q : ℂ)) y = 0) ∧
      (∀ y : ℝ, stripXAvg (fun q ↦ (uy 0 q : ℂ)) y = 0) := by
  have hdy_uy : ∀ y : ℝ, stripXAvg (fun q ↦ ((stripDerivY (uy 0) q : ℝ) : ℂ)) y = 0 := fun y ↦ by
    have hsum := stripXAvg_add_ofReal (continuous_stripDerivX_of_smooth2 hux 0)
      (continuous_stripDerivY_of_smooth2 huy 0) y
    have hdiv : (fun q ↦ (stripDiv (ux 0) (uy 0) q : ℂ)) =
        fun q ↦ (stripDerivX (ux 0) q + stripDerivY (uy 0) q : ℂ) := by ext q; simp [stripDiv_apply]
    have hpsi := havg_psi y
    rw [hdiv, hsum, stripXAvg_stripDerivX_eq_zero_of1 hux.lift3_contDiff1 0 y, zero_add] at hpsi
    exact hpsi
  have hdy_ux : ∀ y : ℝ, stripXAvg (fun q ↦ ((stripDerivY (ux 0) q : ℝ) : ℂ)) y = 0 := fun y ↦ by
    have hsub := stripXAvg_sub_ofReal (continuous_stripDerivX_of_smooth2 huy 0)
      (continuous_stripDerivY_of_smooth2 hux 0) y
    have hcurl : (fun q ↦ (stripCurl (ux 0) (uy 0) q : ℂ)) =
        fun q ↦ (stripDerivX (uy 0) q - stripDerivY (ux 0) q : ℂ) := by
      ext q; simp [stripCurl_apply]
    have hom := havg_omega y
    rw [hcurl, hsub, stripXAvg_stripDerivX_eq_zero_of1 huy.lift3_contDiff1 0 y, zero_sub,
      neg_eq_zero] at hom
    exact hom
  exact ⟨stripXAvg_eq_zero_of_stripDerivY_eq_zero hux hux_env hdy_ux,
    stripXAvg_eq_zero_of_stripDerivY_eq_zero huy huy_env hdy_uy⟩

/-- Zero-`x`-mean persistence for `IonLinearizedSolution` from initial `x`-means of
`(η_+^{in}, ψ_+^{in}, ω_+^{in})`. -/
theorem IonLinearizedSolution.zero_x_mean_of_div_curl {p : IonParams}
    (s : IonLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0) :
    (∀ t ξ, s.fourierLagEta t 0 ξ = 0 ∧ s.fourierLagOmega t 0 ξ = 0 ∧
      s.fourierLagPsi t 0 ξ = 0) ∧
    (∀ t, IsStripZeroXMean (s.etaLp t) ∧ IsStripZeroXMean (s.uxLp t) ∧
      IsStripZeroXMean (s.uyLp t) ∧ IsStripZeroXMean (s.phiLp t)) :=
  let ⟨hx, hy⟩ := stripXAvg_ux_uy_eq_zero_of_div_curl s.ux_smooth s.uy_smooth
    s.ux_env s.uy_env havg_psi havg_omega
  s.zero_x_mean_modes havg_eta hx hy

/-- Zero-`x`-mean persistence for `ElectronLinearizedSolution` from initial `x`-means of
`(η_-^{in}, ψ_-^{in}, ω_-^{in})`. -/
theorem ElectronLinearizedSolution.zero_x_mean_of_div_curl {p : ElectronParams}
    (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0) :
    (∀ t ξ, s.fourierLagEta t 0 ξ = 0 ∧ s.fourierLagOmega t 0 ξ = 0 ∧
      s.fourierLagPsi t 0 ξ = 0) ∧
    (∀ t, IsStripZeroXMean (s.etaLp t) ∧ IsStripZeroXMean (s.uxLp t) ∧
      IsStripZeroXMean (s.uyLp t) ∧ IsStripZeroXMean (s.phiLp t)) :=
  let ⟨hx, hy⟩ := stripXAvg_ux_uy_eq_zero_of_div_curl s.ux_smooth s.uy_smooth
    s.ux_env s.uy_env havg_psi havg_omega
  s.zero_x_mean_modes havg_eta hx hy

private lemma continuous_stripDerivX_lift3 {f : ℝ → PeriodicStrip → ℝ}
    (hf1 : ContDiff ℝ 1 (stripLift3 f)) (y : ℝ) :
    Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ stripDerivX (f p.1) (p.2, y)) := by
  have hq : Topology.IsQuotientMap (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (2 * Real.pi)))) :=
    (IsOpenMap.id.prodMap (QuotientAddGroup.isOpenMap_coe
      (N := AddSubgroup.zmultiples (2 * Real.pi)))).isQuotientMap
      (continuous_id.prodMap (AddCircle.continuous_mk' _))
      (fun ⟨τ, x⟩ ↦ ⟨(τ, Quotient.out x), by simp⟩)
  rw [hq.continuous_iff]
  have hfn : (fun p : ℝ × AddCircle (2 * Real.pi) ↦ stripDerivX (f p.1) (p.2, y)) ∘
      (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (2 * Real.pi)))) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (stripLift3 f) (p.1, p.2, y) eX := by
    ext ⟨τ, x⟩; exact stripDerivX_lift3_of1 hf1 τ x y
  rw [hfn]; exact ((hf1.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const).continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

private lemma hasDerivAt_stripLift3_t {f : ℝ → PeriodicStrip → ℝ}
    (hf1 : ContDiff ℝ 1 (stripLift3 f)) (σ x₀ y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f s ((x₀ : AddCircle (2 * Real.pi)), y))
      (fderiv ℝ (stripLift3 f) (σ, x₀, y) eT) σ := by
  have hfun : (fun s : ℝ ↦ f s ((x₀ : AddCircle (2 * Real.pi)), y)) =
      fun s ↦ stripLift3 f (s, x₀, y) := by ext s; simp [stripLift3_apply]
  have hline : HasDerivAt (fun s : ℝ ↦ (s, (x₀, y))) eT σ :=
    ((hasDerivAt_id σ).hasFDerivAt.prodMk
      (hasDerivAt_const σ (x₀, y)).hasFDerivAt).hasDerivAt.congr_deriv
      (by ext <;> simp [eT_def])
  rw [hfun]; exact ((hf1.contDiffAt (x := (σ, x₀, y))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt σ hline

private lemma stripXAvg_eta_add_omega_eq_shared {eta ux uy phi : ℝ → PeriodicStrip → ℝ}
    {cEta cPhi : ℝ} (heta : IsStripSmooth2 eta) (hux : IsStripSmooth2 ux)
    (huy : IsStripSmooth2 uy) (hphi : IsStripSmooth2 phi)
    (heq_eta : ∀ t q,
      stripDerivT eta t q + q.2 * stripDerivX (eta t) q + stripDiv (ux t) (uy t) q = 0)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (t y : ℝ) :
    stripXAvg (fun q ↦ (eta t q + stripCurl (ux t) (uy t) q : ℂ)) y =
      stripXAvg (fun q ↦ (eta 0 q + stripCurl (ux 0) (uy 0) q : ℂ)) y := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let μ := (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
  let ω : ℝ → PeriodicStrip → ℝ := fun τ q ↦ stripCurl (ux τ) (uy τ) q
  have hω_lift3 : stripLift3 ω = fun z : ℝ × ℝ × ℝ ↦
      fderiv ℝ (stripLift3 uy) z eX - fderiv ℝ (stripLift3 ux) z eY := by
    ext ⟨τ, x, y'⟩; simp only [ω, stripLift3_apply, stripCurl_apply]
    rw [stripDerivX_lift3 huy, stripDerivY_lift3 hux]
  have hω1 : ContDiff ℝ 1 (stripLift3 ω) := by
    rw [hω_lift3]; exact (contDiff1_lift3_deriv huy eX).sub (contDiff1_lift3_deriv hux eY)
  have hη1 := heta.lift3_contDiff1
  let F : ℝ → AddCircle (2 * Real.pi) → ℂ := fun τ x ↦ (eta τ (x, y) + ω τ (x, y) : ℂ)
  let F' : ℝ → AddCircle (2 * Real.pi) → ℂ := fun τ x ↦
    (-(y * stripDerivX (eta τ) (x, y) + y * stripDerivX (ω τ) (x, y)) : ℂ)
  have hcη := continuous_of_isStripSmooth2 heta
  have hcω : ∀ τ, Continuous (ω τ) := continuous_stripCurl_of_smooth2 hux huy
  have hcη_x := continuous_stripDerivX_lift3 hη1 y; have hcω_x := continuous_stripDerivX_lift3 hω1 y
  have hc_F' : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ F' p.1 p.2) := by
    have hc_sum : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        -(y * stripDerivX (eta p.1) (p.2, y) + y * stripDerivX (ω p.1) (p.2, y))) :=
      ((continuous_const.mul hcη_x).add (continuous_const.mul hcω_x)).neg
    simpa [F', Function.comp_def] using Complex.continuous_ofReal.comp hc_sum
  have hderiv_τ : ∀ τ : ℝ, HasDerivAt
      (fun σ : ℝ ↦ stripXAvg (fun q ↦ (eta σ q + ω σ q : ℂ)) y) 0 τ := fun τ ↦ by
    obtain ⟨C, hC⟩ := exists_max_on_strip_strip (f := fun σ x ↦ ‖F' σ x‖) hc_F'.norm τ
    have hcF : ∀ σ, Continuous (F σ) := fun σ ↦ by
      have hc0 : Continuous (fun x : AddCircle (2 * Real.pi) ↦ eta σ (x, y) + ω σ (x, y)) :=
        ((hcη σ).comp (continuous_id.prodMk continuous_const)).add
          ((hcω σ).comp (continuous_id.prodMk continuous_const))
      simpa [F, Function.comp_def] using Complex.continuous_ofReal.comp hc0
    have h_diff : ∀ᵐ x ∂μ, ∀ σ ∈ Set.Ioo (τ - 1) (τ + 1),
        HasDerivAt (fun s ↦ F s x) (F' σ x) σ := .of_forall fun x σ _ ↦ by
      obtain ⟨x₀, rfl⟩ := Quotient.exists_rep x
      have hη_fix : HasDerivAt (fun s : ℝ ↦ eta s ((x₀ : AddCircle (2 * Real.pi)), y))
          (stripDerivT eta σ ((x₀ : AddCircle (2 * Real.pi)), y)) σ := by
        rw [stripDerivT_lift3 heta σ x₀ y]; exact hasDerivAt_stripLift3_t hη1 σ x₀ y
      have hω_fix : HasDerivAt (fun s : ℝ ↦ ω s ((x₀ : AddCircle (2 * Real.pi)), y))
          (-y * stripDerivX (ω σ) ((x₀ : AddCircle (2 * Real.pi)), y) +
            stripDiv (ux σ) (uy σ) ((x₀ : AddCircle (2 * Real.pi)), y)) σ := by
        have hlag_pt : HasDerivAt (fun s : ℝ ↦ ω s (stripShear s
              (((x₀ - σ * y : ℝ) : AddCircle (2 * Real.pi)), y)))
            (stripDiv (ux σ) (uy σ) ((x₀ : AddCircle (2 * Real.pi)), y)) σ := by
          have hsh_eq : stripShear σ (((x₀ - σ * y : ℝ) : AddCircle (2 * Real.pi)), y) =
              ((x₀ : AddCircle (2 * Real.pi)), y) := by
            rw [stripShear_apply, ← QuotientAddGroup.mk_add]; simp only [sub_add_cancel]
          simpa only [ω, hsh_eq] using hasDerivAt_lagOmega_of_pde hux huy heta hphi
            heq_ux heq_uy σ (((x₀ - σ * y : ℝ) : AddCircle (2 * Real.pi)), y)
        have hchain2 : HasDerivAt (fun s : ℝ ↦ ω s (stripShear s
              (((x₀ - σ * y : ℝ) : AddCircle (2 * Real.pi)), y)))
            (fderiv ℝ (stripLift3 ω) (σ, x₀, y) eT +
              y * fderiv ℝ (stripLift3 ω) (σ, x₀, y) eX) σ := by
          have hfun' : (fun s : ℝ ↦ ω s (stripShear s
                (((x₀ - σ * y : ℝ) : AddCircle (2 * Real.pi)), y))) =
              fun s ↦ stripLift3 ω (s, (x₀ - σ * y) + s * y, y) := by
            ext s; simp [stripLift3_apply, stripShear_apply, QuotientAddGroup.mk_add]
          have hγ : HasDerivAt (fun s : ℝ ↦ (s, ((x₀ - σ * y) + s * y, y))) (1, (y, 0)) σ :=
            ((hasDerivAt_id σ).hasFDerivAt.prodMk
              ((((hasDerivAt_id σ).mul_const y).const_add (x₀ - σ * y)).hasFDerivAt.prodMk
              (hasDerivAt_const σ y).hasFDerivAt)).hasDerivAt.congr_deriv
              (by ext <;> simp [mul_one])
          have hc := ((hω1.contDiffAt (x := (σ, ((x₀ - σ * y) + σ * y, y)))).differentiableAt
            one_ne_zero).hasFDerivAt.comp_hasDerivAt σ hγ
          rw [hfun']; refine hc.congr_deriv ?_
          have hvec : (1, (y, (0 : ℝ))) = eT + y • eX := by ext <;> simp [eT_def, eX_def]
          rw [show (x₀ - σ * y) + σ * y = x₀ by ring, hvec, map_add, map_smul, smul_eq_mul]
        have hder : fderiv ℝ (stripLift3 ω) (σ, x₀, y) eT =
            -y * stripDerivX (ω σ) ((x₀ : AddCircle (2 * Real.pi)), y) +
              stripDiv (ux σ) (uy σ) ((x₀ : AddCircle (2 * Real.pi)), y) := by
          have heq_d := hlag_pt.unique hchain2; rw [stripDerivX_lift3_of1 hω1 σ x₀ y]; linarith
        rw [← hder]; exact hasDerivAt_stripLift3_t hω1 σ x₀ y
      have heq_η : stripDerivT eta σ ((x₀ : AddCircle (2 * Real.pi)), y) =
          -y * stripDerivX (eta σ) ((x₀ : AddCircle (2 * Real.pi)), y) -
            stripDiv (ux σ) (uy σ) ((x₀ : AddCircle (2 * Real.pi)), y) := by
        have h := heq_eta σ ((x₀ : AddCircle (2 * Real.pi)), y); linarith
      have htot : HasDerivAt (fun s ↦ F s ((x₀ : AddCircle (2 * Real.pi))))
          (((stripDerivT eta σ ((x₀ : AddCircle (2 * Real.pi)), y) +
            (-y * stripDerivX (ω σ) ((x₀ : AddCircle (2 * Real.pi)), y) +
              stripDiv (ux σ) (uy σ) ((x₀ : AddCircle (2 * Real.pi)), y))) : ℝ) : ℂ) σ := by
        simpa [F, Complex.ofReal_add] using (hη_fix.add hω_fix).ofReal_comp
      refine htot.congr_deriv ?_; dsimp only [F', ω]; rw [heq_η]; push_cast; ring
    have hint_d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℂ) (μ := μ)
      (F := F) (F' := F') (x₀ := τ) (s := Set.Ioo (τ - 1) (τ + 1)) (bound := fun _ ↦ C)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (.of_forall fun σ ↦ (hcF σ).aestronglyMeasurable)
      ((hcF τ).integrable_of_hasCompactSupport (.of_compactSpace _))
      (hc_F'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (.of_forall fun x σ hσ ↦ hC σ ⟨hσ.1.le, hσ.2.le⟩ x) (integrable_const C) h_diff).2
    have hrhs : (∫ x : AddCircle (2 * Real.pi), F' τ x ∂μ) = 0 := by
      have hsplit : (fun x : AddCircle (2 * Real.pi) ↦ F' τ x) =
          fun x ↦ (-y : ℂ) * ((stripDerivX (eta τ) (x, y) : ℝ) : ℂ) +
            (-y : ℂ) * ((stripDerivX (ω τ) (x, y) : ℝ) : ℂ) := by
        ext x; dsimp only [F']; ring
      have hc_mul : ∀ {g : ℝ → PeriodicStrip → ℝ}, Continuous (fun p : ℝ × AddCircle (2 * Real.pi)
          ↦ stripDerivX (g p.1) (p.2, y)) → Integrable (fun x : AddCircle (2 * Real.pi) ↦
          (-y : ℂ) * ((stripDerivX (g τ) (x, y) : ℝ) : ℂ)) μ := fun hcg ↦
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (hcg.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [hsplit, integral_add (hc_mul hcη_x) (hc_mul hcω_x), integral_const_mul,
        integral_const_mul,
        ← stripXAvg_eq_integral_haar (fun q ↦ ((stripDerivX (eta τ) q : ℝ) : ℂ)) y,
        ← stripXAvg_eq_integral_haar (fun q ↦ ((stripDerivX (ω τ) q : ℝ) : ℂ)) y,
        stripXAvg_stripDerivX_eq_zero_of1 hη1 τ y, stripXAvg_stripDerivX_eq_zero_of1 hω1 τ y,
        mul_zero, add_zero]
    have hlhs : (fun σ : ℝ ↦ ∫ x : AddCircle (2 * Real.pi), F σ x ∂μ) =
        fun σ : ℝ ↦ stripXAvg (fun q ↦ (eta σ q + ω σ q : ℂ)) y := by
      ext σ; exact (stripXAvg_eq_integral_haar (fun q ↦ (eta σ q + ω σ q : ℂ)) y).symm
    rwa [hlhs, hrhs] at hint_d
  exact is_const_of_deriv_eq_zero (fun σ ↦ (hderiv_τ σ).differentiableAt)
    (fun σ ↦ (hderiv_τ σ).deriv) t 0

private lemma electron_eq_ux_uy {p : ElectronParams} (s : ElectronLinearizedSolution p) :
    (∀ τ q, stripDerivT s.ux τ q + q.2 * stripDerivX (s.ux τ) q + s.uy τ q +
      (1 / p.m_neg) * stripDerivX (s.eta τ) q = -(-(p.e / p.m_neg)) * stripDerivX (s.phi τ) q) ∧
    (∀ τ q, stripDerivT s.uy τ q + q.2 * stripDerivX (s.uy τ) q +
      (1 / p.m_neg) * stripDerivY (s.eta τ) q = -(-(p.e / p.m_neg)) * stripDerivY (s.phi τ) q) :=
  ⟨fun τ q ↦ by simpa only [neg_neg] using s.eq_ux τ q,
   fun τ q ↦ by simpa only [neg_neg] using s.eq_uy τ q⟩

/-- Physical `x`-average conservation `(η_+ + ω_+)_a(t, y) = (η_+^{in} + ω_+^{in})_a(y)`
(`\eqref{eq:ain}`) for `IonLinearizedSolution`. -/
theorem IonLinearizedSolution.stripXAvg_eta_add_omega_eq {p : IonParams}
    (s : IonLinearizedSolution p) (t y : ℝ) :
    stripXAvg (fun q ↦ (s.eta t q + stripCurl (s.ux t) (s.uy t) q : ℂ)) y =
      stripXAvg (fun q ↦ (s.eta 0 q + stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y :=
  stripXAvg_eta_add_omega_eq_shared s.eta_smooth s.ux_smooth s.uy_smooth s.phi_smooth
    s.eq_eta s.eq_ux s.eq_uy t y

/-- Physical `x`-average conservation `(η_- + ω_-)_a(t, y) = (η_-^{in} + ω_-^{in})_a(y)`
(`\eqref{eepeq:ain}`) for `ElectronLinearizedSolution`. -/
theorem ElectronLinearizedSolution.stripXAvg_eta_add_omega_eq {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (t y : ℝ) :
    stripXAvg (fun q ↦ (s.eta t q + stripCurl (s.ux t) (s.uy t) q : ℂ)) y =
      stripXAvg (fun q ↦ (s.eta 0 q + stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y :=
  stripXAvg_eta_add_omega_eq_shared s.eta_smooth s.ux_smooth s.uy_smooth s.phi_smooth
    s.eq_eta (electron_eq_ux_uy s).1 (electron_eq_ux_uy s).2 t y

private lemma solve_ion_phi_of_den_pos {e T_neg α : ℝ} {φ η : ℂ}
    (hden_pos : 0 < α + 4 * Real.pi * e ^ 2 / T_neg)
    (hφ : ((α + 4 * Real.pi * e ^ 2 / T_neg : ℝ) : ℂ) * φ = ((4 * Real.pi * e : ℝ) : ℂ) * η) :
    φ = ((4 * Real.pi * e / (α + 4 * Real.pi * e ^ 2 / T_neg) : ℝ) : ℂ) * η := by
  have hden_ne : ((α + 4 * Real.pi * e ^ 2 / T_neg : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  apply eq_of_sub_eq_zero
  have hm0 : ((α + 4 * Real.pi * e ^ 2 / T_neg : ℝ) : ℂ) *
      (φ - ((4 * Real.pi * e / (α + 4 * Real.pi * e ^ 2 / T_neg) : ℝ) : ℂ) * η) = 0 := by
    rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hden_pos.ne']
    linear_combination hφ
  exact (mul_eq_zero.mp hm0).resolve_left hden_ne

private lemma fourierLagEta_zero_secondDeriv_shared
    {eta ux uy phi : ℝ → PeriodicStrip → ℝ} {cEta cPhi C0 : ℝ}
    (heta : IsStripSmooth2 eta) (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (hphi : IsStripSmooth2 phi) (heta_env : HasOrder2VerticalEnvelopes eta)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (hphi_env : HasOrder2VerticalEnvelopes phi)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (t ξ : ℝ) (fEta fPsi : ℝ → ℤ → ℝ → ℂ)
    (hfPsi : ∀ τ, fPsi τ 0 ξ =
      stripFourier (fun q ↦ (stripDiv (ux τ) (uy τ) (stripShear τ q) : ℂ)) 0 ξ)
    (hdEta : ∀ τ, HasDerivAt (fun σ ↦ fEta σ 0 ξ) (-fPsi τ 0 ξ) τ)
    (hrhs : (((cEta * ξ ^ 2 : ℝ) : ℂ) * stripFourier (fun q ↦ (eta t (stripShear t q) : ℂ)) 0 ξ +
      ((cPhi * ξ ^ 2 : ℝ) : ℂ) * stripFourier (fun q ↦ (phi t (stripShear t q) : ℂ)) 0 ξ) =
      (C0 : ℂ) * fEta t 0 ξ) :
    HasDerivAt (fun τ ↦ deriv (fun σ ↦ fEta σ 0 ξ) τ) (-((C0 : ℂ) * fEta t 0 ξ)) t := by
  have hderiv_fun : (fun τ ↦ deriv (fun σ ↦ fEta σ 0 ξ) τ) = fun τ ↦ -fPsi τ 0 ξ := by
    ext τ; exact (hdEta τ).deriv
  have hpsi_eq : (fun τ ↦ stripFourier (fun q ↦ (stripDiv (ux τ) (uy τ)
      (stripShear τ q) : ℂ)) 0 ξ) = fun τ ↦ fPsi τ 0 ξ := by ext τ; exact (hfPsi τ).symm
  have hpsi_raw := fourierLagPsi_hasDerivAt_rhs_shared hux huy heta hphi hux_env huy_env heta_env
    hphi_env heq_ux heq_uy t 0 ξ
  rw [hpsi_eq] at hpsi_raw; rw [hderiv_fun]
  refine (HasDerivAt.congr_deriv hpsi_raw ?_).neg
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, stripAlpha_apply, sub_zero]
  push_cast at hrhs ⊢; linear_combination hrhs

/-- `k = 0` acoustic-wave second-order ODE `\eqref{eq:ptt}` in Fourier space for
`IonLinearizedSolution`. -/
theorem IonLinearizedSolution.fourierLagEta_zero_secondDeriv {p : IonParams}
    (s : IonLinearizedSolution p) (t ξ : ℝ) :
    HasDerivAt (fun τ ↦ deriv (fun σ ↦ s.fourierLagEta σ 0 ξ) τ)
      (-((((p.T_pos / p.m_pos) * ξ ^ 2 +
        (4 * Real.pi * p.e ^ 2 / p.m_pos) * ξ ^ 2 /
          (ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg) : ℝ) : ℂ) *
        s.fourierLagEta t 0 ξ)) t := by
  refine fourierLagEta_zero_secondDeriv_shared s.eta_smooth s.ux_smooth s.uy_smooth s.phi_smooth
    s.eta_env s.ux_env s.uy_env s.phi_env s.eq_ux s.eq_uy t ξ s.fourierLagEta s.fourierLagPsi
    (fun τ ↦ s.fourierLagPsi_apply τ 0 ξ) (fun τ ↦ s.fourierLagEta_hasDerivAt τ 0 ξ) ?_
  have hφ := s.fourierLagPhi_eq t 0 ξ
  have hα0 : stripAlpha t 0 ξ = ξ ^ 2 := by simp [stripAlpha_apply]
  rw [hα0] at hφ
  rcases eq_or_ne p.e 0 with he | he
  · rw [← IonLinearizedSolution.fourierLagEta_apply s t 0 ξ]; simp [he]
  · have hTn := p.hT_neg; have hpi := Real.pi_pos; have he2 : 0 < p.e ^ 2 := sq_pos_of_ne_zero he
    have hden_pos : 0 < ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg := by positivity
    have hden_ne : ((ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.T_neg : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hden_pos.ne'
    have hφ_sol := solve_ion_phi_of_den_pos hden_pos hφ
    rw [← IonLinearizedSolution.fourierLagEta_apply s t 0 ξ,
      ← IonLinearizedSolution.fourierLagPhi_apply s t 0 ξ, hφ_sol]
    push_cast; field_simp [hden_ne]

/-- `k = 0` Klein–Gordon second-order ODE `\eqref{eepeq:ptt}` in Fourier space for
`ElectronLinearizedSolution`. -/
theorem ElectronLinearizedSolution.fourierLagEta_zero_secondDeriv {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (t ξ : ℝ) :
    HasDerivAt (fun τ ↦ deriv (fun σ ↦ s.fourierLagEta σ 0 ξ) τ)
      (-((((1 / p.m_neg) * ξ ^ 2 + 4 * Real.pi * p.e ^ 2 / p.m_neg : ℝ) : ℂ) *
        s.fourierLagEta t 0 ξ)) t := by
  refine fourierLagEta_zero_secondDeriv_shared s.eta_smooth s.ux_smooth s.uy_smooth s.phi_smooth
    s.eta_env s.ux_env s.uy_env s.phi_env (electron_eq_ux_uy s).1 (electron_eq_ux_uy s).2 t ξ
    s.fourierLagEta s.fourierLagPsi (fun τ ↦ s.fourierLagPsi_apply τ 0 ξ)
    (fun τ ↦ s.fourierLagEta_hasDerivAt τ 0 ξ) ?_
  have hφ := s.fourierLagPhi_eq t 0 ξ
  have hα0 : stripAlpha t 0 ξ = ξ ^ 2 := by simp [stripAlpha_apply]
  rw [hα0] at hφ
  have hmul := congrArg (fun z : ℂ ↦ ((p.e / p.m_neg : ℝ) : ℂ) * z) hφ
  rw [← ElectronLinearizedSolution.fourierLagEta_apply s t 0 ξ,
    ← ElectronLinearizedSolution.fourierLagPhi_apply s t 0 ξ]
  push_cast at hmul ⊢; linear_combination hmul

end ZeroMeanInitialData

/-! ### Sheared Continuity and Plancherel Electric-Potential Formulas -/

section PotentialPlancherel

private lemma continuous_stripFourier_lag {f : ℝ → PeriodicStrip → ℝ}
    (hc : ∀ τ, Continuous (f τ)) (henv : HasLocalVerticalEnvelope f) (t : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ stripFourier (fun q ↦ (f t (stripShear t q) : ℂ)) k ξ) :=
  continuous_stripFourier_snd (integrable_stripShearPullback t (integrable_of_envelope hc henv t)) k

/-- Continuity of `ξ ↦ s.fourierLagEta t k ξ` for `IonLinearizedSolution`. -/
theorem IonLinearizedSolution.continuous_fourierLagEta {p : IonParams}
    (s : IonLinearizedSolution p) (t : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ s.fourierLagEta t k ξ) := by
  simp_rw [IonLinearizedSolution.fourierLagEta_apply]
  exact continuous_stripFourier_lag (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t k

/-- Continuity of `ξ ↦ s.fourierLagOmega t k ξ` for `IonLinearizedSolution`. -/
theorem IonLinearizedSolution.continuous_fourierLagOmega {p : IonParams}
    (s : IonLinearizedSolution p) (t : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ s.fourierLagOmega t k ξ) := by
  simp_rw [IonLinearizedSolution.fourierLagOmega_apply]
  exact continuous_stripFourier_lag (continuous_stripCurl_of_smooth2 s.ux_smooth s.uy_smooth)
    (hasLocalVerticalEnvelope_stripCurl s.ux_env s.uy_env) t k

/-- Continuity of `ξ ↦ s.fourierLagPsi t k ξ` for `IonLinearizedSolution`. -/
theorem IonLinearizedSolution.continuous_fourierLagPsi {p : IonParams}
    (s : IonLinearizedSolution p) (t : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ s.fourierLagPsi t k ξ) := by
  simp_rw [IonLinearizedSolution.fourierLagPsi_apply]
  exact continuous_stripFourier_lag (continuous_stripDiv_of_smooth2 s.ux_smooth s.uy_smooth)
    (hasLocalVerticalEnvelope_stripDiv s.ux_env s.uy_env) t k

/-- Continuity of `ξ ↦ s.fourierLagEta t k ξ` for `ElectronLinearizedSolution`. -/
theorem ElectronLinearizedSolution.continuous_fourierLagEta {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (t : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ s.fourierLagEta t k ξ) := by
  simp_rw [ElectronLinearizedSolution.fourierLagEta_apply]
  exact continuous_stripFourier_lag (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t k

/-- Continuity of `ξ ↦ s.fourierLagOmega t k ξ` for `ElectronLinearizedSolution`. -/
theorem ElectronLinearizedSolution.continuous_fourierLagOmega {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (t : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ s.fourierLagOmega t k ξ) := by
  simp_rw [ElectronLinearizedSolution.fourierLagOmega_apply]
  exact continuous_stripFourier_lag (continuous_stripCurl_of_smooth2 s.ux_smooth s.uy_smooth)
    (hasLocalVerticalEnvelope_stripCurl s.ux_env s.uy_env) t k

/-- Continuity of `ξ ↦ s.fourierLagPsi t k ξ` for `ElectronLinearizedSolution`. -/
theorem ElectronLinearizedSolution.continuous_fourierLagPsi {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (t : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ s.fourierLagPsi t k ξ) := by
  simp_rw [ElectronLinearizedSolution.fourierLagPsi_apply]
  exact continuous_stripFourier_lag (continuous_stripDiv_of_smooth2 s.ux_smooth s.uy_smooth)
    (hasLocalVerticalEnvelope_stripDiv s.ux_env s.uy_env) t k

private lemma normSq_phi_eq_tsum_lag_zero {phi : ℝ → PeriodicStrip → ℝ}
    (hphi : IsStripSmooth2 phi) (hphi_env : HasOrder2VerticalEnvelopes phi) (t : ℝ)
    (hzero : IsStripZeroXMean
      ((memLp_of_envelope (continuous_of_isStripSmooth2 hphi) hphi_env.env0 t).toLp
        (fun q ↦ (phi t q : ℂ)))) :
    ‖(memLp_of_envelope (continuous_of_isStripSmooth2 hphi) hphi_env.env0 t).toLp
        (fun q ↦ (phi t q : ℂ))‖ ^ 2 =
      ∑' k : ℤ, ∫ ξ : ℝ, if k = 0 then 0 else
        ‖stripFourier (fun q ↦ (phi t (stripShear t q) : ℂ)) k ξ‖ ^ 2 := by
  have h1 := integrable_of_envelope (continuous_of_isStripSmooth2 hphi) hphi_env.env0 t
  have h2 := memLp_of_envelope (continuous_of_isStripSmooth2 hphi) hphi_env.env0 t
  set u := h2.toLp (fun q ↦ (phi t q : ℂ))
  have h_norm : ‖u‖ ^ 2 =
      ∫ q : PeriodicStripFreq, (1 : ℝ) * ‖stripPlancherelEquiv u q‖ ^ 2 ∂stripFreqMeasure := by
    rw [← norm_stripPlancherelEquiv u, (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
      L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae (.of_forall fun q ↦ by dsimp only; rw [one_mul, inner_self_eq_norm_sq])
  have hint : Integrable (fun q : PeriodicStripFreq ↦
      (1 : ℝ) * ‖stripPlancherelEquiv u q‖ ^ 2) stripFreqMeasure := by
    simpa using (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [h_norm, shifted_plancherel_tsum_integral h1 h2 (fun _ ↦ (1 : ℝ)) hint t]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp only [ite_true, integral_zero]; rw [isStripZeroXMean_def] at hzero
    have hae0 : (fun ξ : ℝ ↦ (1 : ℝ) * ‖stripFourier (stripShearPullback t
        (fun q ↦ (phi t q : ℂ))) 0 ξ‖ ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [hzero,
        ae_stripFreqMeasure_iff.mp (h1.coeFn_stripPlancherelEquiv_toLp h2) 0] with ξ hξ1 hξ2
      have hpb : stripFourier (stripShearPullback t (fun q ↦ (phi t q : ℂ))) 0 ξ =
          stripFourier (fun q ↦ (phi t q : ℂ)) 0 ξ := by
        simpa [stripShearPullback_apply] using stripFourier_stripShearPullback h1 t 0 ξ
      rw [Pi.zero_apply, hpb, ← hξ2, hξ1, norm_zero, sq, mul_zero, mul_zero]
    rw [integral_congr_ae hae0]; simp
  · simp only [hk, ite_false]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [one_mul, stripShearPullback_def])

/-- Exact sheared Plancherel norm-squared formula for the ion electric potential `s.phiLp t`. -/
theorem IonLinearizedSolution.phiLp_normSq_eq {p : IonParams} (s : IonLinearizedSolution p)
    (t : ℝ) (hzero : IsStripZeroXMean (s.phiLp t)) :
    ‖s.phiLp t‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
      if k = 0 then 0 else
        (4 * Real.pi * p.e / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) ^ 2 *
          ‖s.fourierLagEta t k ξ‖ ^ 2 := by
  rw [IonLinearizedSolution.phiLp_def] at hzero ⊢
  rw [normSq_phi_eq_tsum_lag_zero s.phi_smooth s.phi_env t hzero]; refine tsum_congr fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false]; refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    have hα := stripAlpha_pos t hk ξ; have hTn := p.hT_neg; have hpi := Real.pi_pos.le
    have hφ_sol := solve_ion_phi_of_den_pos (by positivity) (s.fourierLagPhi_eq t k ξ)
    rw [← IonLinearizedSolution.fourierLagPhi_apply s t k ξ, hφ_sol, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact sheared Plancherel norm-squared formula for the electron electric potential
`s.phiLp t`. -/
theorem ElectronLinearizedSolution.phiLp_normSq_eq {p : ElectronParams}
    (s : ElectronLinearizedSolution p) (t : ℝ) (hzero : IsStripZeroXMean (s.phiLp t)) :
    ‖s.phiLp t‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ,
      if k = 0 then 0 else
        (4 * Real.pi * p.e / stripAlpha t k ξ) ^ 2 * ‖s.fourierLagEta t k ξ‖ ^ 2 := by
  rw [ElectronLinearizedSolution.phiLp_def] at hzero ⊢
  rw [normSq_phi_eq_tsum_lag_zero s.phi_smooth s.phi_env t hzero]; refine tsum_congr fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false]; refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    have hα_ne : (stripAlpha t k ξ : ℂ) ≠ 0 := by exact_mod_cast (stripAlpha_pos t hk ξ).ne'
    have hφ_sol : s.fourierLagPhi t k ξ =
        -((4 * Real.pi * p.e / stripAlpha t k ξ : ℝ) : ℂ) * s.fourierLagEta t k ξ := by
      have hm0 := congrArg (fun z : ℂ ↦ (-(stripAlpha t k ξ : ℂ))⁻¹ * z) (s.fourierLagPhi_eq t k ξ)
      rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hα_ne), one_mul] at hm0
      rw [hm0]; push_cast; ring
    rw [← ElectronLinearizedSolution.fourierLagPhi_apply s t k ξ, hφ_sol, norm_mul, mul_pow,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end PotentialPlancherel

/-! ### Pointwise Sheared Symbol Inequalities and `ℤ × ℝ` Comparison -/

section SymbolBoundsAndComparison

private lemma one_le_sq_of_ne_zero {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  nlinarith [sq_abs (k : ℝ)]

private lemma stripBracket_int_le_sqrt_two_mul_abs {k : ℤ} (hk : k ≠ 0) :
    stripBracket (k : ℝ) ≤ Real.sqrt 2 * |(k : ℝ)| := by
  rw [← sq_le_sq₀ (stripBracket_pos _).le (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
    stripBracket_sq, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; linarith [one_le_sq_of_ne_zero hk]

private lemma stripBracket_mul_abs_le_sqrt_alpha {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) :
    stripBracket t * |(k : ℝ)| ≤ Real.sqrt 2 * Real.sqrt (stripAlpha t k ξ) * stripBracket ξ := by
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hα_div : stripBracket (ξ / (k : ℝ) - t) = Real.sqrt (stripAlpha t k ξ) / |(k : ℝ)| := by
    rw [stripBracket_apply, stripAlpha_apply, show 1 + (ξ / (k : ℝ) - t) ^ 2 =
        ((k : ℝ) ^ 2 + (ξ - (k : ℝ) * t) ^ 2) / (k : ℝ) ^ 2 by field_simp [hk_ne],
      Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  have hξ_div : stripBracket (ξ / (k : ℝ)) ≤ stripBracket ξ := by
    rw [stripBracket_apply, stripBracket_apply]; refine Real.sqrt_le_sqrt ?_
    rw [div_pow]; linarith [div_le_self (sq_nonneg ξ) (one_le_sq_of_ne_zero hk)]
  have hstep : stripBracket t ≤
      Real.sqrt 2 * (Real.sqrt (stripAlpha t k ξ) / |(k : ℝ)|) * stripBracket ξ := by
    calc stripBracket t ≤ Real.sqrt 2 * stripBracket (ξ / (k : ℝ) - t) *
          stripBracket (ξ / (k : ℝ)) := stripBracket_le_sqrt_two_mul hk t ξ
      _ ≤ Real.sqrt 2 * (Real.sqrt (stripAlpha t k ξ) / |(k : ℝ)|) * stripBracket ξ := by
          rw [hα_div]; gcongr
  have hpos : 0 < |(k : ℝ)| := abs_pos.mpr hk_ne
  calc stripBracket t * |(k : ℝ)|
      ≤ (Real.sqrt 2 * (Real.sqrt (stripAlpha t k ξ) / |(k : ℝ)|) * stripBracket ξ) *
          |(k : ℝ)| := mul_le_mul_of_nonneg_right hstep hpos.le
    _ = Real.sqrt 2 * Real.sqrt (stripAlpha t k ξ) * stripBracket ξ := by field_simp [hpos.ne']

/-- Uniform lower bound `1 ≤ stripAlpha t k ξ` for `k ≠ 0`. -/
theorem one_le_stripAlpha {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) : 1 ≤ stripAlpha t k ξ :=
  stripAlpha_ge_one t hk ξ

/-- Inverse square-root bound `(stripAlpha t k ξ)^{-1/2} ≤ 2 ⟨ξ⟩ / (⟨t⟩ ⟨k⟩)` for `k ≠ 0`. -/
theorem inv_sqrt_stripAlpha_le {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) :
    (Real.sqrt (stripAlpha t k ξ))⁻¹ ≤
      2 * stripBracket ξ / (stripBracket t * stripBracket (k : ℝ)) := by
  have hsq := Real.sqrt_pos.mpr (stripAlpha_pos t hk ξ)
  have hden := mul_pos (stripBracket_pos t) (stripBracket_pos (k : ℝ))
  rw [inv_eq_one_div, div_le_div_iff₀ hsq hden]
  have hmul : stripBracket t * stripBracket (k : ℝ) ≤
      2 * stripBracket ξ * Real.sqrt (stripAlpha t k ξ) := by
    calc stripBracket t * stripBracket (k : ℝ)
        ≤ stripBracket t * (Real.sqrt 2 * |(k : ℝ)|) := mul_le_mul_of_nonneg_left
          (stripBracket_int_le_sqrt_two_mul_abs hk) (stripBracket_pos _).le
      _ = Real.sqrt 2 * (stripBracket t * |(k : ℝ)|) := by ring
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (stripAlpha t k ξ) * stripBracket ξ) :=
          mul_le_mul_of_nonneg_left (stripBracket_mul_abs_le_sqrt_alpha hk t ξ) (Real.sqrt_nonneg _)
      _ = 2 * stripBracket ξ * Real.sqrt (stripAlpha t k ξ) := by
          rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt zero_le_two]; ring
  linarith

/-- Inverse symbol bound `(stripAlpha t k ξ)⁻¹ ≤ 4 ⟨ξ⟩² / (⟨t⟩² ⟨k⟩²)` for `k ≠ 0`. -/
theorem inv_stripAlpha_le {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) :
    (stripAlpha t k ξ)⁻¹ ≤
      4 * stripBracket ξ ^ 2 / (stripBracket t ^ 2 * stripBracket (k : ℝ) ^ 2) := by
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (inv_sqrt_stripAlpha_le hk t ξ) 2
  rw [inv_pow, Real.sq_sqrt (stripAlpha_nonneg t k ξ), div_pow, mul_pow, mul_pow] at hsq
  norm_num at hsq; simpa only [← stripAlpha_apply, ← stripBracket_apply] using hsq

/-- Anisotropic decay bound `k² / α² ≤ 8 ⟨ξ⟩⁴ / (⟨t⟩⁴ ⟨k⟩²)` for `k ≠ 0`. -/
theorem sq_div_stripAlpha_sq_le {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) :
    (k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2 ≤
      8 * stripBracket ξ ^ 4 / (stripBracket t ^ 4 * stripBracket (k : ℝ) ^ 2) := by
  have hα := stripAlpha_pos t hk ξ
  have hden := mul_pos (pow_pos (stripBracket_pos t) 4) (pow_pos (stripBracket_pos (k : ℝ)) 2)
  rw [div_le_div_iff₀ (sq_pos_of_pos hα) hden]
  have h1 := pow_le_pow_left₀ (mul_nonneg (stripBracket_pos _).le (abs_nonneg _))
    (stripBracket_mul_abs_le_sqrt_alpha hk t ξ) 2
  have h2 : stripBracket t ^ 2 * (k : ℝ) ^ 2 ≤ 2 * stripAlpha t k ξ * stripBracket ξ ^ 2 := by
    calc stripBracket t ^ 2 * (k : ℝ) ^ 2
        = (stripBracket t * |(k : ℝ)|) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (Real.sqrt 2 * Real.sqrt (stripAlpha t k ξ) * stripBracket ξ) ^ 2 := h1
      _ = 2 * stripAlpha t k ξ * stripBracket ξ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hα.le]
  have hk_bd : stripBracket (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by
    rw [stripBracket_sq]; linarith [one_le_sq_of_ne_zero hk]
  calc (k : ℝ) ^ 2 * (stripBracket t ^ 4 * stripBracket (k : ℝ) ^ 2)
      ≤ (k : ℝ) ^ 2 * (stripBracket t ^ 4 * (2 * (k : ℝ) ^ 2)) := by gcongr
    _ = 2 * (stripBracket t ^ 2 * (k : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ 2 * (2 * stripAlpha t k ξ * stripBracket ξ ^ 2) ^ 2 := by gcongr
    _ = 8 * stripBracket ξ ^ 4 * stripAlpha t k ξ ^ 2 := by ring

/-- Anisotropic decay bound `k² / α^{3/2} ≤ 4 ⟨ξ⟩³ / (⟨t⟩³ ⟨k⟩)` for `k ≠ 0`. -/
theorem sq_div_stripAlpha_three_halves_le {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) :
    (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) ≤
      4 * stripBracket ξ ^ 3 / (stripBracket t ^ 3 * stripBracket (k : ℝ)) := by
  have hα := stripAlpha_pos t hk ξ
  have hden := mul_pos (pow_pos (stripBracket_pos t) 3) (stripBracket_pos (k : ℝ))
  rw [div_le_div_iff₀ (mul_pos hα (Real.sqrt_pos.mpr hα)) hden]
  have h1 := pow_le_pow_left₀ (mul_nonneg (stripBracket_pos _).le (abs_nonneg _))
    (stripBracket_mul_abs_le_sqrt_alpha hk t ξ) 3
  have hsqrt2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, Real.sq_sqrt zero_le_two]
  have hα_cub : (Real.sqrt (stripAlpha t k ξ)) ^ 3 =
      stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ) := by rw [pow_succ, Real.sq_sqrt hα.le]
  calc (k : ℝ) ^ 2 * (stripBracket t ^ 3 * stripBracket (k : ℝ))
      = |(k : ℝ)| ^ 2 * (stripBracket t ^ 3 * stripBracket (k : ℝ)) := by rw [sq_abs]
    _ ≤ |(k : ℝ)| ^ 2 * (stripBracket t ^ 3 * (Real.sqrt 2 * |(k : ℝ)|)) := by
        gcongr
        exacts [pow_nonneg (stripBracket_pos _).le 3, stripBracket_int_le_sqrt_two_mul_abs hk]
    _ = Real.sqrt 2 * (stripBracket t * |(k : ℝ)|) ^ 3 := by ring
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (stripAlpha t k ξ) * stripBracket ξ) ^ 3 := by gcongr
    _ = (Real.sqrt 2 * Real.sqrt 2 ^ 3) * stripBracket ξ ^ 3 *
          (Real.sqrt (stripAlpha t k ξ)) ^ 3 := by ring
    _ = 4 * stripBracket ξ ^ 3 * (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) := by
        rw [hsqrt2, hα_cub, show Real.sqrt 2 * (2 * Real.sqrt 2) = 4 by
          nlinarith [Real.sq_sqrt zero_le_two]]

/-- Sheared frequency decay bound `(ξ - k t)² / α² ≤ α⁻¹ ≤ 4 ⟨ξ⟩² / (⟨t⟩² ⟨k⟩²)` for `k ≠ 0`. -/
theorem sub_sq_div_stripAlpha_sq_le {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) :
    (ξ - (k : ℝ) * t) ^ 2 / (stripAlpha t k ξ) ^ 2 ≤
      4 * stripBracket ξ ^ 2 / (stripBracket t ^ 2 * stripBracket (k : ℝ) ^ 2) := by
  have hα := stripAlpha_pos t hk ξ
  have h1 : (ξ - (k : ℝ) * t) ^ 2 / (stripAlpha t k ξ) ^ 2 ≤ (stripAlpha t k ξ)⁻¹ := by
    rw [div_le_iff₀ (sq_pos_of_pos hα)]
    calc (ξ - (k : ℝ) * t) ^ 2 ≤ stripAlpha t k ξ := by
          rw [stripAlpha_apply]; linarith [sq_nonneg (k : ℝ)]
      _ = (stripAlpha t k ξ)⁻¹ * (stripAlpha t k ξ) ^ 2 := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  exact h1.trans (inv_stripAlpha_le hk t ξ)

/-- Sheared frequency decay bound `(ξ - k t)² / α^{3/2} ≤ α^{-1/2} ≤ 2 ⟨ξ⟩ / (⟨t⟩ ⟨k⟩)`
for `k ≠ 0`. -/
theorem sub_sq_div_stripAlpha_three_halves_le {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) :
    (ξ - (k : ℝ) * t) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) ≤
      2 * stripBracket ξ / (stripBracket t * stripBracket (k : ℝ)) := by
  have hα := stripAlpha_pos t hk ξ; have hsq := Real.sqrt_pos.mpr hα
  have h1 : (ξ - (k : ℝ) * t) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) ≤
      (Real.sqrt (stripAlpha t k ξ))⁻¹ := by
    rw [div_le_iff₀ (mul_pos hα hsq)]
    calc (ξ - (k : ℝ) * t) ^ 2 ≤ stripAlpha t k ξ := by
          rw [stripAlpha_apply]; linarith [sq_nonneg (k : ℝ)]
      _ = (Real.sqrt (stripAlpha t k ξ))⁻¹ * (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) := by
        rw [mul_comm (stripAlpha t k ξ), ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
  exact h1.trans (inv_sqrt_stripAlpha_le hk t ξ)

/-- Potential-term decay bound `(α + c)⁻² * √α ≤ α^{-3/2} ≤ 2 ⟨ξ⟩ / (⟨t⟩ ⟨k⟩)` for `k ≠ 0`
and `0 ≤ c`. -/
theorem inv_stripAlpha_sq_mul_sqrt_le {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (stripAlpha t k ξ + c) ^ (-2 : ℝ) * Real.sqrt (stripAlpha t k ξ) ≤
      2 * stripBracket ξ / (stripBracket t * stripBracket (k : ℝ)) := by
  have hα := stripAlpha_pos t hk ξ; have hsq := Real.sqrt_pos.mpr hα
  have h_le : (stripAlpha t k ξ + c) ^ (-2 : ℝ) ≤ (stripAlpha t k ξ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hα (by linarith) (by norm_num)
  have h_pow : (stripAlpha t k ξ) ^ (-2 : ℝ) * Real.sqrt (stripAlpha t k ξ) =
      (stripAlpha t k ξ)⁻¹ * (Real.sqrt (stripAlpha t k ξ))⁻¹ := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
      mul_inv, mul_assoc]; congr 1
    rw [inv_eq_one_div, inv_eq_one_div, div_eq_mul_inv]
    nth_rw 1 [← Real.mul_self_sqrt hα.le]; field_simp [hsq.ne']
  calc (stripAlpha t k ξ + c) ^ (-2 : ℝ) * Real.sqrt (stripAlpha t k ξ)
      ≤ (stripAlpha t k ξ) ^ (-2 : ℝ) * Real.sqrt (stripAlpha t k ξ) :=
        mul_le_mul_of_nonneg_right h_le hsq.le
    _ = (stripAlpha t k ξ)⁻¹ * (Real.sqrt (stripAlpha t k ξ))⁻¹ := h_pow
    _ ≤ 1 * (Real.sqrt (stripAlpha t k ξ))⁻¹ := by
        gcongr; exact inv_le_one_of_one_le₀ (stripAlpha_ge_one t hk ξ)
    _ ≤ 2 * stripBracket ξ / (stripBracket t * stripBracket (k : ℝ)) := by
        rw [one_mul]; exact inv_sqrt_stripAlpha_le hk t ξ

/-- Upper growth bound `√(stripAlpha t k ξ) ≤ √2 ⟨t⟩ ⟨k, ξ⟩`. -/
theorem sqrt_stripAlpha_le (t : ℝ) (k : ℤ) (ξ : ℝ) :
    Real.sqrt (stripAlpha t k ξ) ≤ Real.sqrt 2 * stripBracket t * stripBracket₂ (k : ℝ) ξ := by
  have hnonneg : 0 ≤ Real.sqrt 2 * stripBracket t * stripBracket₂ (k : ℝ) ξ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (stripBracket_pos _).le) (stripBracket₂_pos _ _).le
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) hnonneg, Real.sq_sqrt (stripAlpha_nonneg t k ξ),
    stripAlpha_apply, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; exact sq_add_sq_shear_le k t ξ

/-- Lower growth bound `⟨t⟩ / (√2 ⟨ξ⟩) ≤ √(stripAlpha t k ξ)` for `k ≠ 0`. -/
theorem sqrt_stripAlpha_ge {k : ℤ} (hk : k ≠ 0) (t ξ : ℝ) :
    stripBracket t / (Real.sqrt 2 * stripBracket ξ) ≤ Real.sqrt (stripAlpha t k ξ) := by
  have hden := mul_pos (Real.sqrt_pos.mpr zero_lt_two) (stripBracket_pos ξ)
  rw [div_le_iff₀ hden]
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  calc stripBracket t ≤ stripBracket t * |(k : ℝ)| :=
        le_mul_of_one_le_right (stripBracket_pos _).le hk_abs
    _ ≤ Real.sqrt 2 * Real.sqrt (stripAlpha t k ξ) * stripBracket ξ :=
        stripBracket_mul_abs_le_sqrt_alpha hk t ξ
    _ = Real.sqrt (stripAlpha t k ξ) * (Real.sqrt 2 * stripBracket ξ) := by ring

/-- At `t = 0` with `k ≠ 0`, `⟨ξ⟩ ≤ √(stripAlpha 0 k ξ)`. -/
theorem stripBracket_le_sqrt_stripAlpha_zero {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    stripBracket ξ ≤ Real.sqrt (stripAlpha 0 k ξ) := by
  rw [stripBracket_apply, stripAlpha_apply, mul_zero, sub_zero]
  exact Real.sqrt_le_sqrt (by linarith [one_le_sq_of_ne_zero hk])

/-- At `t = 0` with `k ≠ 0`, `⟨k, ξ⟩ ≤ √2 √(stripAlpha 0 k ξ)`. -/
theorem stripBracket₂_le_sqrt_two_mul_sqrt_stripAlpha_zero {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    stripBracket₂ (k : ℝ) ξ ≤ Real.sqrt 2 * Real.sqrt (stripAlpha 0 k ξ) := by
  have hnonneg := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (stripAlpha 0 k ξ))
  rw [← sq_le_sq₀ (stripBracket₂_pos _ _).le hnonneg, stripBracket₂_sq, mul_pow,
    Real.sq_sqrt zero_le_two, Real.sq_sqrt (stripAlpha_nonneg 0 k ξ), stripAlpha_apply,
    mul_zero, sub_zero]; linarith [one_le_sq_of_ne_zero hk, sq_nonneg ξ]

private lemma stripAlpha_zero_rpow_neg_le {p q : ℝ} (hp : p ≤ 0) (hq : q = p / 2)
    {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) : (stripAlpha 0 k ξ) ^ q ≤ stripBracket ξ ^ p := by
  have hrpow := Real.rpow_le_rpow_of_nonpos (stripBracket_pos _)
    (stripBracket_le_sqrt_stripAlpha_zero hk ξ) hp
  refine (le_of_eq ?_).trans hrpow
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (stripAlpha_pos 0 hk ξ).le, hq]; congr 1; ring

private lemma stripAlpha_zero_rpow_neg_ge {p q : ℝ} (hp : p ≤ 0) (hq : q = p / 2)
    {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    stripBracket (k : ℝ) ^ p * stripBracket ξ ^ p ≤ (stripAlpha 0 k ξ) ^ q := by
  have hα := stripAlpha_pos 0 hk ξ
  have hsqrt_le : Real.sqrt (stripAlpha 0 k ξ) ≤ stripBracket (k : ℝ) * stripBracket ξ := by
    have hnonneg := mul_nonneg (stripBracket_pos (k : ℝ)).le (stripBracket_pos ξ).le
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) hnonneg, Real.sq_sqrt hα.le, stripAlpha_apply,
      mul_zero, sub_zero, mul_pow]
    calc (k : ℝ) ^ 2 + ξ ^ 2 ≤ 1 + (k : ℝ) ^ 2 + ξ ^ 2 := by linarith
      _ = stripBracket₂ (k : ℝ) ξ ^ 2 := (stripBracket₂_sq _ _).symm
      _ ≤ stripBracket (k : ℝ) ^ 2 * stripBracket ξ ^ 2 := stripBracket₂_sq_le_prod _ _
  have hrpow := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hα) hsqrt_le hp
  rw [Real.mul_rpow (stripBracket_pos _).le (stripBracket_pos _).le] at hrpow
  refine hrpow.trans_eq ?_; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα.le, hq]; congr 1; ring

/-- At `t = 0` with `k ≠ 0`, `(stripAlpha 0 k ξ)^{-1/2} ≤ ⟨ξ⟩⁻¹`. -/
theorem stripAlpha_zero_rpow_neg_half_le {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    (stripAlpha 0 k ξ) ^ (-(1 / 2 : ℝ)) ≤ stripBracket ξ ^ (-1 : ℝ) :=
  stripAlpha_zero_rpow_neg_le (by norm_num) (by norm_num) hk ξ

/-- At `t = 0` with `k ≠ 0`, `(stripAlpha 0 k ξ)^{-3/2} ≤ ⟨ξ⟩⁻³`. -/
theorem stripAlpha_zero_rpow_neg_three_halves_le {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    (stripAlpha 0 k ξ) ^ (-(3 / 2 : ℝ)) ≤ stripBracket ξ ^ (-3 : ℝ) :=
  stripAlpha_zero_rpow_neg_le (by norm_num) (by norm_num) hk ξ

/-- At `t = 0` with `k ≠ 0`, `⟨k⟩⁻¹ ⟨ξ⟩⁻¹ ≤ (stripAlpha 0 k ξ)^{-1/2}`. -/
theorem stripAlpha_zero_rpow_neg_half_ge {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    stripBracket (k : ℝ) ^ (-1 : ℝ) * stripBracket ξ ^ (-1 : ℝ) ≤
      (stripAlpha 0 k ξ) ^ (-(1 / 2 : ℝ)) :=
  stripAlpha_zero_rpow_neg_ge (by norm_num) (by norm_num) hk ξ

/-- At `t = 0` with `k ≠ 0`, `⟨k⟩⁻³ ⟨ξ⟩⁻³ ≤ (stripAlpha 0 k ξ)^{-3/2}`. -/
theorem stripAlpha_zero_rpow_neg_three_halves_ge {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    stripBracket (k : ℝ) ^ (-3 : ℝ) * stripBracket ξ ^ (-3 : ℝ) ≤
      (stripAlpha 0 k ξ) ^ (-(3 / 2 : ℝ)) :=
  stripAlpha_zero_rpow_neg_ge (by norm_num) (by norm_num) hk ξ

/-- Monotone comparison for nonnegative `tsum`-integrals on `ℤ × ℝ`. -/
theorem tsum_integral_mono_of_nonneg {f g : ℤ → ℝ → ℝ}
    (hf_nonneg : ∀ k ξ, 0 ≤ f k ξ) (hle : ∀ k ξ, f k ξ ≤ g k ξ)
    (hf_meas : ∀ k : ℤ, AEStronglyMeasurable (f k) volume)
    (hg_int : ∀ k : ℤ, Integrable (g k) volume)
    (hg_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, g k ξ)) :
    (∀ k : ℤ, Integrable (f k) volume) ∧ Summable (fun k : ℤ ↦ ∫ ξ : ℝ, f k ξ) ∧
      (∑' k : ℤ, ∫ ξ : ℝ, f k ξ) ≤ ∑' k : ℤ, ∫ ξ : ℝ, g k ξ := by
  have hf_int : ∀ k : ℤ, Integrable (f k) volume := fun k ↦
    (hg_int k).mono' (hf_meas k) (.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (hf_nonneg k ξ)]; exact hle k ξ)
  have hle_int : ∀ k : ℤ, ∫ ξ : ℝ, f k ξ ≤ ∫ ξ : ℝ, g k ξ := fun k ↦
    integral_mono (hf_int k) (hg_int k) (hle k)
  have hf_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, f k ξ) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg (hf_nonneg k)) hle_int hg_sum
  exact ⟨hf_int, hf_sum, Summable.tsum_le_tsum hle_int hf_sum hg_sum⟩

end SymbolBoundsAndComparison

end Papers.arxiv_2401_17102
