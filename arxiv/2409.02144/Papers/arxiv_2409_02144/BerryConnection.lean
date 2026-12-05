module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chen Zhao, "Note on Dirac monopole
   theory and Berry geometric phase", arXiv:2409.02144 (v1), https://arxiv.org/abs/2409.02144.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2409_02144.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Adiabatic Projection and Complex Berry Connection

Formalization of the first half of Section 3 (Eqs. (6)–(9)) of `arXiv:2409.02144v1`, under
standard Lean axioms.

## Main results

* `adiabaticState`, `hasDerivAt_adiabaticState`, `hasDerivAt_dynamicalPhase`,
  `adiabatic_schrodinger_residual`, `adiabatic_zerothOrder_dynamicalPhase`,
  `complexBerryConn_eq_inner_proj`, `adiabatic_firstOrder_projection`,
  `adiabatic_projected_schrodinger_iff`, `adiabatic_projected_schrodinger_of_dynamicalPhase`,
  `adiabaticPathPhase`, `adiabaticPathState`, `hasDerivAt_adiabaticPathPhase`,
  `hasDerivAt_adiabaticPathState`, `continuous_complexBerryConn_along`,
  `adiabaticPathState_projected_schrodinger`: adiabatic Schrödinger residual, zero-order
  dynamical phase, dynamical-phase FTC, projection, and explicit Eq. (7) path-integral solution.
* `unprojected_firstOrder_false_at_unitZ`, `unprojected_firstOrder_neg_false_at_negUnitZ`,
  `unprojected_firstOrder_linearMap_false_at_unitZ`,
  `unprojected_firstOrder_linearMap_false_at_negUnitZ`: failure of unprojected proportionality
  (both scalar and $\mathbb{R}$-linear-map) for $|V_\pm\rangle$ at $(0, 0, \pm 1)$.
* `hasFDerivAt_paramRadius`, `contDiffAt_paramRadius`, `hasFDerivAt_eigenStatePos`,
  `hasFDerivAt_eigenStateNeg`, `hasFDerivAt_altEigenStatePos`, `hasFDerivAt_altEigenStateNeg`,
  `contDiffAt_eigenStatePos`, `contDiffAt_eigenStateNeg`, `contDiffAt_altEigenStatePos`,
  `contDiffAt_altEigenStateNeg`, `fderiv_altEigenStatePos_apply`, `fderiv_altEigenStateNeg_apply`,
  `altEigenStatePos_norm_sq_eq`, `altEigenStateNeg_norm_sq_eq`,
  `altEigenStatePos_ne_zero_of_notMem`, `altEigenStateNeg_ne_zero_of_notMem`,
  `complexBerryConn_eigenStatePos_eq`, `complexBerryConn_eigenStateNeg_eq`: derivatives,
  smoothness, norms, nonvanishing, and components of $\tilde{\mathbf{A}}_\pm$.
* `complexBerryConn_im_eq_fderiv_log_norm`, `complexBerryConn_im_eq_zero_of_const_norm`,
  `complexBerryConn_im_eq_zero_of_norm_eq_one`, `vecCurl_complexBerryConn_im_eq_zero`,
  `complexBerryConn_eigenStatePos_re`, `complexBerryConn_eigenStateNeg_re`,
  `vecCurl_complexBerryConnPosComp_im_eq_zero`, `vecCurl_complexBerryConnNegComp_im_eq_zero`:
  gradient imaginary part $\nabla \log \|V\|$, vanishing imaginary part for constant-norm and
  normalized states, curl-free imaginary part, and real parts.
* `adiabaticPathPhase_im_eq_log_norm_sub`, `adiabaticPathState_norm_eq`,
  `complexBerryConn_comp`, `complexBerryConn_smul_exp_phase`: path-integral norm preservation,
  reparametrization chain rule, and $U(1)$ phase-gauge shift of $\tilde{\mathbf{A}}_V$.

## Source correspondence

Corresponds to `Dirac_and_Berry_MS.tex` (`arXiv:2409.02144v1`):
* Sec. 3, Eqs. (6)–(8) (`\label{timedep}`, `\label{timedep4}`, L94–109): zero-order dynamical
  phase, adiabatic projection, dynamical phase $\phi(t) = -\int_0^t E_\pm(\mathbf{R}(s))\,ds$,
  and Eq. (7) path-integral solution.
* Sec. 3, Eqs. (8)–(9) (L110–118): $\tilde{\mathbf{A}}_\pm$,
  $\nabla \times \mathrm{Im}\,\tilde{\mathbf{A}} = 0$, and $\mathrm{Re}\,\tilde{\mathbf{A}}_\pm$.

## Formalization notes

Unprojected first-order proportionality counterexamples at $(0, 0, \pm 1)$ are proved directly in
`unprojected_firstOrder_false_at_unitZ`, `unprojected_firstOrder_neg_false_at_negUnitZ`,
`unprojected_firstOrder_linearMap_false_at_unitZ`, and
`unprojected_firstOrder_linearMap_false_at_negUnitZ`; see `Papers/arxiv-2409.02144/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_02144

open Complex EuclideanSpace InnerProductSpace TauCeti
open scoped RealInnerProductSpace Topology

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | 0 => h0 | 1 => h1 | 2 => h2

/-! ### 1. Time-Dependent Schrödinger Equation and Adiabatic Projection -/

/-- Adiabatic time-dependent spinor state
$\psi(t) = \exp(i (\gamma(\mathbf{R}(t)) + \phi(t))) |V(\mathbf{R}(t))\rangle$. -/
def adiabaticState (V : ParamVec → Spinor) (γ : ParamVec → ℂ) (φ : ℝ → ℝ)
    (R : ℝ → ParamVec) (t : ℝ) : Spinor :=
  Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ))) • V (R t)

lemma adiabaticState_def (V : ParamVec → Spinor) (γ : ParamVec → ℂ) (φ : ℝ → ℝ)
    (R : ℝ → ParamVec) : adiabaticState V γ φ R = fun t ↦
      Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ))) • V (R t) := (rfl)

@[simp, grind =] lemma adiabaticState_apply (V : ParamVec → Spinor) (γ : ParamVec → ℂ)
    (φ : ℝ → ℝ) (R : ℝ → ParamVec) (t : ℝ) :
    adiabaticState V γ φ R t = Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ))) • V (R t) := (rfl)

/-- Time derivative of `adiabaticState V γ φ R` along a differentiable parameter path `R`. -/
theorem hasDerivAt_adiabaticState {V : ParamVec → Spinor} {γ : ParamVec → ℂ} {φ : ℝ → ℝ}
    {R : ℝ → ParamVec} {t dφ : ℝ} (hV : DifferentiableAt ℝ V (R t))
    (hγ : DifferentiableAt ℝ γ (R t)) (hR : DifferentiableAt ℝ R t) (hφ : HasDerivAt φ dφ t) :
    HasDerivAt (adiabaticState V γ φ R)
      ((Complex.I * (fderiv ℝ γ (R t) (deriv R t) + (dφ : ℂ)) *
          Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ)))) • V (R t) +
        Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ))) • fderiv ℝ V (R t) (deriv R t)) t := by
  have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (γ (R s) + (φ s : ℂ))))
      (Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ))) *
        (Complex.I * (fderiv ℝ γ (R t) (deriv R t) + (dφ : ℂ)))) t :=
    (Complex.hasDerivAt_exp _).comp t (((hγ.hasFDerivAt.comp_hasDerivAt t hR.hasDerivAt).add
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hφ)).const_mul Complex.I)
  have hVR : HasDerivAt (fun s ↦ V (R s)) (fderiv ℝ V (R t) (deriv R t)) t :=
    hV.hasFDerivAt.comp_hasDerivAt t hR.hasDerivAt
  rw [show adiabaticState V γ φ R = fun s ↦ Complex.exp (Complex.I * (γ (R s) + (φ s : ℂ))) •
    V (R s) from funext (adiabaticState_apply V γ φ R)]
  convert hexp.smul hVR using 1; rw [add_comm, mul_comm (Complex.exp _)]

/-- Explicit Schrödinger residual $i \partial_t \psi - H(\mathbf{R}(t)) \psi$ for an adiabatic
state whose dynamical phase satisfies $\dot{\phi}(t) = -E(\mathbf{R}(t))$. -/
theorem adiabatic_schrodinger_residual
    (H : ParamVec → Matrix (Fin 2) (Fin 2) ℂ) (E : ParamVec → ℝ)
    (V : ParamVec → Spinor) (γ : ParamVec → ℂ) (φ : ℝ → ℝ) (R : ℝ → ParamVec) {t : ℝ}
    (hV : DifferentiableAt ℝ V (R t)) (hγ : DifferentiableAt ℝ γ (R t))
    (hR : DifferentiableAt ℝ R t) (hφ : HasDerivAt φ (-E (R t)) t)
    (heig : actSpinor (H (R t)) (V (R t)) = (E (R t) : ℂ) • V (R t)) :
    Complex.I • deriv (adiabaticState V γ φ R) t -
        actSpinor (H (R t)) (adiabaticState V γ φ R t) =
      Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ))) •
        (Complex.I • fderiv ℝ V (R t) (deriv R t) - fderiv ℝ γ (R t) (deriv R t) • V (R t)) := by
  set c : ℂ := Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ)))
  rw [adiabaticState_apply, actSpinor_smul, heig, (hasDerivAt_adiabaticState hV hγ hR hφ).deriv,
    smul_add, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
  have hI2 :
      Complex.I * (Complex.I * (fderiv ℝ γ (R t) (deriv R t) + ((-E (R t) : ℝ) : ℂ)) * c) =
        c * (E (R t) : ℂ) - c * fderiv ℝ γ (R t) (deriv R t) := by
    push_cast
    linear_combination (fderiv ℝ γ (R t) (deriv R t) - (E (R t) : ℂ)) * c * Complex.I_sq
  rw [hI2, mul_comm Complex.I c, sub_smul, smul_smul]; abel

/-- Inner-product projection of $i D_{\mathbf{v}} V(\mathbf{R})$ onto $V(\mathbf{R})$ equals
the complex Berry connection `complexBerryConn V R v`. -/
theorem complexBerryConn_eq_inner_proj (V : ParamVec → Spinor) (R v : ParamVec) :
    ⟪V R, Complex.I • fderiv ℝ V R v⟫_ℂ / ((‖V R‖ ^ 2 : ℝ) : ℂ) = complexBerryConn V R v := by
  rw [complexBerryConn_apply, inner_smul_right]

/-- If the unprojected first-order equation $i D_{\mathbf{v}} V(\mathbf{R}) - c V(\mathbf{R}) = 0$
holds at a nonvanishing state $V(\mathbf{R}) \ne 0$, then $c = \tilde{\mathbf{A}}_V(\mathbf{R})
(\mathbf{v})$. -/
theorem adiabatic_firstOrder_projection {V : ParamVec → Spinor} {R v : ParamVec} {c : ℂ}
    (hV : V R ≠ 0) (hc : Complex.I • fderiv ℝ V R v - c • V R = 0) :
    c = complexBerryConn V R v := by
  have hnorm : (‖V R‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hV))
  have hinner : ⟪V R, c • V R⟫_ℂ = ⟪V R, Complex.I • fderiv ℝ V R v⟫_ℂ :=
    congrArg (inner ℂ (V R)) (sub_eq_zero.mp hc).symm
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at hinner
  rw [← complexBerryConn_eq_inner_proj, ← hinner, Complex.ofReal_pow]
  exact (mul_div_cancel_right₀ c hnorm).symm

/-- Vanishing of the inner-product projection of the adiabatic Schrödinger residual onto
$V(\mathbf{R}(t))$ is equivalent to $D_{\dot{\mathbf{R}}} \gamma(\mathbf{R}(t)) =
\tilde{\mathbf{A}}_V(\mathbf{R}(t))(\dot{\mathbf{R}}(t))$. -/
theorem adiabatic_projected_schrodinger_iff
    (H : ParamVec → Matrix (Fin 2) (Fin 2) ℂ) (E : ParamVec → ℝ)
    (V : ParamVec → Spinor) (γ : ParamVec → ℂ) (φ : ℝ → ℝ) (R : ℝ → ParamVec) {t : ℝ}
    (hV : DifferentiableAt ℝ V (R t)) (hγ : DifferentiableAt ℝ γ (R t))
    (hR : DifferentiableAt ℝ R t) (hφ : HasDerivAt φ (-E (R t)) t)
    (heig : actSpinor (H (R t)) (V (R t)) = (E (R t) : ℂ) • V (R t)) (hVne : V (R t) ≠ 0) :
    ⟪V (R t), Complex.I • deriv (adiabaticState V γ φ R) t -
        actSpinor (H (R t)) (adiabaticState V γ φ R t)⟫_ℂ = 0 ↔
      fderiv ℝ γ (R t) (deriv R t) = complexBerryConn V (R t) (deriv R t) := by
  rw [adiabatic_schrodinger_residual H E V γ φ R hV hγ hR hφ heig, inner_smul_right,
    inner_sub_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have hexp : Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  have hnorm : (‖V (R t)‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hVne))
  rw [mul_eq_zero, or_iff_right hexp, sub_eq_zero, eq_comm]
  exact (eq_div_iff hnorm).symm.trans (by rw [complexBerryConn_apply, Complex.ofReal_pow])

/-- Fundamental theorem of calculus for the dynamical phase
$\phi(t) = -\int_0^t E(\mathbf{R}(s))\,ds$: its time derivative equals $-E(\mathbf{R}(t))$. -/
theorem hasDerivAt_dynamicalPhase {E : ParamVec → ℝ} {R : ℝ → ParamVec}
    (hcont : Continuous fun s ↦ E (R s)) (t : ℝ) :
    HasDerivAt (fun s ↦ -∫ u in (0 : ℝ)..s, E (R u)) (-E (R t)) t :=
  (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).neg

/-- Specialization of `adiabatic_projected_schrodinger_iff` to the dynamical phase
$\phi(t) = -\int_0^t E(\mathbf{R}(s))\,ds$. -/
theorem adiabatic_projected_schrodinger_of_dynamicalPhase
    (H : ParamVec → Matrix (Fin 2) (Fin 2) ℂ) (E : ParamVec → ℝ)
    (V : ParamVec → Spinor) (γ : ParamVec → ℂ) (R : ℝ → ParamVec) {t : ℝ}
    (hV : DifferentiableAt ℝ V (R t)) (hγ : DifferentiableAt ℝ γ (R t))
    (hR : DifferentiableAt ℝ R t) (hcont : Continuous fun s ↦ E (R s))
    (heig : actSpinor (H (R t)) (V (R t)) = (E (R t) : ℂ) • V (R t)) (hVne : V (R t) ≠ 0) :
    ⟪V (R t), Complex.I • deriv
        (adiabaticState V γ (fun s ↦ -∫ u in (0 : ℝ)..s, E (R u)) R) t -
        actSpinor (H (R t))
          (adiabaticState V γ (fun s ↦ -∫ u in (0 : ℝ)..s, E (R u)) R t)⟫_ℂ = 0 ↔
      fderiv ℝ γ (R t) (deriv R t) = complexBerryConn V (R t) (deriv R t) :=
  adiabatic_projected_schrodinger_iff H E V γ _ R hV hγ hR (hasDerivAt_dynamicalPhase hcont t)
    heig hVne

/-- Zero-order adiabatic condition ($\dot{\mathbf{R}}(t) = 0$): for an instantaneous
eigenstate $V(\mathbf{R}(t)) \ne 0$, the exact time-dependent Schrödinger residual vanishes iff
$\dot{\phi}(t) = -E(\mathbf{R}(t))$. -/
theorem adiabatic_zerothOrder_dynamicalPhase
    (H : ParamVec → Matrix (Fin 2) (Fin 2) ℂ) (E : ParamVec → ℝ)
    (V : ParamVec → Spinor) (γ : ParamVec → ℂ) (φ : ℝ → ℝ) (R : ℝ → ParamVec) {t dφ : ℝ}
    (hV : DifferentiableAt ℝ V (R t)) (hγ : DifferentiableAt ℝ γ (R t))
    (hR : DifferentiableAt ℝ R t) (hdR : deriv R t = 0) (hφ : HasDerivAt φ dφ t)
    (heig : actSpinor (H (R t)) (V (R t)) = (E (R t) : ℂ) • V (R t)) (hVne : V (R t) ≠ 0) :
    Complex.I • deriv (adiabaticState V γ φ R) t -
        actSpinor (H (R t)) (adiabaticState V γ φ R t) = 0 ↔
      dφ = -E (R t) := by
  set c : ℂ := Complex.exp (Complex.I * (γ (R t) + (φ t : ℂ)))
  have hexp : c ≠ 0 := Complex.exp_ne_zero _
  rw [adiabaticState_apply, actSpinor_smul, heig,
    (hasDerivAt_adiabaticState hV hγ hR hφ).deriv, hdR, map_zero, map_zero, zero_add,
    smul_zero, add_zero, smul_smul, smul_smul]
  have hI2 : Complex.I * (Complex.I * (dφ : ℂ) * c) - c * (E (R t) : ℂ) =
      -(c * ((dφ : ℂ) + (E (R t) : ℂ))) := by
    linear_combination (dφ : ℂ) * c * Complex.I_sq
  rw [← sub_smul, hI2, smul_eq_zero, or_iff_left hVne, neg_eq_zero, mul_eq_zero,
    or_iff_right hexp, ← Complex.ofReal_add, Complex.ofReal_eq_zero, eq_neg_iff_add_eq_zero]

/-- Path-integral non-integrable geometric phase
$\gamma(t) = \int_0^t \tilde{\mathbf{A}}_V(\mathbf{R}(s))(\dot{\mathbf{R}}(s))\,ds$ along a
parameter path $\mathbf{R}$. -/
def adiabaticPathPhase (V : ParamVec → Spinor) (R : ℝ → ParamVec) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, complexBerryConn V (R s) (deriv R s)

lemma adiabaticPathPhase_def (V : ParamVec → Spinor) (R : ℝ → ParamVec) :
    adiabaticPathPhase V R = fun t ↦
      ∫ s in (0 : ℝ)..t, complexBerryConn V (R s) (deriv R s) := (rfl)

lemma adiabaticPathPhase_apply (V : ParamVec → Spinor) (R : ℝ → ParamVec) (t : ℝ) :
    adiabaticPathPhase V R t =
      ∫ s in (0 : ℝ)..t, complexBerryConn V (R s) (deriv R s) := (rfl)

@[simp, grind =] lemma adiabaticPathPhase_zero (V : ParamVec → Spinor) (R : ℝ → ParamVec) :
    adiabaticPathPhase V R 0 = 0 := by
  rw [adiabaticPathPhase_apply, intervalIntegral.integral_same]

/-- Explicit Eq. (7) adiabatic path-integral state
$\psi(t) = \exp\!\left(i \int_0^t (\tilde{\mathbf{A}}_V(\mathbf{R}(s))(\dot{\mathbf{R}}(s))
- E(\mathbf{R}(s)))\,ds\right) |V(\mathbf{R}(t))\rangle$. -/
def adiabaticPathState (V : ParamVec → Spinor) (E : ParamVec → ℝ)
    (R : ℝ → ParamVec) (t : ℝ) : Spinor :=
  Complex.exp (Complex.I * (adiabaticPathPhase V R t +
    ((-∫ s in (0 : ℝ)..t, E (R s) : ℝ) : ℂ))) • V (R t)

lemma adiabaticPathState_def (V : ParamVec → Spinor) (E : ParamVec → ℝ) (R : ℝ → ParamVec) :
    adiabaticPathState V E R = fun t ↦
      Complex.exp (Complex.I * (adiabaticPathPhase V R t +
        ((-∫ s in (0 : ℝ)..t, E (R s) : ℝ) : ℂ))) • V (R t) := (rfl)

@[simp, grind =] lemma adiabaticPathState_apply (V : ParamVec → Spinor) (E : ParamVec → ℝ)
    (R : ℝ → ParamVec) (t : ℝ) :
    adiabaticPathState V E R t =
      Complex.exp (Complex.I * (adiabaticPathPhase V R t +
        ((-∫ s in (0 : ℝ)..t, E (R s) : ℝ) : ℂ))) • V (R t) := (rfl)

theorem adiabaticPathState_zero (V : ParamVec → Spinor) (E : ParamVec → ℝ)
    (R : ℝ → ParamVec) : adiabaticPathState V E R 0 = V (R 0) := by
  simp

/-- Fundamental theorem of calculus for the path-integral geometric phase
`adiabaticPathPhase`: its time derivative equals
$\tilde{\mathbf{A}}_V(\mathbf{R}(t))(\dot{\mathbf{R}}(t))$. -/
theorem hasDerivAt_adiabaticPathPhase {V : ParamVec → Spinor} {R : ℝ → ParamVec}
    (hcont : Continuous fun s ↦ complexBerryConn V (R s) (deriv R s)) (t : ℝ) :
    HasDerivAt (adiabaticPathPhase V R) (complexBerryConn V (R t) (deriv R t)) t := by
  rw [adiabaticPathPhase_def]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Time derivative of `adiabaticPathState V E R` along a differentiable parameter path `R`. -/
theorem hasDerivAt_adiabaticPathState {V : ParamVec → Spinor} {E : ParamVec → ℝ}
    {R : ℝ → ParamVec} {t : ℝ} (hV : DifferentiableAt ℝ V (R t))
    (hR : DifferentiableAt ℝ R t)
    (hcontA : Continuous fun s ↦ complexBerryConn V (R s) (deriv R s))
    (hcontE : Continuous fun s ↦ E (R s)) :
    HasDerivAt (adiabaticPathState V E R)
      ((Complex.I * (complexBerryConn V (R t) (deriv R t) - (E (R t) : ℂ)) *
          Complex.exp (Complex.I * (adiabaticPathPhase V R t +
            ((-∫ s in (0 : ℝ)..t, E (R s) : ℝ) : ℂ)))) • V (R t) +
        Complex.exp (Complex.I * (adiabaticPathPhase V R t +
          ((-∫ s in (0 : ℝ)..t, E (R s) : ℝ) : ℂ))) • fderiv ℝ V (R t) (deriv R t)) t := by
  have hphase := hasDerivAt_adiabaticPathPhase hcontA t
  have hdyn : HasDerivAt (fun s ↦ ((-∫ u in (0 : ℝ)..s, E (R u) : ℝ) : ℂ))
      ((-E (R t) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_dynamicalPhase hcontE t)
  have hexp : HasDerivAt
      (fun s ↦ Complex.exp (Complex.I * (adiabaticPathPhase V R s +
        ((-∫ u in (0 : ℝ)..s, E (R u) : ℝ) : ℂ))))
      (Complex.exp (Complex.I * (adiabaticPathPhase V R t +
        ((-∫ u in (0 : ℝ)..t, E (R u) : ℝ) : ℂ))) *
        (Complex.I * (complexBerryConn V (R t) (deriv R t) - (E (R t) : ℂ)))) t := by
    have hderiv_eq :
        Complex.exp (Complex.I * (adiabaticPathPhase V R t +
            ((-∫ u in (0 : ℝ)..t, E (R u) : ℝ) : ℂ))) *
            (Complex.I * (complexBerryConn V (R t) (deriv R t) + ((-E (R t) : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (adiabaticPathPhase V R t +
            ((-∫ u in (0 : ℝ)..t, E (R u) : ℝ) : ℂ))) *
            (Complex.I * (complexBerryConn V (R t) (deriv R t) - (E (R t) : ℂ))) := by
      push_cast; ring
    exact hderiv_eq ▸ (Complex.hasDerivAt_exp _).comp t ((hphase.add hdyn).const_mul Complex.I)
  have hVR : HasDerivAt (fun s ↦ V (R s)) (fderiv ℝ V (R t) (deriv R t)) t :=
    hV.hasFDerivAt.comp_hasDerivAt t hR.hasDerivAt
  rw [adiabaticPathState_def]
  convert hexp.smul hVR using 1
  rw [add_comm, mul_comm (Complex.exp _)]

/-- Along a $C^1$ path `R` where `V` is $C^1$ and nonvanishing, the pulled-back complex Berry
connection $s \mapsto \tilde{\mathbf{A}}_V(\mathbf{R}(s))(\dot{\mathbf{R}}(s))$ is continuous. -/
theorem continuous_complexBerryConn_along {V : ParamVec → Spinor} {R : ℝ → ParamVec}
    (hR : ContDiff ℝ 1 R) (hV : ∀ s, ContDiffAt ℝ 1 V (R s)) (hVne : ∀ s, V (R s) ≠ 0) :
    Continuous fun s ↦ complexBerryConn V (R s) (deriv R s) := by
  have hVR : Continuous fun s ↦ V (R s) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hV s).continuousAt.comp hR.continuous.continuousAt
  have hfV : Continuous fun s ↦ fderiv ℝ V (R s) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((hV s).continuousAt_fderiv one_ne_zero).comp hR.continuous.continuousAt
  have hdR : Continuous (deriv R) := hR.continuous_deriv le_rfl
  have hdf : Continuous fun s ↦ fderiv ℝ V (R s) (deriv R s) := hfV.clm_apply hdR
  have hnum : Continuous fun s ↦ Complex.I * ⟪V (R s), fderiv ℝ V (R s) (deriv R s)⟫_ℂ :=
    continuous_const.mul (hVR.inner hdf)
  have hden : Continuous fun s ↦ ((‖V (R s)‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((hVR.norm).pow 2)
  have hne : ∀ s, ((‖V (R s)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun s ↦ by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (hVne s))
  exact (hnum.div hden hne).congr fun s ↦ (complexBerryConn_apply V (R s) (deriv R s)).symm

/-- The explicit Eq. (7) path-integral state `adiabaticPathState V E R` satisfies the projected
time-dependent Schrödinger equation along any $C^1$ path avoiding zeros of $V$. -/
theorem adiabaticPathState_projected_schrodinger
    (H : ParamVec → Matrix (Fin 2) (Fin 2) ℂ) (E : ParamVec → ℝ)
    (V : ParamVec → Spinor) (R : ℝ → ParamVec) {t : ℝ}
    (hR : ContDiff ℝ 1 R) (hV : ∀ s, ContDiffAt ℝ 1 V (R s)) (hVne : ∀ s, V (R s) ≠ 0)
    (hcontE : Continuous fun s ↦ E (R s))
    (heig : actSpinor (H (R t)) (V (R t)) = (E (R t) : ℂ) • V (R t)) :
    ⟪V (R t), Complex.I • deriv (adiabaticPathState V E R) t -
        actSpinor (H (R t)) (adiabaticPathState V E R t)⟫_ℂ = 0 := by
  have hcontA := continuous_complexBerryConn_along hR hV hVne
  have hVt : DifferentiableAt ℝ V (R t) := (hV t).differentiableAt one_ne_zero
  have hRt : DifferentiableAt ℝ R t := hR.differentiable one_ne_zero t
  set c : ℂ := Complex.exp (Complex.I * (adiabaticPathPhase V R t +
    ((-∫ s in (0 : ℝ)..t, E (R s) : ℝ) : ℂ)))
  have hres :
      Complex.I • deriv (adiabaticPathState V E R) t -
          actSpinor (H (R t)) (adiabaticPathState V E R t) =
        c • (Complex.I • fderiv ℝ V (R t) (deriv R t) -
          complexBerryConn V (R t) (deriv R t) • V (R t)) := by
    rw [adiabaticPathState_apply, actSpinor_smul, heig,
      (hasDerivAt_adiabaticPathState hVt hRt hcontA hcontE).deriv,
      smul_add, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
    have hI2 :
        Complex.I * (Complex.I * (complexBerryConn V (R t) (deriv R t) - (E (R t) : ℂ)) * c) =
          c * (E (R t) : ℂ) - c * complexBerryConn V (R t) (deriv R t) := by
      linear_combination (complexBerryConn V (R t) (deriv R t) - (E (R t) : ℂ)) * c * Complex.I_sq
    rw [hI2, mul_comm Complex.I c, sub_smul, smul_smul]
    abel
  have hnorm1 : (‖V (R t)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hVne t))
  rw [hres, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, complexBerryConn_apply]
  simp [hnorm1]

/-! ### 2. Radius, Eigenstate Derivatives, and Complex Berry Connection Components -/

lemma not_mem_diracStringPos_ne_zero {R : ParamVec} (hR : R ∉ diracStringPos) : R ≠ 0 :=
  fun h0 ↦ hR (by rw [mem_diracStringPos_iff, h0]; simp)

lemma not_mem_diracStringNeg_ne_zero {R : ParamVec} (hR : R ∉ diracStringNeg) : R ≠ 0 :=
  fun h0 ↦ hR (by rw [mem_diracStringNeg_iff, h0]; simp)

lemma not_mem_zAxis_not_mem_diracStringPos {R : ParamVec} (hR : R ∉ zAxis) :
    R ∉ diracStringPos := fun h ↦
  hR (mem_zAxis_iff.mpr ⟨(mem_diracStringPos_iff.mp h).1, (mem_diracStringPos_iff.mp h).2.1⟩)

lemma not_mem_zAxis_not_mem_diracStringNeg {R : ParamVec} (hR : R ∉ zAxis) :
    R ∉ diracStringNeg := fun h ↦
  hR (mem_zAxis_iff.mpr ⟨(mem_diracStringNeg_iff.mp h).1, (mem_diracStringNeg_iff.mp h).2.1⟩)

private lemma isClosed_diracString_half (P : ℝ → Prop) (hP : IsClosed {z : ℝ | P z}) :
    IsClosed {R : ParamVec | R 0 = 0 ∧ R 1 = 0 ∧ P (R 2)} := by
  rw [show {R : ParamVec | R 0 = 0 ∧ R 1 = 0 ∧ P (R 2)} =
      ({R : ParamVec | R 0 = 0} ∩ {R : ParamVec | R 1 = 0}) ∩ {R : ParamVec | P (R 2)} by
    ext R; simp [and_assoc]]
  exact ((isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)).inter
    (hP.preimage (PiLp.continuous_apply 2 _ 2))

lemma isClosed_diracStringPos : IsClosed diracStringPos := by
  rw [show diracStringPos = {R : ParamVec | R 0 = 0 ∧ R 1 = 0 ∧ R 2 ≤ 0} from
    Set.ext fun _ ↦ mem_diracStringPos_iff]
  exact isClosed_diracString_half (· ≤ 0) (isClosed_le continuous_id continuous_const)

lemma isClosed_diracStringNeg : IsClosed diracStringNeg := by
  rw [show diracStringNeg = {R : ParamVec | R 0 = 0 ∧ R 1 = 0 ∧ 0 ≤ R 2} from
    Set.ext fun _ ↦ mem_diracStringNeg_iff]
  exact isClosed_diracString_half (0 ≤ ·) (isClosed_le continuous_const continuous_id)

lemma paramRadius_add_z_pos_norm {R : ParamVec} (h : R ∉ diracStringPos) : 0 < ‖R‖ + R 2 := by
  simpa only [paramRadius_apply] using
    paramRadius_add_z_pos (by simpa [mem_diracStringPos_iff] using h)

lemma paramRadius_sub_z_pos_norm {R : ParamVec} (h : R ∉ diracStringNeg) : 0 < ‖R‖ - R 2 := by
  simpa only [paramRadius_apply] using
    paramRadius_sub_z_pos (by simpa [mem_diracStringNeg_iff] using h)

lemma coord_sq_add_sq_eq {R : ParamVec} : R 0 ^ 2 + R 1 ^ 2 = ‖R‖ ^ 2 - R 2 ^ 2 := by
  have hp : R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 = ‖R‖ ^ 2 := by
    simpa only [paramRadius_apply] using (paramRadius_sq_eq R).symm
  linarith

/-- Fréchet derivative of `paramRadius` away from the origin. -/
theorem hasFDerivAt_paramRadius {R : ParamVec} (hR : R ≠ 0) :
    HasFDerivAt paramRadius (‖R‖⁻¹ • innerSL ℝ R) R := by
  rw [show paramRadius = fun y : ParamVec ↦ ‖y‖ from funext paramRadius_def]
  exact TauCeti.hasFDerivAt_norm_of_ne hR

/-- Smoothness of `paramRadius` away from the origin. -/
theorem contDiffAt_paramRadius {n : WithTop ℕ∞} {R : ParamVec} (hR : R ≠ 0) :
    ContDiffAt ℝ n paramRadius R := by
  rw [show paramRadius = fun y : ParamVec ↦ ‖y‖ from funext paramRadius_def]
  exact contDiffAt_norm ℝ hR

lemma hasFDerivAt_coord (j : Fin 3) (R : ParamVec) :
    HasFDerivAt (fun y : ParamVec ↦ y j) (EuclideanSpace.proj j : ParamVec →L[ℝ] ℝ) R :=
  (EuclideanSpace.proj j : ParamVec →L[ℝ] ℝ).hasFDerivAt

private lemma contDiffAt_coord {n : WithTop ℕ∞} (j : Fin 3) (R : ParamVec) :
    ContDiffAt ℝ n (fun y : ParamVec ↦ y j) R :=
  (EuclideanSpace.proj j : ParamVec →L[ℝ] ℝ).contDiff.contDiffAt

lemma single_apply (k j : Fin 3) :
    (EuclideanSpace.single k (1 : ℝ) : ParamVec) j = if j = k then 1 else 0 := by
  rw [PiLp.single_apply]

lemma proj_single (j k : Fin 3) :
    (EuclideanSpace.proj j : ParamVec →L[ℝ] ℝ) (EuclideanSpace.single k 1) =
      if j = k then 1 else 0 := by
  change (EuclideanSpace.single k (1 : ℝ) : ParamVec) j = _; rw [PiLp.single_apply]

private lemma hasFDerivAt_spinor_sum {R : ParamVec} {a b c : ParamVec → ℝ}
    {da db dc : ParamVec →L[ℝ] ℝ} {v₁ v₂ v₃ : Spinor}
    (ha : HasFDerivAt a da R) (hb : HasFDerivAt b db R) (hc : HasFDerivAt c dc R) :
    HasFDerivAt (fun y ↦ a y • v₁ + b y • v₂ + c y • v₃)
      (da.smulRight v₁ + db.smulRight v₂ + dc.smulRight v₃) R :=
  ((ha.smul_const v₁).add (hb.smul_const v₂)).add (hc.smul_const v₃)

private lemma contDiffAt_spinor_sum {n : WithTop ℕ∞} {R : ParamVec} {a b c : ParamVec → ℝ}
    (ha : ContDiffAt ℝ n a R) (hb : ContDiffAt ℝ n b R) (hc : ContDiffAt ℝ n c R)
    (v₁ v₂ v₃ : Spinor) : ContDiffAt ℝ n (fun y ↦ a y • v₁ + b y • v₂ + c y • v₃) R :=
  ((ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)).add (hc.smul contDiffAt_const)

private lemma eigenStatePos_eq_smul_sum (y : ParamVec) :
    eigenStatePos y = (y 2 + ‖y‖) • WithLp.toLp 2 ![(1 : ℂ), 0] +
      y 0 • WithLp.toLp 2 ![(0 : ℂ), 1] + y 1 • WithLp.toLp 2 ![(0 : ℂ), Complex.I] := by
  ext i; fin_cases i <;> simp [eigenStatePos_zero, eigenStatePos_one, mul_comm]

private lemma eigenStateNeg_eq_smul_sum (y : ParamVec) :
    eigenStateNeg y = (y 2 - ‖y‖) • WithLp.toLp 2 ![(1 : ℂ), 0] +
      y 0 • WithLp.toLp 2 ![(0 : ℂ), 1] + y 1 • WithLp.toLp 2 ![(0 : ℂ), Complex.I] := by
  ext i; fin_cases i <;> simp [eigenStateNeg_zero, eigenStateNeg_one, mul_comm]

private lemma altEigenStatePos_eq_smul_sum (y : ParamVec) :
    altEigenStatePos y = y 0 • WithLp.toLp 2 ![(1 : ℂ), 0] +
      (-y 1) • WithLp.toLp 2 ![Complex.I, 0] + (‖y‖ - y 2) • WithLp.toLp 2 ![(0 : ℂ), 1] := by
  ext i; fin_cases i <;>
    simp [altEigenStatePos_zero, altEigenStatePos_one, sub_eq_add_neg, mul_comm]

private lemma altEigenStateNeg_eq_smul_sum (y : ParamVec) :
    altEigenStateNeg y = (-y 0) • WithLp.toLp 2 ![(1 : ℂ), 0] +
      y 1 • WithLp.toLp 2 ![Complex.I, 0] + (‖y‖ + y 2) • WithLp.toLp 2 ![(0 : ℂ), 1] := by
  ext i; fin_cases i <;> simp [altEigenStateNeg_zero, altEigenStateNeg_one, mul_comm]

/-- Fréchet derivative of `eigenStatePos` away from the origin. -/
theorem hasFDerivAt_eigenStatePos {R : ParamVec} (hR : R ≠ 0) :
    HasFDerivAt eigenStatePos
      (((EuclideanSpace.proj 2 : ParamVec →L[ℝ] ℝ) + ‖R‖⁻¹ • innerSL ℝ R).smulRight
          (WithLp.toLp 2 ![(1 : ℂ), 0]) +
        (EuclideanSpace.proj 0 : ParamVec →L[ℝ] ℝ).smulRight (WithLp.toLp 2 ![(0 : ℂ), 1]) +
        (EuclideanSpace.proj 1 : ParamVec →L[ℝ] ℝ).smulRight
          (WithLp.toLp 2 ![(0 : ℂ), Complex.I])) R := by
  rw [show eigenStatePos = _ from funext eigenStatePos_eq_smul_sum]
  exact hasFDerivAt_spinor_sum ((hasFDerivAt_coord 2 R).add (TauCeti.hasFDerivAt_norm_of_ne hR))
    (hasFDerivAt_coord 0 R) (hasFDerivAt_coord 1 R)

/-- Fréchet derivative of `eigenStateNeg` away from the origin. -/
theorem hasFDerivAt_eigenStateNeg {R : ParamVec} (hR : R ≠ 0) :
    HasFDerivAt eigenStateNeg
      (((EuclideanSpace.proj 2 : ParamVec →L[ℝ] ℝ) - ‖R‖⁻¹ • innerSL ℝ R).smulRight
          (WithLp.toLp 2 ![(1 : ℂ), 0]) +
        (EuclideanSpace.proj 0 : ParamVec →L[ℝ] ℝ).smulRight (WithLp.toLp 2 ![(0 : ℂ), 1]) +
        (EuclideanSpace.proj 1 : ParamVec →L[ℝ] ℝ).smulRight
          (WithLp.toLp 2 ![(0 : ℂ), Complex.I])) R := by
  rw [show eigenStateNeg = _ from funext eigenStateNeg_eq_smul_sum]
  exact hasFDerivAt_spinor_sum ((hasFDerivAt_coord 2 R).sub (TauCeti.hasFDerivAt_norm_of_ne hR))
    (hasFDerivAt_coord 0 R) (hasFDerivAt_coord 1 R)

/-- Fréchet derivative of `altEigenStatePos` away from the origin. -/
theorem hasFDerivAt_altEigenStatePos {R : ParamVec} (hR : R ≠ 0) :
    HasFDerivAt altEigenStatePos
      ((EuclideanSpace.proj 0 : ParamVec →L[ℝ] ℝ).smulRight (WithLp.toLp 2 ![(1 : ℂ), 0]) +
        (-(EuclideanSpace.proj 1 : ParamVec →L[ℝ] ℝ)).smulRight (WithLp.toLp 2 ![Complex.I, 0]) +
        (‖R‖⁻¹ • innerSL ℝ R - (EuclideanSpace.proj 2 : ParamVec →L[ℝ] ℝ)).smulRight
          (WithLp.toLp 2 ![(0 : ℂ), 1])) R := by
  rw [show altEigenStatePos = _ from funext altEigenStatePos_eq_smul_sum]
  exact hasFDerivAt_spinor_sum (hasFDerivAt_coord 0 R) (hasFDerivAt_coord 1 R).neg
    ((TauCeti.hasFDerivAt_norm_of_ne hR).sub (hasFDerivAt_coord 2 R))

/-- Fréchet derivative of `altEigenStateNeg` away from the origin. -/
theorem hasFDerivAt_altEigenStateNeg {R : ParamVec} (hR : R ≠ 0) :
    HasFDerivAt altEigenStateNeg
      ((-(EuclideanSpace.proj 0 : ParamVec →L[ℝ] ℝ)).smulRight (WithLp.toLp 2 ![(1 : ℂ), 0]) +
        (EuclideanSpace.proj 1 : ParamVec →L[ℝ] ℝ).smulRight (WithLp.toLp 2 ![Complex.I, 0]) +
        (‖R‖⁻¹ • innerSL ℝ R + (EuclideanSpace.proj 2 : ParamVec →L[ℝ] ℝ)).smulRight
          (WithLp.toLp 2 ![(0 : ℂ), 1])) R := by
  rw [show altEigenStateNeg = _ from funext altEigenStateNeg_eq_smul_sum]
  exact hasFDerivAt_spinor_sum (hasFDerivAt_coord 0 R).neg (hasFDerivAt_coord 1 R)
    ((TauCeti.hasFDerivAt_norm_of_ne hR).add (hasFDerivAt_coord 2 R))

/-- Smoothness of `eigenStatePos` away from the origin. -/
theorem contDiffAt_eigenStatePos {n : WithTop ℕ∞} {R : ParamVec} (hR : R ≠ 0) :
    ContDiffAt ℝ n eigenStatePos R := by
  rw [show eigenStatePos = _ from funext eigenStatePos_eq_smul_sum]
  exact contDiffAt_spinor_sum ((contDiffAt_coord 2 R).add (contDiffAt_norm ℝ hR))
    (contDiffAt_coord 0 R) (contDiffAt_coord 1 R) _ _ _

/-- Smoothness of `eigenStateNeg` away from the origin. -/
theorem contDiffAt_eigenStateNeg {n : WithTop ℕ∞} {R : ParamVec} (hR : R ≠ 0) :
    ContDiffAt ℝ n eigenStateNeg R := by
  rw [show eigenStateNeg = _ from funext eigenStateNeg_eq_smul_sum]
  exact contDiffAt_spinor_sum ((contDiffAt_coord 2 R).sub (contDiffAt_norm ℝ hR))
    (contDiffAt_coord 0 R) (contDiffAt_coord 1 R) _ _ _

/-- Smoothness of `altEigenStatePos` away from the origin. -/
theorem contDiffAt_altEigenStatePos {n : WithTop ℕ∞} {R : ParamVec} (hR : R ≠ 0) :
    ContDiffAt ℝ n altEigenStatePos R := by
  rw [show altEigenStatePos = _ from funext altEigenStatePos_eq_smul_sum]
  exact contDiffAt_spinor_sum (contDiffAt_coord 0 R) (contDiffAt_coord 1 R).neg
    ((contDiffAt_norm ℝ hR).sub (contDiffAt_coord 2 R)) _ _ _

/-- Smoothness of `altEigenStateNeg` away from the origin. -/
theorem contDiffAt_altEigenStateNeg {n : WithTop ℕ∞} {R : ParamVec} (hR : R ≠ 0) :
    ContDiffAt ℝ n altEigenStateNeg R := by
  rw [show altEigenStateNeg = _ from funext altEigenStateNeg_eq_smul_sum]
  exact contDiffAt_spinor_sum (contDiffAt_coord 0 R).neg (contDiffAt_coord 1 R)
    ((contDiffAt_norm ℝ hR).add (contDiffAt_coord 2 R)) _ _ _

private lemma fderiv_eigenStatePos_apply {R : ParamVec} (hR : R ≠ 0) (v : ParamVec) :
    fderiv ℝ eigenStatePos R v =
      WithLp.toLp 2 ![((v 2 + ⟪R, v⟫_ℝ / ‖R‖ : ℝ) : ℂ), (v 0 : ℂ) + (v 1 : ℂ) * Complex.I] := by
  rw [(hasFDerivAt_eigenStatePos hR).fderiv]; ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm]

private lemma fderiv_eigenStateNeg_apply {R : ParamVec} (hR : R ≠ 0) (v : ParamVec) :
    fderiv ℝ eigenStateNeg R v =
      WithLp.toLp 2 ![((v 2 - ⟪R, v⟫_ℝ / ‖R‖ : ℝ) : ℂ), (v 0 : ℂ) + (v 1 : ℂ) * Complex.I] := by
  rw [(hasFDerivAt_eigenStateNeg hR).fderiv]; ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm]

lemma fderiv_altEigenStatePos_apply {R : ParamVec} (hR : R ≠ 0) (v : ParamVec) :
    fderiv ℝ altEigenStatePos R v =
      WithLp.toLp 2 ![(v 0 : ℂ) - (v 1 : ℂ) * Complex.I, ((⟪R, v⟫_ℝ / ‖R‖ - v 2 : ℝ) : ℂ)] := by
  rw [(hasFDerivAt_altEigenStatePos hR).fderiv]
  ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm, sub_eq_add_neg]

/-- Directional derivative of `altEigenStateNeg` away from the origin. -/
lemma fderiv_altEigenStateNeg_apply {R : ParamVec} (hR : R ≠ 0) (v : ParamVec) :
    fderiv ℝ altEigenStateNeg R v =
      WithLp.toLp 2 ![-(v 0 : ℂ) + (v 1 : ℂ) * Complex.I, ((⟪R, v⟫_ℝ / ‖R‖ + v 2 : ℝ) : ℂ)] := by
  rw [(hasFDerivAt_altEigenStateNeg hR).fderiv]
  ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm]

private lemma unprojected_firstOrder_false_of_coord1_zero {V : ParamVec → Spinor}
    {R v : ParamVec} (hV1 : V R 1 = 0) (hd1 : fderiv ℝ V R v 1 = 1) :
    ¬ ∃ c : ℂ, c • V R = Complex.I • fderiv ℝ V R v := by
  rintro ⟨c, hc⟩
  have hcoord1 := congrArg (fun ψ : Spinor ↦ ψ 1) hc
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hV1, hd1, mul_zero,
    mul_one] at hcoord1
  exact Complex.I_ne_zero hcoord1.symm

/-- Counterexample showing the unprojected first-order proportionality equation fails for
`eigenStatePos` at `(0, 0, 1)` along `(1, 0, 0)`. -/
theorem unprojected_firstOrder_false_at_unitZ :
    let R : ParamVec := WithLp.toLp 2 ![0, 0, 1]
    let v : ParamVec := WithLp.toLp 2 ![1, 0, 0]
    ¬ ∃ c : ℂ, c • eigenStatePos R = Complex.I • fderiv ℝ eigenStatePos R v := by
  intro R v
  have hR : R ≠ 0 := fun h0 ↦ by simpa [R] using congrArg (fun x : ParamVec ↦ x 2) h0
  refine unprojected_firstOrder_false_of_coord1_zero (by simp [R]) ?_
  rw [fderiv_eigenStatePos_apply hR v]; simp [v]

/-- Counterexample showing the unprojected first-order proportionality equation fails for
`eigenStateNeg` at `(0, 0, -1)` along `(1, 0, 0)`. -/
theorem unprojected_firstOrder_neg_false_at_negUnitZ :
    let R : ParamVec := WithLp.toLp 2 ![0, 0, -1]
    let v : ParamVec := WithLp.toLp 2 ![1, 0, 0]
    ¬ ∃ c : ℂ, c • eigenStateNeg R = Complex.I • fderiv ℝ eigenStateNeg R v := by
  intro R v
  have hR : R ≠ 0 := fun h0 ↦ by simpa [R] using congrArg (fun x : ParamVec ↦ x 2) h0
  refine unprojected_firstOrder_false_of_coord1_zero (by simp [R]) ?_
  rw [fderiv_eigenStateNeg_apply hR v]; simp [v]

/-- Counterexample showing no continuous $\mathbb{R}$-linear map $L : \mathbb{R}^3 \to \mathbb{C}$
satisfies the unprojected first-order equation
$L(\mathbf{v}) |V_+(\mathbf{R})\rangle = i D_{\mathbf{v}} |V_+(\mathbf{R})\rangle$ for all
$\mathbf{v} \in \mathbb{R}^3$ at $\mathbf{R} = (0, 0, 1)$. -/
theorem unprojected_firstOrder_linearMap_false_at_unitZ :
    let R : ParamVec := WithLp.toLp 2 ![0, 0, 1]
    ¬ ∃ L : ParamVec →L[ℝ] ℂ, ∀ v : ParamVec,
        L v • eigenStatePos R = Complex.I • fderiv ℝ eigenStatePos R v := by
  intro R ⟨L, hL⟩
  exact unprojected_firstOrder_false_at_unitZ ⟨L (WithLp.toLp 2 ![1, 0, 0]), hL _⟩

/-- Counterexample showing no continuous $\mathbb{R}$-linear map $L : \mathbb{R}^3 \to \mathbb{C}$
satisfies the unprojected first-order equation
$L(\mathbf{v}) |V_-(\mathbf{R})\rangle = i D_{\mathbf{v}} |V_-(\mathbf{R})\rangle$ for all
$\mathbf{v} \in \mathbb{R}^3$ at $\mathbf{R} = (0, 0, -1)$. -/
theorem unprojected_firstOrder_linearMap_false_at_negUnitZ :
    let R : ParamVec := WithLp.toLp 2 ![0, 0, -1]
    ¬ ∃ L : ParamVec →L[ℝ] ℂ, ∀ v : ParamVec,
        L v • eigenStateNeg R = Complex.I • fderiv ℝ eigenStateNeg R v := by
  intro R ⟨L, hL⟩
  exact unprojected_firstOrder_neg_false_at_negUnitZ ⟨L (WithLp.toLp 2 ![1, 0, 0]), hL _⟩

private lemma eigenStatePos_norm_sq_eq {R : ParamVec} :
    ‖eigenStatePos R‖ ^ 2 = 2 * ‖R‖ * (‖R‖ + R 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, eigenStatePos_zero, eigenStatePos_one]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I]; linarith [coord_sq_add_sq_eq (R := R)]

private lemma eigenStateNeg_norm_sq_eq {R : ParamVec} :
    ‖eigenStateNeg R‖ ^ 2 = 2 * ‖R‖ * (‖R‖ - R 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, eigenStateNeg_zero, eigenStateNeg_one]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I]; linarith [coord_sq_add_sq_eq (R := R)]

lemma altEigenStatePos_norm_sq_eq {R : ParamVec} :
    ‖altEigenStatePos R‖ ^ 2 = 2 * ‖R‖ * (‖R‖ - R 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, altEigenStatePos_zero, altEigenStatePos_one]
  rw [show (R 0 : ℂ) - (R 1 : ℂ) * Complex.I = (R 0 : ℂ) + ((-R 1 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; linarith [coord_sq_add_sq_eq (R := R)]

/-- Squared Euclidean norm of `altEigenStateNeg`. -/
lemma altEigenStateNeg_norm_sq_eq {R : ParamVec} :
    ‖altEigenStateNeg R‖ ^ 2 = 2 * ‖R‖ * (‖R‖ + R 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, altEigenStateNeg_zero, altEigenStateNeg_one]
  rw [show -(R 0 : ℂ) + (R 1 : ℂ) * Complex.I = ((-R 0 : ℝ) : ℂ) + (R 1 : ℂ) * Complex.I by
    push_cast; ring, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; linarith [coord_sq_add_sq_eq (R := R)]

private lemma ne_zero_of_norm_sq_pos {v : Spinor} (h : 0 < ‖v‖ ^ 2) : v ≠ 0 :=
  norm_ne_zero_iff.mp fun h0 ↦ by simp [h0] at h

lemma eigenStatePos_ne_zero_of_notMem {R : ParamVec} (hR : R ∉ diracStringPos) :
    eigenStatePos R ≠ 0 := ne_zero_of_norm_sq_pos (by
  have h1 := paramRadius_add_z_pos_norm hR
  have h2 := norm_pos_iff.mpr (not_mem_diracStringPos_ne_zero hR)
  rw [eigenStatePos_norm_sq_eq]; positivity)

lemma eigenStateNeg_ne_zero_of_notMem {R : ParamVec} (hR : R ∉ diracStringNeg) :
    eigenStateNeg R ≠ 0 := ne_zero_of_norm_sq_pos (by
  have h1 := paramRadius_sub_z_pos_norm hR
  have h2 := norm_pos_iff.mpr (not_mem_diracStringNeg_ne_zero hR)
  rw [eigenStateNeg_norm_sq_eq]; positivity)

lemma altEigenStatePos_ne_zero_of_notMem {R : ParamVec} (hR : R ∉ diracStringNeg) :
    altEigenStatePos R ≠ 0 := ne_zero_of_norm_sq_pos (by
  have h1 := paramRadius_sub_z_pos_norm hR
  have h2 := norm_pos_iff.mpr (not_mem_diracStringNeg_ne_zero hR)
  rw [altEigenStatePos_norm_sq_eq]; positivity)

/-- Nonvanishing of `altEigenStateNeg` away from `diracStringPos`. -/
lemma altEigenStateNeg_ne_zero_of_notMem {R : ParamVec} (hR : R ∉ diracStringPos) :
    altEigenStateNeg R ≠ 0 := ne_zero_of_norm_sq_pos (by
  have h1 := paramRadius_add_z_pos_norm hR
  have h2 := norm_pos_iff.mpr (not_mem_diracStringPos_ne_zero hR)
  rw [altEigenStateNeg_norm_sq_eq]; positivity)

private lemma mul_I_div_eq_ofReal_add_I {u v x y d : ℝ} (hd : d ≠ 0)
    (hre : -v = x * d) (him : u = y * d) :
    Complex.I * ((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ) = (x : ℂ) + Complex.I * (y : ℂ) := by
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hd)]; apply Complex.ext <;> simp [hre, him]

private lemma inner_spinor_pair (a d e f b c : ℝ) :
    (a : ℂ) * (d : ℂ) + ((e : ℂ) + (f : ℂ) * Complex.I) * ((b : ℂ) + (c : ℂ) * -Complex.I) =
      ((a * d + e * b + f * c : ℝ) : ℂ) + ((f * b - e * c : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp <;> ring

private lemma complexBerryConn_eigenState_signed {s : ℝ} (hs : s = 1 ∨ s = -1)
    {R : ParamVec} (hrpos : 0 < ‖R‖) (hzpos : 0 < ‖R‖ + s * R 2) (k : Fin 3) :
    Complex.I *
        (((((if (2 : Fin 3) = k then (1 : ℝ) else 0) + s * (R k / ‖R‖)) * (R 2 + s * ‖R‖) +
            (if (0 : Fin 3) = k then 1 else 0) * R 0 +
            (if (1 : Fin 3) = k then 1 else 0) * R 1 : ℝ) : ℂ) +
          (((if (1 : Fin 3) = k then (1 : ℝ) else 0) * R 0 -
            (if (0 : Fin 3) = k then 1 else 0) * R 1 : ℝ) : ℂ) * Complex.I) /
        ((2 * ‖R‖ * (‖R‖ + s * R 2) : ℝ) : ℂ) =
      ![((R 1 / (2 * ‖R‖ * (‖R‖ + s * R 2)) : ℝ) : ℂ) +
          Complex.I * ((R 0 * (2 * ‖R‖ + s * R 2) /
            (2 * ‖R‖ ^ 2 * (‖R‖ + s * R 2)) : ℝ) : ℂ),
        ((-R 0 / (2 * ‖R‖ * (‖R‖ + s * R 2)) : ℝ) : ℂ) +
          Complex.I * ((R 1 * (2 * ‖R‖ + s * R 2) /
            (2 * ‖R‖ ^ 2 * (‖R‖ + s * R 2)) : ℝ) : ℂ),
        Complex.I * ((s * (‖R‖ + s * R 2) / (2 * ‖R‖ ^ 2) : ℝ) : ℂ)] k := by
  have hd : 2 * ‖R‖ * (‖R‖ + s * R 2) ≠ 0 := by positivity
  revert k; refine fin3_cases ?_ ?_ ?_
  · refine mul_I_div_eq_ofReal_add_I hd (by norm_num; field_simp [hd]) ?_
    norm_num; field_simp [hd, hrpos.ne', hzpos.ne']; rcases hs with rfl | rfl <;> ring
  · refine mul_I_div_eq_ofReal_add_I hd (by norm_num; field_simp [hd]) ?_
    norm_num; field_simp [hd, hrpos.ne', hzpos.ne']; rcases hs with rfl | rfl <;> ring
  · rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      show Complex.I * ((s * (‖R‖ + s * R 2) / (2 * ‖R‖ ^ 2) : ℝ) : ℂ) =
        ((0 : ℝ) : ℂ) + Complex.I * ((s * (‖R‖ + s * R 2) / (2 * ‖R‖ ^ 2) : ℝ) : ℂ) by simp]
    refine mul_I_div_eq_ofReal_add_I hd (by norm_num) ?_
    norm_num; field_simp [hd, hrpos.ne', hzpos.ne']; rcases hs with rfl | rfl <;> ring

/-- Explicit components of the complex Berry connection for `eigenStatePos` off `diracStringPos`. -/
theorem complexBerryConn_eigenStatePos_eq {R : ParamVec} (hR : R ∉ diracStringPos) (k : Fin 3) :
    complexBerryConn eigenStatePos R (EuclideanSpace.single k 1) = complexBerryConnPosComp R k := by
  have hne := not_mem_diracStringPos_ne_zero hR
  have hrpos : 0 < ‖R‖ := norm_pos_iff.mpr hne
  have hzpos := paramRadius_add_z_pos_norm hR
  rw [complexBerryConn_apply, eigenStatePos_norm_sq_eq, fderiv_eigenStatePos_apply hne,
    PiLp.inner_apply, Fin.sum_univ_two, eigenStatePos_zero, eigenStatePos_one,
    EuclideanSpace.inner_single_right]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Matrix.cons_val_zero, Matrix.cons_val_one, single_apply]
  rw [inner_spinor_pair]
  have hmain := complexBerryConn_eigenState_signed (s := 1) (Or.inl rfl) hrpos
    (by simpa only [one_mul] using hzpos) k
  simp only [one_mul] at hmain; rw [hmain]; clear hmain; revert k
  refine fin3_cases (by rw [complexBerryConnPosComp_zero]; rfl)
    (by rw [complexBerryConnPosComp_one]; rfl) ?_
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, complexBerryConnPosComp_two]
  congr 2; field_simp [hzpos.ne']

/-- Explicit components of the complex Berry connection for `eigenStateNeg` off `diracStringNeg`. -/
theorem complexBerryConn_eigenStateNeg_eq {R : ParamVec} (hR : R ∉ diracStringNeg) (k : Fin 3) :
    complexBerryConn eigenStateNeg R (EuclideanSpace.single k 1) = complexBerryConnNegComp R k := by
  have hne := not_mem_diracStringNeg_ne_zero hR
  have hrpos : 0 < ‖R‖ := norm_pos_iff.mpr hne
  have hzpos := paramRadius_sub_z_pos_norm hR
  rw [complexBerryConn_apply, eigenStateNeg_norm_sq_eq, fderiv_eigenStateNeg_apply hne,
    PiLp.inner_apply, Fin.sum_univ_two, eigenStateNeg_zero, eigenStateNeg_one,
    EuclideanSpace.inner_single_right]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Matrix.cons_val_zero, Matrix.cons_val_one, single_apply]
  rw [inner_spinor_pair]
  have hmain := complexBerryConn_eigenState_signed (s := -1) (Or.inr rfl) hrpos
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hzpos) k
  simp only [neg_one_mul, ← sub_eq_add_neg] at hmain; rw [hmain]; clear hmain; revert k
  refine fin3_cases (by rw [complexBerryConnNegComp_zero]; rfl)
    (by rw [complexBerryConnNegComp_one]; rfl) ?_
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, complexBerryConnNegComp_two,
    neg_div, Complex.ofReal_neg]

/-! ### 3. Pure-Gradient Imaginary Part, Curl-Free Property, and Real Berry Connections -/

private lemma log_norm_spinor_eq (V : ParamVec → Spinor) :
    (fun x ↦ Real.log ‖V x‖) = fun x ↦ (1 / 2 : ℝ) * Real.log (⟪V x, V x⟫_ℂ).re := by
  funext x
  have hre : (⟪V x, V x⟫_ℂ).re = ‖V x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [hre, Real.log_pow]; ring

private lemma hasFDerivAt_norm_sq_self (x : Spinor) :
    HasFDerivAt (fun z : Spinor ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : Spinor ↦ ‖x + h‖ ^ 2 - ‖x‖ ^ 2 -
      ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)) h) =
      fun h : Spinor ↦ ‖h‖ ^ 2 := by
    ext h; rw [@norm_add_sq ℂ Spinor _ _ _ x h]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
      smul_eq_mul, RCLike.re_to_complex]; ring
  rw [heq, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.closedBall_mem_nhds (0 : Spinor) hc] with h hh
  rw [Metric.mem_closedBall, dist_zero_right] at hh; rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg h)

/-- The imaginary part of the complex Berry connection equals the derivative of $\log \|V\|$. -/
theorem complexBerryConn_im_eq_fderiv_log_norm {V : ParamVec → Spinor} {R : ParamVec}
    (hV : DifferentiableAt ℝ V R) (hVne : V R ≠ 0) (v : ParamVec) :
    (complexBerryConn V R v).im = fderiv ℝ (fun x ↦ Real.log ‖V x‖) R v := by
  have hnorm2 : ‖V R‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hVne)
  have hsq := (hasFDerivAt_norm_sq_self (V R)).comp R hV.hasFDerivAt
  have hlog := ((Real.hasDerivAt_log hnorm2).comp_hasFDerivAt R hsq).const_smul (1 / 2 : ℝ)
  rw [show (fun x ↦ Real.log ‖V x‖) = (1 / 2 : ℝ) • Real.log ∘ (fun z : Spinor ↦ ‖z‖ ^ 2) ∘ V from
    funext fun x ↦ by simp [Real.log_pow], hlog.fderiv, complexBerryConn_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, Complex.reCLM_apply,
    smul_eq_mul, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.mul_im]
  field_simp [hnorm2]; ring

/-- If a differentiable spinor field `V` has constant nonzero norm on a neighborhood of `R`, then
the imaginary part of its complex Berry connection vanishes at `R`. -/
theorem complexBerryConn_im_eq_zero_of_const_norm {V : ParamVec → Spinor} {R : ParamVec} {c : ℝ}
    (hV : DifferentiableAt ℝ V R) (hc : c ≠ 0) (hnorm : ∀ᶠ x in 𝓝 R, ‖V x‖ = c) (v : ParamVec) :
    (complexBerryConn V R v).im = 0 := by
  have hVne : V R ≠ 0 := norm_ne_zero_iff.mp (hnorm.self_of_nhds.trans_ne hc)
  have hlog : (fun x ↦ Real.log ‖V x‖) =ᶠ[𝓝 R] fun _ ↦ Real.log c :=
    hnorm.mono fun _ hx ↦ congrArg Real.log hx
  rw [complexBerryConn_im_eq_fderiv_log_norm hV hVne v, hlog.fderiv_eq, fderiv_const_apply,
    zero_apply]

/-- For a differentiable locally normalized spinor field `V` ($\|V(\mathbf{x})\| = 1$ on a
neighborhood of `R`), the imaginary part of its complex Berry connection vanishes at `R`. -/
theorem complexBerryConn_im_eq_zero_of_norm_eq_one {V : ParamVec → Spinor} {R : ParamVec}
    (hV : DifferentiableAt ℝ V R) (hnorm : ∀ᶠ x in 𝓝 R, ‖V x‖ = 1) (v : ParamVec) :
    (complexBerryConn V R v).im = 0 :=
  complexBerryConn_im_eq_zero_of_const_norm hV one_ne_zero hnorm v

lemma vecCurl_congr_nhds {u v : ParamVec → ParamVec} {R : ParamVec} (huv : u =ᶠ[𝓝 R] v) :
    VectorCalculus3D.curl3D u R = VectorCalculus3D.curl3D v R := by
  have hc : ∀ k : Fin 3, (fun y ↦ u y k) =ᶠ[𝓝 R] (fun y ↦ v y k) :=
    fun k ↦ huv.mono fun y hy ↦ congrArg (fun w : ParamVec ↦ w k) hy
  ext m
  revert m
  refine fin3_cases ?_ ?_ ?_
  · rw [VectorCalculus3D.curl3D_apply_zero, VectorCalculus3D.curl3D_apply_zero,
      VectorCalculus3D.partialDeriv3D_apply, VectorCalculus3D.partialDeriv3D_apply,
      VectorCalculus3D.partialDeriv3D_apply, VectorCalculus3D.partialDeriv3D_apply,
      (hc 2).fderiv_eq, (hc 1).fderiv_eq]
  · rw [VectorCalculus3D.curl3D_apply_one, VectorCalculus3D.curl3D_apply_one,
      VectorCalculus3D.partialDeriv3D_apply, VectorCalculus3D.partialDeriv3D_apply,
      VectorCalculus3D.partialDeriv3D_apply, VectorCalculus3D.partialDeriv3D_apply,
      (hc 0).fderiv_eq, (hc 2).fderiv_eq]
  · rw [VectorCalculus3D.curl3D_apply_two, VectorCalculus3D.curl3D_apply_two,
      VectorCalculus3D.partialDeriv3D_apply, VectorCalculus3D.partialDeriv3D_apply,
      VectorCalculus3D.partialDeriv3D_apply, VectorCalculus3D.partialDeriv3D_apply,
      (hc 1).fderiv_eq, (hc 0).fderiv_eq]

lemma vecCurl_fderiv_eq_zero {g : ParamVec → ℝ} {R : ParamVec} (hg : ContDiffAt ℝ 2 g R) :
    VectorCalculus3D.curl3D
        (fun x ↦ WithLp.toLp 2 fun k ↦ fderiv ℝ g x (EuclideanSpace.single k 1)) R = 0 := by
  rw [show (fun x ↦ WithLp.toLp 2 fun k ↦ fderiv ℝ g x (EuclideanSpace.single k 1)) =
      VectorCalculus3D.grad3D g from by
    funext x
    rw [VectorCalculus3D.grad3D_def]
    simp only [VectorCalculus3D.partialDeriv3D_apply, VectorCalculus3D.basisVec3D_def]]
  exact VectorCalculus3D.curl3D_grad3D hg

lemma contDiffAt_log_norm_spinor {V : ParamVec → Spinor} {R : ParamVec}
    (hV : ContDiffAt ℝ 2 V R) (hVne : V R ≠ 0) : ContDiffAt ℝ 2 (fun x ↦ Real.log ‖V x‖) R := by
  have hpos : (⟪V R, V R⟫_ℂ).re ≠ 0 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hVne)
  rw [log_norm_spinor_eq V]
  exact ((Real.contDiffAt_log.mpr hpos).comp R
    (Complex.reCLM.contDiff.contDiffAt.comp R (hV.inner ℂ hV))).const_smul (1 / 2 : ℝ)

/-- For any $C^2$ nonvanishing spinor field $V$, the imaginary part of its complex Berry
connection has vanishing curl (`VectorCalculus3D.curl3D`). -/
theorem vecCurl_complexBerryConn_im_eq_zero {V : ParamVec → Spinor} {R : ParamVec}
    (hV : ContDiffAt ℝ 2 V R) (hVne : V R ≠ 0) :
    VectorCalculus3D.curl3D
        (fun x ↦ WithLp.toLp 2 fun k ↦ (complexBerryConn V x (EuclideanSpace.single k 1)).im) R =
      0 := by
  have heq : (fun x ↦ WithLp.toLp 2 fun k ↦ (complexBerryConn V x (EuclideanSpace.single k 1)).im)
      =ᶠ[𝓝 R] (fun x ↦ WithLp.toLp 2 fun k ↦
        fderiv ℝ (fun y ↦ Real.log ‖V y‖) x (EuclideanSpace.single k 1)) := by
    filter_upwards [hV.eventually (by simp), hV.continuousAt.eventually_ne hVne] with x hx hne
    ext k; exact complexBerryConn_im_eq_fderiv_log_norm (hx.differentiableAt (by simp)) hne _
  rw [vecCurl_congr_nhds heq]; exact vecCurl_fderiv_eq_zero (contDiffAt_log_norm_spinor hV hVne)

private lemma ofReal_add_I_re (x y : ℝ) : ((x : ℂ) + Complex.I * (y : ℂ)).re = x := by simp

private lemma I_mul_ofReal_re (y : ℝ) : (Complex.I * (y : ℂ)).re = 0 := by simp

/-- The real part of `complexBerryConn eigenStatePos` equals `berryConnPos` off `diracStringPos`. -/
theorem complexBerryConn_eigenStatePos_re {R : ParamVec} (hR : R ∉ diracStringPos) (k : Fin 3) :
    (complexBerryConn eigenStatePos R (EuclideanSpace.single k 1)).re = berryConnPos R k := by
  rw [complexBerryConn_eigenStatePos_eq hR k]; revert k; refine fin3_cases ?_ ?_ ?_
  · rw [complexBerryConnPosComp_zero, berryConnPos_zero, ofReal_add_I_re]
  · rw [complexBerryConnPosComp_one, berryConnPos_one, ofReal_add_I_re]
  · rw [complexBerryConnPosComp_two, berryConnPos_two, I_mul_ofReal_re]

/-- The real part of `complexBerryConn eigenStateNeg` equals `berryConnNeg` off `diracStringNeg`. -/
theorem complexBerryConn_eigenStateNeg_re {R : ParamVec} (hR : R ∉ diracStringNeg) (k : Fin 3) :
    (complexBerryConn eigenStateNeg R (EuclideanSpace.single k 1)).re = berryConnNeg R k := by
  rw [complexBerryConn_eigenStateNeg_eq hR k]; revert k; refine fin3_cases ?_ ?_ ?_
  · rw [complexBerryConnNegComp_zero, berryConnNeg_zero, ofReal_add_I_re]
  · rw [complexBerryConnNegComp_one, berryConnNeg_one, ofReal_add_I_re]
  · rw [complexBerryConnNegComp_two, berryConnNeg_two, ← Complex.ofReal_neg, I_mul_ofReal_re]

private lemma vecCurl_comp_im_eq_zero {V : ParamVec → Spinor} {f : ParamVec → Fin 3 → ℂ}
    {S : Set ParamVec} {R : ParamVec} (hR : R ∉ S) (hS : IsClosed S)
    (hV : ContDiffAt ℝ 2 V R) (hVne : V R ≠ 0)
    (heq : ∀ x ∉ S, ∀ k : Fin 3, f x k = complexBerryConn V x (EuclideanSpace.single k 1)) :
    VectorCalculus3D.curl3D (fun x ↦ WithLp.toLp 2 fun k ↦ (f x k).im) R = 0 := by
  refine (vecCurl_congr_nhds ?_).trans (vecCurl_complexBerryConn_im_eq_zero hV hVne)
  filter_upwards [hS.isOpen_compl.mem_nhds hR] with x hx; ext k; simp only [heq x hx k]

/-- The imaginary part of `complexBerryConnPosComp` has vanishing curl off `diracStringPos`. -/
theorem vecCurl_complexBerryConnPosComp_im_eq_zero {R : ParamVec} (hR : R ∉ diracStringPos) :
    VectorCalculus3D.curl3D
        (fun x ↦ WithLp.toLp 2 fun k ↦ (complexBerryConnPosComp x k).im) R = 0 :=
  vecCurl_comp_im_eq_zero hR isClosed_diracStringPos
    (contDiffAt_eigenStatePos (not_mem_diracStringPos_ne_zero hR))
    (eigenStatePos_ne_zero_of_notMem hR)
    (fun _ hx k ↦ (complexBerryConn_eigenStatePos_eq hx k).symm)

/-- The imaginary part of `complexBerryConnNegComp` has vanishing curl off `diracStringNeg`. -/
theorem vecCurl_complexBerryConnNegComp_im_eq_zero {R : ParamVec} (hR : R ∉ diracStringNeg) :
    VectorCalculus3D.curl3D
        (fun x ↦ WithLp.toLp 2 fun k ↦ (complexBerryConnNegComp x k).im) R = 0 :=
  vecCurl_comp_im_eq_zero hR isClosed_diracStringNeg
    (contDiffAt_eigenStateNeg (not_mem_diracStringNeg_ne_zero hR))
    (eigenStateNeg_ne_zero_of_notMem hR)
    (fun _ hx k ↦ (complexBerryConn_eigenStateNeg_eq hx k).symm)

/-! ### 4. Path-Integral Norm Preservation, Chain Rule, and Phase-Gauge Shift -/

private lemma hasFDerivAt_log_norm_spinor {V : ParamVec → Spinor} {R : ParamVec}
    (hV : DifferentiableAt ℝ V R) (hVne : V R ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ Real.log ‖V x‖) R := by
  have hnorm2 : ‖V R‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hVne)
  have hsq := (hasFDerivAt_norm_sq_self (V R)).comp R hV.hasFDerivAt
  have hlog := ((Real.hasDerivAt_log hnorm2).comp_hasFDerivAt R hsq).const_smul (1 / 2 : ℝ)
  rw [show (fun x ↦ Real.log ‖V x‖) =
      (1 / 2 : ℝ) • Real.log ∘ (fun z : Spinor ↦ ‖z‖ ^ 2) ∘ V from
    funext fun x ↦ by simp [Real.log_pow]]
  exact hlog.differentiableAt

/-- Along any differentiable path `R` avoiding zeros of `V`, the imaginary part of the
path-integral complex Berry phase equals $\log \|V(\mathbf{R}(t))\| - \log \|V(\mathbf{R}(0))\|$.
-/
theorem adiabaticPathPhase_im_eq_log_norm_sub {V : ParamVec → Spinor} {R : ℝ → ParamVec} {t : ℝ}
    (hV : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ V (R s))
    (hVne : ∀ s ∈ Set.uIcc 0 t, V (R s) ≠ 0)
    (hR : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ R s)
    (hcont : ContinuousOn (fun s ↦ complexBerryConn V (R s) (deriv R s)) (Set.uIcc 0 t)) :
    (adiabaticPathPhase V R t).im = Real.log ‖V (R t)‖ - Real.log ‖V (R 0)‖ := by
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun u ↦ Real.log ‖V (R u)‖) ((complexBerryConn V (R s) (deriv R s)).im) s := by
    intro s hs
    have hd : HasDerivAt (fun u ↦ Real.log ‖V (R u)‖)
        (fderiv ℝ (fun x ↦ Real.log ‖V x‖) (R s) (deriv R s)) s :=
      (hasFDerivAt_log_norm_spinor (hV s hs) (hVne s hs)).hasFDerivAt.comp_hasDerivAt s
        (hR s hs).hasDerivAt
    rwa [← complexBerryConn_im_eq_fderiv_log_norm (hV s hs) (hVne s hs) (deriv R s)] at hd
  have hint : IntervalIntegrable (fun s ↦ (complexBerryConn V (R s) (deriv R s)).im)
      MeasureTheory.volume 0 t :=
    (Complex.continuous_im.comp_continuousOn hcont).intervalIntegrable
  rw [adiabaticPathPhase_apply]
  change Complex.imCLM (∫ s in (0 : ℝ)..t, complexBerryConn V (R s) (deriv R s)) = _
  rw [← Complex.imCLM.intervalIntegral_comp_comm hcont.intervalIntegrable]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact norm preservation of the Eq. (7) path-integral adiabatic state:
$\|\psi(t)\| = \|V(\mathbf{R}(0))\|$. -/
theorem adiabaticPathState_norm_eq (V : ParamVec → Spinor) (E : ParamVec → ℝ)
    (R : ℝ → ParamVec) {t : ℝ}
    (hV : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ V (R s))
    (hVne : ∀ s ∈ Set.uIcc 0 t, V (R s) ≠ 0)
    (hR : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ R s)
    (hcont : ContinuousOn (fun s ↦ complexBerryConn V (R s) (deriv R s)) (Set.uIcc 0 t)) :
    ‖adiabaticPathState V E R t‖ = ‖V (R 0)‖ := by
  have him := adiabaticPathPhase_im_eq_log_norm_sub hV hVne hR hcont
  have h0pos : 0 < ‖V (R 0)‖ := norm_pos_iff.mpr (hVne 0 Set.left_mem_uIcc)
  have htpos : 0 < ‖V (R t)‖ := norm_pos_iff.mpr (hVne t Set.right_mem_uIcc)
  have hre :
      (Complex.I * (adiabaticPathPhase V R t +
        ((-∫ s in (0 : ℝ)..t, E (R s) : ℝ) : ℂ))).re = -(adiabaticPathPhase V R t).im := by
    simp [Complex.mul_re]
  rw [adiabaticPathState_apply, norm_smul, Complex.norm_exp, hre, him, neg_sub, Real.exp_sub,
    Real.exp_log h0pos, Real.exp_log htpos, div_mul_cancel₀ _ htpos.ne']

/-- Chain rule for the complex Berry connection under parameter reparametrization $V \circ f$. -/
theorem complexBerryConn_comp {f : ParamVec → ParamVec} {V : ParamVec → Spinor} {R : ParamVec}
    (hf : DifferentiableAt ℝ f R) (hV : DifferentiableAt ℝ V (f R)) (v : ParamVec) :
    complexBerryConn (V ∘ f) R v = complexBerryConn V (f R) (fderiv ℝ f R v) := by
  rw [complexBerryConn_apply, complexBerryConn_apply, Function.comp_apply,
    fderiv_comp R hV hf, ContinuousLinearMap.comp_apply]

/-- $U(1)$ phase-gauge transformation law for the complex Berry connection:
$\tilde{\mathbf{A}}_{e^{i \chi} V}(\mathbf{R})(\mathbf{v}) =
\tilde{\mathbf{A}}_V(\mathbf{R})(\mathbf{v}) - D_{\mathbf{v}} \chi(\mathbf{R})$. -/
theorem complexBerryConn_smul_exp_phase {χ : ParamVec → ℝ} {V : ParamVec → Spinor}
    {R : ParamVec} (hχ : DifferentiableAt ℝ χ R) (hV : DifferentiableAt ℝ V R)
    (hVne : V R ≠ 0) (v : ParamVec) :
    complexBerryConn (fun x ↦ Complex.exp (Complex.I * (χ x : ℂ)) • V x) R v =
      complexBerryConn V R v - (fderiv ℝ χ R v : ℂ) := by
  let c : ℂ := Complex.exp (Complex.I * (χ R : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    simp [c, mul_comm Complex.I]
  have hc_conj : starRingEnd ℂ c * c = 1 := by
    simp [Complex.conj_mul', hc_norm]
  have hphase : HasFDerivAt (fun x ↦ Complex.exp (Complex.I * (χ x : ℂ)))
      ((c * Complex.I) • Complex.ofRealCLM.comp (fderiv ℝ χ R)) R := by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp R hχ.hasFDerivAt).const_mul Complex.I)
    have h2 := (Complex.hasDerivAt_exp _).comp_hasFDerivAt R h1
    simp only [Function.comp_def, Complex.ofRealCLM_apply, smul_smul] at h2
    exact h2
  have hderiv :
      fderiv ℝ (fun x ↦ Complex.exp (Complex.I * (χ x : ℂ)) • V x) R v =
        c • fderiv ℝ V R v + (c * Complex.I * (fderiv ℝ χ R v : ℂ)) • V R := by
    have hsmul : HasFDerivAt (fun x ↦ Complex.exp (Complex.I * (χ x : ℂ)) • V x)
        (c • fderiv ℝ V R +
          ((c * Complex.I) • Complex.ofRealCLM.comp (fderiv ℝ χ R)).smulRight (V R)) R :=
      hphase.smul hV.hasFDerivAt
    rw [hsmul.fderiv]
    simp [mul_assoc]
  have hnorm_smul : ‖c • V R‖ = ‖V R‖ := by rw [norm_smul, hc_norm, one_mul]
  rw [complexBerryConn_apply, complexBerryConn_apply, hderiv, hnorm_smul, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  dsimp only [c] at hc_conj ⊢
  simp only [← mul_assoc, hc_conj, one_mul, mul_add]
  have hnorm1 : (‖V R‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hVne)
  rw [Complex.I_mul_I, neg_one_mul, neg_mul, add_div, neg_div]
  simp [hnorm1, sub_eq_add_neg]

end Papers.arxiv_2409_02144
