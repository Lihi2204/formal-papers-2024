module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hashemitaheri, T. T. Le, T. Khan,
   H. Cherukuri, "Sensitivity Analysis and Monte Carlo Based Uncertainty Quantification of the
   In-process Modal Parameters in Milling", arXiv:2407.10202 (v1),
   https://arxiv.org/abs/2407.10202v1. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Structural Dynamics Modal Parameters and Frequency Response Functions

This module formalizes the structural dynamics modal carriers, complex harmonic-oscillator
Frequency Response Functions (FRFs), two-degree-of-freedom planar coordinate equivalences, cutting
process parameters, and numerical benchmark datasets from M. Hashemitaheri, T. T. Le, T. Khan, and
H. Cherukuri, *Sensitivity Analysis and Monte Carlo Based Uncertainty Quantification of the
In-process Modal Parameters in Milling* (`arXiv:2407.10202v1`).

## Main declarations

* `ModalMode`, `ModalMode.IsPhysical`, `ModalMode.angularNaturalFreq`, `ModalMode.modalMass`,
  `ModalMode.modalDamping`, `ModalMode.freqRatio`: single-DOF structural mode $(f_n, k, \zeta)$,
  physicality domain, and derived oscillator parameters.
* `ModalMode.frfDenomSq`, `ModalMode.modeFRFRe`, `ModalMode.modeFRFIm`, `ModalMode.modeFRF`,
  `ModalMode.modeFRF_eq_inv`, `ModalMode.hasDerivAt_harmonicSteadyState`: complex compliance FRF
  $G(\omega)$, dynamic-stiffness reciprocal identity, and forced harmonic-oscillator ODE theorem.
* `ModalMode.modeFRF_zero`, `ModalMode.modeFRFIm_angularNaturalFreq`, `ModalMode.modeFRFIm_neg`,
  `ModalMode.tlusty_min_le_modeFRFRe`, `ModalMode.modeFRFRe_tlustyFreq`, `multiModeFRF`,
  `multiModeFRF_im_neg`: static compliance, quadrature resonance, strict passivity, Tlusty's exact
  minimum real receptance $-(4 k \zeta (1 + \zeta))^{-1}$, and multi-mode passivity.
* `modalModeEquiv`, `PlanarModal`, `planarModalEquiv`: planar $(x, y)$ modal carrier and
  Euclidean equivalences.
* `CuttingConfig`, `ex1Cutting`, `ex2Cutting`, `ex3Cutting`, `eynianCutting`, `ex1TargetModal`,
  `ex2TargetModal`, `ex3TargetModal`, `ex1PredictedModal`, `ex2PredictedModal`,
  `ex3PredictedModal`, `eynianIdleMode`, `eynianNewtonMode`, `eynianTwoPointMode`,
  `eynianRegressionMode`: cutting process configurations and Tables 1–4 benchmark datasets.

## Source correspondence

* `arXiv:2407.10202v1`, Section 1 & Table 1:
  `CuttingConfig`, `ex1Cutting`, `ex2Cutting`, `ex3Cutting`, `ex1TargetModal`, `ex2TargetModal`,
  `ex3TargetModal`.
* `arXiv:2407.10202v1`, Section 2 & Table 2:
  `ModalMode`, `ModalMode.modeFRF`, `PlanarModal`, `planarModalEquiv`, `ex1PredictedModal`,
  `ex2PredictedModal`, `ex3PredictedModal`, `ex1Modal_relError_lt`, `ex2Modal_relError_lt`,
  `ex3Modal_relError_le`.
* `arXiv:2407.10202v1`, Section 3.1, Table 3, and
  Table 4: `multiModeFRF`, `eynianCutting`, `eynianIdleMode`,
  `eynianNewtonMode`, `eynianTwoPointMode`, `eynianRegressionMode`,
  `eynianNewtonMode_naturalFreq_lt`, `eynianNewtonMode_stiffness_lt`,
  `eynianIdleMode_one_dampingRatio_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_10202

/-! ### Single-degree-of-freedom modal parameters and Frequency Response Function -/

/-- A single-degree-of-freedom structural vibration mode $(f_n, k, \zeta)$. -/
@[ext]
structure ModalMode where
  /-- Undamped natural frequency $f_n$ in Hertz. -/
  naturalFreq : ℝ
  /-- Modal stiffness $k$. -/
  stiffness : ℝ
  /-- Dimensionless viscous damping ratio $\zeta$. -/
  dampingRatio : ℝ

namespace ModalMode

/-- Strict positivity of natural frequency, modal stiffness, and viscous damping ratio. -/
def IsPhysical (m : ModalMode) : Prop :=
  0 < m.naturalFreq ∧ 0 < m.stiffness ∧ 0 < m.dampingRatio

theorem isPhysical_def (m : ModalMode) :
    m.IsPhysical = (0 < m.naturalFreq ∧ 0 < m.stiffness ∧ 0 < m.dampingRatio) := rfl
@[simp, grind =] theorem isPhysical_iff (m : ModalMode) :
    m.IsPhysical ↔ 0 < m.naturalFreq ∧ 0 < m.stiffness ∧ 0 < m.dampingRatio := Iff.rfl

/-- Natural frequency positivity for a physical structural mode. -/
theorem naturalFreq_pos {m : ModalMode} (hm : m.IsPhysical) : 0 < m.naturalFreq := hm.1
/-- Modal stiffness positivity for a physical structural mode. -/
theorem stiffness_pos {m : ModalMode} (hm : m.IsPhysical) : 0 < m.stiffness := hm.2.1
/-- Viscous damping ratio positivity for a physical structural mode. -/
theorem dampingRatio_pos {m : ModalMode} (hm : m.IsPhysical) : 0 < m.dampingRatio := hm.2.2

/-- Angular natural frequency $\omega_n = 2\pi f_n$ in rad/s. -/
noncomputable def angularNaturalFreq (m : ModalMode) : ℝ := 2 * Real.pi * m.naturalFreq
theorem angularNaturalFreq_def (m : ModalMode) :
    m.angularNaturalFreq = 2 * Real.pi * m.naturalFreq := rfl

/-- Effective modal mass $m = k / \omega_n^2$. -/
noncomputable def modalMass (m : ModalMode) : ℝ := m.stiffness / m.angularNaturalFreq ^ 2
theorem modalMass_def (m : ModalMode) : m.modalMass = m.stiffness / m.angularNaturalFreq ^ 2 := rfl

/-- Effective viscous modal damping coefficient $c = 2 \zeta k / \omega_n$. -/
noncomputable def modalDamping (m : ModalMode) : ℝ :=
  2 * m.dampingRatio * m.stiffness / m.angularNaturalFreq
theorem modalDamping_def (m : ModalMode) :
    m.modalDamping = 2 * m.dampingRatio * m.stiffness / m.angularNaturalFreq := rfl

/-- Dimensionless excitation-to-natural frequency ratio $r(\omega) = \omega / \omega_n$. -/
noncomputable def freqRatio (m : ModalMode) (ω : ℝ) : ℝ := ω / m.angularNaturalFreq
theorem freqRatio_def (m : ModalMode) (ω : ℝ) : m.freqRatio ω = ω / m.angularNaturalFreq := rfl

/-- Dimensionless squared impedance magnitude $(1 - r(\omega)^2)^2 + (2 \zeta r(\omega))^2$. -/
noncomputable def frfDenomSq (m : ModalMode) (ω : ℝ) : ℝ :=
  (1 - m.freqRatio ω ^ 2) ^ 2 + (2 * m.dampingRatio * m.freqRatio ω) ^ 2
theorem frfDenomSq_def (m : ModalMode) (ω : ℝ) :
    m.frfDenomSq ω = (1 - m.freqRatio ω ^ 2) ^ 2 + (2 * m.dampingRatio * m.freqRatio ω) ^ 2 := rfl

/-- Real (in-phase) part of the modal compliance Frequency Response Function $G(\omega)$. -/
noncomputable def modeFRFRe (m : ModalMode) (ω : ℝ) : ℝ :=
  (1 - m.freqRatio ω ^ 2) / (m.stiffness * m.frfDenomSq ω)
theorem modeFRFRe_def (m : ModalMode) (ω : ℝ) :
    m.modeFRFRe ω = (1 - m.freqRatio ω ^ 2) / (m.stiffness * m.frfDenomSq ω) := rfl

/-- Imaginary (quadrature) part of the modal compliance Frequency Response Function $G(\omega)$. -/
noncomputable def modeFRFIm (m : ModalMode) (ω : ℝ) : ℝ :=
  -(2 * m.dampingRatio * m.freqRatio ω) / (m.stiffness * m.frfDenomSq ω)
theorem modeFRFIm_def (m : ModalMode) (ω : ℝ) :
    m.modeFRFIm ω = -(2 * m.dampingRatio * m.freqRatio ω) / (m.stiffness * m.frfDenomSq ω) := rfl

/-- Complex compliance Frequency Response Function $G(\omega)$ of a damped harmonic oscillator. -/
noncomputable def modeFRF (m : ModalMode) (ω : ℝ) : ℂ := ⟨m.modeFRFRe ω, m.modeFRFIm ω⟩
theorem modeFRF_def (m : ModalMode) (ω : ℝ) : m.modeFRF ω = ⟨m.modeFRFRe ω, m.modeFRFIm ω⟩ := rfl
@[simp, grind =]
theorem modeFRF_re (m : ModalMode) (ω : ℝ) : (m.modeFRF ω).re = m.modeFRFRe ω := rfl
@[simp, grind =]
theorem modeFRF_im (m : ModalMode) (ω : ℝ) : (m.modeFRF ω).im = m.modeFRFIm ω := rfl

/-- Rescale the modal stiffness by $c$, preserving natural frequency and damping ratio. -/
def scaleStiffness (c : ℝ) (m : ModalMode) : ModalMode :=
  ⟨m.naturalFreq, c * m.stiffness, m.dampingRatio⟩
theorem scaleStiffness_def (c : ℝ) (m : ModalMode) :
    m.scaleStiffness c = ⟨m.naturalFreq, c * m.stiffness, m.dampingRatio⟩ := rfl
@[simp, grind =] theorem scaleStiffness_naturalFreq (c : ℝ) (m : ModalMode) :
    (m.scaleStiffness c).naturalFreq = m.naturalFreq := rfl
@[simp, grind =] theorem scaleStiffness_stiffness (c : ℝ) (m : ModalMode) :
    (m.scaleStiffness c).stiffness = c * m.stiffness := rfl
@[simp, grind =] theorem scaleStiffness_dampingRatio (c : ℝ) (m : ModalMode) :
    (m.scaleStiffness c).dampingRatio = m.dampingRatio := rfl

/-- Rescale the natural frequency by $c$, preserving modal stiffness and damping ratio. -/
def scaleNaturalFreq (c : ℝ) (m : ModalMode) : ModalMode :=
  ⟨c * m.naturalFreq, m.stiffness, m.dampingRatio⟩
theorem scaleNaturalFreq_def (c : ℝ) (m : ModalMode) :
    m.scaleNaturalFreq c = ⟨c * m.naturalFreq, m.stiffness, m.dampingRatio⟩ := rfl
@[simp, grind =] theorem scaleNaturalFreq_naturalFreq (c : ℝ) (m : ModalMode) :
    (m.scaleNaturalFreq c).naturalFreq = c * m.naturalFreq := rfl
@[simp, grind =] theorem scaleNaturalFreq_stiffness (c : ℝ) (m : ModalMode) :
    (m.scaleNaturalFreq c).stiffness = m.stiffness := rfl
@[simp, grind =] theorem scaleNaturalFreq_dampingRatio (c : ℝ) (m : ModalMode) :
    (m.scaleNaturalFreq c).dampingRatio = m.dampingRatio := rfl

/-- Positive stiffness scaling preserves `ModalMode.IsPhysical`. -/
theorem isPhysical_scaleStiffness {c : ℝ} {m : ModalMode} (hc : 0 < c) (hm : m.IsPhysical) :
    (m.scaleStiffness c).IsPhysical :=
  ⟨m.naturalFreq_pos hm, mul_pos hc (m.stiffness_pos hm), m.dampingRatio_pos hm⟩

/-- Positive frequency scaling preserves `ModalMode.IsPhysical`. -/
theorem isPhysical_scaleNaturalFreq {c : ℝ} {m : ModalMode} (hc : 0 < c) (hm : m.IsPhysical) :
    (m.scaleNaturalFreq c).IsPhysical :=
  ⟨mul_pos hc (m.naturalFreq_pos hm), m.stiffness_pos hm, m.dampingRatio_pos hm⟩

/-! ### Positivity, complex impedance reciprocity, and steady-state ODE -/

/-- A physical structural mode has strictly positive angular natural frequency $\omega_n > 0$. -/
theorem angularNaturalFreq_pos {m : ModalMode} (hm : m.IsPhysical) : 0 < m.angularNaturalFreq :=
  mul_pos (mul_pos zero_lt_two Real.pi_pos) (m.naturalFreq_pos hm)

/-- The angular natural frequency of a physical mode is nonzero. -/
theorem angularNaturalFreq_ne_zero {m : ModalMode} (hm : m.IsPhysical) :
    m.angularNaturalFreq ≠ 0 := (m.angularNaturalFreq_pos hm).ne'

/-- A physical structural mode has strictly positive modal mass $m > 0$. -/
theorem modalMass_pos {m : ModalMode} (hm : m.IsPhysical) : 0 < m.modalMass :=
  div_pos (m.stiffness_pos hm) (sq_pos_of_pos (m.angularNaturalFreq_pos hm))

/-- A physical structural mode has strictly positive viscous modal damping $c > 0$. -/
theorem modalDamping_pos {m : ModalMode} (hm : m.IsPhysical) : 0 < m.modalDamping :=
  div_pos (mul_pos (mul_pos zero_lt_two (m.dampingRatio_pos hm)) (m.stiffness_pos hm))
    (m.angularNaturalFreq_pos hm)

/-- The dimensionless squared FRF denominator is nonnegative at every frequency. -/
theorem frfDenomSq_nonneg (m : ModalMode) (ω : ℝ) : 0 ≤ m.frfDenomSq ω :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- For a physical structural mode, `frfDenomSq` is strictly positive for all $\omega \in
\mathbb{R}$. -/
theorem frfDenomSq_pos {m : ModalMode} (hm : m.IsPhysical) (ω : ℝ) : 0 < m.frfDenomSq ω := by
  rw [frfDenomSq_def]; by_contra! hle
  have h1 : (1 - m.freqRatio ω ^ 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (1 - m.freqRatio ω ^ 2), sq_nonneg (2 * m.dampingRatio * m.freqRatio ω)]
  have h2 : (2 * m.dampingRatio * m.freqRatio ω) ^ 2 = 0 := by
    nlinarith [sq_nonneg (1 - m.freqRatio ω ^ 2), sq_nonneg (2 * m.dampingRatio * m.freqRatio ω)]
  have hr0 : m.freqRatio ω = 0 :=
    (mul_eq_zero.mp (sq_eq_zero_iff.mp h2)).resolve_left
      (mul_pos zero_lt_two (m.dampingRatio_pos hm)).ne'
  have h1' : 1 - m.freqRatio ω ^ 2 = 0 := sq_eq_zero_iff.mp h1
  rw [hr0] at h1'; norm_num at h1'

/-- Strict positivity of the full real FRF denominator $k \cdot \mathrm{frfDenomSq}(\omega)$. -/
theorem stiffness_mul_frfDenomSq_pos {m : ModalMode} (hm : m.IsPhysical) (ω : ℝ) :
    0 < m.stiffness * m.frfDenomSq ω :=
  mul_pos (m.stiffness_pos hm) (m.frfDenomSq_pos hm ω)

/-- Product identity multiplying the complex dynamic stiffness by `modeFRF`. -/
theorem mul_modeFRF_eq_one {m : ModalMode} (hm : m.IsPhysical) (ω : ℝ) :
    ((m.stiffness : ℂ) *
        ((1 - (m.freqRatio ω : ℂ) ^ 2) + Complex.I * (2 * m.dampingRatio * m.freqRatio ω))) *
      m.modeFRF ω = 1 := by
  have hden : m.stiffness * m.frfDenomSq ω ≠ 0 := (m.stiffness_mul_frfDenomSq_pos hm ω).ne'
  have hcast1 : (1 : ℂ) - (m.freqRatio ω : ℂ) ^ 2 = ((1 - m.freqRatio ω ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have hcast2 : (2 : ℂ) * m.dampingRatio * m.freqRatio ω =
      ((2 * m.dampingRatio * m.freqRatio ω : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast1, hcast2]; apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, modeFRF_re, modeFRF_im,
      modeFRFRe_def, modeFRFIm_def]
    refine Eq.trans ?_ (div_self hden)
    conv_rhs => enter [1, 2]; rw [frfDenomSq_def]
    ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, modeFRF_re, modeFRF_im,
      modeFRFRe_def, modeFRFIm_def]
    field_simp; ring

/-- Nonvanishing of the complex dynamic stiffness $k((1 - r^2) + i\,2\zeta r)$. -/
theorem dynamicStiffness_ne_zero {m : ModalMode} (hm : m.IsPhysical) (ω : ℝ) :
    ((m.stiffness : ℂ) *
      ((1 - (m.freqRatio ω : ℂ) ^ 2) + Complex.I * (2 * m.dampingRatio * m.freqRatio ω))) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (m.mul_modeFRF_eq_one hm ω)

/-- Exact complex reciprocal representation of `ModalMode.modeFRF` as the inverse of the complex
dynamic stiffness $k\bigl((1 - r(\omega)^2) + i\,2\zeta r(\omega)\bigr)$. -/
theorem modeFRF_eq_inv {m : ModalMode} (hm : m.IsPhysical) (ω : ℝ) :
    m.modeFRF ω =
      ((m.stiffness : ℂ) *
        ((1 - (m.freqRatio ω : ℂ) ^ 2) + Complex.I * (2 * m.dampingRatio * m.freqRatio ω)))⁻¹ :=
  eq_inv_of_mul_eq_one_right (m.mul_modeFRF_eq_one hm ω)

/-- Steady-state complex displacement $q(t) = G(\omega) e^{i\omega t}$. -/
noncomputable def harmonicSteadyState (m : ModalMode) (ω t : ℝ) : ℂ :=
  m.modeFRF ω * Complex.exp (Complex.I * ω * t)
theorem harmonicSteadyState_def (m : ModalMode) (ω t : ℝ) :
    m.harmonicSteadyState ω t = m.modeFRF ω * Complex.exp (Complex.I * ω * t) := rfl

private lemma hasDerivAt_cexp_I_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ω * s))
      ((Complex.I * ω) * Complex.exp (Complex.I * ω * t)) t := by
  have hz : HasDerivAt (fun z : ℂ ↦ Complex.exp ((Complex.I * ω) * z))
      (Complex.exp ((Complex.I * ω) * (t : ℂ)) * ((Complex.I * ω) * 1)) (t : ℂ) :=
    ((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * (ω : ℂ))).cexp
  convert hz.comp_ofReal using 1; ring

/-- Steady-state forced harmonic oscillator theorem: $q(t) = G(\omega) e^{i\omega t}$ satisfies
$q'(t) = i\omega q(t)$, $q''(t) = -\omega^2 q(t)$, and $m q''(t) + c q'(t) + k q(t) = e^{i\omega
t}$. -/
theorem hasDerivAt_harmonicSteadyState {m : ModalMode} (hm : m.IsPhysical) (ω t : ℝ) :
    let q : ℝ → ℂ := fun s ↦ m.modeFRF ω * Complex.exp (Complex.I * ω * s)
    let q' : ℝ → ℂ := fun s ↦ Complex.I * ω * (m.modeFRF ω * Complex.exp (Complex.I * ω * s))
    let q'' : ℝ → ℂ := fun s ↦ -((ω : ℂ) ^ 2) * (m.modeFRF ω * Complex.exp (Complex.I * ω * s))
    HasDerivAt q (q' t) t ∧ HasDerivAt q' (q'' t) t ∧
      (m.modalMass : ℂ) * q'' t + (m.modalDamping : ℂ) * q' t + (m.stiffness : ℂ) * q t =
        Complex.exp (Complex.I * ω * t) := by
  dsimp only
  have hq : HasDerivAt (fun s : ℝ ↦ m.modeFRF ω * Complex.exp (Complex.I * ω * s))
      (Complex.I * ω * (m.modeFRF ω * Complex.exp (Complex.I * ω * t))) t := by
    convert (hasDerivAt_cexp_I_mul ω t).const_mul (m.modeFRF ω) using 1; ring
  have hq' : HasDerivAt
      (fun s : ℝ ↦ Complex.I * ω * (m.modeFRF ω * Complex.exp (Complex.I * ω * s)))
      (-((ω : ℂ) ^ 2) * (m.modeFRF ω * Complex.exp (Complex.I * ω * t))) t := by
    convert hq.const_mul (Complex.I * (ω : ℂ)) using 1
    rw [show Complex.I * (ω : ℂ) *
          (Complex.I * (ω : ℂ) * (m.modeFRF ω * Complex.exp (Complex.I * ω * t))) =
        Complex.I ^ 2 * (ω : ℂ) ^ 2 * (m.modeFRF ω * Complex.exp (Complex.I * ω * t)) by ring,
      Complex.I_sq]; ring
  refine ⟨hq, hq', ?_⟩
  have hωn : (m.angularNaturalFreq : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (m.angularNaturalFreq_ne_zero hm)
  have hmass : (m.modalMass : ℂ) * (ω : ℂ) ^ 2 = (m.stiffness : ℂ) * (m.freqRatio ω : ℂ) ^ 2 := by
    simp only [modalMass_def, freqRatio_def, Complex.ofReal_div, Complex.ofReal_pow]; field_simp
  have hdamp : (m.modalDamping : ℂ) * (ω : ℂ) =
      (m.stiffness : ℂ) * (2 * m.dampingRatio * m.freqRatio ω) := by
    simp only [modalDamping_def, freqRatio_def, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]; field_simp
  calc
    (m.modalMass : ℂ) * (-((ω : ℂ) ^ 2) * (m.modeFRF ω * Complex.exp (Complex.I * ω * t))) +
        (m.modalDamping : ℂ) *
          (Complex.I * ω * (m.modeFRF ω * Complex.exp (Complex.I * ω * t))) +
        (m.stiffness : ℂ) * (m.modeFRF ω * Complex.exp (Complex.I * ω * t))
        = (-((m.modalMass : ℂ) * (ω : ℂ) ^ 2) +
            Complex.I * ((m.modalDamping : ℂ) * (ω : ℂ)) + (m.stiffness : ℂ)) *
          m.modeFRF ω * Complex.exp (Complex.I * ω * t) := by ring
    _ = (((m.stiffness : ℂ) *
          ((1 - (m.freqRatio ω : ℂ) ^ 2) + Complex.I * (2 * m.dampingRatio * m.freqRatio ω))) *
          m.modeFRF ω) * Complex.exp (Complex.I * ω * t) := by rw [hmass, hdamp]; ring
    _ = Complex.exp (Complex.I * ω * t) := by rw [m.mul_modeFRF_eq_one hm ω, one_mul]

/-! ### Spectral landmarks: static compliance, resonance, passivity, and Tlusty minimum -/

@[simp, grind =] theorem freqRatio_zero (m : ModalMode) : m.freqRatio 0 = 0 := by
  simp [freqRatio_def]
@[simp, grind =] theorem frfDenomSq_zero (m : ModalMode) : m.frfDenomSq 0 = 1 := by
  simp [frfDenomSq_def]
@[simp, grind =] theorem modeFRFRe_zero (m : ModalMode) : m.modeFRFRe 0 = m.stiffness⁻¹ := by
  simp [modeFRFRe_def]
@[simp, grind =] theorem modeFRFIm_zero (m : ModalMode) : m.modeFRFIm 0 = 0 := by
  simp [modeFRFIm_def]

/-- At zero frequency ($\omega = 0$), the modal FRF reduces to the static compliance $k^{-1}$. -/
@[simp, grind =] theorem modeFRF_zero (m : ModalMode) : m.modeFRF 0 = (m.stiffness : ℂ)⁻¹ := by
  apply Complex.ext <;> simp

/-- At $\omega = \omega_n$, the frequency ratio equals $1$. -/
theorem freqRatio_angularNaturalFreq {m : ModalMode} (hm : m.IsPhysical) :
    m.freqRatio m.angularNaturalFreq = 1 := div_self (m.angularNaturalFreq_ne_zero hm)

/-- At $\omega = \omega_n$, the dimensionless squared FRF denominator equals $4\zeta^2$. -/
theorem frfDenomSq_angularNaturalFreq {m : ModalMode} (hm : m.IsPhysical) :
    m.frfDenomSq m.angularNaturalFreq = 4 * m.dampingRatio ^ 2 := by
  rw [frfDenomSq_def, m.freqRatio_angularNaturalFreq hm]; ring

/-- At undamped resonance $\omega = \omega_n$, the real part of the FRF vanishes identically. -/
theorem modeFRFRe_angularNaturalFreq {m : ModalMode} (hm : m.IsPhysical) :
    m.modeFRFRe m.angularNaturalFreq = 0 := by
  rw [modeFRFRe_def, m.freqRatio_angularNaturalFreq hm]; simp

/-- At $\omega = \omega_n$, the imaginary part of the FRF equals $-(2 k \zeta)^{-1}$. -/
theorem modeFRFIm_angularNaturalFreq {m : ModalMode} (hm : m.IsPhysical) :
    m.modeFRFIm m.angularNaturalFreq = -(2 * m.stiffness * m.dampingRatio)⁻¹ := by
  have hk : m.stiffness ≠ 0 := (m.stiffness_pos hm).ne'
  have hζ : m.dampingRatio ≠ 0 := (m.dampingRatio_pos hm).ne'
  rw [modeFRFIm_def, m.freqRatio_angularNaturalFreq hm, m.frfDenomSq_angularNaturalFreq hm]
  field_simp; ring

/-- At $\omega = \omega_n$, the resonant imaginary receptance is strictly negative. -/
theorem modeFRFIm_angularNaturalFreq_neg {m : ModalMode} (hm : m.IsPhysical) :
    m.modeFRFIm m.angularNaturalFreq < 0 := by
  rw [m.modeFRFIm_angularNaturalFreq hm, neg_neg_iff_pos, inv_pos]
  exact mul_pos (mul_pos zero_lt_two (m.stiffness_pos hm)) (m.dampingRatio_pos hm)

/-- Strict passivity: $\mathrm{Im}\,G(\omega) < 0$ for every $\omega > 0$. -/
theorem modeFRFIm_neg {m : ModalMode} (hm : m.IsPhysical) {ω : ℝ} (hω : 0 < ω) :
    m.modeFRFIm ω < 0 := by
  rw [modeFRFIm_def]
  have hr : 0 < m.freqRatio ω := div_pos hω (m.angularNaturalFreq_pos hm)
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (mul_pos zero_lt_two (m.dampingRatio_pos hm)) hr))
    (m.stiffness_mul_frfDenomSq_pos hm ω)

/-- Sub-resonant real compliance positivity: $0 < \mathrm{Re}\,G(\omega)$ for $0 \le \omega <
\omega_n$. -/
theorem modeFRFRe_pos_of_lt_angularNaturalFreq {m : ModalMode} (hm : m.IsPhysical) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hω : ω < m.angularNaturalFreq) : 0 < m.modeFRFRe ω := by
  rw [modeFRFRe_def]
  have hr0 : 0 ≤ m.freqRatio ω := div_nonneg hω0 (m.angularNaturalFreq_pos hm).le
  have hr1 : m.freqRatio ω < 1 := (div_lt_one (m.angularNaturalFreq_pos hm)).mpr hω
  exact div_pos (by nlinarith) (m.stiffness_mul_frfDenomSq_pos hm ω)

/-- Super-resonant real compliance negativity: $\mathrm{Re}\,G(\omega) < 0$ for $\omega >
\omega_n$. -/
theorem modeFRFRe_neg_of_angularNaturalFreq_lt {m : ModalMode} (hm : m.IsPhysical) {ω : ℝ}
    (hω : m.angularNaturalFreq < ω) : m.modeFRFRe ω < 0 := by
  rw [modeFRFRe_def]
  have hr1 : 1 < m.freqRatio ω := (one_lt_div (m.angularNaturalFreq_pos hm)).mpr hω
  exact div_neg_of_neg_of_pos (by nlinarith) (m.stiffness_mul_frfDenomSq_pos hm ω)

/-- Tlusty's exact global lower bound $-(4 k \zeta (1 + \zeta))^{-1} \le \mathrm{Re}\,G(\omega)$. -/
theorem tlusty_min_le_modeFRFRe {m : ModalMode} (hm : m.IsPhysical) (ω : ℝ) :
    -(4 * m.stiffness * m.dampingRatio * (1 + m.dampingRatio))⁻¹ ≤ m.modeFRFRe ω := by
  have hk : 0 < m.stiffness := m.stiffness_pos hm
  have hζ : 0 < m.dampingRatio := m.dampingRatio_pos hm
  have hden1 : 0 < 4 * m.stiffness * m.dampingRatio * (1 + m.dampingRatio) := by positivity
  have hden2 : 0 < m.stiffness * m.frfDenomSq ω := m.stiffness_mul_frfDenomSq_pos hm ω
  rw [← sub_nonneg, sub_neg_eq_add, modeFRFRe_def, inv_eq_one_div,
    div_add_div _ _ hden2.ne' hden1.ne']
  have hnum : (1 - m.freqRatio ω ^ 2) * (4 * m.stiffness * m.dampingRatio * (1 + m.dampingRatio)) +
      m.stiffness * m.frfDenomSq ω * 1 =
      m.stiffness * (m.freqRatio ω ^ 2 - (1 + 2 * m.dampingRatio)) ^ 2 := by
    rw [frfDenomSq_def]; ring
  rw [hnum]; exact div_nonneg (mul_nonneg hk.le (sq_nonneg _)) (mul_nonneg hden2.le hden1.le)

/-- Exact attainment of Tlusty's minimum receptance at $\omega = \omega_n \sqrt{1 + 2\zeta}$. -/
theorem modeFRFRe_tlustyFreq {m : ModalMode} (hm : m.IsPhysical) :
    m.modeFRFRe (m.angularNaturalFreq * Real.sqrt (1 + 2 * m.dampingRatio)) =
      -(4 * m.stiffness * m.dampingRatio * (1 + m.dampingRatio))⁻¹ := by
  have hk : 0 < m.stiffness := m.stiffness_pos hm
  have hζ : 0 < m.dampingRatio := m.dampingRatio_pos hm
  have hr : m.freqRatio (m.angularNaturalFreq * Real.sqrt (1 + 2 * m.dampingRatio)) =
      Real.sqrt (1 + 2 * m.dampingRatio) := by
    rw [freqRatio_def, mul_div_cancel_left₀ _ (m.angularNaturalFreq_ne_zero hm)]
  have hrsq : m.freqRatio (m.angularNaturalFreq * Real.sqrt (1 + 2 * m.dampingRatio)) ^ 2 =
      1 + 2 * m.dampingRatio := by rw [hr, Real.sq_sqrt (by positivity)]
  have hfrf : m.frfDenomSq (m.angularNaturalFreq * Real.sqrt (1 + 2 * m.dampingRatio)) =
      8 * m.dampingRatio ^ 2 * (1 + m.dampingRatio) := by
    rw [frfDenomSq_def, hrsq]
    calc
      (1 - (1 + 2 * m.dampingRatio)) ^ 2 +
          (2 * m.dampingRatio * m.freqRatio
            (m.angularNaturalFreq * Real.sqrt (1 + 2 * m.dampingRatio))) ^ 2
          = 4 * m.dampingRatio ^ 2 + 4 * m.dampingRatio ^ 2 *
              m.freqRatio (m.angularNaturalFreq * Real.sqrt (1 + 2 * m.dampingRatio)) ^ 2 := by
            ring
      _ = 8 * m.dampingRatio ^ 2 * (1 + m.dampingRatio) := by rw [hrsq]; ring
  have hden1 : 4 * m.stiffness * m.dampingRatio * (1 + m.dampingRatio) ≠ 0 := by positivity
  have hden2 : m.stiffness * (8 * m.dampingRatio ^ 2 * (1 + m.dampingRatio)) ≠ 0 := by positivity
  rw [modeFRFRe_def, hrsq, hfrf, inv_eq_one_div, ← neg_div, div_eq_div_iff hden2 hden1]; ring

/-! ### Stiffness scaling, frequency dilation, and frequency continuity -/

/-- Rescaling stiffness by $c \ne 0$ scales the complex FRF by $c^{-1}$. -/
theorem scaleStiffness_modeFRF {c : ℝ} (hc : c ≠ 0) (m : ModalMode) (ω : ℝ) :
    (m.scaleStiffness c).modeFRF ω = (c : ℂ)⁻¹ * m.modeFRF ω := by
  have hfreq : (m.scaleStiffness c).freqRatio ω = m.freqRatio ω := rfl
  have hden : (m.scaleStiffness c).frfDenomSq ω = m.frfDenomSq ω := rfl
  have hcsq : c * c ≠ 0 := mul_ne_zero hc hc
  apply Complex.ext
  · simp only [modeFRF_re, modeFRF_im, modeFRFRe_def, scaleStiffness_stiffness, hfreq, hden,
      Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_ofReal]
    field_simp [hc, hcsq]; ring
  · simp only [modeFRF_re, modeFRF_im, modeFRFIm_def, scaleStiffness_stiffness,
      scaleStiffness_dampingRatio, hfreq, hden, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
    field_simp [hc, hcsq]; ring

/-- Frequency dilation invariance $G_{c f_n}(c\omega) = G_{f_n}(\omega)$ for $c > 0$. -/
theorem scaleNaturalFreq_modeFRF {c : ℝ} (hc : 0 < c) (m : ModalMode) (ω : ℝ) :
    (m.scaleNaturalFreq c).modeFRF (c * ω) = m.modeFRF ω := by
  have hωn : (m.scaleNaturalFreq c).angularNaturalFreq = c * m.angularNaturalFreq := by
    simp only [angularNaturalFreq_def, scaleNaturalFreq_naturalFreq]; ring
  have hfreq : (m.scaleNaturalFreq c).freqRatio (c * ω) = m.freqRatio ω := by
    rw [freqRatio_def, hωn, mul_div_mul_left ω m.angularNaturalFreq hc.ne', ← freqRatio_def]
  have hden : (m.scaleNaturalFreq c).frfDenomSq (c * ω) = m.frfDenomSq ω := by
    simp [frfDenomSq_def, hfreq]
  apply Complex.ext <;> simp [modeFRFRe_def, modeFRFIm_def, hfreq, hden]

/-- Continuity of the complex compliance FRF $\omega \mapsto G(\omega)$ on $\mathbb{R}$. -/
theorem continuous_modeFRF {m : ModalMode} (hm : m.IsPhysical) :
    Continuous (fun ω ↦ m.modeFRF ω) := by
  have hfreq : Continuous (fun ω ↦ m.freqRatio ω) := continuous_id.div_const m.angularNaturalFreq
  have hden : Continuous (fun ω ↦ m.stiffness * m.frfDenomSq ω) :=
    continuous_const.mul (((continuous_const.sub (hfreq.pow 2)).pow 2).add
      ((continuous_const.mul hfreq).pow 2))
  have hne : ∀ ω, m.stiffness * m.frfDenomSq ω ≠ 0 :=
    fun ω ↦ (m.stiffness_mul_frfDenomSq_pos hm ω).ne'
  have hre : Continuous (fun ω ↦ m.modeFRFRe ω) :=
    (continuous_const.sub (hfreq.pow 2)).div hden hne
  have him : Continuous (fun ω ↦ m.modeFRFIm ω) := (continuous_const.mul hfreq).neg.div hden hne
  rw [show (fun ω ↦ m.modeFRF ω) =
      fun ω ↦ (m.modeFRFRe ω : ℂ) + (m.modeFRFIm ω : ℂ) * Complex.I from
    funext fun ω ↦ (Complex.re_add_im (m.modeFRF ω)).symm]
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

end ModalMode

/-! ### Multi-mode Frequency Response Function superposition -/

/-- Superposition of modal compliance FRFs: $G(\omega) = \sum_l G_l(\omega)$. -/
noncomputable def multiModeFRF {ι : Type*} [Fintype ι] (modes : ι → ModalMode) (ω : ℝ) : ℂ :=
  ∑ l, (modes l).modeFRF ω
theorem multiModeFRF_def {ι : Type*} [Fintype ι] (modes : ι → ModalMode) (ω : ℝ) :
    multiModeFRF modes ω = ∑ l, (modes l).modeFRF ω := rfl
@[simp, grind =] theorem multiModeFRF_re {ι : Type*} [Fintype ι] (modes : ι → ModalMode) (ω : ℝ) :
    (multiModeFRF modes ω).re = ∑ l, (modes l).modeFRFRe ω := by simp [multiModeFRF_def]
@[simp, grind =] theorem multiModeFRF_im {ι : Type*} [Fintype ι] (modes : ι → ModalMode) (ω : ℝ) :
    (multiModeFRF modes ω).im = ∑ l, (modes l).modeFRFIm ω := by simp [multiModeFRF_def]

/-- Multi-mode strict passivity for a nonempty finite superposition of physical modes. -/
theorem multiModeFRF_im_neg {ι : Type*} [Fintype ι] [Nonempty ι] {modes : ι → ModalMode}
    (hmodes : ∀ l, (modes l).IsPhysical) {ω : ℝ} (hω : 0 < ω) :
    (multiModeFRF modes ω).im < 0 := by
  rw [multiModeFRF_im]
  exact Finset.sum_neg (fun l _ ↦ (modes l).modeFRFIm_neg (hmodes l) hω) Finset.univ_nonempty

/-- Continuity of `multiModeFRF` when all constituent modes are physical. -/
theorem continuous_multiModeFRF {ι : Type*} [Fintype ι] {modes : ι → ModalMode}
    (hmodes : ∀ l, (modes l).IsPhysical) : Continuous (multiModeFRF modes) := by
  have hsum : ∀ s : Finset ι, Continuous (fun ω ↦ ∑ l ∈ s, (modes l).modeFRF ω) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      simpa only [Finset.sum_cons, Pi.add_def] using
        ((modes a).continuous_modeFRF (hmodes a)).add ih
  exact hsum Finset.univ

/-! ### Coordinate equivalence for single-mode and 2-DOF planar modal carriers -/

/-- Canonical coordinate equivalence between `ModalMode` and `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def modalModeEquiv : ModalMode ≃ EuclideanSpace ℝ (Fin 3) where
  toFun m := WithLp.toLp 2 ![m.naturalFreq, m.stiffness, m.dampingRatio]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv m := by ext <;> simp
  right_inv v := by ext j; fin_cases j <;> simp

theorem modalModeEquiv_def (m : ModalMode) :
    modalModeEquiv m = WithLp.toLp 2 ![m.naturalFreq, m.stiffness, m.dampingRatio] := rfl
@[simp, grind =] theorem modalModeEquiv_apply_zero (m : ModalMode) :
    modalModeEquiv m 0 = m.naturalFreq := rfl
@[simp, grind =] theorem modalModeEquiv_apply_one (m : ModalMode) :
    modalModeEquiv m 1 = m.stiffness := rfl
@[simp, grind =] theorem modalModeEquiv_apply_two (m : ModalMode) :
    modalModeEquiv m 2 = m.dampingRatio := rfl
@[simp, grind =] theorem modalModeEquiv_symm_naturalFreq (v : EuclideanSpace ℝ (Fin 3)) :
    (modalModeEquiv.symm v).naturalFreq = v 0 := rfl
@[simp, grind =] theorem modalModeEquiv_symm_stiffness (v : EuclideanSpace ℝ (Fin 3)) :
    (modalModeEquiv.symm v).stiffness = v 1 := rfl
@[simp, grind =] theorem modalModeEquiv_symm_dampingRatio (v : EuclideanSpace ℝ (Fin 3)) :
    (modalModeEquiv.symm v).dampingRatio = v 2 := rfl

@[simp high, grind =]
theorem isPhysical_modalModeEquiv_symm_iff (v : EuclideanSpace ℝ (Fin 3)) :
    (modalModeEquiv.symm v).IsPhysical ↔ ∀ j : Fin 3, 0 < v j := by
  rw [ModalMode.isPhysical_iff, modalModeEquiv_symm_naturalFreq, modalModeEquiv_symm_stiffness,
    modalModeEquiv_symm_dampingRatio]
  exact ⟨fun ⟨h0, h1, h2⟩ j ↦ by fin_cases j <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩

/-- Two-degree-of-freedom planar structural dynamics parameters $(f_{nx}, k_x, \zeta_x, f_{ny},
k_y, \zeta_y)$. -/
@[ext]
structure PlanarModal where
  /-- Dominant vibration mode in the feed ($x$) direction. -/
  xMode : ModalMode
  /-- Dominant vibration mode in the cross-feed ($y$) direction. -/
  yMode : ModalMode

namespace PlanarModal

/-- Physicality of both orthogonal planar modes. -/
def IsPhysical (p : PlanarModal) : Prop := p.xMode.IsPhysical ∧ p.yMode.IsPhysical
theorem isPhysical_def (p : PlanarModal) :
    p.IsPhysical = (p.xMode.IsPhysical ∧ p.yMode.IsPhysical) := rfl
@[simp, grind =] theorem isPhysical_iff (p : PlanarModal) :
    p.IsPhysical ↔ p.xMode.IsPhysical ∧ p.yMode.IsPhysical := Iff.rfl

/-- Feed-direction mode physicality from `PlanarModal.IsPhysical`. -/
theorem xMode_isPhysical {p : PlanarModal} (hp : p.IsPhysical) : p.xMode.IsPhysical := hp.1
/-- Cross-feed-direction mode physicality from `PlanarModal.IsPhysical`. -/
theorem yMode_isPhysical {p : PlanarModal} (hp : p.IsPhysical) : p.yMode.IsPhysical := hp.2

/-- Axisymmetry of a planar tool-spindle modal pair (`xMode = yMode`). -/
def IsAxisymmetric (p : PlanarModal) : Prop := p.xMode = p.yMode
theorem isAxisymmetric_def (p : PlanarModal) : p.IsAxisymmetric = (p.xMode = p.yMode) := rfl
@[simp, grind =] theorem isAxisymmetric_iff (p : PlanarModal) :
    p.IsAxisymmetric ↔ p.xMode = p.yMode := Iff.rfl

/-- Embed a single structural mode as an axisymmetric planar modal pair $\langle m, m \rangle$. -/
def axisymmetric (m : ModalMode) : PlanarModal := ⟨m, m⟩
theorem axisymmetric_def (m : ModalMode) : axisymmetric m = ⟨m, m⟩ := rfl
@[simp, grind =] theorem axisymmetric_xMode (m : ModalMode) : (axisymmetric m).xMode = m := rfl
@[simp, grind =] theorem axisymmetric_yMode (m : ModalMode) : (axisymmetric m).yMode = m := rfl
/-- Embedding a single structural mode produces an axisymmetric planar modal pair. -/
theorem isAxisymmetric_axisymmetric (m : ModalMode) : (axisymmetric m).IsAxisymmetric := rfl
@[simp high, grind =] theorem isPhysical_axisymmetric_iff (m : ModalMode) :
    (axisymmetric m).IsPhysical ↔ m.IsPhysical := and_self_iff

/-- Uniformly rescale both feed and cross-feed modal stiffnesses by $c$. -/
def scaleStiffness (c : ℝ) (p : PlanarModal) : PlanarModal :=
  ⟨p.xMode.scaleStiffness c, p.yMode.scaleStiffness c⟩
theorem scaleStiffness_def (c : ℝ) (p : PlanarModal) :
    p.scaleStiffness c = ⟨p.xMode.scaleStiffness c, p.yMode.scaleStiffness c⟩ := rfl
@[simp, grind =] theorem scaleStiffness_xMode (c : ℝ) (p : PlanarModal) :
    (p.scaleStiffness c).xMode = p.xMode.scaleStiffness c := rfl
@[simp, grind =] theorem scaleStiffness_yMode (c : ℝ) (p : PlanarModal) :
    (p.scaleStiffness c).yMode = p.yMode.scaleStiffness c := rfl

/-- Positive stiffness scaling preserves `PlanarModal.IsPhysical`. -/
theorem isPhysical_scaleStiffness {c : ℝ} {p : PlanarModal} (hc : 0 < c) (hp : p.IsPhysical) :
    (p.scaleStiffness c).IsPhysical :=
  ⟨p.xMode.isPhysical_scaleStiffness hc (p.xMode_isPhysical hp),
    p.yMode.isPhysical_scaleStiffness hc (p.yMode_isPhysical hp)⟩

/-- Uniformly rescale both feed and cross-feed natural frequencies by $c$. -/
def scaleNaturalFreq (c : ℝ) (p : PlanarModal) : PlanarModal :=
  ⟨p.xMode.scaleNaturalFreq c, p.yMode.scaleNaturalFreq c⟩
theorem scaleNaturalFreq_def (c : ℝ) (p : PlanarModal) :
    p.scaleNaturalFreq c = ⟨p.xMode.scaleNaturalFreq c, p.yMode.scaleNaturalFreq c⟩ := rfl
@[simp, grind =] theorem scaleNaturalFreq_xMode (c : ℝ) (p : PlanarModal) :
    (p.scaleNaturalFreq c).xMode = p.xMode.scaleNaturalFreq c := rfl
@[simp, grind =] theorem scaleNaturalFreq_yMode (c : ℝ) (p : PlanarModal) :
    (p.scaleNaturalFreq c).yMode = p.yMode.scaleNaturalFreq c := rfl

/-- Positive frequency scaling preserves `PlanarModal.IsPhysical`. -/
theorem isPhysical_scaleNaturalFreq {c : ℝ} {p : PlanarModal} (hc : 0 < c) (hp : p.IsPhysical) :
    (p.scaleNaturalFreq c).IsPhysical :=
  ⟨p.xMode.isPhysical_scaleNaturalFreq hc (p.xMode_isPhysical hp),
    p.yMode.isPhysical_scaleNaturalFreq hc (p.yMode_isPhysical hp)⟩

end PlanarModal

/-- Canonical six-parameter coordinate equivalence between `PlanarModal` and
`EuclideanSpace ℝ (Fin 6)` ordered as $(f_{nx}, k_x, \zeta_x, f_{ny}, k_y, \zeta_y)$. -/
noncomputable def planarModalEquiv : PlanarModal ≃ EuclideanSpace ℝ (Fin 6) where
  toFun p := WithLp.toLp 2
    ![p.xMode.naturalFreq, p.xMode.stiffness, p.xMode.dampingRatio,
      p.yMode.naturalFreq, p.yMode.stiffness, p.yMode.dampingRatio]
  invFun v := ⟨⟨v 0, v 1, v 2⟩, ⟨v 3, v 4, v 5⟩⟩
  left_inv p := by ext <;> simp
  right_inv v := by ext j; fin_cases j <;> simp

theorem planarModalEquiv_def (p : PlanarModal) :
    planarModalEquiv p = WithLp.toLp 2
      ![p.xMode.naturalFreq, p.xMode.stiffness, p.xMode.dampingRatio,
        p.yMode.naturalFreq, p.yMode.stiffness, p.yMode.dampingRatio] := rfl
@[simp, grind =] theorem planarModalEquiv_apply_zero (p : PlanarModal) :
    planarModalEquiv p 0 = p.xMode.naturalFreq := rfl
@[simp, grind =] theorem planarModalEquiv_apply_one (p : PlanarModal) :
    planarModalEquiv p 1 = p.xMode.stiffness := rfl
@[simp, grind =] theorem planarModalEquiv_apply_two (p : PlanarModal) :
    planarModalEquiv p 2 = p.xMode.dampingRatio := rfl
@[simp, grind =] theorem planarModalEquiv_apply_three (p : PlanarModal) :
    planarModalEquiv p 3 = p.yMode.naturalFreq := rfl
@[simp, grind =] theorem planarModalEquiv_apply_four (p : PlanarModal) :
    planarModalEquiv p 4 = p.yMode.stiffness := rfl
@[simp, grind =] theorem planarModalEquiv_apply_five (p : PlanarModal) :
    planarModalEquiv p 5 = p.yMode.dampingRatio := rfl
@[simp, grind =] theorem planarModalEquiv_symm_xMode (v : EuclideanSpace ℝ (Fin 6)) :
    (planarModalEquiv.symm v).xMode = ⟨v 0, v 1, v 2⟩ := rfl
@[simp, grind =] theorem planarModalEquiv_symm_yMode (v : EuclideanSpace ℝ (Fin 6)) :
    (planarModalEquiv.symm v).yMode = ⟨v 3, v 4, v 5⟩ := rfl

@[simp high, grind =]
theorem isPhysical_planarModalEquiv_symm_iff (v : EuclideanSpace ℝ (Fin 6)) :
    (planarModalEquiv.symm v).IsPhysical ↔ ∀ j : Fin 6, 0 < v j := by
  rw [PlanarModal.isPhysical_iff, planarModalEquiv_symm_xMode, planarModalEquiv_symm_yMode,
    ModalMode.isPhysical_iff, ModalMode.isPhysical_iff]
  exact ⟨fun ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩⟩ j ↦ by fin_cases j <;> assumption,
    fun h ↦ ⟨⟨h 0, h 1, h 2⟩, ⟨h 3, h 4, h 5⟩⟩⟩

private lemma continuousOn_modeFRF_of_coords {E : Type*} [TopologicalSpace E] {s : Set E}
    {m : E → ModalMode} (hfn : ContinuousOn (fun x ↦ (m x).naturalFreq) s)
    (hfk : ContinuousOn (fun x ↦ (m x).stiffness) s)
    (hfζ : ContinuousOn (fun x ↦ (m x).dampingRatio) s)
    (hphys : ∀ x ∈ s, (m x).IsPhysical) (ω : ℝ) :
    ContinuousOn (fun x ↦ (m x).modeFRF ω) s := by
  have hωn : ContinuousOn (fun x ↦ (m x).angularNaturalFreq) s := continuousOn_const.mul hfn
  have hfreq : ContinuousOn (fun x ↦ (m x).freqRatio ω) s :=
    continuousOn_const.div hωn fun x hx ↦ (m x).angularNaturalFreq_ne_zero (hphys x hx)
  have hden : ContinuousOn (fun x ↦ (m x).stiffness * (m x).frfDenomSq ω) s :=
    hfk.mul (((continuousOn_const.sub (hfreq.pow 2)).pow 2).add
      (((continuousOn_const.mul hfζ).mul hfreq).pow 2))
  have hne : ∀ x ∈ s, (m x).stiffness * (m x).frfDenomSq ω ≠ 0 :=
    fun x hx ↦ ((m x).stiffness_mul_frfDenomSq_pos (hphys x hx) ω).ne'
  have hre : ContinuousOn (fun x ↦ (m x).modeFRFRe ω) s :=
    (continuousOn_const.sub (hfreq.pow 2)).div hden hne
  have him : ContinuousOn (fun x ↦ (m x).modeFRFIm ω) s :=
    ((continuousOn_const.mul hfζ).mul hfreq).neg.div hden hne
  rw [show (fun x ↦ (m x).modeFRF ω) =
      fun x ↦ ((m x).modeFRFRe ω : ℂ) + ((m x).modeFRFIm ω : ℂ) * Complex.I from
    funext fun x ↦ (Complex.re_add_im ((m x).modeFRF ω)).symm]
  exact (Complex.continuous_ofReal.comp_continuousOn hre).add
    ((Complex.continuous_ofReal.comp_continuousOn him).mul continuousOn_const)

/-- Parameter-space continuity of $v \mapsto G(v, \omega)$ on $\{v \in \mathbb{R}^3 \mid \forall
j,\,0 < v_j\}$. -/
theorem continuousOn_modalModeEquiv_symm_modeFRF (ω : ℝ) :
    ContinuousOn (fun v : EuclideanSpace ℝ (Fin 3) ↦ (modalModeEquiv.symm v).modeFRF ω)
      {v : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, 0 < v j} :=
  continuousOn_modeFRF_of_coords
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0).continuousOn
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1).continuousOn
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2).continuousOn
    (fun v hv ↦ (isPhysical_modalModeEquiv_symm_iff v).mpr hv) ω

/-- Parameter-space continuity of $v \mapsto G_x(v, \omega)$ on $\{v \in \mathbb{R}^6 \mid \forall
j,\,0 < v_j\}$. -/
theorem continuousOn_planarModalEquiv_symm_xMode_modeFRF (ω : ℝ) :
    ContinuousOn (fun v : EuclideanSpace ℝ (Fin 6) ↦ (planarModalEquiv.symm v).xMode.modeFRF ω)
      {v : EuclideanSpace ℝ (Fin 6) | ∀ j : Fin 6, 0 < v j} :=
  continuousOn_modeFRF_of_coords
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0).continuousOn
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 6) ↦ v 1).continuousOn
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 6) ↦ v 2).continuousOn
    (fun v hv ↦ PlanarModal.xMode_isPhysical ((isPhysical_planarModalEquiv_symm_iff v).mpr hv)) ω

/-- Parameter-space continuity of $v \mapsto G_y(v, \omega)$ on $\{v \in \mathbb{R}^6 \mid \forall
j,\,0 < v_j\}$. -/
theorem continuousOn_planarModalEquiv_symm_yMode_modeFRF (ω : ℝ) :
    ContinuousOn (fun v : EuclideanSpace ℝ (Fin 6) ↦ (planarModalEquiv.symm v).yMode.modeFRF ω)
      {v : EuclideanSpace ℝ (Fin 6) | ∀ j : Fin 6, 0 < v j} :=
  continuousOn_modeFRF_of_coords
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 6) ↦ v 3).continuousOn
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 6) ↦ v 4).continuousOn
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 6) ↦ v 5).continuousOn
    (fun v hv ↦ PlanarModal.yMode_isPhysical ((isPhysical_planarModalEquiv_symm_iff v).mpr hv)) ω

/-! ### Milling cutting process configuration -/

/-- Milling process cutting configuration $(k_t, k_n, \phi_s, \phi_e, N_t)$. -/
@[ext]
structure CuttingConfig where
  /-- Tangential specific cutting force coefficient $k_t$ ($\mathrm{N/mm^2}$). -/
  kt : ℝ
  /-- Dimensionless radial-to-tangential cutting force ratio $k_n$. -/
  kn : ℝ
  /-- Cutter entry (start) immersion angle $\phi_s$ in degrees. -/
  phiStartDeg : ℝ
  /-- Cutter exit immersion angle $\phi_e$ in degrees. -/
  phiExitDeg : ℝ
  /-- Number of cutting flutes (teeth) $N_t$ on the milling tool. -/
  numFlutes : ℕ

namespace CuttingConfig

/-- Start immersion angle $\phi_s$ converted from degrees to radians. -/
noncomputable def phiStartRad (c : CuttingConfig) : ℝ := c.phiStartDeg * Real.pi / 180
theorem phiStartRad_def (c : CuttingConfig) : c.phiStartRad = c.phiStartDeg * Real.pi / 180 := rfl

/-- Exit immersion angle $\phi_e$ converted from degrees to radians. -/
noncomputable def phiExitRad (c : CuttingConfig) : ℝ := c.phiExitDeg * Real.pi / 180
theorem phiExitRad_def (c : CuttingConfig) : c.phiExitRad = c.phiExitDeg * Real.pi / 180 := rfl

/-- Angular pitch $\phi_p = 2\pi / N_t$ in radians between adjacent tool flutes. -/
noncomputable def toothPitchRad (c : CuttingConfig) : ℝ := 2 * Real.pi / (c.numFlutes : ℝ)
theorem toothPitchRad_def (c : CuttingConfig) :
    c.toothPitchRad = 2 * Real.pi / (c.numFlutes : ℝ) := rfl

/-- Physical admissibility of a milling cutting configuration. -/
def IsPhysical (c : CuttingConfig) : Prop :=
  0 < c.kt ∧ 0 ≤ c.kn ∧ c.phiStartDeg < c.phiExitDeg ∧
    c.phiExitDeg - c.phiStartDeg ≤ 360 ∧ 0 < c.numFlutes
theorem isPhysical_def (c : CuttingConfig) :
    c.IsPhysical = (0 < c.kt ∧ 0 ≤ c.kn ∧ c.phiStartDeg < c.phiExitDeg ∧
      c.phiExitDeg - c.phiStartDeg ≤ 360 ∧ 0 < c.numFlutes) := rfl
@[simp, grind =] theorem isPhysical_iff (c : CuttingConfig) :
    c.IsPhysical ↔ 0 < c.kt ∧ 0 ≤ c.kn ∧ c.phiStartDeg < c.phiExitDeg ∧
      c.phiExitDeg - c.phiStartDeg ≤ 360 ∧ 0 < c.numFlutes := Iff.rfl

/-- Positive tangential cutting force coefficient from `CuttingConfig.IsPhysical`. -/
theorem kt_pos {c : CuttingConfig} (hc : c.IsPhysical) : 0 < c.kt := hc.1
/-- Nonnegative radial cutting force ratio from `CuttingConfig.IsPhysical`. -/
theorem kn_nonneg {c : CuttingConfig} (hc : c.IsPhysical) : 0 ≤ c.kn := hc.2.1
/-- Positive flute count from `CuttingConfig.IsPhysical`. -/
theorem numFlutes_pos {c : CuttingConfig} (hc : c.IsPhysical) : 0 < c.numFlutes := hc.2.2.2.2

/-- Strict entry-to-exit immersion ordering in degrees from `CuttingConfig.IsPhysical`. -/
theorem phiStartDeg_lt_phiExitDeg {c : CuttingConfig} (hc : c.IsPhysical) :
    c.phiStartDeg < c.phiExitDeg := hc.2.2.1
/-- Immersion span bound $\phi_e - \phi_s \le 360^\circ$ from `CuttingConfig.IsPhysical`. -/
theorem phiExitDeg_sub_phiStartDeg_le {c : CuttingConfig} (hc : c.IsPhysical) :
    c.phiExitDeg - c.phiStartDeg ≤ 360 := hc.2.2.2.1

/-- Strict ordering $\phi_s < \phi_e$ in radians for a physical cutting configuration. -/
theorem phiStartRad_lt_phiExitRad {c : CuttingConfig} (hc : c.IsPhysical) :
    c.phiStartRad < c.phiExitRad :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hc.2.2.1 Real.pi_pos) (by norm_num)

/-- Immersion span bound $\phi_e - \phi_s \le 2\pi$ in radians for a physical cutting config. -/
theorem phiExitRad_sub_phiStartRad_le_two_pi {c : CuttingConfig} (hc : c.IsPhysical) :
    c.phiExitRad - c.phiStartRad ≤ 2 * Real.pi := by
  have hdeg : (c.phiExitDeg - c.phiStartDeg) * Real.pi ≤ 360 * Real.pi :=
    mul_le_mul_of_nonneg_right hc.2.2.2.1 Real.pi_pos.le
  rw [phiExitRad_def, phiStartRad_def]
  linarith

/-- Positive tooth pitch angle $\phi_p > 0$ for a physical cutting configuration. -/
theorem toothPitchRad_pos {c : CuttingConfig} (hc : c.IsPhysical) : 0 < c.toothPitchRad :=
  div_pos (mul_pos zero_lt_two Real.pi_pos) (Nat.cast_pos.mpr (c.numFlutes_pos hc))

/-- Full-immersion slot milling predicate ($\phi_s = 0^\circ$, $\phi_e = 180^\circ$). -/
def IsSlotMilling (c : CuttingConfig) : Prop := c.phiStartDeg = 0 ∧ c.phiExitDeg = 180
theorem isSlotMilling_def (c : CuttingConfig) :
    c.IsSlotMilling = (c.phiStartDeg = 0 ∧ c.phiExitDeg = 180) := rfl
@[simp, grind =] theorem isSlotMilling_iff (c : CuttingConfig) :
    c.IsSlotMilling ↔ c.phiStartDeg = 0 ∧ c.phiExitDeg = 180 := Iff.rfl

/-- In slot milling, the start immersion angle in radians is $0$. -/
theorem phiStartRad_of_isSlotMilling {c : CuttingConfig} (h : c.IsSlotMilling) :
    c.phiStartRad = 0 := by simp [phiStartRad_def, h.1]

/-- In slot milling, the exit immersion angle in radians is $\pi$. -/
theorem phiExitRad_of_isSlotMilling {c : CuttingConfig} (h : c.IsSlotMilling) :
    c.phiExitRad = Real.pi := by rw [phiExitRad_def, h.2]; ring

end CuttingConfig

/-! ### Synthetic and empirical benchmark datasets (Tables 1–4) -/

/-- Cutting parameters for Synthetic Example 1 (two-flute slot milling, Table 1). -/
def ex1Cutting : CuttingConfig := ⟨556.31, 0.404, 0, 180, 2⟩
/-- Cutting parameters for Synthetic Example 2 (four-flute slot milling, Table 1). -/
def ex2Cutting : CuttingConfig := ⟨695, 0.404, 0, 180, 4⟩
/-- Cutting parameters for Synthetic Example 3 ($\phi_s = 126.9^\circ$, $\phi_e = 180^\circ$). -/
def ex3Cutting : CuttingConfig := ⟨2173, 0.268, 126.9, 180, 3⟩
/-- Target planar modal parameters for Synthetic Example 1 (Tables 1 and 2). -/
def ex1TargetModal : PlanarModal := ⟨⟨903, 12.53, 0.03⟩, ⟨903, 12.53, 0.03⟩⟩
/-- Target planar modal parameters for Synthetic Example 2 (Tables 1 and 2). -/
def ex2TargetModal : PlanarModal := ⟨⟨500, 8, 0.02⟩, ⟨500, 8, 0.02⟩⟩
/-- Target planar modal parameters for Synthetic Example 3 (Tables 1 and 2). -/
def ex3TargetModal : PlanarModal := ⟨⟨900, 9, 0.02⟩, ⟨950, 10, 0.01⟩⟩
/-- Newton-Raphson predicted planar modal parameters for Synthetic Example 1 (Table 2). -/
def ex1PredictedModal : PlanarModal := ⟨⟨910.4, 13.44, 0.0287⟩, ⟨910.4, 13.44, 0.0286⟩⟩
/-- Newton-Raphson predicted planar modal parameters for Synthetic Example 2 (Table 2). -/
def ex2PredictedModal : PlanarModal := ⟨⟨503.5, 8.66, 0.0196⟩, ⟨503.5, 8.66, 0.0196⟩⟩
/-- Newton-Raphson predicted planar modal parameters for Synthetic Example 3 (Table 2). -/
def ex3PredictedModal : PlanarModal := ⟨⟨906.8, 9.49, 0.0183⟩, ⟨947.7, 9.56, 0.0104⟩⟩
/-- Cutting parameters for the Eynian four-flute aluminum 7075-T651 experiment (Section 3.1). -/
def eynianCutting : CuttingConfig := ⟨1110, 0.22, 0, 180, 4⟩

/-- Stationary two-mode planar parameters (`0` = Mode 1, `1` = Mode 2, Table 3, $\mathrm{MN/m}$). -/
def eynianIdleMode : Fin 2 → PlanarModal :=
  ![⟨⟨3890, 22.60, 0.0196⟩, ⟨3872, 23.40, 0.0220⟩⟩,
    ⟨⟨4182, 15.40, 0.0170⟩, ⟨4127, 25.10, 0.0177⟩⟩]
@[simp, grind =] theorem eynianIdleMode_zero :
    eynianIdleMode 0 = ⟨⟨3890, 22.60, 0.0196⟩, ⟨3872, 23.40, 0.0220⟩⟩ := rfl
@[simp, grind =] theorem eynianIdleMode_one :
    eynianIdleMode 1 = ⟨⟨4182, 15.40, 0.0170⟩, ⟨4127, 25.10, 0.0177⟩⟩ := rfl

/-- In-process axisymmetric mode from the Newton-Raphson method (Table 4). -/
def eynianNewtonMode : ModalMode := ⟨4103.4, 11.65, 0.0269⟩
/-- In-process axisymmetric mode from the Two-Point Method (Method 1 in Table 4). -/
def eynianTwoPointMode : ModalMode := ⟨4124, 10.63, 0.0307⟩
/-- In-process axisymmetric mode from the Regression Method (Method 2 in Table 4). -/
def eynianRegressionMode : ModalMode := ⟨4103, 8.90, 0.0379⟩

/-- Physicality of `ex1Cutting`. -/
theorem ex1Cutting_isPhysical : ex1Cutting.IsPhysical := by simp [ex1Cutting]; norm_num
/-- Physicality of `ex2Cutting`. -/
theorem ex2Cutting_isPhysical : ex2Cutting.IsPhysical := by simp [ex2Cutting]; norm_num
/-- Physicality of `ex3Cutting`. -/
theorem ex3Cutting_isPhysical : ex3Cutting.IsPhysical := by simp [ex3Cutting]; norm_num
/-- Physicality of `eynianCutting`. -/
theorem eynianCutting_isPhysical : eynianCutting.IsPhysical := by simp [eynianCutting]; norm_num
/-- Physicality of `ex1TargetModal`. -/
theorem ex1TargetModal_isPhysical : ex1TargetModal.IsPhysical := by simp [ex1TargetModal]; norm_num
/-- Physicality of `ex2TargetModal`. -/
theorem ex2TargetModal_isPhysical : ex2TargetModal.IsPhysical := by simp [ex2TargetModal]; norm_num
/-- Physicality of `ex3TargetModal`. -/
theorem ex3TargetModal_isPhysical : ex3TargetModal.IsPhysical := by simp [ex3TargetModal]; norm_num
/-- Physicality of `ex1PredictedModal`. -/
theorem ex1PredictedModal_isPhysical : ex1PredictedModal.IsPhysical := by
  simp [ex1PredictedModal]; norm_num
/-- Physicality of `ex2PredictedModal`. -/
theorem ex2PredictedModal_isPhysical : ex2PredictedModal.IsPhysical := by
  simp [ex2PredictedModal]; norm_num
/-- Physicality of `ex3PredictedModal`. -/
theorem ex3PredictedModal_isPhysical : ex3PredictedModal.IsPhysical := by
  simp [ex3PredictedModal]; norm_num
/-- Both stationary hammer-test modes in Table 3 are physical. -/
theorem eynianIdleMode_isPhysical (l : Fin 2) : (eynianIdleMode l).IsPhysical := by
  fin_cases l <;> (simp; norm_num)
/-- Physicality of `eynianNewtonMode`. -/
theorem eynianNewtonMode_isPhysical : eynianNewtonMode.IsPhysical := by
  simp [eynianNewtonMode]; norm_num
/-- Physicality of `eynianTwoPointMode`. -/
theorem eynianTwoPointMode_isPhysical : eynianTwoPointMode.IsPhysical := by
  simp [eynianTwoPointMode]; norm_num
/-- Physicality of `eynianRegressionMode`. -/
theorem eynianRegressionMode_isPhysical : eynianRegressionMode.IsPhysical := by
  simp [eynianRegressionMode]; norm_num

/-- Strict passivity of the two-mode stationary feed-direction FRF from Table 3. -/
theorem eynianIdleX_multiModeFRF_im_neg {ω : ℝ} (hω : 0 < ω) :
    (multiModeFRF (fun l : Fin 2 ↦ (eynianIdleMode l).xMode) ω).im < 0 :=
  multiModeFRF_im_neg (fun l ↦ (eynianIdleMode_isPhysical l).1) hω

/-- Strict passivity of the two-mode stationary cross-feed-direction FRF from Table 3. -/
theorem eynianIdleY_multiModeFRF_im_neg {ω : ℝ} (hω : 0 < ω) :
    (multiModeFRF (fun l : Fin 2 ↦ (eynianIdleMode l).yMode) ω).im < 0 :=
  multiModeFRF_im_neg (fun l ↦ (eynianIdleMode_isPhysical l).2) hω

/-- Synthetic Example 1 is full-immersion slot milling. -/
theorem ex1Cutting_isSlotMilling : ex1Cutting.IsSlotMilling := ⟨rfl, rfl⟩
/-- Synthetic Example 2 is full-immersion slot milling. -/
theorem ex2Cutting_isSlotMilling : ex2Cutting.IsSlotMilling := ⟨rfl, rfl⟩
/-- The Eynian aluminum 7075-T651 benchmark is full-immersion slot milling. -/
theorem eynianCutting_isSlotMilling : eynianCutting.IsSlotMilling := ⟨rfl, rfl⟩
/-- Synthetic Example 3 ($\phi_s = 126.9^\circ$) is partial-immersion milling, not slot milling. -/
theorem not_ex3Cutting_isSlotMilling : ¬ ex3Cutting.IsSlotMilling := by
  simp [ex3Cutting]; norm_num

/-- Synthetic Example 1 target modal parameters are axisymmetric. -/
theorem ex1TargetModal_isAxisymmetric : ex1TargetModal.IsAxisymmetric := rfl
/-- Synthetic Example 2 target modal parameters are axisymmetric. -/
theorem ex2TargetModal_isAxisymmetric : ex2TargetModal.IsAxisymmetric := rfl
/-- Synthetic Example 2 predicted modal parameters are axisymmetric. -/
theorem ex2PredictedModal_isAxisymmetric : ex2PredictedModal.IsAxisymmetric := rfl
/-- Synthetic Example 1 predicted modal parameters have $\zeta_x \ne \zeta_y$. -/
theorem not_ex1PredictedModal_isAxisymmetric : ¬ ex1PredictedModal.IsAxisymmetric := by
  simp [ex1PredictedModal, ModalMode.ext_iff]; norm_num
/-- Synthetic Example 3 target modal parameters are non-axisymmetric. -/
theorem not_ex3TargetModal_isAxisymmetric : ¬ ex3TargetModal.IsAxisymmetric := by
  simp [ex3TargetModal, ModalMode.ext_iff]

/-- In-process natural frequency shift: $4103.4\,\mathrm{Hz} < 4182\,\mathrm{Hz}$. -/
theorem eynianNewtonMode_naturalFreq_lt :
    eynianNewtonMode.naturalFreq < (eynianIdleMode 1).xMode.naturalFreq := by
  simp [eynianNewtonMode]; norm_num
/-- In-process modal stiffness softening: $11.65\,\mathrm{MN/m} < 15.40\,\mathrm{MN/m}$. -/
theorem eynianNewtonMode_stiffness_lt :
    eynianNewtonMode.stiffness < (eynianIdleMode 1).xMode.stiffness := by
  simp [eynianNewtonMode]; norm_num
/-- In-process damping ratio increase: $0.0170 < 0.0269$. -/
theorem eynianIdleMode_one_dampingRatio_lt :
    (eynianIdleMode 1).xMode.dampingRatio < eynianNewtonMode.dampingRatio := by
  simp [eynianNewtonMode]; norm_num

/-- Componentwise relative error in Example 1 is strictly below $8\%$ across all six coordinates. -/
theorem ex1Modal_relError_lt (j : Fin 6) :
    |planarModalEquiv ex1PredictedModal j - planarModalEquiv ex1TargetModal j| /
      planarModalEquiv ex1TargetModal j < 8 / 100 := by
  fin_cases j <;> simp [ex1PredictedModal, ex1TargetModal] <;> norm_num

/-- Componentwise relative error in Example 2 is $< 8.3\%$ vs Target and $< 8\%$ vs Predicted. -/
theorem ex2Modal_relError_lt (j : Fin 6) :
    |planarModalEquiv ex2PredictedModal j - planarModalEquiv ex2TargetModal j| /
        planarModalEquiv ex2TargetModal j < 83 / 1000 ∧
      |planarModalEquiv ex2PredictedModal j - planarModalEquiv ex2TargetModal j| /
        planarModalEquiv ex2PredictedModal j < 8 / 100 := by
  fin_cases j <;> simp [ex2PredictedModal, ex2TargetModal] <;> norm_num

/-- Componentwise relative error in Example 3 is $\le 8.5\%$ ($17 / 200$) across all coordinates. -/
theorem ex3Modal_relError_le (j : Fin 6) :
    |planarModalEquiv ex3PredictedModal j - planarModalEquiv ex3TargetModal j| /
      planarModalEquiv ex3TargetModal j ≤ 17 / 200 := by
  fin_cases j <;> simp [ex3PredictedModal, ex3TargetModal] <;> norm_num

/-- Across all three synthetic examples in Table 2, $f_{nx}$ and $f_{ny}$ have $< 1\%$ error. -/
theorem table2_naturalFreq_relError_lt :
    |ex1PredictedModal.xMode.naturalFreq - ex1TargetModal.xMode.naturalFreq| /
      ex1TargetModal.xMode.naturalFreq < 1 / 100 ∧
    |ex1PredictedModal.yMode.naturalFreq - ex1TargetModal.yMode.naturalFreq| /
      ex1TargetModal.yMode.naturalFreq < 1 / 100 ∧
    |ex2PredictedModal.xMode.naturalFreq - ex2TargetModal.xMode.naturalFreq| /
      ex2TargetModal.xMode.naturalFreq < 1 / 100 ∧
    |ex2PredictedModal.yMode.naturalFreq - ex2TargetModal.yMode.naturalFreq| /
      ex2TargetModal.yMode.naturalFreq < 1 / 100 ∧
    |ex3PredictedModal.xMode.naturalFreq - ex3TargetModal.xMode.naturalFreq| /
      ex3TargetModal.xMode.naturalFreq < 1 / 100 ∧
    |ex3PredictedModal.yMode.naturalFreq - ex3TargetModal.yMode.naturalFreq| /
      ex3TargetModal.yMode.naturalFreq < 1 / 100 := by
  simp [ex1PredictedModal, ex1TargetModal, ex2PredictedModal, ex2TargetModal, ex3PredictedModal,
    ex3TargetModal]; norm_num

end Papers.arxiv_2407_10202

