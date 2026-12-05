module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.FinCases

/-!
# Satellite Channel Model for LEO SATCOM

Formalization of Section II-A ("Satellite Channel Model", equations (1)–(14) and Footnote 1
Rician $K$-factor asymptotics) of Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park, and
Wonjae Shin, *Rate-Splitting for Joint Unicast and Multicast Transmission in LEO Satellite Networks
with Non-Uniform Traffic Demand* (`arXiv:2408.02872v1`).

## Main declarations

- **Multi-path ray-tracing baseband channel model (Section II-A, equations (1)–(9))**:
  - `Papers.arxiv_2408_02872.leoRayTracingSignal`,
    `Papers.arxiv_2408_02872.leoChannelCoeff`,
    `Papers.arxiv_2408_02872.leoRayTracingSignal_eq_of_const_delay`: narrowband delay-spread
    factorization $y_k^{[n_x,n_y]}(t) = h_k^{[n_x,n_y]}(t)\,x(t - \tau_{k,0}^{[n_x,n_y]})$.
  - `Papers.arxiv_2408_02872.leoChannelCoeff_of_delay_decomp`,
    `Papers.arxiv_2408_02872.leoComplexChannelGain`,
    `Papers.arxiv_2408_02872.leoSteeringElem`,
    `Papers.arxiv_2408_02872.leoChannelCoeff_eq_mul_gain_steering`: reference-point delay and
    satellite/user Doppler decomposition into complex channel gain $g_k(t)$ and array response
    element $a^{[n_x,n_y]}(\theta_k,\varphi_k)$.
- **TDoA, half-wavelength UPA array response, and link-budget channel power (Section II-A,
  equations (10)–(14))**:
  - `Papers.arxiv_2408_02872.leoPropDistDiff`, `Papers.arxiv_2408_02872.leoTdoa`,
    `Papers.arxiv_2408_02872.leoSteeringElem_wavelength`,
    `Papers.arxiv_2408_02872.leoSteeringElem_half_wavelength`.
  - `Papers.arxiv_2408_02872.leoSteeringVecX`, `Papers.arxiv_2408_02872.leoSteeringVecY`,
    `Papers.arxiv_2408_02872.leoArrayResponse`,
    `Papers.arxiv_2408_02872.leoArrayResponse_eq_exp`,
    `Papers.arxiv_2408_02872.leoArrayResponse_eq_leoSteeringElem_compl_azimuth`,
    `Papers.arxiv_2408_02872.leoArrayResponse_ne_leoSteeringElem_rect_upa`,
    `Papers.arxiv_2408_02872.norm_leoSteeringVecX`,
    `Papers.arxiv_2408_02872.norm_leoSteeringVecY`,
    `Papers.arxiv_2408_02872.norm_leoArrayResponse`,
    `Papers.arxiv_2408_02872.sum_norm_sq_leoArrayResponse`.
  - `Papers.arxiv_2408_02872.leoUnsyncChannelVec`,
    `Papers.arxiv_2408_02872.leoSyncChannelVec`,
    `Papers.arxiv_2408_02872.norm_leoUnsyncChannelVec_eq_norm_leoSyncChannelVec`,
    `Papers.arxiv_2408_02872.leoAvgChannelPower`,
    `Papers.arxiv_2408_02872.leoAvgChannelPower_pos`.
- **Rician fading second-moment identity and $K$-factor asymptotic tightness (Section II-A and
  Footnote 1)**:
  - `Papers.arxiv_2408_02872.leoRicianMean`, `Papers.arxiv_2408_02872.leoRicianVar`,
    `Papers.arxiv_2408_02872.leoRician_second_moment_eq_gamma`,
    `Papers.arxiv_2408_02872.leoRician_integral_normSq_eq_gamma`,
    `Papers.arxiv_2408_02872.leoRicianVar_tendsto_zero`,
    `Papers.arxiv_2408_02872.leoRicianMean_sq_tendsto_gamma`.

## Source correspondence

In `arXiv.tex` (Section II-A, lines 384–631):
- : `leoRayTracingSignal`, `leoRayTracingSignal_def`.
- : `leoRayTracingSignal_eq_of_const_delay`.
- : `leoChannelCoeff`, `leoChannelCoeff_def`.
- , , : `leoChannelCoeff_of_delay_decomp`.
- : `leoChannelCoeff_eq_mul_gain_steering`.
- : `leoComplexChannelGain`, `leoComplexChannelGain_def`.
- : `leoSteeringElem`, `leoSteeringElem_def`, `norm_leoSteeringElem`.
- : `leoPropDistDiff`, `leoPropDistDiff_def`, `leoTdoa`, `leoTdoa_def`.
- : `leoSteeringElem_wavelength`, `leoSteeringElem_half_wavelength`.
- : `leoSteeringVecX`, `leoSteeringVecX_apply`, `leoSteeringVecY`,
  `leoSteeringVecY_apply`, `leoArrayResponse`, `leoArrayResponse_apply`,
  `leoArrayResponse_eq_exp`, `leoArrayResponse_eq_leoSteeringElem_compl_azimuth`,
  `leoArrayResponse_ne_leoSteeringElem_rect_upa`, `norm_leoSteeringVecX`,
  `norm_leoSteeringVecY`, `norm_leoArrayResponse`, `sum_norm_sq_leoArrayResponse`.
- : `leoUnsyncChannelVec`, `leoUnsyncChannelVec_apply`.
- : `leoSyncChannelVec`, `leoSyncChannelVec_apply`,
  `norm_leoUnsyncChannelVec_eq_norm_leoSyncChannelVec`.
- : `leoAvgChannelPower`, `leoAvgChannelPower_def`,
  `leoAvgChannelPower_pos`, `leoRicianMean`, `leoRicianMean_def`, `leoRicianMean_nonneg`,
  `leoRicianVar`, `leoRicianVar_def`, `leoRicianVar_nonneg`,
  `leoRician_second_moment_eq_gamma`, `leoRician_integral_normSq_eq_gamma`,
  `leoRicianVar_tendsto_zero`, `leoRicianMean_sq_tendsto_gamma`.

## Formalization Notes

In `arXiv:2408.02872v1` Section II-A, equations (10)–(11) (, ,
lines 552 and 565) pair $(n_x - 1)$ with $\sin\theta_k$ and $(n_y - 1)$ with $\cos\theta_k$,
whereas equation (12) (, lines 585–594, matching the azimuth convention
of Fig. 1) pairs $(n_x - 1)$ with $\cos\theta_k$ and $(n_y - 1)$ with $\sin\theta_k$. On a
rectangular $3 \times 2$ UPA at $\theta_k = 0, \varphi_k = \pi/6$, no entry of equation (11)
equals $-1$ whereas equation (12) attains $-1$ at $(n_x, n_y) = (3, 1)$
(`leoArrayResponse_ne_leoSteeringElem_rect_upa`). Substituting the complementary azimuth
$\frac{\pi}{2} - \theta_k$ reconciles the two expressions entrywise
(`leoArrayResponse_eq_leoSteeringElem_compl_azimuth`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators
open MeasureTheory

/-! ### Multi-Path Ray-Tracing Baseband Channel Model -/

/-- Noise-free multi-path ray-tracing baseband signal received at a user from a single satellite
antenna element over $L$ propagation paths:
$$y(t) = \sum_{l=0}^{L-1} \alpha_l\, x(t - \tau_l)\,
  \exp(-j 2\pi f_{\mathrm{c}} \tau_l)\, \exp(j 2\pi f_l^{\mathrm{D}} t).$$ -/
noncomputable def leoRayTracingSignal (L : ℕ) (α : ℕ → ℂ) (τ : ℕ → ℝ) (fD : ℕ → ℝ) (fc : ℝ)
    (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ l ∈ Finset.range L,
    α l * x (t - τ l) *
      Complex.exp (-Complex.I * (2 * Real.pi * fc * τ l)) *
      Complex.exp (Complex.I * (2 * Real.pi * fD l * t))

lemma leoRayTracingSignal_def (L : ℕ) (α : ℕ → ℂ) (τ : ℕ → ℝ) (fD : ℕ → ℝ) (fc : ℝ)
    (x : ℝ → ℂ) (t : ℝ) :
    leoRayTracingSignal L α τ fD fc x t =
      ∑ l ∈ Finset.range L,
        α l * x (t - τ l) *
          Complex.exp (-Complex.I * (2 * Real.pi * fc * τ l)) *
          Complex.exp (Complex.I * (2 * Real.pi * fD l * t)) := by
  rfl

/-- Multi-path baseband channel coefficient between a satellite antenna element and a user:
$$h(t) = \sum_{l=0}^{L-1} \alpha_l\,
  \exp\!\left(-j 2\pi \{f_{\mathrm{c}} \tau_l - f_l^{\mathrm{D}} t\}\right).$$ -/
noncomputable def leoChannelCoeff (L : ℕ) (α : ℕ → ℂ) (τ : ℕ → ℝ) (fD : ℕ → ℝ) (fc : ℝ)
    (t : ℝ) : ℂ :=
  ∑ l ∈ Finset.range L,
    α l * Complex.exp (-Complex.I * (2 * Real.pi * (fc * τ l - fD l * t)))

lemma leoChannelCoeff_def (L : ℕ) (α : ℕ → ℂ) (τ : ℕ → ℝ) (fD : ℕ → ℝ) (fc : ℝ) (t : ℝ) :
    leoChannelCoeff L α τ fD fc t =
      ∑ l ∈ Finset.range L,
        α l * Complex.exp (-Complex.I * (2 * Real.pi * (fc * τ l - fD l * t))) := by
  rfl

/-- Under the narrowband small-delay-spread condition $x(t - \tau_l) = x(t - \tau_0)$ for all
propagation paths $0 \le l < L$, the received ray-tracing signal factors as
$y(t) = h(t)\, x(t - \tau_0)$. -/
theorem leoRayTracingSignal_eq_of_const_delay (L : ℕ) (α : ℕ → ℂ) (τ : ℕ → ℝ) (fD : ℕ → ℝ)
    (fc : ℝ) (x : ℝ → ℂ) (t : ℝ)
    (hdelay : ∀ l ∈ Finset.range L, x (t - τ l) = x (t - τ 0)) :
    leoRayTracingSignal L α τ fD fc x t = leoChannelCoeff L α τ fD fc t * x (t - τ 0) := by
  rw [leoRayTracingSignal_def, leoChannelCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hdelay l hl]
  have hexp :
      Complex.exp (-Complex.I * (2 * Real.pi * fc * τ l)) *
          Complex.exp (Complex.I * (2 * Real.pi * fD l * t)) =
        Complex.exp (-Complex.I * (2 * Real.pi * (fc * τ l - fD l * t))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    α l * x (t - τ 0) * Complex.exp (-Complex.I * (2 * Real.pi * fc * τ l)) *
        Complex.exp (Complex.I * (2 * Real.pi * fD l * t)) =
      α l * (Complex.exp (-Complex.I * (2 * Real.pi * fc * τ l)) *
        Complex.exp (Complex.I * (2 * Real.pi * fD l * t))) * x (t - τ 0) := by ring
    _ = α l * Complex.exp (-Complex.I * (2 * Real.pi * (fc * τ l - fD l * t))) *
        x (t - τ 0) := by rw [hexp]

/-- Decomposing each path propagation delay as $\tau_l = \tau_l^{\mathrm{ref}} + \Delta\tau$ into
a reference-point delay $\tau_l^{\mathrm{ref}}$ and a common antenna time difference of arrival
$\Delta\tau$ factors each summand of the channel coefficient into the reference delay-Doppler phase,
the relative multipath excess delay $\tau_l^{\mathrm{ref}} - \tau_0^{\mathrm{ref}}$, and the
spatial TDoA phase. -/
theorem leoChannelCoeff_of_delay_decomp (L : ℕ) (α : ℕ → ℂ) (τ τRef : ℕ → ℝ) (Δτ : ℝ)
    (fD : ℕ → ℝ) (fc : ℝ) (t : ℝ)
    (hτ : ∀ l ∈ Finset.range L, τ l = τRef l + Δτ) :
    leoChannelCoeff L α τ fD fc t =
      ∑ l ∈ Finset.range L,
        α l * Complex.exp (-Complex.I * (2 * Real.pi * (fc * τRef 0 - fD l * t))) *
          Complex.exp (-Complex.I * (2 * Real.pi * (fc * (τRef l - τRef 0)))) *
          Complex.exp (-Complex.I * (2 * Real.pi * fc * Δτ)) := by
  rw [leoChannelCoeff_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [mul_assoc (α l) (Complex.exp _), ← Complex.exp_add,
    mul_assoc (α l) (Complex.exp _), ← Complex.exp_add]
  congr 1
  congr 1
  rw [hτ l hl]
  push_cast
  ring

/-- Complex baseband channel gain encapsulating user-side multipath excess delays and user-mobility
Doppler shifts:
$$g(t) = \sum_{l=0}^{L-1} \alpha_l\,
  \exp\!\left(-j 2\pi \{f_{\mathrm{c}}(\tau_l^{\mathrm{ref}} - \tau_0^{\mathrm{ref}}) -
    f_l^{\mathrm{D,user}} t\}\right).$$ -/
noncomputable def leoComplexChannelGain (L : ℕ) (α : ℕ → ℂ) (τRef : ℕ → ℝ) (fDUser : ℕ → ℝ)
    (fc : ℝ) (t : ℝ) : ℂ :=
  ∑ l ∈ Finset.range L,
    α l * Complex.exp (-Complex.I * (2 * Real.pi * (fc * (τRef l - τRef 0) - fDUser l * t)))

lemma leoComplexChannelGain_def (L : ℕ) (α : ℕ → ℂ) (τRef : ℕ → ℝ) (fDUser : ℕ → ℝ)
    (fc : ℝ) (t : ℝ) :
    leoComplexChannelGain L α τRef fDUser fc t =
      ∑ l ∈ Finset.range L,
        α l * Complex.exp
          (-Complex.I * (2 * Real.pi * (fc * (τRef l - τRef 0) - fDUser l * t))) := by
  rfl

/-- Array steering element associated with carrier frequency $f_{\mathrm{c}}$ and antenna time
difference of arrival $\Delta\tau$:
$$a(\Delta\tau) = \exp(-j 2\pi f_{\mathrm{c}} \Delta\tau).$$ -/
noncomputable def leoSteeringElem (fc Δτ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * fc * Δτ))

lemma leoSteeringElem_def (fc Δτ : ℝ) :
    leoSteeringElem fc Δτ = Complex.exp (-Complex.I * (2 * Real.pi * fc * Δτ)) := by
  rfl

private lemma norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Every array steering element has unit complex modulus. -/
@[simp]
lemma norm_leoSteeringElem (fc Δτ : ℝ) : ‖leoSteeringElem fc Δτ‖ = 1 := by
  rw [leoSteeringElem_def]
  exact_mod_cast norm_exp_neg_I_mul_real (2 * Real.pi * fc * Δτ)

/-- Under path-invariant spatial TDoA $\tau_l = \tau_l^{\mathrm{ref}} + \Delta\tau$ and additive
satellite/user Doppler decomposition
$f_l^{\mathrm{D}} = f^{\mathrm{D,sat}} + f_l^{\mathrm{D,user}}$,
the multi-path channel coefficient factors as the product of the reference delay-Doppler phase,
the complex channel gain $g(t)$, and the steering element $a(\Delta\tau)$. -/
theorem leoChannelCoeff_eq_mul_gain_steering (L : ℕ) (α : ℕ → ℂ) (τ τRef : ℕ → ℝ) (Δτ : ℝ)
    (fD fDUser : ℕ → ℝ) (fDSat fc t : ℝ)
    (hτ : ∀ l ∈ Finset.range L, τ l = τRef l + Δτ)
    (hfD : ∀ l ∈ Finset.range L, fD l = fDSat + fDUser l) :
    leoChannelCoeff L α τ fD fc t =
      Complex.exp (-Complex.I * (2 * Real.pi * (fc * τRef 0 - fDSat * t))) *
        leoComplexChannelGain L α τRef fDUser fc t *
        leoSteeringElem fc Δτ := by
  rw [leoChannelCoeff_def, leoComplexChannelGain_def, leoSteeringElem_def,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  calc
    α l * Complex.exp (-Complex.I * (2 * Real.pi * (fc * τ l - fD l * t))) =
      α l * (Complex.exp (-Complex.I * (2 * Real.pi * (fc * τRef 0 - fDSat * t))) *
        Complex.exp (-Complex.I * (2 * Real.pi * (fc * (τRef l - τRef 0) - fDUser l * t))) *
        Complex.exp (-Complex.I * (2 * Real.pi * fc * Δτ))) := by
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hτ l hl, hfD l hl]
      push_cast
      ring
    _ = Complex.exp (-Complex.I * (2 * Real.pi * (fc * τRef 0 - fDSat * t))) *
        (α l * Complex.exp
          (-Complex.I * (2 * Real.pi * (fc * (τRef l - τRef 0) - fDUser l * t)))) *
        Complex.exp (-Complex.I * (2 * Real.pi * fc * Δτ)) := by ring

/-! ### TDoA, Half-Wavelength UPA Array Response, and Link-Budget Channel Power -/

/-- Propagation distance difference $\Delta d^{[n_x,n_y]}(\theta,\varphi)$ between the reference
element $(0,0)$ and the 0-indexed $(n_x, n_y)$-th uniform planar array element (corresponding to
$(n_x - 1, n_y - 1)$ in 1-indexed notation) for azimuth angle $\theta$ and off-nadir angle
$\varphi$:
$$\Delta d^{[n_x,n_y]}(\theta,\varphi) =
  \sin\varphi \cdot (n_x d_x \sin\theta + n_y d_y \cos\theta).$$ -/
noncomputable def leoPropDistDiff (dx dy θ φ : ℝ) (nx ny : ℕ) : ℝ :=
  Real.sin φ * ((nx : ℝ) * dx * Real.sin θ + (ny : ℝ) * dy * Real.cos θ)

lemma leoPropDistDiff_def (dx dy θ φ : ℝ) (nx ny : ℕ) :
    leoPropDistDiff dx dy θ φ nx ny =
      Real.sin φ * ((nx : ℝ) * dx * Real.sin θ + (ny : ℝ) * dy * Real.cos θ) := by
  rfl

/-- Time difference of arrival $\Delta\tau^{[n_x,n_y]}(\theta,\varphi) =
\Delta d^{[n_x,n_y]}(\theta,\varphi) / c$ between the reference point and the $(n_x, n_y)$-th
antenna element at propagation speed $c$. -/
noncomputable def leoTdoa (c dx dy θ φ : ℝ) (nx ny : ℕ) : ℝ :=
  leoPropDistDiff dx dy θ φ nx ny / c

lemma leoTdoa_def (c dx dy θ φ : ℝ) (nx ny : ℕ) :
    leoTdoa c dx dy θ φ nx ny = leoPropDistDiff dx dy θ φ nx ny / c := by
  rfl

/-- Expressing the carrier frequency as $f_{\mathrm{c}} = c / \lambda$ rewrites the steering
element at the TDoA $\Delta\tau^{[n_x,n_y]}(\theta,\varphi)$ in terms of the carrier wavelength
$\lambda$. -/
theorem leoSteeringElem_wavelength {c wavelength fc dx dy θ φ : ℝ} (nx ny : ℕ)
    (hc : c ≠ 0) (hwavelength : wavelength ≠ 0) (hfc : fc = c / wavelength) :
    leoSteeringElem fc (leoTdoa c dx dy θ φ nx ny) =
      Complex.exp (-Complex.I * ((2 * Real.pi / wavelength) * Real.sin φ *
        ((nx : ℝ) * dx * Real.sin θ + (ny : ℝ) * dy * Real.cos θ))) := by
  rw [leoSteeringElem_def, leoTdoa_def, leoPropDistDiff_def]
  have hreal :
      2 * Real.pi * fc *
          (Real.sin φ * ((nx : ℝ) * dx * Real.sin θ + (ny : ℝ) * dy * Real.cos θ) / c) =
        (2 * Real.pi / wavelength) * Real.sin φ *
          ((nx : ℝ) * dx * Real.sin θ + (ny : ℝ) * dy * Real.cos θ) := by
    rw [hfc]
    field_simp [hc, hwavelength]
  exact_mod_cast congrArg (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ))) hreal

/-- Under half-wavelength inter-element spacing $d_x = d_y = \lambda / 2$ and
$f_{\mathrm{c}} = c / \lambda$, the $(n_x, n_y)$-th steering element simplifies to
$$\exp\!\left(-j\pi \sin\varphi\,(n_x \sin\theta + n_y \cos\theta)\right).$$ -/
theorem leoSteeringElem_half_wavelength {c wavelength fc dx dy θ φ : ℝ} (nx ny : ℕ)
    (hc : c ≠ 0) (hwavelength : wavelength ≠ 0) (hfc : fc = c / wavelength)
    (hdx : dx = wavelength / 2) (hdy : dy = wavelength / 2) :
    leoSteeringElem fc (leoTdoa c dx dy θ φ nx ny) =
      Complex.exp (-Complex.I * (Real.pi * Real.sin φ *
        ((nx : ℝ) * Real.sin θ + (ny : ℝ) * Real.cos θ))) := by
  rw [leoSteeringElem_wavelength nx ny hc hwavelength hfc]
  have hreal :
      (2 * Real.pi / wavelength) * Real.sin φ *
          ((nx : ℝ) * dx * Real.sin θ + (ny : ℝ) * dy * Real.cos θ) =
        Real.pi * Real.sin φ * ((nx : ℝ) * Real.sin θ + (ny : ℝ) * Real.cos θ) := by
    rw [hdx, hdy]
    field_simp [hwavelength]
  exact_mod_cast congrArg (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ))) hreal

/-- Horizontal ($x$-axis) uniform linear subarray steering vector
$\mathbf{a}^x(\theta,\varphi) \in \mathbb{C}^{N_{\mathrm{t}}^x}$ with $n_x$-th entry
$\exp(-j\pi n_x \sin\varphi \cos\theta)$. -/
noncomputable def leoSteeringVecX (Ntx : ℕ) (θ φ : ℝ) : Fin Ntx → ℂ :=
  fun nx ↦ Complex.exp (-Complex.I * (Real.pi * (nx.val : ℝ) * Real.sin φ * Real.cos θ))

lemma leoSteeringVecX_apply (Ntx : ℕ) (θ φ : ℝ) (nx : Fin Ntx) :
    leoSteeringVecX Ntx θ φ nx =
      Complex.exp (-Complex.I * (Real.pi * (nx.val : ℝ) * Real.sin φ * Real.cos θ)) := by
  rfl

/-- Vertical ($y$-axis) uniform linear subarray steering vector
$\mathbf{a}^y(\theta,\varphi) \in \mathbb{C}^{N_{\mathrm{t}}^y}$ with $n_y$-th entry
$\exp(-j\pi n_y \sin\varphi \sin\theta)$. -/
noncomputable def leoSteeringVecY (Nty : ℕ) (θ φ : ℝ) : Fin Nty → ℂ :=
  fun ny ↦ Complex.exp (-Complex.I * (Real.pi * (ny.val : ℝ) * Real.sin φ * Real.sin θ))

lemma leoSteeringVecY_apply (Nty : ℕ) (θ φ : ℝ) (ny : Fin Nty) :
    leoSteeringVecY Nty θ φ ny =
      Complex.exp (-Complex.I * (Real.pi * (ny.val : ℝ) * Real.sin φ * Real.sin θ)) := by
  rfl

/-- Kronecker-product uniform planar array (UPA) response vector
$\mathbf{a}(\theta,\varphi) = \mathbf{a}^x(\theta,\varphi) \otimes \mathbf{a}^y(\theta,\varphi)$
indexed by antenna coordinates $(n_x, n_y) \in \mathrm{Fin}\,N_{\mathrm{t}}^x \times
\mathrm{Fin}\,N_{\mathrm{t}}^y$. -/
noncomputable def leoArrayResponse (Ntx Nty : ℕ) (θ φ : ℝ) : Fin Ntx × Fin Nty → ℂ :=
  fun p ↦ leoSteeringVecX Ntx θ φ p.1 * leoSteeringVecY Nty θ φ p.2

lemma leoArrayResponse_apply (Ntx Nty : ℕ) (θ φ : ℝ) (p : Fin Ntx × Fin Nty) :
    leoArrayResponse Ntx Nty θ φ p =
      leoSteeringVecX Ntx θ φ p.1 * leoSteeringVecY Nty θ φ p.2 := by
  rfl

/-- Combined exponential form of the Kronecker-product UPA response entry at antenna index pair
$p = (n_x, n_y)$. -/
theorem leoArrayResponse_eq_exp (Ntx Nty : ℕ) (θ φ : ℝ) (p : Fin Ntx × Fin Nty) :
    leoArrayResponse Ntx Nty θ φ p =
      Complex.exp (-Complex.I * (Real.pi * Real.sin φ *
        ((p.1.val : ℝ) * Real.cos θ + (p.2.val : ℝ) * Real.sin θ))) := by
  rw [leoArrayResponse_apply, leoSteeringVecX_apply, leoSteeringVecY_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Reconciling equations (10)–(11) with the Kronecker-product
steering vector of equation (12): under half-wavelength spacing
$d_x = d_y = \lambda / 2$, the $(n_x, n_y)$-th entry of $\mathbf{a}^x(\theta,\varphi) \otimes
\mathbf{a}^y(\theta,\varphi)$ equals the TDoA steering element evaluated at the complementary
azimuth angle $\frac{\pi}{2} - \theta$. -/
theorem leoArrayResponse_eq_leoSteeringElem_compl_azimuth {Ntx Nty : ℕ}
    {c wavelength fc dx dy θ φ : ℝ} (p : Fin Ntx × Fin Nty)
    (hc : c ≠ 0) (hwavelength : wavelength ≠ 0) (hfc : fc = c / wavelength)
    (hdx : dx = wavelength / 2) (hdy : dy = wavelength / 2) :
    leoArrayResponse Ntx Nty θ φ p =
      leoSteeringElem fc (leoTdoa c dx dy (Real.pi / 2 - θ) φ p.1.val p.2.val) := by
  rw [leoArrayResponse_eq_exp,
    leoSteeringElem_half_wavelength p.1.val p.2.val hc hwavelength hfc hdx hdy,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

/-- Counterexample witnessing the azimuth $\sin\theta \leftrightarrow \cos\theta$ discrepancy
between equation (11) and equation (12): on a
rectangular $3 \times 2$ half-wavelength UPA at $\theta = 0$ and $\varphi = \pi / 6$, the
Kronecker-product array response at antenna $(2, 0)$ equals $-1$, whereas no antenna coordinate
$(n_x, n_y) \in \mathrm{Fin}\,3 \times \mathrm{Fin}\,2$ makes equation (11) equal to $-1$. -/
theorem leoArrayResponse_ne_leoSteeringElem_rect_upa :
    let c : ℝ := 3e8
    let wavelength : ℝ := 1
    let fc : ℝ := c / wavelength
    let dx : ℝ := wavelength / 2
    let dy : ℝ := wavelength / 2
    let θ : ℝ := 0
    let φ : ℝ := Real.pi / 6
    leoArrayResponse 3 2 θ φ ((2 : Fin 3), (0 : Fin 2)) = -1 ∧
      ∀ q : Fin 3 × Fin 2,
        leoSteeringElem fc (leoTdoa c dx dy θ φ q.1.val q.2.val) ≠ -1 := by
  dsimp only
  have hc : (3e8 : ℝ) ≠ 0 := by norm_num
  have hw : (1 : ℝ) ≠ 0 := by norm_num
  constructor
  · rw [leoArrayResponse_eq_exp]
    trans Complex.exp (-((Real.pi : ℂ) * Complex.I))
    · congr 1
      rw [Real.sin_pi_div_six, Real.cos_zero, Real.sin_zero]
      simp only [Fin.val_two, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero]
      push_cast
      ring
    · rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  · intro ⟨qx, qy⟩
    fin_cases qy
    · suffices h :
          leoSteeringElem (3e8 / 1) (leoTdoa 3e8 (1 / 2) (1 / 2) 0 (Real.pi / 6) qx.val 0) = 1 by
        rw [h]; norm_num
      rw [leoSteeringElem_half_wavelength qx.val 0 hc hw rfl rfl rfl]
      rw [← Complex.exp_zero]
      congr 1
      rw [Real.sin_pi_div_six, Real.sin_zero, Real.cos_zero]
      push_cast
      ring
    · suffices h :
          leoSteeringElem (3e8 / 1) (leoTdoa 3e8 (1 / 2) (1 / 2) 0 (Real.pi / 6) qx.val 1) =
            -Complex.I by
        rw [h]
        intro hcontra
        have him := congrArg Complex.im hcontra
        simp at him
      rw [leoSteeringElem_half_wavelength qx.val 1 hc hw rfl rfl rfl]
      trans Complex.exp (-((Real.pi / 2 : ℂ) * Complex.I))
      · congr 1
        rw [Real.sin_pi_div_six, Real.sin_zero, Real.cos_zero]
        push_cast
        ring
      · rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Each entry of the horizontal steering vector $\mathbf{a}^x(\theta,\varphi)$ has unit modulus. -/
@[simp]
theorem norm_leoSteeringVecX (Ntx : ℕ) (θ φ : ℝ) (nx : Fin Ntx) :
    ‖leoSteeringVecX Ntx θ φ nx‖ = 1 := by
  rw [leoSteeringVecX_apply]
  exact_mod_cast norm_exp_neg_I_mul_real (Real.pi * (nx.val : ℝ) * Real.sin φ * Real.cos θ)

/-- Each entry of the vertical steering vector $\mathbf{a}^y(\theta,\varphi)$ has unit modulus. -/
@[simp]
theorem norm_leoSteeringVecY (Nty : ℕ) (θ φ : ℝ) (ny : Fin Nty) :
    ‖leoSteeringVecY Nty θ φ ny‖ = 1 := by
  rw [leoSteeringVecY_apply]
  exact_mod_cast norm_exp_neg_I_mul_real (Real.pi * (ny.val : ℝ) * Real.sin φ * Real.sin θ)

/-- Each entry of the Kronecker-product UPA array response vector $\mathbf{a}(\theta,\varphi)$ has
unit modulus. -/
@[simp]
theorem norm_leoArrayResponse (Ntx Nty : ℕ) (θ φ : ℝ) (p : Fin Ntx × Fin Nty) :
    ‖leoArrayResponse Ntx Nty θ φ p‖ = 1 := by
  rw [leoArrayResponse_apply, norm_mul, norm_leoSteeringVecX, norm_leoSteeringVecY, mul_one]

/-- The squared Euclidean norm of the UPA array response vector equals the total number of
transmit antennas $N_{\mathrm{t}} = N_{\mathrm{t}}^x N_{\mathrm{t}}^y$. -/
theorem sum_norm_sq_leoArrayResponse (Ntx Nty : ℕ) (θ φ : ℝ) :
    ∑ p : Fin Ntx × Fin Nty, ‖leoArrayResponse Ntx Nty θ φ p‖ ^ 2 = (Ntx * Nty : ℝ) := by
  simp

/-- Unsynchronized spatial channel vector prior to reference delay and satellite Doppler
compensation:
$$\mathbf{h}_k(t) =
  \exp\!\left(-j 2\pi \{f_{\mathrm{c}}\tau_{k,0}^{[1,1]} - f_k^{\mathrm{D,sat}} t\}\right)
  g_k(t)\,\mathbf{a}_k.$$ -/
noncomputable def leoUnsyncChannelVec {ι : Type*} (fc τRef0 fDSat t : ℝ) (g : ℂ)
    (a : ι → ℂ) : ι → ℂ :=
  fun i ↦ Complex.exp (-Complex.I * (2 * Real.pi * (fc * τRef0 - fDSat * t))) * g * a i

@[simp, grind =]
lemma leoUnsyncChannelVec_apply {ι : Type*} (fc τRef0 fDSat t : ℝ) (g : ℂ) (a : ι → ℂ) (i : ι) :
    leoUnsyncChannelVec fc τRef0 fDSat t g a i =
      Complex.exp (-Complex.I * (2 * Real.pi * (fc * τRef0 - fDSat * t))) * g * a i := by
  rfl

/-- Time- and frequency-synchronized spatial channel vector
$\mathbf{h}_k(t) = g_k(t)\,\mathbf{a}_k$. -/
def leoSyncChannelVec {ι : Type*} (g : ℂ) (a : ι → ℂ) : ι → ℂ :=
  fun i ↦ g * a i

@[simp, grind =]
lemma leoSyncChannelVec_apply {ι : Type*} (g : ℂ) (a : ι → ℂ) (i : ι) :
    leoSyncChannelVec g a i = g * a i := by
  rfl

/-- Time and frequency synchronization removes a unit-modulus global phase factor and therefore
preserves the entrywise channel magnitude. -/
theorem norm_leoUnsyncChannelVec_eq_norm_leoSyncChannelVec {ι : Type*} (fc τRef0 fDSat t : ℝ)
    (g : ℂ) (a : ι → ℂ) (i : ι) :
    ‖leoUnsyncChannelVec fc τRef0 fDSat t g a i‖ = ‖leoSyncChannelVec g a i‖ := by
  rw [leoUnsyncChannelVec_apply, leoSyncChannelVec_apply, mul_assoc, norm_mul, norm_mul]
  have hphase :
      ‖Complex.exp (-Complex.I * (2 * Real.pi * (fc * τRef0 - fDSat * t)))‖ = 1 := by
    exact_mod_cast norm_exp_neg_I_mul_real (2 * Real.pi * (fc * τRef0 - fDSat * t))
  rw [hphase, one_mul]

/-- Average channel power determined by the free-space path-loss link budget:
$$\gamma_k = \frac{G_{\mathrm{Tx}} G_{\mathrm{Rx}}}
  {(4\pi f_{\mathrm{c}} d_k / c)^2\, k_{\mathrm{B}} T_{\mathrm{sys}} B}.$$ -/
noncomputable def leoAvgChannelPower (GTx GRx fc d c kB Tsys B : ℝ) : ℝ :=
  (GTx * GRx) / ((4 * Real.pi * fc * d / c) ^ 2 * kB * Tsys * B)

lemma leoAvgChannelPower_def (GTx GRx fc d c kB Tsys B : ℝ) :
    leoAvgChannelPower GTx GRx fc d c kB Tsys B =
      (GTx * GRx) / ((4 * Real.pi * fc * d / c) ^ 2 * kB * Tsys * B) := by
  rfl

/-- The link-budget average channel power $\gamma_k$ is strictly positive whenever the antenna
gains, carrier frequency, propagation distance, speed of light, Boltzmann constant, system noise
temperature, and bandwidth are strictly positive. -/
theorem leoAvgChannelPower_pos {GTx GRx fc d c kB Tsys B : ℝ}
    (hGTx : 0 < GTx) (hGRx : 0 < GRx) (hfc : 0 < fc) (hd : 0 < d) (hc : 0 < c)
    (hkB : 0 < kB) (hTsys : 0 < Tsys) (hB : 0 < B) :
    0 < leoAvgChannelPower GTx GRx fc d c kB Tsys B := by
  rw [leoAvgChannelPower_def]
  positivity

/-! ### Rician Fading Moment Identity and $K$-Factor Asymptotic Tightness -/

/-- Mean $\sqrt{\frac{\kappa \gamma}{2(\kappa + 1)}}$ of the independent real and imaginary
Gaussian components of a Rician complex channel gain with $K$-factor $\kappa$ and average power
$\gamma$. -/
noncomputable def leoRicianMean (κ γ : ℝ) : ℝ :=
  Real.sqrt (κ * γ / (2 * (κ + 1)))

lemma leoRicianMean_def (κ γ : ℝ) :
    leoRicianMean κ γ = Real.sqrt (κ * γ / (2 * (κ + 1))) := by
  rfl

/-- The Rician component mean is non-negative. -/
theorem leoRicianMean_nonneg (κ γ : ℝ) : 0 ≤ leoRicianMean κ γ := by
  rw [leoRicianMean_def]
  exact Real.sqrt_nonneg _

/-- Variance $\frac{\gamma}{2(\kappa + 1)}$ of the independent real and imaginary Gaussian
components of a Rician complex channel gain with $K$-factor $\kappa$ and average power $\gamma$. -/
noncomputable def leoRicianVar (κ γ : ℝ) : ℝ :=
  γ / (2 * (κ + 1))

lemma leoRicianVar_def (κ γ : ℝ) :
    leoRicianVar κ γ = γ / (2 * (κ + 1)) := by
  rfl

/-- The Rician component variance is non-negative for $\kappa \ge 0$ and $\gamma \ge 0$. -/
theorem leoRicianVar_nonneg {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) :
    0 ≤ leoRicianVar κ γ := by
  rw [leoRicianVar_def]
  positivity

/-- Because the real and imaginary components of $g_k(t)$ have mean
$\mu = \sqrt{\frac{\kappa_k\gamma_k}{2(\kappa_k+1)}}$ and variance
$\sigma^2 = \frac{\gamma_k}{2(\kappa_k+1)}$, their combined second moment
$2(\mu^2 + \sigma^2)$ equals the average channel power $\gamma_k$. -/
theorem leoRician_second_moment_eq_gamma {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) :
    2 * (leoRicianMean κ γ ^ 2 + leoRicianVar κ γ) = γ := by
  rw [leoRicianMean_def, leoRicianVar_def]
  have harg : 0 ≤ κ * γ / (2 * (κ + 1)) := by positivity
  have hκ1 : κ + 1 ≠ 0 := by linarith
  rw [Real.sq_sqrt harg]
  field_simp [hκ1]

/-- Measure-theoretic Rician second-moment identity: if the real and imaginary parts of a complex
random variable $g : \Omega \to \mathbb{C}$ each have second moment
$\mu^2 + \sigma^2 = \frac{\kappa\gamma}{2(\kappa+1)} + \frac{\gamma}{2(\kappa+1)}$, then
$\mathbb{E}[\lvert g\rvert^2] = \gamma$. -/
theorem leoRician_integral_normSq_eq_gamma {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g : Ω → ℂ) {κ γ : ℝ}
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (hIntRe : Integrable (fun ω ↦ (g ω).re ^ 2) μ)
    (hIntIm : Integrable (fun ω ↦ (g ω).im ^ 2) μ)
    (hRe : ∫ ω, (g ω).re ^ 2 ∂μ = leoRicianMean κ γ ^ 2 + leoRicianVar κ γ)
    (hIm : ∫ ω, (g ω).im ^ 2 ∂μ = leoRicianMean κ γ ^ 2 + leoRicianVar κ γ) :
    ∫ ω, ‖g ω‖ ^ 2 ∂μ = γ := by
  have hpoint : (fun ω ↦ ‖g ω‖ ^ 2) = fun ω ↦ (g ω).re ^ 2 + (g ω).im ^ 2 := by
    ext ω
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hpoint, integral_add hIntRe hIntIm, hRe, hIm, ← two_mul,
    leoRician_second_moment_eq_gamma hκ hγ]

/-- As the Rician $K$-factor $\kappa \to \infty$, the non-line-of-sight component variance
$\frac{\gamma}{2(\kappa+1)}$ vanishes. -/
theorem leoRicianVar_tendsto_zero (γ : ℝ) :
    Filter.Tendsto (fun κ ↦ leoRicianVar κ γ) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun κ : ℝ ↦ κ + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id
  have h2 : Filter.Tendsto (fun κ : ℝ ↦ (κ + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1
  have h3 : Filter.Tendsto (fun κ : ℝ ↦ (γ / 2) * (κ + 1)⁻¹) Filter.atTop (nhds ((γ / 2) * 0)) :=
    Filter.Tendsto.const_mul (γ / 2) h2
  rw [mul_zero] at h3
  refine h3.congr fun κ ↦ ?_
  simp only [leoRicianVar_def, div_eq_mul_inv, mul_inv]
  ring

/-- As the Rician $K$-factor $\kappa \to \infty$, the deterministic line-of-sight power
$2\,\mu(\kappa,\gamma)^2$ converges to the total average channel power $\gamma$. -/
theorem leoRicianMean_sq_tendsto_gamma {γ : ℝ} (hγ : 0 ≤ γ) :
    Filter.Tendsto (fun κ ↦ 2 * leoRicianMean κ γ ^ 2) Filter.atTop (nhds γ) := by
  have hvar : Filter.Tendsto (fun κ ↦ γ - 2 * leoRicianVar κ γ) Filter.atTop (nhds (γ - 2 * 0)) :=
    tendsto_const_nhds.sub (Filter.Tendsto.const_mul 2 (leoRicianVar_tendsto_zero γ))
  rw [mul_zero, sub_zero] at hvar
  refine hvar.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with κ hκ
  have hid := leoRician_second_moment_eq_gamma hκ hγ
  linarith

end Papers.arxiv_2408_02872

end
