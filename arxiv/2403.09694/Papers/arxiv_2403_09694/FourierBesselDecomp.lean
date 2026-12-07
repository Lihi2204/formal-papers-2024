module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr B. Plachenov, Aleksei. P. Kiselev,
   "Unidirectional pulses: relatively undistorted quasi-spherical waves, Fourier-Bessel
   integrals, and plane-waves decompositions", arXiv:2403.09694 (v3),
   https://arxiv.org/abs/2403.09694v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2403_09694.PlaneWaveDecomp
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier–Bessel Representation of Quasi-Spherical Waves (Section 3.3)

This module formalizes Section 3.3 and `\eqref{FouBess}` of Plachenov and Kiselev
(`arXiv:2403.09694v3`):

* **Azimuthal Bessel $J_0$ integral (`integral_cexp_neg_I_mul_cos_sub_eq_besselJ0`)**:
  For every $m, \varphi_0 \in \mathbb{R}$,
  $$\frac{1}{2\pi} \int_{-\pi}^{\pi} e^{-i m \cos(\varphi - \varphi_0)}\, d\varphi = J_0(m).$$
* **Superposition of monochromatic cylindrical waves (`\eqref{cyl}`) and Fourier–Bessel integral
  (`\eqref{FouBess}`)**:
  Passing to cylindrical coordinates $(x, y) = (\rho\cos\varphi_0, \rho\sin\varphi_0)$ in the
  spherical monochromatic integral `\eqref{uk}`, substituting $k_z = k\cos\chi$, and rescaling
  $\omega = c k$, we derive the cylindrical representation `\eqref{cyl}` and identify the
  quasi-spherical wave with the Fourier–Bessel integral `\eqref{FouBess}` with spectral weight
  $$A(k_z, \omega) = -\frac{i}{c} e^{-(\omega/c - k_z) b}\, \hat{f}(k_z).$$
* **Unidirectional splash-pulse instantiation (`splashPulse_fourierBesselWeight_eq`)**:
  For $\hat{f}(\kappa) = i e^{-(c\tau - \zeta)\kappa}$ ($\zeta < c\tau = b$), the Laplace
  transform yields $f(\theta) = -1 / (\theta + i(b - \zeta))$ and the Fourier–Bessel weight
  reduces to $A(k_z, \omega) = c^{-1} e^{-(\omega\tau - k_z\zeta)}$.

## Main declarations

- `Papers.arxiv_2403_09694.integral_cexp_neg_I_mul_cos_sub_eq_besselJ0`: azimuthal integral
  formula for $J_0(m)$.
- `Papers.arxiv_2403_09694.sphericalBesselIntegral`: intermediate polar-angular Fourier–Bessel
  integral (`main.tex` line 329).
- `Papers.arxiv_2403_09694.cylindricalWaveIntegral`: superposition of monochromatic cylindrical
  waves (`main.tex` eq. `\eqref{cyl}`, line 336).
- `Papers.arxiv_2403_09694.fourierBesselIntegral`: general axisymmetric Fourier–Bessel integral
  (`main.tex` eq. `\eqref{FouBess}`, line 73).
- `Papers.arxiv_2403_09694.fourierBesselWeight`: spectral weight relating `\eqref{RNDW}` to
  `\eqref{FouBess}` (`main.tex` eq. (25), line 345).
- `Papers.arxiv_2403_09694.sphericalMonochromaticIntegral_eq_sphericalBesselIntegral`: azimuthal
  integration of `\eqref{uk}` into `sphericalBesselIntegral`.
- `Papers.arxiv_2403_09694.sphericalBesselIntegral_eq_cylindricalWaveIntegral`: change of
  variables $k_z = k\cos\chi$ into `\eqref{cyl}`.
- `Papers.arxiv_2403_09694.cylindricalWaveIntegral_eq_fourierBesselIntegral`: frequency
  rescaling $\omega = c k$ into `\eqref{FouBess}`.
- `Papers.arxiv_2403_09694.splashPulse_fourierBesselWeight_eq`: explicit Fourier–Bessel weight
  and Laplace waveform for the unidirectional splash pulse.

## Source correspondence

- `main.tex` eq. `\eqref{FouBess}` (lines 72–77): `fourierBesselIntegral`.
- `main.tex` Section 3.3 (lines 322–347): `integral_cexp_neg_I_mul_cos_sub_eq_besselJ0`,
  `sphericalBesselIntegral`, `cylindricalWaveIntegral`, `fourierBesselWeight`,
  `sphericalMonochromaticIntegral_eq_sphericalBesselIntegral`,
  `sphericalBesselIntegral_eq_cylindricalWaveIntegral`,
  `cylindricalWaveIntegral_eq_fourierBesselIntegral`, `splashPulse_fourierBesselWeight_eq`.

## Formalization Notes

None in Section 3.3.
-/

@[expose] public section

namespace Papers.arxiv_2403_09694

open Complex MeasureTheory Set Filter Topology
open scoped Interval

/-! ### Azimuthal Bessel $J_0$ Integral (`main.tex` line 327) -/

/-- Azimuthal integral identity (`main.tex` line 327):
$$\frac{1}{2\pi} \int_{-\pi}^{\pi} e^{-i m \cos(\varphi - \varphi_0)}\, d\varphi = J_0(m).$$ -/
theorem integral_cexp_neg_I_mul_cos_sub_eq_besselJ0 (m φ₀ : ℝ) :
    ((2 * (Real.pi : ℂ))⁻¹) *
        ∫ φ in (-Real.pi)..Real.pi,
          Complex.exp (-I * (m : ℂ) * (Real.cos (φ - φ₀) : ℂ)) =
      (Real.besselJ 0 m : ℂ) := by
  have hbess : (Real.besselJ 0 m : ℂ) =
      ((2 * (Real.pi : ℂ))⁻¹) *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (I * (m : ℂ) * (Real.sin θ : ℂ)) := by
    have h0 : (Real.besselJ (0 : ℝ) m : ℂ) = ((Real.besselJ ((0 : ℤ) : ℝ) m : ℝ) : ℂ) := by simp
    rw [h0, Real.ofReal_besselJ_intCast (0 : ℤ) m, Complex.besselJ_int_eq_integral (0 : ℤ) (m : ℂ)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hbess]
  congr 1
  let c : ℝ := φ₀ + Real.pi / 2
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (I * (m : ℂ) * (Real.sin θ : ℂ))
  have hcongr :
      (∫ φ in (-Real.pi)..Real.pi, Complex.exp (-I * (m : ℂ) * (Real.cos (φ - φ₀) : ℂ))) =
        ∫ φ in (-Real.pi)..Real.pi, g (φ - c) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [g, c]
    have hcos : -Real.cos (φ - φ₀) = Real.sin (φ - (φ₀ + Real.pi / 2)) := by
      have harg : φ - φ₀ = (φ - (φ₀ + Real.pi / 2)) + Real.pi / 2 := by ring
      rw [harg, Real.cos_add_pi_div_two, neg_neg]
    congr 1
    calc -I * (m : ℂ) * (Real.cos (φ - φ₀) : ℂ)
        = I * (m : ℂ) * ((-Real.cos (φ - φ₀) : ℝ) : ℂ) := by push_cast; ring
      _ = I * (m : ℂ) * (Real.sin (φ - (φ₀ + Real.pi / 2)) : ℂ) := by rw [hcos]
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp only [g]
    rw [Real.sin_add_two_pi]
  rw [hcongr, intervalIntegral.integral_comp_sub_right g c]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi - c) (-Real.pi)
  have h1 : -Real.pi - c + 2 * Real.pi = Real.pi - c := by ring
  have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h1, h2] at hshift
  exact hshift

/-! ### Cylindrical-Wave and Fourier–Bessel Integrals (`\eqref{cyl}`, `\eqref{FouBess}`) -/

/-- Intermediate polar-angular Fourier–Bessel representation (`main.tex` line 329):
$$-i \int_{0}^{\pi/2} \sin\chi\, d\chi \int_{(0, \infty)} \hat{f}(k\cos\chi)\,
  J_0(k\rho\sin\chi)\, e^{i k [(ct + ib) - (z + ib)\cos\chi]}\, k\, dk.$$ -/
noncomputable def sphericalBesselIntegral (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) : ℂ :=
  -I * ∫ χ in (0 : ℝ)..(Real.pi / 2),
    (Real.sin χ : ℂ) *
      ∫ k in Ioi (0 : ℝ),
        fHat (k * Real.cos χ) *
          (Real.besselJ 0 (k * cylRadius R * Real.sin χ) : ℂ) *
          Complex.exp (I * (k : ℂ) *
            ((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
              (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ))) *
          (k : ℂ)

lemma sphericalBesselIntegral_def (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) :
    sphericalBesselIntegral fHat b c t R =
      -I * ∫ χ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin χ : ℂ) *
          ∫ k in Ioi (0 : ℝ),
            fHat (k * Real.cos χ) *
              (Real.besselJ 0 (k * cylRadius R * Real.sin χ) : ℂ) *
              Complex.exp (I * (k : ℂ) *
                ((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
                  (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ))) *
              (k : ℂ) := rfl

/-- Superposition of monochromatic cylindrical waves (`\eqref{cyl}`, `main.tex` line 336):
$$-i \int_{(0, \infty)} e^{i k (ct + ib)}\, dk \int_{0}^{k} \hat{f}(k_z)\,
  J_0(\sqrt{k^2 - k_z^2}\,\rho)\, e^{-i k_z (z + ib)}\, dk_z.$$ -/
noncomputable def cylindricalWaveIntegral (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) : ℂ :=
  -I * ∫ k in Ioi (0 : ℝ),
    Complex.exp (I * (k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ))) *
      ∫ kz in (0 : ℝ)..k,
        fHat kz *
          (Real.besselJ 0 (Real.sqrt (k ^ 2 - kz ^ 2) * cylRadius R) : ℂ) *
          Complex.exp (-I * (kz : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))

lemma cylindricalWaveIntegral_def (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) :
    cylindricalWaveIntegral fHat b c t R =
      -I * ∫ k in Ioi (0 : ℝ),
        Complex.exp (I * (k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ))) *
          ∫ kz in (0 : ℝ)..k,
            fHat kz *
              (Real.besselJ 0 (Real.sqrt (k ^ 2 - kz ^ 2) * cylRadius R) : ℂ) *
              Complex.exp (-I * (kz : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ))) := rfl

/-- General axisymmetric Fourier–Bessel integral (`\eqref{FouBess}`, `main.tex` line 73):
$$\int_{(0, \infty)} e^{i\omega t}\, d\omega \int_{0}^{\omega/c} A(k_z, \omega)\,
  e^{-i k_z z}\, J_0(\rho\sqrt{\omega^2/c^2 - k_z^2})\, dk_z.$$ -/
noncomputable def fourierBesselIntegral (A : ℝ → ℝ → ℂ) (c t : ℝ) (R : SpaceVec) : ℂ :=
  ∫ ω in Ioi (0 : ℝ),
    Complex.exp (I * (ω : ℂ) * (t : ℂ)) *
      ∫ kz in (0 : ℝ)..(ω / c),
        A kz ω *
          Complex.exp (-I * (kz : ℂ) * (R 2 : ℂ)) *
          (Real.besselJ 0 (cylRadius R * Real.sqrt ((ω / c) ^ 2 - kz ^ 2)) : ℂ)

lemma fourierBesselIntegral_def (A : ℝ → ℝ → ℂ) (c t : ℝ) (R : SpaceVec) :
    fourierBesselIntegral A c t R =
      ∫ ω in Ioi (0 : ℝ),
        Complex.exp (I * (ω : ℂ) * (t : ℂ)) *
          ∫ kz in (0 : ℝ)..(ω / c),
            A kz ω *
              Complex.exp (-I * (kz : ℂ) * (R 2 : ℂ)) *
              (Real.besselJ 0 (cylRadius R * Real.sqrt ((ω / c) ^ 2 - kz ^ 2)) : ℂ) := rfl

/-- Spectral weight $A(k_z, \omega) = -\frac{i}{c} e^{-(\omega/c - k_z) b} \hat{f}(k_z)$
relating `\eqref{RNDW}` to `\eqref{FouBess}` (`main.tex` eq. (25), line 345). -/
noncomputable def fourierBesselWeight (fHat : ℝ → ℂ) (b c kz ω : ℝ) : ℂ :=
  -(I / (c : ℂ)) * Complex.exp (-(((ω / c - kz) * b : ℝ) : ℂ)) * fHat kz

lemma fourierBesselWeight_def (fHat : ℝ → ℂ) (b c kz ω : ℝ) :
    fourierBesselWeight fHat b c kz ω =
      -(I / (c : ℂ)) * Complex.exp (-(((ω / c - kz) * b : ℝ) : ℂ)) * fHat kz := rfl

/-! ### Private Polar, Change-of-Variables, and Fubini Helpers -/

private lemma exists_cylindrical_angle (R : SpaceVec) :
    ∃ φ₀ : ℝ, R 0 = cylRadius R * Real.cos φ₀ ∧ R 1 = cylRadius R * Real.sin φ₀ := by
  by_cases hρ : cylRadius R = 0
  · have hsq : R 0 ^ 2 + R 1 ^ 2 = 0 := by
      rw [← cylRadius_sq, hρ, zero_pow two_ne_zero]
    have h0 : R 0 = 0 := by nlinarith [sq_nonneg (R 0), sq_nonneg (R 1)]
    have h1 : R 1 = 0 := by nlinarith [sq_nonneg (R 0), sq_nonneg (R 1)]
    exact ⟨0, by simp [hρ, h0], by simp [hρ, h1]⟩
  · let z : ℂ := (R 0 : ℂ) + I * (R 1 : ℂ)
    have hnorm : ‖z‖ = cylRadius R := by
      rw [cylRadius_def, Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp only [z, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_self, add_zero, add_im, mul_im, one_mul, zero_add]
      ring
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hρ
      rw [← hnorm, h0, norm_zero]
    refine ⟨Complex.arg z, ?_, ?_⟩
    · rw [Complex.cos_arg hz_ne, hnorm]
      have hre : z.re = R 0 := by simp [z]
      rw [hre, mul_div_cancel₀ _ hρ]
    · rw [Complex.sin_arg, hnorm]
      have him : z.im = R 1 := by simp [z]
      rw [him, mul_div_cancel₀ _ hρ]

private lemma transverse_dot_eq_cos_sub (R : SpaceVec) {φ₀ : ℝ}
    (hx : R 0 = cylRadius R * Real.cos φ₀) (hy : R 1 = cylRadius R * Real.sin φ₀) (φ : ℝ) :
    R 0 * Real.cos φ + R 1 * Real.sin φ = cylRadius R * Real.cos (φ - φ₀) := by
  rw [hx, hy, Real.cos_sub]
  ring

private lemma integral_Ioi_exp_neg_mul {α : ℝ} (hα : 0 < α) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-α * y) = α⁻¹ := by
  have hint : IntegrableOn (fun y : ℝ ↦ Real.exp (-α * y)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -α < 0) 0
  let F : ℝ → ℝ := fun y ↦ -α⁻¹ * Real.exp (-α * y)
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-α * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) y := by
      simpa using (hasDerivAt_id y).const_mul (-α)
    convert (h1.exp).const_mul (-α⁻¹) using 1
    field_simp [ne_of_gt hα]
  have htend : Tendsto F atTop (nhds 0) := by
    have hlim : Tendsto (fun y : ℝ ↦ -α * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith : -α < 0)
    simpa [F] using (Real.tendsto_exp_atBot.comp hlim).const_mul (-α⁻¹)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F] using hftc

private lemma integral_Ioo_sin_div_cos_sq_mul_exp {r : ℝ} (hr : 0 < r) :
    ∫ χ in Ioo (0 : ℝ) (Real.pi / 2),
        (Real.sin χ / Real.cos χ ^ 2) * Real.exp (-r * ((1 - Real.cos χ) / Real.cos χ)) =
      r⁻¹ := by
  let u : ℝ → ℝ := fun χ ↦ (1 - Real.cos χ) / Real.cos χ
  have himg : u '' Ioo (0 : ℝ) (Real.pi / 2) = Ioi (0 : ℝ) := by
    ext y
    simp only [mem_image, mem_Ioo, mem_Ioi, u]
    constructor
    · rintro ⟨χ, ⟨hχ0, hχpi⟩, rfl⟩
      have hcos_pos : 0 < Real.cos χ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ0, Real.pi_pos], hχpi⟩
      have hcos_lt : Real.cos χ < 1 := by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hχpi, Real.pi_pos]) hχ0
      exact div_pos (sub_pos.mpr hcos_lt) hcos_pos
    · intro hy
      have h1y_pos : 0 < 1 + y := by linarith
      have hinv_pos : 0 < (1 + y)⁻¹ := inv_pos.mpr h1y_pos
      have hinv_lt : (1 + y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      refine ⟨Real.arccos ((1 + y)⁻¹), ⟨Real.arccos_pos.mpr hinv_lt,
        Real.arccos_lt_pi_div_two.mpr hinv_pos⟩, ?_⟩
      rw [Real.cos_arccos (by linarith) (le_of_lt hinv_lt)]
      field_simp [ne_of_gt h1y_pos]
      ring
  have hderiv : ∀ χ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt u (Real.sin χ / Real.cos χ ^ 2) (Ioo 0 (Real.pi / 2)) χ := by
    intro χ hχ
    have hcos_pos : 0 < Real.cos χ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ.1, Real.pi_pos], hχ.2⟩
    have hcos_ne : Real.cos χ ≠ 0 := ne_of_gt hcos_pos
    have h1 : HasDerivWithinAt (fun x : ℝ ↦ (Real.cos x)⁻¹ - 1)
        (-(-Real.sin χ) / Real.cos χ ^ 2) (Ioo 0 (Real.pi / 2)) χ :=
      (((Real.hasDerivAt_cos χ).inv hcos_ne).sub_const 1).hasDerivWithinAt
    have h2 : HasDerivWithinAt u (-(-Real.sin χ) / Real.cos χ ^ 2) (Ioo 0 (Real.pi / 2)) χ :=
      h1.congr
        (fun x hx ↦ by
          have hcx : Real.cos x ≠ 0 :=
            ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
          dsimp [u]
          field_simp [hcx])
        (by
          dsimp [u]
          field_simp [hcos_ne])
    refine h2.congr_deriv ?_
    ring
  have hinj : InjOn u (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro χ₁ hχ₁ χ₂ hχ₂ hxy
    dsimp [u] at hxy
    have hc1 : 0 < Real.cos χ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ₁.1, Real.pi_pos], hχ₁.2⟩
    have hc2 : 0 < Real.cos χ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ₂.1, Real.pi_pos], hχ₂.2⟩
    rw [div_eq_div_iff (ne_of_gt hc1) (ne_of_gt hc2)] at hxy
    have hcos_eq : Real.cos χ₁ = Real.cos χ₂ := by linarith
    exact Real.injOn_cos ⟨le_of_lt hχ₁.1, by linarith [hχ₁.2, Real.pi_pos]⟩
      ⟨le_of_lt hχ₂.1, by linarith [hχ₂.2, Real.pi_pos]⟩ hcos_eq
  rw [← integral_Ioi_exp_neg_mul hr, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun χ hχ ↦ ?_
  have hsin_pos : 0 < Real.sin χ :=
    Real.sin_pos_of_pos_of_lt_pi hχ.1 (by linarith [hχ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos χ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ.1, Real.pi_pos], hχ.2⟩
  rw [smul_eq_mul, abs_of_pos (div_pos hsin_pos (sq_pos_of_pos hcos_pos))]

private lemma integrableOn_mul_right_Ioi {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun k : ℝ ↦ g (k * a)) (Ioi 0) := by
  let φ : ℝ → ℝ := fun k ↦ k * a
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext κ
    simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ mul_pos hk ha,
      fun hκ ↦ ⟨κ / a, div_pos hκ ha, div_mul_cancel₀ κ (ne_of_gt ha)⟩⟩
  have hderiv : ∀ k ∈ Ioi (0 : ℝ), HasDerivWithinAt φ a (Ioi 0) k := fun k _ ↦ by
    simpa [φ] using ((hasDerivAt_id k).mul_const a).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun x _ y _ hxy ↦ mul_right_cancel₀ (ne_of_gt ha) hxy
  rw [← himg] at hg
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv hinj g).mp hg
  have h2 : IntegrableOn (fun k : ℝ ↦ a⁻¹ • (|a| • g (k * a))) (Ioi 0) :=
    Integrable.smul a⁻¹ h1
  refine h2.congr_fun (fun k _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos ha, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt ha)]

private lemma integral_Ioi_mul_right {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) :
    ∫ k in Ioi (0 : ℝ), g (k * a) = a⁻¹ * ∫ κ in Ioi (0 : ℝ), g κ := by
  let φ : ℝ → ℝ := fun k ↦ k * a
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext κ
    simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ mul_pos hk ha,
      fun hκ ↦ ⟨κ / a, div_pos hκ ha, div_mul_cancel₀ κ (ne_of_gt ha)⟩⟩
  have hderiv : ∀ k ∈ Ioi (0 : ℝ), HasDerivWithinAt φ a (Ioi 0) k := fun k _ ↦ by
    simpa [φ] using ((hasDerivAt_id k).mul_const a).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun x _ y _ hxy ↦ mul_right_cancel₀ (ne_of_gt ha) hxy
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hsub
  have hpull : (∫ κ in Ioi (0 : ℝ), g κ) = a * ∫ k in Ioi (0 : ℝ), g (k * a) := by
    rw [hsub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos ha]
  rw [hpull, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha), one_mul]

private lemma ae_comp_mul_right_Ioi {f₁ f₂ : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hae : f₁ =ᵐ[volume.restrict (Ioi 0)] f₂) :
    (fun k : ℝ ↦ f₁ (k * a)) =ᵐ[volume.restrict (Ioi 0)] (fun k : ℝ ↦ f₂ (k * a)) := by
  let S : Set ℝ := toMeasurable volume {κ ∈ Ioi (0 : ℝ) | f₁ κ ≠ f₂ κ}
  have hS_null : volume S = 0 := by
    rw [measure_toMeasurable]
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hae
    have hae' : volume {κ : ℝ | ¬ (κ ∈ Ioi 0 → f₁ κ = f₂ κ)} = 0 := hae
    have hsub : {κ ∈ Ioi (0 : ℝ) | f₁ κ ≠ f₂ κ} ⊆ {κ : ℝ | ¬ (κ ∈ Ioi 0 → f₁ κ = f₂ κ)} :=
      fun κ hκ h ↦ hκ.2 (h hκ.1)
    exact measure_mono_null hsub hae'
  have hpre_null : volume ((fun k : ℝ ↦ k * a) ⁻¹' S) = 0 := by
    rw [Real.volume_preimage_mul_right (ne_of_gt ha), hS_null, mul_zero]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hpre_null) fun k hk hk_pos ↦ ?_
  by_contra hne
  apply hk
  exact subset_toMeasurable volume _ ⟨mul_pos hk_pos ha, hne⟩

private lemma integrableOn_spherical_envelope_strong {fHat₀ : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hfHat₀_meas : StronglyMeasurable fHat₀)
    (hfHat₀_dom : IntegrableOn (fun κ : ℝ ↦ ‖fHat₀ κ‖ * (1 + κ)) (Ioi 0)) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        Real.sin p.1 * ‖fHat₀ (p.2 * Real.cos p.1)‖ * p.2 *
          Real.exp (-p.2 * b * (1 - Real.cos p.1)))
      (Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ)) := by
  let env₀ : ℝ × ℝ → ℝ := fun p ↦
    Real.sin p.1 * ‖fHat₀ (p.2 * Real.cos p.1)‖ * p.2 *
      Real.exp (-p.2 * b * (1 - Real.cos p.1))
  have henv₀_meas : StronglyMeasurable env₀ := by
    have hcomp : StronglyMeasurable (fun p : ℝ × ℝ ↦ fHat₀ (p.2 * Real.cos p.1)) :=
      hfHat₀_meas.comp_measurable (measurable_snd.mul (Real.measurable_cos.comp measurable_fst))
    exact (((((Real.measurable_sin.comp measurable_fst).stronglyMeasurable).mul hcomp.norm).mul
      measurable_snd.stronglyMeasurable).mul
      (Real.measurable_exp.comp
        (((measurable_snd.neg.mul measurable_const).mul
          (measurable_const.sub (Real.measurable_cos.comp measurable_fst)))
        )).stronglyMeasurable)
  let H : ℝ × ℝ → ℝ := fun p ↦
    (Real.sin p.1 / Real.cos p.1 ^ 2) *
      (‖fHat₀ p.2‖ * p.2 * Real.exp (-p.2 * b * ((1 - Real.cos p.1) / Real.cos p.1)))
  have hH_meas : StronglyMeasurable H :=
    ((((Real.measurable_sin.comp measurable_fst).div
      ((Real.measurable_cos.comp measurable_fst).pow_const 2)).stronglyMeasurable).mul
      (((hfHat₀_meas.norm.comp_measurable measurable_snd).mul measurable_snd.stronglyMeasurable).mul
        (Real.measurable_exp.comp
          (((measurable_snd.neg.mul measurable_const).mul
            ((measurable_const.sub (Real.measurable_cos.comp measurable_fst)).div
              (Real.measurable_cos.comp measurable_fst))))).stronglyMeasurable))
  have hH_int_χ : ∀ κ ∈ Ioi (0 : ℝ),
      IntegrableOn (fun χ : ℝ ↦ H (χ, κ)) (Ioo 0 (Real.pi / 2)) ∧
        ∫ χ in Ioo (0 : ℝ) (Real.pi / 2), H (χ, κ) = b⁻¹ * ‖fHat₀ κ‖ := by
    intro κ hκ
    have hκ_pos : 0 < κ := hκ
    have hr : 0 < κ * b := mul_pos hκ_pos hb
    have hlin : (fun χ : ℝ ↦ H (χ, κ)) = fun χ : ℝ ↦
        (‖fHat₀ κ‖ * κ) *
          ((Real.sin χ / Real.cos χ ^ 2) *
            Real.exp (-(κ * b) * ((1 - Real.cos χ) / Real.cos χ))) := by
      ext χ
      dsimp only [H]
      ring_nf
    have heval : ∫ χ in Ioo (0 : ℝ) (Real.pi / 2),
        (Real.sin χ / Real.cos χ ^ 2) *
          Real.exp (-(κ * b) * ((1 - Real.cos χ) / Real.cos χ)) = (κ * b)⁻¹ :=
      integral_Ioo_sin_div_cos_sq_mul_exp hr
    have hbase_int : IntegrableOn
        (fun χ : ℝ ↦ (Real.sin χ / Real.cos χ ^ 2) *
          Real.exp (-(κ * b) * ((1 - Real.cos χ) / Real.cos χ)))
        (Ioo 0 (Real.pi / 2)) := by
      by_contra hnot
      rw [integral_undef hnot] at heval
      exact absurd heval.symm (inv_ne_zero (ne_of_gt hr))
    have hint : IntegrableOn (fun χ : ℝ ↦ H (χ, κ)) (Ioo 0 (Real.pi / 2)) := by
      rw [hlin]
      exact hbase_int.const_mul (‖fHat₀ κ‖ * κ)
    refine ⟨hint, ?_⟩
    rw [hlin, integral_const_mul, heval]
    field_simp [ne_of_gt hκ_pos, ne_of_gt hb]
  have hH_prod : IntegrableOn H (Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integrable_prod_iff' hH_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
      exact (hH_int_χ κ hκ).1
    · have hdom_κ : IntegrableOn (fun κ : ℝ ↦ b⁻¹ * (‖fHat₀ κ‖ * (1 + κ))) (Ioi 0) :=
        hfHat₀_dom.const_mul b⁻¹
      refine hdom_κ.mono' ?_ ?_
      · exact hH_meas.norm.integral_prod_left.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
        have hκ_pos : 0 < κ := hκ
        have hnorm_eq : (∫ χ in Ioo (0 : ℝ) (Real.pi / 2), ‖H (χ, κ)‖) =
            ∫ χ in Ioo (0 : ℝ) (Real.pi / 2), H (χ, κ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun χ hχ ↦ ?_
          have hsin : 0 < Real.sin χ :=
            Real.sin_pos_of_pos_of_lt_pi hχ.1 (by linarith [hχ.2, Real.pi_pos])
          have hcos : 0 < Real.cos χ :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ.1, Real.pi_pos], hχ.2⟩
          have hH_nonneg : 0 ≤ H (χ, κ) := by
            dsimp only [H]
            positivity
          exact Real.norm_of_nonneg hH_nonneg
        rw [hnorm_eq]
        have heq := (hH_int_χ κ hκ).2
        have hnonneg : 0 ≤ ∫ χ in Ioo (0 : ℝ) (Real.pi / 2), H (χ, κ) := by
          rw [heq]
          positivity
        rw [Real.norm_of_nonneg hnonneg, heq]
        have hle : ‖fHat₀ κ‖ ≤ ‖fHat₀ κ‖ * (1 + κ) := by nlinarith [norm_nonneg (fHat₀ κ)]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hb))
  have henv₀_k : ∀ χ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      IntegrableOn (fun k : ℝ ↦ env₀ (χ, k)) (Ioi 0) ∧
        ∫ k in Ioi (0 : ℝ), env₀ (χ, k) = ∫ κ in Ioi (0 : ℝ), H (χ, κ) := by
    intro χ hχ
    have hsin : 0 < Real.sin χ :=
      Real.sin_pos_of_pos_of_lt_pi hχ.1 (by linarith [hχ.2, Real.pi_pos])
    have hcos : 0 < Real.cos χ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ.1, Real.pi_pos], hχ.2⟩
    have hcos_lt : Real.cos χ < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hχ.2, Real.pi_pos]) hχ.1
    let g : ℝ → ℝ := fun κ ↦
      (Real.sin χ / Real.cos χ) * ‖fHat₀ κ‖ * κ *
        Real.exp (-κ * b * ((1 - Real.cos χ) / Real.cos χ))
    have hg_eq : (fun k : ℝ ↦ env₀ (χ, k)) = fun k : ℝ ↦ g (k * Real.cos χ) := by
      ext k
      dsimp only [env₀, g]
      have h2 : -(k * Real.cos χ) * b * ((1 - Real.cos χ) / Real.cos χ) =
          -k * b * (1 - Real.cos χ) := by
        field_simp [ne_of_gt hcos]
      rw [h2]
      field_simp [ne_of_gt hcos]
    have hg_int : IntegrableOn g (Ioi 0) := by
      refine (hfHat₀_dom.const_mul (Real.sin χ / Real.cos χ)).mono' ?_ ?_
      · exact (((hfHat₀_meas.norm.const_mul (Real.sin χ / Real.cos χ)).mul
          measurable_id.stronglyMeasurable).mul
          (Real.measurable_exp.comp
            ((measurable_id.neg.mul measurable_const).mul measurable_const)).stronglyMeasurable
          ).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
        have hκ_pos : 0 < κ := hκ
        have hexp_le : Real.exp (-κ * b * ((1 - Real.cos χ) / Real.cos χ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hsub : 0 < 1 - Real.cos χ := sub_pos.mpr hcos_lt
          have hpos : 0 < κ * b * ((1 - Real.cos χ) / Real.cos χ) := by positivity
          linarith
        have hg_nonneg : 0 ≤ g κ := by
          dsimp only [g]
          positivity
        rw [Real.norm_of_nonneg hg_nonneg]
        dsimp only [g]
        calc (Real.sin χ / Real.cos χ) * ‖fHat₀ κ‖ * κ *
              Real.exp (-κ * b * ((1 - Real.cos χ) / Real.cos χ))
            ≤ (Real.sin χ / Real.cos χ) * ‖fHat₀ κ‖ * κ * 1 := by gcongr
          _ ≤ (Real.sin χ / Real.cos χ) * (‖fHat₀ κ‖ * (1 + κ)) := by
              have hle : ‖fHat₀ κ‖ * κ ≤ ‖fHat₀ κ‖ * (1 + κ) := by nlinarith [norm_nonneg (fHat₀ κ)]
              have hsc : 0 ≤ Real.sin χ / Real.cos χ := by positivity
              nlinarith
    refine ⟨?_, ?_⟩
    · rw [hg_eq]
      exact integrableOn_mul_right_Ioi hcos hg_int
    · rw [hg_eq, integral_Ioi_mul_right hcos, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun κ _ ↦ ?_
      dsimp only [g, H]
      field_simp [ne_of_gt hcos]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integrable_prod_iff henv₀_meas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with χ hχ
    exact (henv₀_k χ hχ).1
  · have hH_left : IntegrableOn (fun χ : ℝ ↦ ∫ κ in Ioi (0 : ℝ), H (χ, κ))
        (Ioo (0 : ℝ) (Real.pi / 2)) :=
      MeasureTheory.Integrable.integral_prod_left
        (by rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hH_prod)
    refine hH_left.congr_fun (fun χ hχ ↦ ?_) measurableSet_Ioo
    have hnorm_eq : (∫ k in Ioi (0 : ℝ), ‖env₀ (χ, k)‖) = ∫ k in Ioi (0 : ℝ), env₀ (χ, k) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
      have hsin : 0 < Real.sin χ :=
        Real.sin_pos_of_pos_of_lt_pi hχ.1 (by linarith [hχ.2, Real.pi_pos])
      have hk_pos : 0 < k := hk
      have henv_nonneg : 0 ≤ env₀ (χ, k) := by
        dsimp only [env₀]
        positivity
      exact Real.norm_of_nonneg henv_nonneg
    rw [hnorm_eq, (henv₀_k χ hχ).2]

/-! ### Equivalence Chain (`main.tex` lines 324–346) -/

/-- Azimuthal integration of the spherical monochromatic representation `\eqref{uk}` yields the
polar-angular Fourier–Bessel integral (`main.tex` lines 324–330). -/
theorem sphericalMonochromaticIntegral_eq_sphericalBesselIntegral
    {fHat : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hfHat : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * (1 + κ)) (Ioi 0))
    (hfHat_meas : AEStronglyMeasurable fHat (volume.restrict (Ioi 0)))
    (c t : ℝ) (R : SpaceVec) :
    sphericalMonochromaticIntegral fHat b c t R =
      sphericalBesselIntegral fHat b c t R := by
  obtain ⟨fHat₀, hfHat₀_meas, hfHat₀_ae⟩ := hfHat_meas
  have hfHat₀_dom : IntegrableOn (fun κ : ℝ ↦ ‖fHat₀ κ‖ * (1 + κ)) (Ioi 0) := by
    refine hfHat.congr_fun_ae ?_
    filter_upwards [hfHat₀_ae] with κ hκ
    rw [hκ]
  obtain ⟨φ₀, hx₀, hy₀⟩ := exists_cylindrical_angle R
  let Z₀ : ℝ → ℂ := fun χ ↦
    (((c * t : ℝ) : ℂ) + I * (b : ℂ)) - (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ)
  let base : ℝ × ℝ → ℂ := fun p ↦
    (Real.sin p.1 : ℂ) *
      (fHat₀ (p.2 * Real.cos p.1) * Complex.exp (I * (p.2 : ℂ) * Z₀ p.1) * (p.2 : ℂ))
  let baseBess : ℝ × ℝ → ℂ := fun p ↦
    (Real.besselJ 0 (p.2 * cylRadius R * Real.sin p.1) : ℂ) * base p
  let F : ℝ → ℝ × ℝ → ℂ := fun φ p ↦
    Complex.exp
      (-I * ((p.2 * cylRadius R * Real.sin p.1 : ℝ) : ℂ) * (Real.cos (φ - φ₀) : ℂ)) *
      base p
  have hZ₀_re : ∀ χ k : ℝ, (I * (k : ℂ) * Z₀ χ).re = -k * b * (1 - Real.cos χ) := by
    intro χ k
    dsimp only [Z₀]
    simp only [mul_re, I_re, zero_mul, I_im, ofReal_re, ofReal_im, sub_re, sub_im, add_re,
      add_im, mul_im, zero_add, sub_zero, one_mul, zero_sub]
    ring
  have hbase_norm : ∀ p : ℝ × ℝ, p ∈ Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ) →
      ‖base p‖ =
        Real.sin p.1 * ‖fHat₀ (p.2 * Real.cos p.1)‖ * p.2 *
          Real.exp (-p.2 * b * (1 - Real.cos p.1)) := by
    intro p hp
    have hsin_pos : 0 < Real.sin p.1 :=
      Real.sin_pos_of_pos_of_lt_pi hp.1.1 (by linarith [hp.1.2, Real.pi_pos])
    have hk_pos : 0 < p.2 := hp.2
    dsimp only [base]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (le_of_lt hsin_pos),
      Complex.norm_of_nonneg (le_of_lt hk_pos), Complex.norm_exp, hZ₀_re]
    ring
  have hbase_meas : StronglyMeasurable base := by
    have hcomp : StronglyMeasurable (fun p : ℝ × ℝ ↦ fHat₀ (p.2 * Real.cos p.1)) :=
      hfHat₀_meas.comp_measurable (measurable_snd.mul (Real.measurable_cos.comp measurable_fst))
    have hZ₀_meas : Measurable Z₀ := by
      dsimp only [Z₀]
      fun_prop
    have hexp_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (I * (p.2 : ℂ) * Z₀ p.1)) :=
      Complex.measurable_exp.comp
        ((measurable_const.mul (Complex.measurable_ofReal.comp measurable_snd)).mul
          (hZ₀_meas.comp measurable_fst))
    exact (((Complex.measurable_ofReal.comp (Real.measurable_sin.comp measurable_fst)
      ).stronglyMeasurable).mul
      ((hcomp.mul hexp_meas.stronglyMeasurable).mul
        (Complex.measurable_ofReal.comp measurable_snd).stronglyMeasurable))
  have hbase_int : IntegrableOn base (Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ)) := by
    refine (integrableOn_spherical_envelope_strong hb hfHat₀_meas hfHat₀_dom).mono'
      hbase_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
    exact le_of_eq (hbase_norm p hp)
  have hbess0 : Real.besselJ (0 : ℝ) = Real.besselJ ((0 : ℤ) : ℝ) := by simp
  have hbaseBess_int : IntegrableOn baseBess (Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ)) := by
    have hbess_meas : Measurable (fun p : ℝ × ℝ ↦
        (Real.besselJ 0 (p.2 * cylRadius R * Real.sin p.1) : ℂ)) := by
      rw [hbess0]
      exact Complex.measurable_ofReal.comp
        ((Real.continuous_besselJ_int (0 : ℤ)).measurable.comp
          ((measurable_snd.mul measurable_const).mul (Real.measurable_sin.comp measurable_fst)))
    refine (integrableOn_spherical_envelope_strong hb hfHat₀_meas hfHat₀_dom).mono'
      (hbess_meas.stronglyMeasurable.mul hbase_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
    dsimp only [baseBess]
    rw [norm_mul, hbess0, Complex.norm_real, Real.norm_eq_abs, ← hbase_norm p hp]
    have hb_le : |Real.besselJ (0 : ℤ) (p.2 * cylRadius R * Real.sin p.1)| ≤ 1 :=
      Real.abs_besselJ_int_le_one (0 : ℤ) _
    nlinarith [norm_nonneg (base p)]
  have hF_meas : StronglyMeasurable (Function.uncurry F) := by
    have hexp_meas : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        Complex.exp (-I * ((q.2.2 * cylRadius R * Real.sin q.2.1 : ℝ) : ℂ) *
          (Real.cos (q.1 - φ₀) : ℂ))) := by
      fun_prop
    exact hexp_meas.stronglyMeasurable.mul (hbase_meas.comp_measurable measurable_snd)
  have hF_φ : ∀ φ : ℝ, IntegrableOn (F φ) (Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ)) := by
    intro φ
    refine hbase_int.norm.mono' (hF_meas.comp_measurable (measurable_const.prodMk measurable_id)
      ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p _
    dsimp only [F]
    rw [norm_mul, show -I * ((p.2 * cylRadius R * Real.sin p.1 : ℝ) : ℂ) *
        (Real.cos (φ - φ₀) : ℂ) =
      ((-(p.2 * cylRadius R * Real.sin p.1 * Real.cos (φ - φ₀)) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hF_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (-Real.pi) Real.pi)).prod
        (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    have hdom : IntegrableOn (fun q : ℝ × (ℝ × ℝ) ↦ ‖base q.2‖)
        (Ioc (-Real.pi) Real.pi ×ˢ (Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ))) := by
      rw [IntegrableOn, Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ), ← Measure.prod_restrict]
      exact hbase_int.norm.comp_snd (volume.restrict (Ioc (-Real.pi) Real.pi))
    refine hdom.mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioc.prod (measurableSet_Ioo.prod measurableSet_Ioi))] with q _
    dsimp only [Function.uncurry, F]
    rw [norm_mul, show -I * ((q.2.2 * cylRadius R * Real.sin q.2.1 : ℝ) : ℂ) *
        (Real.cos (q.1 - φ₀) : ℂ) =
      ((-(q.2.2 * cylRadius R * Real.sin q.2.1 * Real.cos (q.1 - φ₀)) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hswap := MeasureTheory.integral_integral_swap hF_prod
  have hLHS : sphericalMonochromaticIntegral fHat b c t R =
      -(I / (2 * (Real.pi : ℂ))) *
        ∫ φ in (-Real.pi)..Real.pi,
          ∫ p in Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ), F φ p := by
    change -(I / (2 * (Real.pi : ℂ))) *
      ∫ φ in (-Real.pi)..Real.pi,
        ∫ χ in (0 : ℝ)..(Real.pi / 2),
          (Real.sin χ : ℂ) *
            ∫ k in Ioi (0 : ℝ),
              fHat (k * Real.cos χ) *
                Complex.exp (I * (k : ℂ) *
                  ((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
                    (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ) -
                    (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)) * (Real.sin χ : ℂ))) *
                (k : ℂ) = _
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hF_φ_prod : Integrable (F φ)
        ((volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have h := hF_φ φ
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      integral_Ioc_eq_integral_Ioo, Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod (F φ) hF_φ_prod]
    refine setIntegral_congr_fun measurableSet_Ioo fun χ hχ ↦ ?_
    have hcos : 0 < Real.cos χ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ.1, Real.pi_pos], hχ.2⟩
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_comp_mul_right_Ioi hcos hfHat₀_ae] with k hk
    dsimp only [F, base, Z₀]
    rw [hk, transverse_dot_eq_cos_sub R hx₀ hy₀ φ]
    have hexp :
        Complex.exp (I * (k : ℂ) *
          ((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
            (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ) -
            ((cylRadius R * Real.cos (φ - φ₀) : ℝ) : ℂ) * (Real.sin χ : ℂ))) =
        Complex.exp
          (-I * ((k * cylRadius R * Real.sin χ : ℝ) : ℂ) * (Real.cos (φ - φ₀) : ℂ)) *
          Complex.exp (I * (k : ℂ) *
            ((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
              (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have hRHS : sphericalBesselIntegral fHat b c t R =
      -(I / (2 * (Real.pi : ℂ))) *
        ∫ p in Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ),
          ∫ φ in (-Real.pi)..Real.pi, F φ p := by
    have hbaseBess_prod : Integrable baseBess
        ((volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hbaseBess_int
    have hRHS_0 : sphericalBesselIntegral fHat b c t R =
        -I * ∫ p in Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ), baseBess p := by
      rw [sphericalBesselIntegral_def,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        integral_Ioc_eq_integral_Ioo, Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod baseBess hbaseBess_prod]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun χ hχ ↦ ?_
      have hcos : 0 < Real.cos χ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ.1, Real.pi_pos], hχ.2⟩
      rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_comp_mul_right_Ioi hcos hfHat₀_ae] with k hk
      dsimp only [baseBess, base, Z₀]
      rw [hk]
      ring
    rw [hRHS_0, ← integral_const_mul (-I),
      ← integral_const_mul (-(I / (2 * (Real.pi : ℂ))))]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi) fun p _ ↦ ?_
    have hbess_int : (∫ φ in (-Real.pi)..Real.pi, F φ p) =
        (2 * (Real.pi : ℂ)) * baseBess p := by
      dsimp only [F, baseBess]
      rw [intervalIntegral.integral_mul_const]
      have h1 := congrArg ((2 * (Real.pi : ℂ)) * ·)
        (integral_cexp_neg_I_mul_cos_sub_eq_besselJ0 (p.2 * cylRadius R * Real.sin p.1) φ₀)
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
      rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at h1
      rw [h1, mul_assoc]
    rw [hbess_int]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi]
  rw [hLHS, hRHS]
  congr 1
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi_le, hswap]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi) fun p _ ↦ ?_
  rw [intervalIntegral.integral_of_le hpi_le]

/-- Substituting $k_z = k\cos\chi$ transforms the polar-angular Fourier–Bessel integral into
the superposition of monochromatic cylindrical waves `\eqref{cyl}` (`main.tex` lines 332–338). -/
theorem sphericalBesselIntegral_eq_cylindricalWaveIntegral
    {fHat : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hfHat : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * (1 + κ)) (Ioi 0))
    (hfHat_meas : AEStronglyMeasurable fHat (volume.restrict (Ioi 0)))
    (c t : ℝ) (R : SpaceVec) :
    sphericalBesselIntegral fHat b c t R =
      cylindricalWaveIntegral fHat b c t R := by
  obtain ⟨fHat₀, hfHat₀_meas, hfHat₀_ae⟩ := hfHat_meas
  have hfHat₀_dom : IntegrableOn (fun κ : ℝ ↦ ‖fHat₀ κ‖ * (1 + κ)) (Ioi 0) := by
    refine hfHat.congr_fun_ae ?_
    filter_upwards [hfHat₀_ae] with κ hκ
    rw [hκ]
  let Z₀ : ℝ → ℂ := fun χ ↦
    (((c * t : ℝ) : ℂ) + I * (b : ℂ)) - (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ)
  let G : ℝ × ℝ → ℂ := fun p ↦
    (Real.sin p.1 : ℂ) *
      (fHat₀ (p.2 * Real.cos p.1) *
        (Real.besselJ 0 (p.2 * cylRadius R * Real.sin p.1) : ℂ) *
        Complex.exp (I * (p.2 : ℂ) * Z₀ p.1) *
        (p.2 : ℂ))
  have hbess0 : Real.besselJ (0 : ℝ) = Real.besselJ ((0 : ℤ) : ℝ) := by simp
  have hG_meas : StronglyMeasurable G := by
    have hcomp : StronglyMeasurable (fun p : ℝ × ℝ ↦ fHat₀ (p.2 * Real.cos p.1)) :=
      hfHat₀_meas.comp_measurable (measurable_snd.mul (Real.measurable_cos.comp measurable_fst))
    have hZ₀_meas : Measurable Z₀ := by dsimp only [Z₀]; fun_prop
    have hbess_meas : Measurable (fun p : ℝ × ℝ ↦
        (Real.besselJ 0 (p.2 * cylRadius R * Real.sin p.1) : ℂ)) := by
      rw [hbess0]
      exact Complex.measurable_ofReal.comp
        ((Real.continuous_besselJ_int (0 : ℤ)).measurable.comp
          ((measurable_snd.mul measurable_const).mul (Real.measurable_sin.comp measurable_fst)))
    have hexp_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (I * (p.2 : ℂ) * Z₀ p.1)) :=
      Complex.measurable_exp.comp
        ((measurable_const.mul (Complex.measurable_ofReal.comp measurable_snd)).mul
          (hZ₀_meas.comp measurable_fst))
    exact ((Complex.measurable_ofReal.comp (Real.measurable_sin.comp measurable_fst)
      ).stronglyMeasurable).mul
      (((hcomp.mul hbess_meas.stronglyMeasurable).mul hexp_meas.stronglyMeasurable).mul
        (Complex.measurable_ofReal.comp measurable_snd).stronglyMeasurable)
  have hG_prod : Integrable G
      ((volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    refine (integrableOn_spherical_envelope_strong hb hfHat₀_meas hfHat₀_dom).mono'
      hG_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
    have hsin_pos : 0 < Real.sin p.1 :=
      Real.sin_pos_of_pos_of_lt_pi hp.1.1 (by linarith [hp.1.2, Real.pi_pos])
    have hk_pos : 0 < p.2 := hp.2
    have hbess_le : ‖(Real.besselJ 0 (p.2 * cylRadius R * Real.sin p.1) : ℂ)‖ ≤ 1 := by
      rw [hbess0, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_besselJ_int_le_one (0 : ℤ) _
    have hZ₀_re : (I * (p.2 : ℂ) * Z₀ p.1).re = -p.2 * b * (1 - Real.cos p.1) := by
      dsimp only [Z₀]
      simp only [mul_re, I_re, zero_mul, I_im, ofReal_re, ofReal_im, sub_re, sub_im, add_re,
        add_im, mul_im, zero_add, sub_zero, one_mul, zero_sub]
      ring
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (le_of_lt hsin_pos),
      Complex.norm_of_nonneg (le_of_lt hk_pos), Complex.norm_exp, hZ₀_re]
    calc Real.sin p.1 * (‖fHat₀ (p.2 * Real.cos p.1)‖ *
            ‖(Real.besselJ 0 (p.2 * cylRadius R * Real.sin p.1) : ℂ)‖ *
            Real.exp (-p.2 * b * (1 - Real.cos p.1)) * p.2)
        ≤ Real.sin p.1 * (‖fHat₀ (p.2 * Real.cos p.1)‖ * 1 *
            Real.exp (-p.2 * b * (1 - Real.cos p.1)) * p.2) := by gcongr
      _ = Real.sin p.1 * ‖fHat₀ (p.2 * Real.cos p.1)‖ * p.2 *
            Real.exp (-p.2 * b * (1 - Real.cos p.1)) := by ring
  have hLHS : sphericalBesselIntegral fHat b c t R =
      -I * ∫ χ in Ioo (0 : ℝ) (Real.pi / 2), ∫ k in Ioi (0 : ℝ), G (χ, k) := by
    rw [sphericalBesselIntegral_def,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun χ hχ ↦ ?_
    have hcos : 0 < Real.cos χ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ.1, Real.pi_pos], hχ.2⟩
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_comp_mul_right_Ioi hcos hfHat₀_ae] with k hk
    dsimp only [G, Z₀]
    rw [hk]
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry G) hG_prod
  have hRHS : cylindricalWaveIntegral fHat b c t R =
      -I * ∫ k in Ioi (0 : ℝ), ∫ χ in Ioo (0 : ℝ) (Real.pi / 2), G (χ, k) := by
    rw [cylindricalWaveIntegral_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk_pos : 0 < k := hk
    let φ : ℝ → ℝ := fun χ ↦ k * Real.cos χ
    have himg : φ '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) k := by
      ext kz
      simp only [mem_image, mem_Ioo, φ]
      constructor
      · rintro ⟨χ, ⟨hχ0, hχpi⟩, rfl⟩
        have hcos_pos : 0 < Real.cos χ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hχ0, Real.pi_pos], hχpi⟩
        have hcos_lt : Real.cos χ < 1 := by
          simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
            (by linarith [hχpi, Real.pi_pos]) hχ0
        exact ⟨mul_pos hk_pos hcos_pos, mul_lt_of_lt_one_right hk_pos hcos_lt⟩
      · intro hkz
        have hdiv_pos : 0 < kz / k := div_pos hkz.1 hk_pos
        have hdiv_lt : kz / k < 1 := (div_lt_one hk_pos).mpr hkz.2
        refine ⟨Real.arccos (kz / k), ⟨Real.arccos_pos.mpr hdiv_lt,
          Real.arccos_lt_pi_div_two.mpr hdiv_pos⟩, ?_⟩
        rw [Real.cos_arccos (by linarith) (le_of_lt hdiv_lt),
          mul_div_cancel₀ kz (ne_of_gt hk_pos)]
    have hderiv : ∀ χ ∈ Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivWithinAt φ (-k * Real.sin χ) (Ioo 0 (Real.pi / 2)) χ := fun χ _ ↦ by
      convert ((Real.hasDerivAt_cos χ).const_mul k).hasDerivWithinAt using 1
      ring
    have hinj : InjOn φ (Ioo (0 : ℝ) (Real.pi / 2)) := by
      intro χ₁ hχ₁ χ₂ hχ₂ hxy
      dsimp [φ] at hxy
      have hcos_eq : Real.cos χ₁ = Real.cos χ₂ := mul_left_cancel₀ (ne_of_gt hk_pos) hxy
      exact Real.injOn_cos ⟨le_of_lt hχ₁.1, by linarith [hχ₁.2, Real.pi_pos]⟩
        ⟨le_of_lt hχ₂.1, by linarith [hχ₂.2, Real.pi_pos]⟩ hcos_eq
    let Fkz : ℝ → ℂ := fun kz ↦
      fHat₀ kz *
        (Real.besselJ 0 (Real.sqrt (k ^ 2 - kz ^ 2) * cylRadius R) : ℂ) *
        Complex.exp (-I * (kz : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))
    have hinner_eq : (∫ kz in (0 : ℝ)..k,
        fHat kz *
          (Real.besselJ 0 (Real.sqrt (k ^ 2 - kz ^ 2) * cylRadius R) : ℂ) *
          Complex.exp (-I * (kz : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))) =
        ∫ kz in Ioo (0 : ℝ) k, Fkz kz := by
      rw [intervalIntegral.integral_of_le (le_of_lt hk_pos), integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      have hae_sub : fHat =ᵐ[volume.restrict (Ioo 0 k)] fHat₀ :=
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hfHat₀_ae
      filter_upwards [hae_sub] with kz hkz
      dsimp only [Fkz]
      rw [hkz]
    rw [hinner_eq, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj Fkz,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun χ hχ ↦ ?_
    have hsin_pos : 0 < Real.sin χ :=
      Real.sin_pos_of_pos_of_lt_pi hχ.1 (by linarith [hχ.2, Real.pi_pos])
    have habs : |-k * Real.sin χ| = k * Real.sin χ := by
      rw [neg_mul, abs_neg, abs_of_pos (mul_pos hk_pos hsin_pos)]
    have hsqrt : Real.sqrt (k ^ 2 - (k * Real.cos χ) ^ 2) * cylRadius R =
        k * cylRadius R * Real.sin χ := by
      have hsq : k ^ 2 - (k * Real.cos χ) ^ 2 = (k * Real.sin χ) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq χ
        linear_combination -k ^ 2 * hsc
      rw [hsq, Real.sqrt_sq (le_of_lt (mul_pos hk_pos hsin_pos))]
      ring
    rw [real_smul, habs]
    dsimp only [G, Z₀, Fkz, φ]
    rw [hsqrt]
    have hexp_split :
        Complex.exp (I * (k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ))) *
          Complex.exp (-I * ((k * Real.cos χ : ℝ) : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ))) =
        Complex.exp (I * (k : ℂ) *
          ((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
            (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (I * (k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ))) *
          (((k * Real.sin χ : ℝ) : ℂ) *
            (fHat₀ (k * Real.cos χ) *
              (Real.besselJ 0 (k * cylRadius R * Real.sin χ) : ℂ) *
              Complex.exp (-I * ((k * Real.cos χ : ℝ) : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))))
        = (Real.sin χ : ℂ) *
            (fHat₀ (k * Real.cos χ) *
              (Real.besselJ 0 (k * cylRadius R * Real.sin χ) : ℂ) *
              (Complex.exp (I * (k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ))) *
                Complex.exp (-I * ((k * Real.cos χ : ℝ) : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))) *
              (k : ℂ)) := by push_cast; ring
      _ = (Real.sin χ : ℂ) *
            (fHat₀ (k * Real.cos χ) *
              (Real.besselJ 0 (k * cylRadius R * Real.sin χ) : ℂ) *
              Complex.exp (I * (k : ℂ) *
                ((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
                  (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ))) *
              (k : ℂ)) := by rw [hexp_split]
  dsimp only [Function.curry] at hswap
  rw [hLHS, hRHS, hswap]

/-- Frequency rescaling $\omega = c k$ transforms `\eqref{cyl}` into the Fourier–Bessel integral
`\eqref{FouBess}` with weight $A(k_z, \omega) = -\frac{i}{c} e^{-(\omega/c - k_z) b} \hat{f}(k_z)$
(`main.tex` lines 339–346). -/
theorem cylindricalWaveIntegral_eq_fourierBesselIntegral
    (fHat : ℝ → ℂ) (b : ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) (R : SpaceVec) :
    cylindricalWaveIntegral fHat b c t R =
      fourierBesselIntegral (fourierBesselWeight fHat b c) c t R := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hcC_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc_ne
  let φ : ℝ → ℝ := fun k ↦ c * k
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext ω
    simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ mul_pos hc hk,
      fun hω ↦ ⟨ω / c, div_pos hω hc, mul_div_cancel₀ ω hc_ne⟩⟩
  have hderiv : ∀ k ∈ Ioi (0 : ℝ), HasDerivWithinAt φ c (Ioi (0 : ℝ)) k := fun k _ ↦ by
    simpa [φ] using ((hasDerivAt_id k).const_mul c).hasDerivWithinAt
  have hinj : InjOn φ (Ioi (0 : ℝ)) := fun x _ y _ hxy ↦ mul_left_cancel₀ hc_ne hxy
  let H : ℝ → ℂ := fun ω ↦
    Complex.exp (I * (ω : ℂ) * (t : ℂ)) *
      ∫ kz in (0 : ℝ)..(ω / c),
        fourierBesselWeight fHat b c kz ω *
          Complex.exp (-I * (kz : ℂ) * (R 2 : ℂ)) *
          (Real.besselJ 0 (cylRadius R * Real.sqrt ((ω / c) ^ 2 - kz ^ 2)) : ℂ)
  have hsub := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hderiv hinj H
  rw [himg] at hsub
  rw [fourierBesselIntegral_def]
  change _ = ∫ ω in Ioi (0 : ℝ), H ω
  rw [hsub, cylindricalWaveIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) fun k hk ↦ ?_
  have hk_pos : 0 < k := hk
  rw [real_smul, abs_of_pos hc]
  dsimp only [H, φ]
  have hdiv : (c * k) / c = k := mul_div_cancel_left₀ k hc_ne
  rw [hdiv]
  have hpull_kz :
      (∫ kz in (0 : ℝ)..k,
        fourierBesselWeight fHat b c kz (c * k) *
          Complex.exp (-I * (kz : ℂ) * (R 2 : ℂ)) *
          (Real.besselJ 0 (cylRadius R * Real.sqrt (k ^ 2 - kz ^ 2)) : ℂ)) =
      -(I / (c : ℂ)) *
        ∫ kz in (0 : ℝ)..k,
          Complex.exp (-(((k - kz) * b : ℝ) : ℂ)) *
            (fHat kz *
              (Real.besselJ 0 (Real.sqrt (k ^ 2 - kz ^ 2) * cylRadius R) : ℂ) *
              Complex.exp (-I * (kz : ℂ) * (R 2 : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun kz _ ↦ ?_
    rw [fourierBesselWeight_def, hdiv, mul_comm (cylRadius R) _]
    ring
  rw [hpull_kz, ← mul_assoc (Complex.exp _), ← mul_assoc (c : ℂ), ← mul_assoc (c : ℂ)]
  have hcoeff : (c : ℂ) * Complex.exp (I * ((c * k : ℝ) : ℂ) * (t : ℂ)) * -(I / (c : ℂ)) =
      -I * Complex.exp (I * (k : ℂ) * ((c * t : ℝ) : ℂ)) := by
    have hct : I * ((c * k : ℝ) : ℂ) * (t : ℂ) = I * (k : ℂ) * ((c * t : ℝ) : ℂ) := by
      push_cast; ring
    rw [hct]
    field_simp [hcC_ne]
  rw [hcoeff, mul_assoc (-I)]
  congr 1
  rw [← intervalIntegral.integral_const_mul (Complex.exp (I * (k : ℂ) * ((c * t : ℝ) : ℂ))),
    ← intervalIntegral.integral_const_mul
      (Complex.exp (I * (k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ))))]
  refine intervalIntegral.integral_congr fun kz _ ↦ ?_
  have hexp1 :
      Complex.exp (I * (k : ℂ) * ((c * t : ℝ) : ℂ)) *
        (Complex.exp (-(((k - kz) * b : ℝ) : ℂ)) *
          (fHat kz *
            (Real.besselJ 0 (Real.sqrt (k ^ 2 - kz ^ 2) * cylRadius R) : ℂ) *
            Complex.exp (-I * (kz : ℂ) * (R 2 : ℂ)))) =
      (Complex.exp (I * (k : ℂ) * ((c * t : ℝ) : ℂ)) *
        Complex.exp (-(((k - kz) * b : ℝ) : ℂ)) *
        Complex.exp (-I * (kz : ℂ) * (R 2 : ℂ))) *
        (fHat kz * (Real.besselJ 0 (Real.sqrt (k ^ 2 - kz ^ 2) * cylRadius R) : ℂ)) := by ring
  have hexp2 :
      Complex.exp (I * (k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ))) *
        (fHat kz *
          (Real.besselJ 0 (Real.sqrt (k ^ 2 - kz ^ 2) * cylRadius R) : ℂ) *
          Complex.exp (-I * (kz : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))) =
      (Complex.exp (I * (k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ))) *
        Complex.exp (-I * (kz : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))) *
        (fHat kz * (Real.besselJ 0 (Real.sqrt (k ^ 2 - kz ^ 2) * cylRadius R) : ℂ)) := by ring
  rw [hexp1, hexp2]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Splash-pulse instantiation (`main.tex` eqs. `\eqref{IS}` and (25), lines 81, 134, 345):
for $\hat{f}(\kappa) = i e^{-(c\tau - \zeta)\kappa}$ with $\zeta < c\tau = b$, the Fourier–Bessel
weight simplifies to $A(k_z, \omega) = c^{-1} e^{-(\omega\tau - k_z\zeta)}$ and the Laplace
transform recovers $f(\theta) = -1 / (\theta + i(c\tau - \zeta))$. -/
theorem splashPulse_fourierBesselWeight_eq
    {c τ ζ : ℝ} (hc : 0 < c) (_hτ : 0 < τ) (hζ : ζ < c * τ) (kz ω : ℝ) {θ : ℂ}
    (hθ : 0 ≤ θ.im) :
    let fHat : ℝ → ℂ := fun κ ↦ I * Complex.exp (-(((c * τ - ζ) * κ : ℝ) : ℂ))
    fourierBesselWeight fHat (c * τ) c kz ω =
        ((c : ℂ))⁻¹ * Complex.exp (-((ω * τ - kz * ζ : ℝ) : ℂ)) ∧
      ∫ κ in Ioi (0 : ℝ), fHat κ * Complex.exp (I * (κ : ℂ) * θ) =
        -1 / (θ + I * ((c * τ - ζ : ℝ) : ℂ)) := by
  dsimp only
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hcC_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc_ne
  refine ⟨?_, ?_⟩
  · rw [fourierBesselWeight_def]
    have hcoeff : -(I / (c : ℂ)) *
        (Complex.exp (-(((ω / c - kz) * (c * τ) : ℝ) : ℂ)) *
          (I * Complex.exp (-(((c * τ - ζ) * kz : ℝ) : ℂ)))) =
        (-(I / (c : ℂ)) * I) *
          (Complex.exp (-(((ω / c - kz) * (c * τ) : ℝ) : ℂ)) *
            Complex.exp (-(((c * τ - ζ) * kz : ℝ) : ℂ))) := by ring
    rw [mul_assoc, hcoeff, ← Complex.exp_add]
    have hI : -(I / (c : ℂ)) * I = ((c : ℂ))⁻¹ := by
      field_simp [hcC_ne]
      rw [I_sq]
      ring
    have hexp :
        -(((ω / c - kz) * (c * τ) : ℝ) : ℂ) + -(((c * τ - ζ) * kz : ℝ) : ℂ) =
          -((ω * τ - kz * ζ : ℝ) : ℂ) := by
      have hreal : -((ω / c - kz) * (c * τ)) + -((c * τ - ζ) * kz) = -(ω * τ - kz * ζ) := by
        field_simp [hc_ne]
        ring
      exact_mod_cast hreal
    rw [hI, hexp]
  · let α : ℂ := I * θ - ((c * τ - ζ : ℝ) : ℂ)
    have hα_re : α.re < 0 := by
      simp only [α, sub_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, ofReal_re]
      linarith
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, zero_re] at hα_re
      exact lt_irrefl 0 hα_re
    have hcongr :
        (∫ κ in Ioi (0 : ℝ),
          I * Complex.exp (-(((c * τ - ζ) * κ : ℝ) : ℂ)) * Complex.exp (I * (κ : ℂ) * θ)) =
        I * ∫ κ in Ioi (0 : ℝ), Complex.exp (α * (κ : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun κ _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      dsimp only [α]
      push_cast
      ring
    have hint_exp : IntegrableOn (fun κ : ℝ ↦ Complex.exp (α * (κ : ℂ))) (Ioi 0) :=
      integrableOn_exp_mul_complex_Ioi hα_re 0
    let F : ℝ → ℂ := fun κ ↦ Complex.exp (α * (κ : ℂ)) / α
    have hderiv : ∀ κ ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (α * (κ : ℂ))) κ := by
      intro κ _
      have h1 : HasDerivAt (fun x : ℝ ↦ α * (x : ℂ)) α κ := by
        simpa using ((hasDerivAt_id κ).ofReal_comp).const_mul α
      convert (h1.cexp).div_const α using 1
      field_simp [hα_ne]
    have htend : Tendsto F atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun κ : ℝ ↦ ‖F κ‖) = fun κ : ℝ ↦ Real.exp (α.re * κ) / ‖α‖ := by
        ext κ
        dsimp only [F]
        rw [norm_div, Complex.norm_exp]
        simp [mul_re]
      rw [hnorm]
      have hlim : Tendsto (fun κ : ℝ ↦ α.re * κ) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg hα_re
      simpa using (Real.tendsto_exp_atBot.comp hlim).div_const ‖α‖
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_exp htend
    rw [hcongr, hftc]
    dsimp only [F, α]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, zero_sub]
    have hdenom : θ + I * ((c * τ - ζ : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [add_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add,
        zero_im] at him
      linarith
    have hα_ne' : I * θ - ((c * τ - ζ : ℝ) : ℂ) ≠ 0 := hα_ne
    field_simp [hα_ne', hdenom]
    ring_nf
    rw [I_sq]
    ring

end Papers.arxiv_2403_09694
