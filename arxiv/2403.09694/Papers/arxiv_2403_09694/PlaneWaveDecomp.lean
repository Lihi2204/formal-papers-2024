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

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_09694.Asymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Plane-Wave Decompositions of Quasi-Spherical Waves (Sections 3.1–3.2)

This module formalizes Sections 3.1 and 3.2 of Plachenov and Kiselev (`arXiv:2403.09694v3`):

* **Non-stationary plane-wave superposition (`\eqref{uF1}` & `\eqref{plane}`)**:
  `nonstationaryPlaneWaveIntegral` and `bmpPlaneWaveIntegrand`, together with the exact
  identification of the Blagoveshchenskii–Moses–Prosser unit-sphere integral `\eqref{plane}`
  with the forward-hemisphere integral `\eqref{uF1}`.
* **Weyl / Sommerfeld plane-wave identity for exponential modes**:
  Using the Schwinger proper-time representation and 2D Gaussian Fourier transform, we prove
  for every $\kappa > 0$, $c > 0$, $\tau > 0$ ($b = c\tau$), $t \in \mathbb{R}$, and
  $\mathbf{R} = (x, y, z) \in \mathbb{R}^3$:
  $$-\frac{i}{2\pi} \iint_{\mathbb{R}^2}
    \frac{e^{i[k(ct+ib) - \kappa(z+ib) - k_x x - k_y y]}}{k}\, dk_y\, dk_x
    = \frac{e^{i\kappa\theta(t,\mathbf{R})}}{S(t,\mathbf{R})},
    \quad k = \sqrt{k_x^2 + k_y^2 + \kappa^2}.$$
* **Superposition of monochromatic plane waves (`\eqref{uk}`, `\eqref{Fourier}`, and
  repaired `\eqref{Fourier3D}`)**:
  For every Laplace-transform waveform
  $f(\theta) = \int_0^\infty \hat{f}(\kappa) e^{i\kappa\theta}\, d\kappa$,
  we prove that `quasiSphericalWave f c τ t R` equals both the 2D+1D Cartesian Fourier integral
  `\eqref{Fourier}` (`quasiSphericalWave_eq_cartesianFourier2D`) and the 3D Cartesian Fourier
  integral `\eqref{Fourier3D}` with $z + ib$ (`quasiSphericalWave_eq_cartesianFourier3D`).
-/

@[expose] public section

namespace Papers.arxiv_2403_09694

open Complex MeasureTheory Set Filter Topology
open scoped Interval

/-! ### Non-Stationary Plane-Wave Integral `\eqref{uF1}` & BMP Integrand `\eqref{plane}` -/

/-- Forward-hemisphere non-stationary plane-wave integral (`\eqref{uF1}`, `main.tex` line 274):
$$-\frac{1}{2\pi} \int_{-\pi}^{\pi} d\phi \int_{0}^{\pi/2} \frac{\sin\chi}{\cos^2\chi}
  f'\!\left(\frac{(ct + ib) - (z + ib)\cos\chi - (x\cos\phi + y\sin\phi)\sin\chi}{\cos\chi}
  \right) d\chi.$$ -/
noncomputable def nonstationaryPlaneWaveIntegral (f : ℂ → ℂ) (b c t : ℝ) (R : SpaceVec) : ℂ :=
  -((2 * (Real.pi : ℂ))⁻¹) *
    ∫ φ in (-Real.pi)..Real.pi,
      ∫ χ in (0 : ℝ)..(Real.pi / 2),
        ((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
          deriv f (((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
            (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ) -
            (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)) * (Real.sin χ : ℂ)) /
            (Real.cos χ : ℂ))

/-- Integrand $F'(\mathbf{N}\cdot\mathbf{R} - ct, \mathbf{N}) \sin\chi$ of the
Blagoveshchenskii–Moses–Prosser spherical integral (`\eqref{plane}`, `main.tex` lines 183–190)
for $\mathbf{N} = \text{unitDir}\ \chi\ \phi$. -/
noncomputable def bmpPlaneWaveIntegrand (f : ℂ → ℂ) (b c t : ℝ) (R : SpaceVec) (χ φ : ℝ) : ℂ :=
  let N := unitDir χ φ
  let sN := N 0 * R 0 + N 1 * R 1 + N 2 * R 2 - c * t
  deriv (fun s' : ℝ ↦ quasiSphericalRadiationPattern f b s' χ) sN * (Real.sin χ : ℂ)

/-- Algebraic phase identity linking $-(\mathbf{N}\cdot\mathbf{R} - ct) + ib(1 - \cos\chi)$
in `\eqref{plane}` to $(ct + ib) - (z + ib)\cos\chi - (x\cos\phi + y\sin\phi)\sin\chi$
in `\eqref{uF1}` (`main.tex` line 274). -/
lemma bmp_phase_num_eq (b c t : ℝ) (R : SpaceVec) (χ φ : ℝ) :
    let N := unitDir χ φ
    let sN := N 0 * R 0 + N 1 * R 1 + N 2 * R 2 - c * t
    (-(sN : ℂ) + I * (b : ℂ) * (1 - (Real.cos χ : ℂ))) =
      (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
        (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ) -
        (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)) * (Real.sin χ : ℂ) := by
  dsimp only
  simp only [unitDir_zero, unitDir_one, unitDir_two]
  push_cast
  ring

/-- In the forward hemisphere ($\cos\chi > 0$), `bmpPlaneWaveIntegrand` equals the integrand of
`\eqref{uF1}` (`main.tex` lines 267–276). -/
theorem bmpPlaneWaveIntegrand_eq_of_cos_pos {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hsub : {w : ℂ | 0 ≤ w.im} ⊆ U)
    {b : ℝ} (hb : 0 < b) (c t : ℝ) (R : SpaceVec) {χ : ℝ} (hcos : 0 < Real.cos χ) (φ : ℝ) :
    bmpPlaneWaveIntegrand f b c t R χ φ =
      -((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
        deriv f (((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
          (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ) -
          (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)) * (Real.sin χ : ℂ)) /
          (Real.cos χ : ℂ)) := by
  dsimp only [bmpPlaneWaveIntegrand]
  rw [deriv_quasiSphericalRadiationPattern hU hf hsub hb _ (ne_of_gt hcos),
    heaviside_of_pos hcos, bmp_phase_num_eq]
  push_cast
  ring

/-- In the backward hemisphere ($\cos\chi < 0$), `bmpPlaneWaveIntegrand` vanishes identically
(`\eqref{<0}`). -/
theorem bmpPlaneWaveIntegrand_eq_of_cos_neg {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hsub : {w : ℂ | 0 ≤ w.im} ⊆ U)
    {b : ℝ} (hb : 0 < b) (c t : ℝ) (R : SpaceVec) {χ : ℝ} (hcos : Real.cos χ < 0) (φ : ℝ) :
    bmpPlaneWaveIntegrand f b c t R χ φ = 0 := by
  dsimp only [bmpPlaneWaveIntegrand]
  rw [deriv_quasiSphericalRadiationPattern hU hf hsub hb _ (ne_of_lt hcos),
    heaviside_of_nonpos (le_of_lt hcos)]
  simp

/-! ### Monochromatic Plane-Wave Integrals (`\eqref{uk}`, `\eqref{Fourier}`, `\eqref{Fourier3D}`) -/

/-- Spherical monochromatic plane-wave integral (`\eqref{uk}`, `main.tex` lines 292–295):
$$-\frac{i}{2\pi} \int_{-\pi}^{\pi} d\phi \int_{0}^{\pi/2} \sin\chi\, d\chi
  \int_{(0, \infty)} \hat{f}(k\cos\chi)
  \exp\!\left(i k [(ct + ib) - (z + ib)\cos\chi - (x\cos\phi + y\sin\phi)\sin\chi]\right)
  k\, dk.$$ -/
noncomputable def sphericalMonochromaticIntegral (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) : ℂ :=
  -(I / (2 * (Real.pi : ℂ))) *
    ∫ φ in (-Real.pi)..Real.pi,
      ∫ χ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin χ : ℂ) *
          ∫ k in Ioi (0 : ℝ),
            fHat (k * Real.cos χ) *
              Complex.exp (I * (k : ℂ) *
                ((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
                  (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ) -
                  (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)) * (Real.sin χ : ℂ))) *
              (k : ℂ)

/-- Cartesian monochromatic plane-wave integral (`\eqref{Fourier}`, `main.tex` lines 304–308):
$$-\frac{i}{2\pi} \int_{k_z \in (0, \infty)} \hat{f}(k_z)
  \left(\int_{k_x : \mathbb{R}} \int_{k_y : \mathbb{R}}
    \frac{\exp(i [k(ct + ib) - k_z(z + ib) - k_x x - k_y y])}{k}\, dk_y\, dk_x\right) dk_z$$
with $k = \sqrt{k_x^2 + k_y^2 + k_z^2}$. -/
noncomputable def cartesianFourier2D (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) : ℂ :=
  -(I / (2 * (Real.pi : ℂ))) *
    ∫ kz in Ioi (0 : ℝ),
      fHat kz *
        ∫ kx : ℝ, ∫ ky : ℝ,
          let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2)
          Complex.exp (I * ((k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
            (kz : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
            (kx : ℂ) * (R 0 : ℂ) - (ky : ℂ) * (R 1 : ℂ))) / (k : ℂ)

/-- Three-dimensional Cartesian Fourier integral (`\eqref{Fourier3D}`, `main.tex` lines 315–319,
with the axial decay factor $z + ib$):
$$-\frac{i}{2\pi} \int_{\mathbf{k} \in \mathbb{R}^3} H(k_z) \hat{f}(k_z)
  \frac{\exp(i [\|\mathbf{k}\|(ct + ib) - k_z(z + ib) - k_x x - k_y y])}{\|\mathbf{k}\|}\,
  d^3\mathbf{k}.$$ -/
noncomputable def cartesianFourier3D (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) : ℂ :=
  -(I / (2 * (Real.pi : ℂ))) *
    ∫ kVec : SpaceVec,
      (heaviside (kVec 2) : ℂ) * fHat (kVec 2) *
        (Complex.exp (I * ((‖kVec‖ : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
          (kVec 2 : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
          (kVec 0 : ℂ) * (R 0 : ℂ) - (kVec 1 : ℂ) * (R 1 : ℂ))) / (‖kVec‖ : ℂ))

/-! ### Schwinger Proper-Time Identity and 2D Weyl Plane-Wave Integral -/

private lemma integrableOn_exp_neg_sq_sub_inv_sq {k : ℝ} (hk : 0 < k) (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2))) (Ioi 0) := by
  have hdom : IntegrableOn (fun s : ℝ ↦ Real.exp (-k ^ 2 * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq (sq_pos_of_pos hk)).integrableOn
  refine hdom.mono' ?_ ?_
  · exact (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_id.pow_const 2)).sub
        (measurable_const.div
          (measurable_const.mul (measurable_id.pow_const 2))))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    have hnonneg : 0 ≤ a ^ 2 / (4 * s ^ 2) := by positivity
    linarith

private lemma integrableOn_inv_sq_mul_exp_neg_sq_sub_inv_sq {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    IntegrableOn
      (fun s : ℝ ↦ (a / (2 * k * s ^ 2)) * Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)))
      (Ioi 0) := by
  have hdom : IntegrableOn
      (fun s : ℝ ↦ (4 / (k * a)) * Real.exp (-k ^ 2 * s ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (sq_pos_of_pos hk)).const_mul (4 / (k * a))).integrableOn
  refine hdom.mono' ?_ ?_
  · refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · exact measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))
    · exact Real.measurable_exp.comp
        ((measurable_const.mul (measurable_id.pow_const 2)).sub
          (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hs
    have hnonneg : 0 ≤ (a / (2 * k * s ^ 2)) *
        Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hu : a ^ 2 / (4 * s ^ 2) ≤ Real.exp (a ^ 2 / (4 * s ^ 2)) := by
      linarith [Real.add_one_le_exp (a ^ 2 / (4 * s ^ 2))]
    have hexp_split : Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) =
        Real.exp (-k ^ 2 * s ^ 2) * (Real.exp (a ^ 2 / (4 * s ^ 2)))⁻¹ := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    rw [hexp_split]
    have hbound : (a / (2 * k * s ^ 2)) * (Real.exp (a ^ 2 / (4 * s ^ 2)))⁻¹ ≤ 4 / (k * a) := by
      have hexp_pos : 0 < Real.exp (a ^ 2 / (4 * s ^ 2)) := Real.exp_pos _
      rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have halg : a * (k * a) = k * s ^ 2 * (4 * (a ^ 2 / (4 * s ^ 2))) := by
        have h4 : (4 : ℝ) ≠ 0 := by norm_num
        field_simp [ne_of_gt hs_pos, h4]
      calc a * (k * a) = k * s ^ 2 * (4 * (a ^ 2 / (4 * s ^ 2))) := halg
        _ ≤ 2 * k * s ^ 2 * (4 * Real.exp (a ^ 2 / (4 * s ^ 2))) := by
            have h1 : k * s ^ 2 * (4 * (a ^ 2 / (4 * s ^ 2))) ≤
                k * s ^ 2 * (4 * Real.exp (a ^ 2 / (4 * s ^ 2))) := by gcongr
            nlinarith [Real.exp_pos (a ^ 2 / (4 * s ^ 2)), sq_nonneg s]
        _ = 4 * (2 * k * s ^ 2 * Real.exp (a ^ 2 / (4 * s ^ 2))) := by ring
    calc (a / (2 * k * s ^ 2)) * (Real.exp (-k ^ 2 * s ^ 2) * (Real.exp (a ^ 2 / (4 * s ^ 2)))⁻¹)
        = ((a / (2 * k * s ^ 2)) * (Real.exp (a ^ 2 / (4 * s ^ 2)))⁻¹) *
            Real.exp (-k ^ 2 * s ^ 2) := by ring
      _ ≤ (4 / (k * a)) * Real.exp (-k ^ 2 * s ^ 2) := by gcongr

private lemma integral_Ioi_inv_sq_mul_exp_eq {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ),
        (a / (2 * k * s ^ 2)) * Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) := by
  let φ : ℝ → ℝ := fun t ↦ a / (2 * k * t)
  have h_image : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      positivity
    · intro hs
      refine ⟨a / (2 * k * s), by positivity, ?_⟩
      field_simp [ne_of_gt hk, ne_of_gt ha, ne_of_gt hs]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-a / (2 * k * t ^ 2)) (Ioi 0) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun x : ℝ ↦ (a / (2 * k)) * x⁻¹) ((a / (2 * k)) * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht_ne).const_mul (a / (2 * k))
    have h2 : HasDerivWithinAt φ ((a / (2 * k)) * -(t ^ 2)⁻¹) (Ioi 0) t :=
      h1.hasDerivWithinAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp [φ]; ring)
        (by dsimp [φ]; ring)
    refine h2.congr_deriv ?_
    field_simp [ne_of_gt hk, ht_ne]
  have hinj : InjOn φ (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    dsimp [φ] at hxy
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hy_ne : y ≠ 0 := ne_of_gt hy
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hk_ne : k ≠ 0 := ne_of_gt hk
    field_simp [hk_ne, hx_ne, hy_ne] at hxy
    exact hxy.symm
  rw [← h_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj, h_image]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have habs : |-a / (2 * k * t ^ 2)| = a / (2 * k * t ^ 2) := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  rw [smul_eq_mul, habs]
  dsimp [φ]
  have harg : -k ^ 2 * (a / (2 * k * t)) ^ 2 - a ^ 2 / (4 * (a / (2 * k * t)) ^ 2) =
      -k ^ 2 * t ^ 2 - a ^ 2 / (4 * t ^ 2) := by
    field_simp [ne_of_gt hk, ne_of_gt ha, ne_of_gt ht_pos]
    ring
  rw [harg]
  field_simp [ne_of_gt hk, ne_of_gt ha, ne_of_gt ht_pos]

/-- Real Schwinger proper-time Gaussian integral (`k > 0`, `a > 0`):
$$\int_{(0, \infty)} \exp\!\left(-k^2 s^2 - \frac{a^2}{4 s^2}\right) ds =
\frac{\sqrt{\pi}}{2 k} \exp(-a k).$$ -/
lemma integral_Ioi_exp_neg_sq_sub_inv_sq_real {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) =
      (Real.sqrt Real.pi / (2 * k)) * Real.exp (-a * k) := by
  let u : ℝ → ℝ := fun s ↦ k * s - a / (2 * s)
  let F : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..(u s), Real.exp (-x ^ 2)
  have hu_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt u (k + a / (2 * s ^ 2)) s := by
    intro s hs
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have h1 : HasDerivAt (fun x : ℝ ↦ k * x) k s := by simpa using (hasDerivAt_id s).const_mul k
    have h2 : HasDerivAt (fun x : ℝ ↦ (a / 2) * x⁻¹) ((a / 2) * -(s ^ 2)⁻¹) s :=
      (hasDerivAt_inv hs_ne).const_mul (a / 2)
    convert h1.sub h2 using 1
    · ext x; dsimp [u]; ring
    · field_simp [hs_ne]; ring
  have hF_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F
      (Real.exp (-u s ^ 2) * (k + a / (2 * s ^ 2))) s := by
    intro s hs
    have hint_g : Continuous (fun x : ℝ ↦ Real.exp (-x ^ 2)) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))
    have hftc : HasDerivAt (fun v : ℝ ↦ ∫ x in (0 : ℝ)..v, Real.exp (-x ^ 2))
        (Real.exp (-u s ^ 2)) (u s) :=
      intervalIntegral.integral_hasDerivAt_right (hint_g.intervalIntegrable 0 (u s))
        (hint_g.stronglyMeasurableAtFilter _ _) (hint_g.continuousAt)
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hftc.scomp s (hu_deriv s hs)
  have hF'_eq : ∀ s ∈ Ioi (0 : ℝ),
      Real.exp (-u s ^ 2) * (k + a / (2 * s ^ 2)) =
        k * Real.exp (a * k) *
          (Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) +
            (a / (2 * k * s ^ 2)) * Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2))) := by
    intro s hs
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have hsq : -u s ^ 2 = a * k + (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) := by
      dsimp [u]
      field_simp [hs_ne]
      ring
    rw [hsq, Real.exp_add]
    field_simp [hk_ne, hs_ne]
  have hF'_int : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-u s ^ 2) * (k + a / (2 * s ^ 2))) (Ioi 0) := by
    have hsum : IntegrableOn
        (fun s : ℝ ↦ k * Real.exp (a * k) *
          (Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) +
            (a / (2 * k * s ^ 2)) * Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2))))
        (Ioi 0) :=
      ((integrableOn_exp_neg_sq_sub_inv_sq hk a).add
        (integrableOn_inv_sq_mul_exp_neg_sq_sub_inv_sq hk ha)).const_mul (k * Real.exp (a * k))
    exact hsum.congr_fun (fun s hs ↦ (hF'_eq s hs).symm) measurableSet_Ioi
  have hu_top : Tendsto u atTop atTop := by
    have h1 : Tendsto (fun s : ℝ ↦ k * s) atTop atTop := tendsto_id.const_mul_atTop hk
    have h2 : Tendsto (fun s : ℝ ↦ -(a / (2 * s))) atTop (nhds 0) := by
      simpa using
        (tendsto_const_nhds.div_atTop
          (tendsto_id.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2))).neg
    simpa [u, sub_eq_add_neg] using h1.atTop_add h2
  have hu_zero : Tendsto u (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun s : ℝ ↦ k * s) (𝓝[>] 0) (nhds 0) :=
      (continuous_const.mul continuous_id).continuousWithinAt.tendsto.trans_eq
        (congrArg nhds (mul_zero k))
    have h2 : Tendsto (fun s : ℝ ↦ a / (2 * s)) (𝓝[>] 0) atTop := by
      refine Tendsto.const_mul_atTop ha ?_
      have h2s : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_const.mul continuous_id).continuousWithinAt.tendsto.trans_eq
          (congrArg nhds (mul_zero 2)), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos two_pos hs
      exact (tendsto_inv_nhdsGT_zero.comp h2s).congr fun s ↦ by
        simp [mul_comm]
    simpa [u, sub_eq_add_neg] using h1.add_atBot (tendsto_neg_atTop_atBot.comp h2)
  have hF_Ioi : Tendsto (fun v : ℝ ↦ ∫ x in (0 : ℝ)..v, Real.exp (-x ^ 2)) atTop
      (nhds (Real.sqrt Real.pi / 2)) := by
    have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Ioi 0) := by
      simpa using (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
    have hlim : Tendsto
        (fun v : ℝ ↦ ∫ x in Ioi (0 : ℝ), (Ioc 0 v).indicator (fun y : ℝ ↦ Real.exp (-y ^ 2)) x)
        atTop (nhds (∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ Real.exp (-x ^ 2))
        (Eventually.of_forall fun v ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun v ↦ Eventually.of_forall fun x ↦ ?_)
        hint ?_
      · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _)]
        exact indicator_le_self' (fun _ _ ↦ Real.exp_nonneg _) x
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        refine (tendsto_const_nhds (f := (atTop : Filter ℝ))).congr' ?_
        filter_upwards [eventually_ge_atTop x] with v hv
        exact (indicator_of_mem (mem_Ioc.mpr ⟨hx, hv⟩) (fun y : ℝ ↦ Real.exp (-y ^ 2))).symm
    have hgauss : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi 1
    rw [hgauss] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self, intervalIntegral.integral_of_le hv]
  have hF_top : Tendsto F atTop (nhds (Real.sqrt Real.pi / 2)) := hF_Ioi.comp hu_top
  have hF_zero : Tendsto F (𝓝[>] 0) (nhds (-Real.sqrt Real.pi / 2)) := by
    have hodd : ∀ v : ℝ, (∫ x in (0 : ℝ)..v, Real.exp (-x ^ 2)) =
        -(∫ x in (0 : ℝ)..(-v), Real.exp (-x ^ 2)) := by
      intro v
      have h := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ Real.exp (-x ^ 2))
        (a := (0 : ℝ)) (b := v)
      rw [neg_zero, intervalIntegral.integral_symm 0 (-v)] at h
      simp only [neg_sq] at h
      exact h
    have hlim := (hF_Ioi.comp (tendsto_neg_atBot_atTop.comp hu_zero)).neg
    refine hlim.congr (fun s ↦ ?_) |>.trans_eq ?_
    · dsimp only [F, Function.comp_def]
      exact (hodd (u s)).symm
    · apply congrArg nhds
      ring
  have hsplit_union : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hsplit_disj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi_same
  have hpart1 : ∫ s in Ioi (1 : ℝ), Real.exp (-u s ^ 2) * (k + a / (2 * s ^ 2)) =
      Real.sqrt Real.pi / 2 - F 1 :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun s hs ↦ hF_deriv s (lt_of_lt_of_le zero_lt_one hs))
      (hF'_int.mono_set (Ioi_subset_Ioi zero_le_one))
      hF_top
  have hpart0 : ∫ s in Ioc (0 : ℝ) 1, Real.exp (-u s ^ 2) * (k + a / (2 * s ^ 2)) =
      Real.sqrt Real.pi / 2 + F 1 := by
    have himg_ici : Inv.inv '' Ici (1 : ℝ) = Ioc (0 : ℝ) 1 := by
      ext s
      simp only [mem_image, mem_Ici, mem_Ioc]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one ht), inv_le_one_of_one_le₀ ht⟩
      · rintro ⟨hs0, hs1⟩
        exact ⟨s⁻¹, (one_le_inv₀ hs0).mpr hs1, inv_inv s⟩
    rw [← himg_ici, integral_image_eq_integral_abs_deriv_smul measurableSet_Ici
      (fun t ht ↦ (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le zero_lt_one ht))).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ inv_injective hxy)]
    have hcongr : ∫ t in Ici (1 : ℝ),
        |-(t ^ 2)⁻¹| • (Real.exp (-u t⁻¹ ^ 2) * (k + a / (2 * (t⁻¹) ^ 2))) =
        ∫ t in Ioi (1 : ℝ),
          (Real.exp (-u t⁻¹ ^ 2) * (k + a / (2 * (t⁻¹) ^ 2))) * t⁻¹ ^ 2 := by
      rw [integral_Ici_eq_integral_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have habs : |-(t ^ 2)⁻¹| = t⁻¹ ^ 2 := by
        rw [abs_neg, abs_of_pos (by positivity), inv_pow]
      rw [smul_eq_mul, habs]
      ring
    rw [hcongr]
    let G : ℝ → ℝ := fun t ↦ -F t⁻¹
    have hG_deriv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt G
        ((Real.exp (-u t⁻¹ ^ 2) * (k + a / (2 * (t⁻¹) ^ 2))) * t⁻¹ ^ 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht_ne
      have hcomp : HasDerivAt (fun x : ℝ ↦ F x⁻¹)
          ((-(t ^ 2)⁻¹) • (Real.exp (-u t⁻¹ ^ 2) * (k + a / (2 * (t⁻¹) ^ 2)))) t := by
        simpa only [Function.comp_def] using (hF_deriv t⁻¹ (inv_pos.mpr ht_pos)).scomp t hinv
      convert hcomp.neg using 1
      rw [smul_eq_mul, inv_pow]
      ring
    have hG_int : IntegrableOn
        (fun t : ℝ ↦ (Real.exp (-u t⁻¹ ^ 2) * (k + a / (2 * (t⁻¹) ^ 2))) * t⁻¹ ^ 2) (Ioi 1) := by
      have hint_ioc : IntegrableOn (fun s : ℝ ↦ Real.exp (-u s ^ 2) * (k + a / (2 * s ^ 2)))
          (Ioc 0 1) := hF'_int.mono_set Ioc_subset_Ioi_self
      rw [← himg_ici, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici
        (fun t ht ↦ (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le zero_lt_one ht))).hasDerivWithinAt)
        (fun x _ y _ hxy ↦ inv_injective hxy)] at hint_ioc
      rw [integrableOn_Ici_iff_integrableOn_Ioi] at hint_ioc
      refine hint_ioc.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have habs : |-(t ^ 2)⁻¹| = t⁻¹ ^ 2 := by
        rw [abs_neg, abs_of_pos (by positivity), inv_pow]
      dsimp only
      rw [smul_eq_mul, habs]
      ring
    have hG_top : Tendsto G atTop (nhds (Real.sqrt Real.pi / 2)) := by
      have hinv_top : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
      simpa [G, neg_div] using (hF_zero.comp hinv_top).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hG_int hG_top
    simpa [G, sub_neg_eq_add] using hftc
  have htot : ∫ s in Ioi (0 : ℝ), Real.exp (-u s ^ 2) * (k + a / (2 * s ^ 2)) =
      Real.sqrt Real.pi := by
    rw [hsplit_union, setIntegral_union hsplit_disj measurableSet_Ioi
      (hF'_int.mono_set Ioc_subset_Ioi_self) (hF'_int.mono_set (Ioi_subset_Ioi zero_le_one)),
      hpart0, hpart1]
    ring
  have htot2 : ∫ s in Ioi (0 : ℝ), Real.exp (-u s ^ 2) * (k + a / (2 * s ^ 2)) =
      2 * k * Real.exp (a * k) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hF'_eq,
      integral_const_mul,
      integral_add (integrableOn_exp_neg_sq_sub_inv_sq hk a)
        (integrableOn_inv_sq_mul_exp_neg_sq_sub_inv_sq hk ha),
      integral_Ioi_inv_sq_mul_exp_eq hk ha]
    ring
  have hexp_ne : Real.exp (a * k) ≠ 0 := Real.exp_ne_zero _
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have heq : 2 * k * Real.exp (a * k) *
      ∫ s in Ioi (0 : ℝ), Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2)) = Real.sqrt Real.pi :=
    htot2.symm.trans htot
  calc ∫ s in Ioi (0 : ℝ), Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2))
      = Real.sqrt Real.pi / (2 * k * Real.exp (a * k)) := by
          rw [eq_div_iff (by positivity)]
          linarith
    _ = (Real.sqrt Real.pi / (2 * k)) * Real.exp (-a * k) := by
          rw [neg_mul, Real.exp_neg]
          field_simp [hk_ne, hexp_ne]

private def schwingerSector : Set ℂ := {A : ℂ | |A.im| < A.re}

private lemma isOpen_schwingerSector : IsOpen schwingerSector :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) Complex.continuous_re

private lemma convex_schwingerSector : Convex ℝ schwingerSector := by
  intro A hA B hB a b ha hb hab
  simp only [schwingerSector, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_im, mul_im, add_zero] at hA hB ⊢
  have hpos : 0 < a ∨ 0 < b := by
    by_cases ha0 : a = 0
    · right; linarith
    · left; exact lt_of_le_of_ne ha (Ne.symm ha0)
  have h1 : |a * A.im + b * B.im| ≤ a * |A.im| + b * |B.im| := by
    calc |a * A.im + b * B.im| ≤ |a * A.im| + |b * B.im| := abs_add_le _ _
      _ = a * |A.im| + b * |B.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : a * |A.im| + b * |B.im| < a * A.re + b * B.re := by
    rcases hpos with ha_pos | hb_pos
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hA ha_pos)
        (mul_le_mul_of_nonneg_left (le_of_lt hB) hb)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hA) ha)
        (mul_lt_mul_of_pos_left hB hb_pos)
  exact lt_of_le_of_lt h1 h2

private lemma sq_re_pos_of_mem_schwingerSector {A : ℂ} (hA : A ∈ schwingerSector) :
    0 < (A ^ 2).re := by
  simp only [schwingerSector, mem_ofPred_eq] at hA
  have hA_re : 0 < A.re := lt_of_le_of_lt (abs_nonneg _) hA
  have hsq_lt : A.im ^ 2 < A.re ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg A.im]
  have hre : (A ^ 2).re = A.re ^ 2 - A.im ^ 2 := by
    simp [sq, mul_re]
  linarith

private lemma schwinger_integrand_re (k s : ℝ) (A : ℂ) :
    (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))).re =
      -k ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2) := by
  have h4s : ((4 : ℂ) * (s : ℂ) ^ 2) = (((4 * s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [h4s, neg_re, add_re, div_ofReal_re]
  simp only [sq, mul_re, ofReal_re, ofReal_im, mul_zero, mul_im, sub_zero]
  ring

private lemma hasDerivAt_schwinger_integrand (k : ℝ) {s : ℝ} (hs : s ≠ 0) (A : ℂ) :
    HasDerivAt
      (fun Z : ℂ ↦ Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + Z ^ 2 / (4 * (s : ℂ) ^ 2))))
      (-(A / (2 * (s : ℂ) ^ 2)) *
        Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2)))) A := by
  have hs_c : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  have hpow : HasDerivAt (fun Z : ℂ ↦ Z ^ 2) (2 * A) A := by
    simpa using hasDerivAt_pow 2 A
  have hdiv : HasDerivAt (fun Z : ℂ ↦ Z ^ 2 / (4 * (s : ℂ) ^ 2))
      ((2 * A) / (4 * (s : ℂ) ^ 2)) A := hpow.div_const _
  have harg : HasDerivAt
      (fun Z : ℂ ↦ -((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + Z ^ 2 / (4 * (s : ℂ) ^ 2)))
      (-((2 * A) / (4 * (s : ℂ) ^ 2))) A := (hdiv.const_add _).neg
  convert harg.cexp using 1
  field_simp [hs_c]
  ring

private lemma aestronglyMeasurable_schwinger_integrand (k : ℝ) (A : ℂ) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hm_s : Measurable (fun s : ℝ ↦ (s : ℂ)) := Complex.measurable_ofReal
  have hm_arg : Measurable (fun s : ℝ ↦
      -((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))) :=
    ((measurable_const.mul (hm_s.pow_const 2)).add
      (measurable_const.div (measurable_const.mul (hm_s.pow_const 2)))).neg
  exact (Complex.measurable_exp.comp hm_arg).aestronglyMeasurable

private lemma hasDerivAt_integral_schwinger {k : ℝ} (hk : 0 < k) {A₀ : ℂ}
    (hA₀ : A₀ ∈ schwingerSector) :
    HasDerivAt
      (fun A : ℂ ↦ ∫ s in Ioi (0 : ℝ),
        Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))))
      (∫ s in Ioi (0 : ℝ), -(A₀ / (2 * (s : ℂ) ^ 2)) *
        Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A₀ ^ 2 / (4 * (s : ℂ) ^ 2)))) A₀ := by
  have hr_pos : 0 < (A₀ ^ 2).re := sq_re_pos_of_mem_schwingerSector hA₀
  have hcont : Continuous (fun Z : ℂ ↦ (Z ^ 2).re) :=
    Complex.continuous_re.comp (continuous_pow 2)
  have hnhds : {Z : ℂ | (A₀ ^ 2).re / 2 < (Z ^ 2).re} ∈ 𝓝 A₀ :=
    (isOpen_lt continuous_const hcont).mem_nhds (by simp [hr_pos])
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ⟩
  set r₀ : ℝ := (A₀ ^ 2).re / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  set a₀ : ℝ := Real.sqrt r₀
  have ha₀_pos : 0 < a₀ := Real.sqrt_pos.mpr hr₀_pos
  have ha₀_sq : a₀ ^ 2 = r₀ := Real.sq_sqrt (le_of_lt hr₀_pos)
  set C : ℝ := k * (‖A₀‖ + δ) / a₀
  let bound : ℝ → ℝ := fun s ↦
    C * ((a₀ / (2 * k * s ^ 2)) * Real.exp (-k ^ 2 * s ^ 2 - a₀ ^ 2 / (4 * s ^ 2)))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_inv_sq_mul_exp_neg_sq_sub_inv_sq hk ha₀_pos).const_mul C
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun A s ↦ Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))))
    (F' := fun A s ↦ -(A / (2 * (s : ℂ) ^ 2)) *
      Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))))
    (Metric.ball_mem_nhds A₀ hδ_pos) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · filter_upwards with A
    exact aestronglyMeasurable_schwinger_integrand k A
  · refine (integrableOn_exp_neg_sq_sub_inv_sq hk a₀).mono'
      (aestronglyMeasurable_schwinger_integrand k A₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hs
    rw [Complex.norm_exp, schwinger_integrand_re, Real.exp_le_exp]
    have hre_ge : r₀ ≤ (A₀ ^ 2).re := by dsimp [r₀]; linarith
    rw [ha₀_sq]
    have hdiv_le : r₀ / (4 * s ^ 2) ≤ (A₀ ^ 2).re / (4 * s ^ 2) := by gcongr
    linarith
  · have hm_s : Measurable (fun s : ℝ ↦ (s : ℂ)) := Complex.measurable_ofReal
    have hm_pre : Measurable (fun s : ℝ ↦ -(A₀ / (2 * (s : ℂ) ^ 2))) :=
      (measurable_const.div (measurable_const.mul (hm_s.pow_const 2))).neg
    exact hm_pre.aestronglyMeasurable.mul (aestronglyMeasurable_schwinger_integrand k A₀)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs A hA
    have hs_pos : 0 < s := hs
    have hA_re : r₀ < (A ^ 2).re := hδ hA
    have hA_norm : ‖A‖ ≤ ‖A₀‖ + δ := by
      have h1 : ‖A‖ ≤ ‖A₀‖ + ‖A - A₀‖ := norm_le_insert' A A₀
      have h2 : ‖A - A₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hA
      linarith
    rw [norm_mul, norm_neg, norm_div, Complex.norm_exp, schwinger_integrand_re]
    have hdenom_norm : ‖(2 : ℂ) * (s : ℂ) ^ 2‖ = 2 * s ^ 2 := by
      have h2s : ((2 : ℂ) * (s : ℂ) ^ 2) = (((2 * s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [h2s, Complex.norm_of_nonneg (by positivity)]
    rw [hdenom_norm]
    have hexp_le : Real.exp (-k ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2)) ≤
        Real.exp (-k ^ 2 * s ^ 2 - a₀ ^ 2 / (4 * s ^ 2)) := by
      rw [Real.exp_le_exp, ha₀_sq]
      have hdiv_le : r₀ / (4 * s ^ 2) ≤ (A ^ 2).re / (4 * s ^ 2) := by gcongr
      linarith
    have halg : C * (a₀ / (2 * k * s ^ 2)) = (‖A₀‖ + δ) / (2 * s ^ 2) := by
      dsimp [C]
      field_simp [ne_of_gt hk, ne_of_gt ha₀_pos, ne_of_gt hs_pos]
    calc (‖A‖ / (2 * s ^ 2)) * Real.exp (-k ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2))
        ≤ ((‖A₀‖ + δ) / (2 * s ^ 2)) * Real.exp (-k ^ 2 * s ^ 2 - a₀ ^ 2 / (4 * s ^ 2)) := by
          gcongr
      _ = bound s := by
          dsimp [bound]
          rw [← halg]
          ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs A _
    exact hasDerivAt_schwinger_integrand k (ne_of_gt hs) A

/-- Complex Schwinger proper-time Gaussian integral (`k > 0`, `|Im A| < Re A`):
$$\int_{(0, \infty)} \exp\!\left(-k^2 s^2 - \frac{A^2}{4 s^2}\right) ds =
\frac{\sqrt{\pi}}{2 k} \exp(-A k).$$ -/
lemma integral_Ioi_exp_sub_inv_sq {k : ℝ} (hk : 0 < k) {A : ℂ} (hA : |A.im| < A.re) :
    ∫ s in Ioi (0 : ℝ),
        Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))) =
      ((Real.sqrt Real.pi : ℂ) / (2 * (k : ℂ))) * Complex.exp (-A * (k : ℂ)) := by
  let lhs : ℂ → ℂ := fun Z ↦ ∫ s in Ioi (0 : ℝ),
    Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + Z ^ 2 / (4 * (s : ℂ) ^ 2)))
  let rhs : ℂ → ℂ := fun Z ↦
    ((Real.sqrt Real.pi : ℂ) / (2 * (k : ℂ))) * Complex.exp (-Z * (k : ℂ))
  have hlhs_diff : DifferentiableOn ℂ lhs schwingerSector :=
    fun Z hZ ↦ (hasDerivAt_integral_schwinger hk hZ).differentiableAt.differentiableWithinAt
  have hlhs_an : AnalyticOnNhd ℂ lhs schwingerSector :=
    hlhs_diff.analyticOnNhd isOpen_schwingerSector
  have hrhs_an : AnalyticOnNhd ℂ rhs schwingerSector := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_schwingerSector
    exact (Differentiable.const_mul
      (Complex.differentiable_exp.comp (differentiable_id.neg.mul_const _)) _).differentiableOn
  have h1_mem : (1 : ℂ) ∈ schwingerSector := by
    simp [schwingerSector]
  have hfreq : ∃ᶠ Z in 𝓝[≠] (1 : ℂ), lhs Z = rhs Z := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add h0
        exact (Complex.continuous_ofReal.tendsto 1).comp h1
      · filter_upwards with n
        simp only [mem_compl_iff, mem_singleton_iff, ← ofReal_one, ofReal_inj]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    refine htend.frequently (Eventually.frequently (Eventually.of_forall fun n ↦ ?_))
    set a : ℝ := 1 + ((n : ℝ) + 1)⁻¹
    have ha : 0 < a := by positivity
    have hreal := integral_Ioi_exp_neg_sq_sub_inv_sq_real hk ha
    have hlhs_eq : lhs (a : ℂ) =
        (((∫ s in Ioi (0 : ℝ), Real.exp (-k ^ 2 * s ^ 2 - a ^ 2 / (4 * s ^ 2))) : ℝ) : ℂ) := by
      dsimp only [lhs]
      have hcomm := Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_neg_sq_sub_inv_sq hk a)
      dsimp only [Complex.ofRealCLM_apply] at hcomm
      rw [← hcomm]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hlhs_eq, hreal]
    dsimp only [rhs]
    rw [ofReal_mul, ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_exp]
    push_cast
    ring
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an
    convex_schwingerSector.isPreconnected h1_mem hfreq hA

/-- Derivative of `integral_Ioi_exp_sub_inv_sq` with respect to `A`:
$$\int_{(0, \infty)} \frac{1}{s^2} \exp\!\left(-k^2 s^2 - \frac{A^2}{4 s^2}\right) ds =
\frac{\sqrt{\pi}}{A} \exp(-A k).$$ -/
lemma integral_Ioi_inv_sq_mul_exp_sub_inv_sq {k : ℝ} (hk : 0 < k) {A : ℂ} (hA : |A.im| < A.re) :
    ∫ s in Ioi (0 : ℝ),
        ((s : ℂ) ^ 2)⁻¹ *
          Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))) =
      ((Real.sqrt Real.pi : ℂ) / A) * Complex.exp (-A * (k : ℂ)) := by
  have hA_re : 0 < A.re := lt_of_le_of_lt (abs_nonneg _) hA
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hA_re
    exact lt_irrefl 0 hA_re
  have hd1 := hasDerivAt_integral_schwinger hk hA
  have hd2 : HasDerivAt
      (fun Z : ℂ ↦ ((Real.sqrt Real.pi : ℂ) / (2 * (k : ℂ))) * Complex.exp (-Z * (k : ℂ)))
      (((Real.sqrt Real.pi : ℂ) / (2 * (k : ℂ))) * (Complex.exp (-A * (k : ℂ)) * -(k : ℂ))) A := by
    have hlin : HasDerivAt (fun Z : ℂ ↦ -Z * (k : ℂ)) (-(k : ℂ)) A := by
      simpa using ((hasDerivAt_id A).neg.mul_const (k : ℂ))
    exact (hlin.cexp).const_mul _
  have hev : (fun Z : ℂ ↦ ∫ s in Ioi (0 : ℝ),
        Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + Z ^ 2 / (4 * (s : ℂ) ^ 2)))) =ᶠ[𝓝 A]
      (fun Z : ℂ ↦ ((Real.sqrt Real.pi : ℂ) / (2 * (k : ℂ))) * Complex.exp (-Z * (k : ℂ))) := by
    filter_upwards [isOpen_schwingerSector.mem_nhds hA] with Z hZ
    exact integral_Ioi_exp_sub_inv_sq hk hZ
  have hd1' : HasDerivAt
      (fun Z : ℂ ↦ ∫ s in Ioi (0 : ℝ),
        Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + Z ^ 2 / (4 * (s : ℂ) ^ 2))))
      (((Real.sqrt Real.pi : ℂ) / (2 * (k : ℂ))) * (Complex.exp (-A * (k : ℂ)) * -(k : ℂ))) A :=
    hd2.congr_of_eventuallyEq hev
  have huniq : (∫ s in Ioi (0 : ℝ), -(A / (2 * (s : ℂ) ^ 2)) *
        Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2)))) =
      ((Real.sqrt Real.pi : ℂ) / (2 * (k : ℂ))) * (Complex.exp (-A * (k : ℂ)) * -(k : ℂ)) :=
    hd1.unique hd1'
  have hfactor : (∫ s in Ioi (0 : ℝ), -(A / (2 * (s : ℂ) ^ 2)) *
        Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2)))) =
      -(A / 2) * ∫ s in Ioi (0 : ℝ), ((s : ℂ) ^ 2)⁻¹ *
        Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    ring
  rw [hfactor] at huniq
  have hk_ne : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hk)
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hcoeff_ne : -(A / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hA_ne h2_ne)
  rw [← mul_div_cancel_left₀
    (∫ s in Ioi (0 : ℝ), ((s : ℂ) ^ 2)⁻¹ *
      Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2)))) hcoeff_ne, huniq]
  field_simp [hA_ne, hk_ne, h2_ne]

end Papers.arxiv_2403_09694
