module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr B. Plachenov, Aleksei. P. Kiselev,
   "Unidirectional pulses: relatively undistorted quasi-spherical waves, Fourier-Bessel
   integrals, and plane-waves decompositions", arXiv:2403.09694 (v1),
   https://arxiv.org/abs/2403.09694v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09694.WeylPlaneWaveDecomp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Monochromatic Plane-Wave Decompositions of Quasi-Spherical Waves (Sections 3.1–3.2)

This module completes Sections 3.1 and 3.2 of Plachenov and Kiselev (`arXiv:2403.09694v1`):

* **Blagoveshchenskii–Moses–Prosser sphere integral (`\eqref{plane}` = `\eqref{uF1}`)**:
  `bmpSphereIntegral` and `bmpSphereIntegral_eq_nonstationaryPlaneWaveIntegral`, proving that the
  unit-sphere superposition `\eqref{plane}` reduces to the forward-hemisphere integral
  `nonstationaryPlaneWaveIntegral` (`\eqref{uF1}`) for any waveform analytic on a neighborhood of
  `{w : ℂ | 0 ≤ w.im}` with $O(|\theta|^{-2})$ derivative decay.
* **Laplace-transform waveform (`main.tex` lines 282, 285)**:
  `laplaceWaveform`, `hasDerivAt_laplaceWaveform`, and `differentiableOn_laplaceWaveform`.
* **Equivalence of `\eqref{RNDW}`, `\eqref{uF1}`, `\eqref{uk}`, `\eqref{Fourier}`, and
  `\eqref{Fourier3D}`**:
  - `quasiSphericalWave_laplaceWaveform_eq_cartesianFourier2D` (`\eqref{RNDW}` = `\eqref{Fourier}`);
  - `cartesianFourier3D_eq_cartesianFourier2D` (`\eqref{Fourier3D}` = `\eqref{Fourier}`);
  - `sphericalMonochromaticIntegral_eq_cartesianFourier2D` (`\eqref{uk}` = `\eqref{Fourier}`);
  - `nonstationaryPlaneWaveIntegral_laplaceWaveform_eq_sphericalMonochromatic`
    (`\eqref{uF1}` = `\eqref{uk}`).
* **Source erratum in `\eqref{Fourier3D}` (`main.tex` line 318)**:
  `cartesianFourier3DPrinted` and `cartesianFourier3DPrinted_counterexample`, showing that the
  printed axial factor $z + i\zeta$ disagrees with `quasiSphericalWave` when $\zeta \ne b$.
-/

@[expose] public section

namespace Papers.arxiv_2403_09694

open Complex MeasureTheory Set Filter Topology
open scoped Interval

/-! ### Same-File Accessors for Upstream Definitions -/

private lemma nonstationaryPlaneWaveIntegral_eq (f : ℂ → ℂ) (b c t : ℝ) (R : SpaceVec) :
    nonstationaryPlaneWaveIntegral f b c t R =
      -((2 * (Real.pi : ℂ))⁻¹) *
        ∫ φ in (-Real.pi)..Real.pi,
          ∫ χ in (0 : ℝ)..(Real.pi / 2),
            ((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
              deriv f (((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
                (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ) -
                (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)) * (Real.sin χ : ℂ)) /
                (Real.cos χ : ℂ)) := rfl

private lemma sphericalMonochromaticIntegral_eq (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) :
    sphericalMonochromaticIntegral fHat b c t R =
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
                  (k : ℂ) := rfl

private lemma cartesianFourier2D_eq (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) :
    cartesianFourier2D fHat b c t R =
      -(I / (2 * (Real.pi : ℂ))) *
        ∫ kz in Ioi (0 : ℝ),
          fHat kz *
            ∫ kx : ℝ, ∫ ky : ℝ,
              let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2)
              Complex.exp (I * ((k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
                (kz : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
                (kx : ℂ) * (R 0 : ℂ) - (ky : ℂ) * (R 1 : ℂ))) / (k : ℂ) := rfl

private lemma cartesianFourier3D_eq (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) :
    cartesianFourier3D fHat b c t R =
      -(I / (2 * (Real.pi : ℂ))) *
        ∫ kVec : SpaceVec,
          (heaviside (kVec 2) : ℂ) * fHat (kVec 2) *
            (Complex.exp (I * ((‖kVec‖ : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
              (kVec 2 : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
              (kVec 0 : ℂ) * (R 0 : ℂ) - (kVec 1 : ℂ) * (R 1 : ℂ))) / (‖kVec‖ : ℂ)) := rfl

/-! ### Blagoveshchenskii–Moses–Prosser Sphere Integral (`\eqref{plane}` = `\eqref{uF1}`) -/

/-- Full unit-sphere Blagoveshchenskii–Moses–Prosser superposition of non-stationary plane waves
(`\eqref{plane}`, `main.tex` lines 182–190):
$$u(t, \mathbf{R}) = \frac{1}{2\pi} \int_{-\pi}^{\pi} d\phi \int_{0}^{\pi}
  F'(\mathbf{N}\cdot\mathbf{R} - ct, \mathbf{N}) \sin\chi\, d\chi.$$ -/
noncomputable def bmpSphereIntegral (f : ℂ → ℂ) (b c t : ℝ) (R : SpaceVec) : ℂ :=
  ((2 * (Real.pi : ℂ))⁻¹) *
    ∫ φ in (-Real.pi)..Real.pi,
      ∫ χ in (0 : ℝ)..Real.pi,
        bmpPlaneWaveIntegrand f b c t R χ φ

lemma bmpSphereIntegral_def (f : ℂ → ℂ) (b c t : ℝ) (R : SpaceVec) :
    bmpSphereIntegral f b c t R =
      ((2 * (Real.pi : ℂ))⁻¹) *
        ∫ φ in (-Real.pi)..Real.pi,
          ∫ χ in (0 : ℝ)..Real.pi,
            bmpPlaneWaveIntegrand f b c t R χ φ := rfl

private noncomputable def uF1PhaseNum (b c t : ℝ) (R : SpaceVec) (χ φ : ℝ) : ℂ :=
  (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
    (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ) -
    (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)) * (Real.sin χ : ℂ)

private lemma uF1PhaseNum_im (b c t : ℝ) (R : SpaceVec) (χ φ : ℝ) :
    (uF1PhaseNum b c t R χ φ).im = b * (1 - Real.cos χ) := by
  simp only [uF1PhaseNum, sub_im, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im,
    ofReal_re, one_mul, zero_add]; ring

private lemma uF1Phase_im_nonneg {b : ℝ} (hb : 0 < b) (c t : ℝ) (R : SpaceVec)
    {χ : ℝ} (hcos : 0 < Real.cos χ) (φ : ℝ) :
    0 ≤ (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ)).im := by
  rw [div_ofReal_im, uF1PhaseNum_im]
  exact div_nonneg (mul_nonneg (le_of_lt hb) (sub_nonneg.mpr (Real.cos_le_one χ))) (le_of_lt hcos)

private lemma ae_mem_Ioo_of_uIoc {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ χ ∂volume.restrict (Ι a b), χ ∈ Ioo a b := by
  rw [uIoc_of_le hab]
  have hne : ∀ᵐ χ : ℝ, χ ≠ b := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with χ hχ hne_b
  exact ⟨hχ.1, lt_of_le_of_ne hχ.2 hne_b⟩

private lemma deriv_bound_closedUpperHalfPlane {f : ℂ → ℂ} {U : Set ℂ} {C : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hsub : {w : ℂ | 0 ≤ w.im} ⊆ U)
    (hdecay : ∀ θ : ℂ, 0 ≤ θ.im → ‖θ‖ ^ 2 * ‖deriv f θ‖ ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℂ, 0 ≤ θ.im → ‖deriv f θ‖ ≤ M := by
  have hcont : ContinuousOn (deriv f) U := (hf.analyticOnNhd hU).deriv.continuousOn
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1 ∩ {w : ℂ | 0 ≤ w.im}) :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    (hcont.mono (inter_subset_right.trans hsub))
  refine ⟨max (max M₀ (max C 0)) 0, le_max_right _ _, fun θ hθ ↦ ?_⟩
  by_cases hnorm : ‖θ‖ ≤ 1
  · have hmem : θ ∈ Metric.closedBall (0 : ℂ) 1 ∩ {w : ℂ | 0 ≤ w.im} := by
      simpa [Metric.mem_closedBall, dist_zero_right] using ⟨hnorm, hθ⟩
    exact (hM₀ θ hmem).trans ((le_max_left _ _).trans (le_max_left _ _))
  · push Not at hnorm
    have hsq : 1 ≤ ‖θ‖ ^ 2 := by nlinarith
    have h1 : ‖deriv f θ‖ ≤ ‖θ‖ ^ 2 * ‖deriv f θ‖ := by nlinarith [norm_nonneg (deriv f θ)]
    have hC : C ≤ max (max M₀ (max C 0)) 0 :=
      le_sup_of_le_left (le_sup_of_le_right (le_sup_left : C ≤ max C 0))
    exact (h1.trans (hdecay θ hθ)).trans hC

private lemma cos_pos_of_mem_Ioo_zero_pi_div_two
    {χ : ℝ} (hχ : χ ∈ Ioo (0 : ℝ) (Real.pi / 2)) : 0 < Real.cos χ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hχ.1], hχ.2⟩

private lemma bmp_inner_forward_integral {f : ℂ → ℂ} {U : Set ℂ} {C : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hsub : {w : ℂ | 0 ≤ w.im} ⊆ U)
    {b : ℝ} (hb : 0 < b) (hdecay : ∀ θ : ℂ, 0 ≤ θ.im → ‖θ‖ ^ 2 * ‖deriv f θ‖ ≤ C)
    (c t : ℝ) (R : SpaceVec) (φ : ℝ) :
    IntervalIntegrable (fun χ : ℝ ↦ bmpPlaneWaveIntegrand f b c t R χ φ) volume 0 (Real.pi / 2) ∧
      (∫ χ in (0 : ℝ)..(Real.pi / 2), bmpPlaneWaveIntegrand f b c t R χ φ) =
        -(∫ χ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
            deriv f (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ))) := by
  obtain ⟨M, _, hM⟩ := deriv_bound_closedUpperHalfPlane hU hf hsub hdecay
  let g : ℝ → ℂ := fun χ ↦
    -((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
      deriv f (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ))
  have hae : ∀ᵐ χ ∂volume.restrict (Ι (0 : ℝ) (Real.pi / 2)),
      bmpPlaneWaveIntegrand f b c t R χ φ = g χ := by
    filter_upwards [ae_mem_Ioo_of_uIoc (by positivity : (0 : ℝ) ≤ Real.pi / 2)] with χ hχ
    exact bmpPlaneWaveIntegrand_eq_of_cos_pos hU hf hsub hb c t R
      (cos_pos_of_mem_Ioo_zero_pi_div_two hχ) φ
  have hcont_g : ContinuousOn g (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro χ hχ
    have hcos_ne : (Real.cos χ : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (ne_of_gt (cos_pos_of_mem_Ioo_zero_pi_div_two hχ))
    have hnum_cont : Continuous (fun y : ℝ ↦ uF1PhaseNum b c t R y φ) := by
      unfold uF1PhaseNum; fun_prop
    have hθ_cont : ContinuousWithinAt
        (fun y : ℝ ↦ uF1PhaseNum b c t R y φ / (Real.cos y : ℂ)) (Ioo 0 (Real.pi / 2)) χ :=
      hnum_cont.continuousWithinAt.div
        (Complex.continuous_ofReal.comp Real.continuous_cos).continuousWithinAt hcos_ne
    have hθ_mem : uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ) ∈ U :=
      hsub (uF1Phase_im_nonneg hb c t R (cos_pos_of_mem_Ioo_zero_pi_div_two hχ) φ)
    have hcomp : ContinuousWithinAt
        (fun y : ℝ ↦ deriv f (uF1PhaseNum b c t R y φ / (Real.cos y : ℂ)))
        (Ioo 0 (Real.pi / 2)) χ :=
      ContinuousWithinAt.comp (g := deriv f)
        ((hf.analyticOnNhd hU).deriv.continuousOn _ hθ_mem) hθ_cont
        (fun y hy ↦ hsub (uF1Phase_im_nonneg hb c t R (cos_pos_of_mem_Ioo_zero_pi_div_two hy) φ))
    have hpref : ContinuousWithinAt
        (fun y : ℝ ↦ -((Real.sin y : ℂ) / (Real.cos y : ℂ) ^ 2)) (Ioo 0 (Real.pi / 2)) χ :=
      ContinuousWithinAt.neg (ContinuousWithinAt.div
        (Complex.continuous_ofReal.comp Real.continuous_sin).continuousWithinAt
        ((Complex.continuous_ofReal.comp Real.continuous_cos).pow 2).continuousWithinAt
        (pow_ne_zero 2 hcos_ne))
    exact hpref.mul hcomp
  have hmeas : AEStronglyMeasurable (fun χ : ℝ ↦ bmpPlaneWaveIntegrand f b c t R χ φ)
      (volume.restrict (Ι (0 : ℝ) (Real.pi / 2))) := by
    rw [aestronglyMeasurable_congr hae, uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hcont_g.aestronglyMeasurable measurableSet_Ioo
  let B : ℝ := max (4 * M) (max C 0 / (b / 2) ^ 2)
  have hbound : ∀ᵐ χ ∂volume.restrict (Ι (0 : ℝ) (Real.pi / 2)),
      ‖bmpPlaneWaveIntegrand f b c t R χ φ‖ ≤ B := by
    filter_upwards [ae_mem_Ioo_of_uIoc (by positivity : (0 : ℝ) ≤ Real.pi / 2)] with χ hχ
    have hcos_pos : 0 < Real.cos χ := cos_pos_of_mem_Ioo_zero_pi_div_two hχ
    rw [bmpPlaneWaveIntegrand_eq_of_cos_pos hU hf hsub hb c t R hcos_pos φ]
    set θ : ℂ := uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ)
    have hθ_im : 0 ≤ θ.im := uF1Phase_im_nonneg hb c t R hcos_pos φ
    change ‖-((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) * deriv f θ‖ ≤ B
    rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
    have hsin_le : |Real.sin χ| ≤ 1 := Real.abs_sin_le_one χ
    by_cases hhalf : 1 / 2 ≤ Real.cos χ
    · have hcos_sq : (1 / 4 : ℝ) ≤ Real.cos χ ^ 2 := by nlinarith
      have h1 : |Real.sin χ| / Real.cos χ ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hcos_pos)]; linarith
      exact (mul_le_mul h1 (hM θ hθ_im) (norm_nonneg _) (by norm_num)).trans (le_max_left _ _)
    · push Not at hhalf
      have him_ge : b / 2 ≤ (uF1PhaseNum b c t R χ φ).im := by rw [uF1PhaseNum_im]; nlinarith
      have hnum_norm : b / 2 ≤ ‖uF1PhaseNum b c t R χ φ‖ :=
        him_ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      have hθ_norm : ‖uF1PhaseNum b c t R χ φ‖ = ‖θ‖ * Real.cos χ := by
        dsimp only [θ]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcos_pos,
          div_mul_cancel₀ _ (ne_of_gt hcos_pos)]
      have hden_ge : (b / 2) ^ 2 ≤ ‖θ‖ ^ 2 * Real.cos χ ^ 2 := by
        have hsq : (b / 2) ^ 2 ≤ ‖uF1PhaseNum b c t R χ φ‖ ^ 2 := by nlinarith
        rwa [hθ_norm, mul_pow] at hsq
      have hcos_sq_pos : 0 < Real.cos χ ^ 2 := sq_pos_of_pos hcos_pos
      have hb2_pos : 0 < (b / 2) ^ 2 := by positivity
      have hstep : (|Real.sin χ| / Real.cos χ ^ 2) * ‖deriv f θ‖ ≤
          (‖θ‖ ^ 2 * ‖deriv f θ‖) / (b / 2) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hcos_sq_pos hb2_pos]
        calc |Real.sin χ| * ‖deriv f θ‖ * (b / 2) ^ 2
            ≤ 1 * ‖deriv f θ‖ * (‖θ‖ ^ 2 * Real.cos χ ^ 2) := by gcongr
          _ = ‖θ‖ ^ 2 * ‖deriv f θ‖ * Real.cos χ ^ 2 := by ring
      have h2 : (‖θ‖ ^ 2 * ‖deriv f θ‖) / (b / 2) ^ 2 ≤ max C 0 / (b / 2) ^ 2 :=
        div_le_div_of_nonneg_right ((hdecay θ hθ_im).trans (le_max_left _ _)) (le_of_lt hb2_pos)
      exact (hstep.trans h2).trans (le_max_right _ _)
  refine ⟨intervalIntegrable_iff.mpr (IntegrableOn.of_bound measure_Ioc_lt_top hmeas B hbound), ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae)]
  dsimp only [g]
  have hneg : (fun χ : ℝ ↦ -((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
      deriv f (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ))) =
      fun χ : ℝ ↦ -(((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
        deriv f (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ))) := by ext χ; ring
  rw [hneg, intervalIntegral.integral_neg]

private lemma bmp_inner_backward_integral {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hsub : {w : ℂ | 0 ≤ w.im} ⊆ U)
    {b : ℝ} (hb : 0 < b) (c t : ℝ) (R : SpaceVec) (φ : ℝ) :
    IntervalIntegrable (fun χ : ℝ ↦ bmpPlaneWaveIntegrand f b c t R χ φ)
        volume (Real.pi / 2) Real.pi ∧
      (∫ χ in (Real.pi / 2)..Real.pi, bmpPlaneWaveIntegrand f b c t R χ φ) = 0 := by
  have hae : ∀ᵐ χ ∂volume.restrict (Ι (Real.pi / 2) Real.pi),
      bmpPlaneWaveIntegrand f b c t R χ φ = 0 := by
    filter_upwards [ae_mem_Ioo_of_uIoc (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)]
      with χ hχ
    exact bmpPlaneWaveIntegrand_eq_of_cos_neg hU hf hsub hb c t R
      (Real.cos_neg_of_pi_div_two_lt_of_lt hχ.1 (by linarith [Real.pi_pos, hχ.2])) φ
  refine ⟨(intervalIntegrable_const (c := (0 : ℂ))).congr_ae (hae.mono fun _ h ↦ h.symm), ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
    intervalIntegral.integral_zero]

/-- **Equivalence of the BMP unit-sphere integral `\eqref{plane}` and the forward-hemisphere
non-stationary plane-wave integral `\eqref{uF1}` (`main.tex` lines 267–276)**:
for every waveform $f$ holomorphic on a neighborhood of `{w : ℂ | 0 ≤ w.im}` with
$O(|\theta|^{-2})$ derivative decay, the backward hemisphere $\pi/2 < \chi \le \pi$ drops out
identically (`\eqref{<0}`) and
$$\frac{1}{2\pi} \int_{-\pi}^{\pi} d\phi \int_{0}^{\pi}
  F'(\mathbf{N}\cdot\mathbf{R} - ct, \mathbf{N}) \sin\chi\, d\chi
  = -\frac{1}{2\pi} \int_{-\pi}^{\pi} d\phi \int_{0}^{\pi/2}
  \frac{\sin\chi}{\cos^2\chi} f'(\cdots)\, d\chi.$$ -/
theorem bmpSphereIntegral_eq_nonstationaryPlaneWaveIntegral {f : ℂ → ℂ} {U : Set ℂ} {C : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hsub : {w : ℂ | 0 ≤ w.im} ⊆ U)
    {b : ℝ} (hb : 0 < b) (hdecay : ∀ θ : ℂ, 0 ≤ θ.im → ‖θ‖ ^ 2 * ‖deriv f θ‖ ≤ C)
    (c t : ℝ) (R : SpaceVec) :
    bmpSphereIntegral f b c t R = nonstationaryPlaneWaveIntegral f b c t R := by
  rw [bmpSphereIntegral_def, nonstationaryPlaneWaveIntegral_eq]
  have hinner : ∀ φ : ℝ,
      (∫ χ in (0 : ℝ)..Real.pi, bmpPlaneWaveIntegrand f b c t R χ φ) =
        -(∫ χ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
            deriv f (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ))) := by
    intro φ
    obtain ⟨hint1, heq1⟩ := bmp_inner_forward_integral hU hf hsub hb hdecay c t R φ
    obtain ⟨hint2, heq2⟩ := bmp_inner_backward_integral hU hf hsub hb c t R φ
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, heq1, heq2, add_zero]
  have hout :
      (∫ φ in (-Real.pi)..Real.pi, ∫ χ in (0 : ℝ)..Real.pi,
        bmpPlaneWaveIntegrand f b c t R χ φ) =
      -(∫ φ in (-Real.pi)..Real.pi, ∫ χ in (0 : ℝ)..(Real.pi / 2),
        ((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
          deriv f (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun φ _ ↦ hinner φ
  rw [hout]; dsimp only [uF1PhaseNum]; ring

/-! ### Laplace-Transform Waveform (`main.tex` lines 282, 285) -/

/-- Laplace-transform representation of a waveform holomorphic in the upper half-plane
(`main.tex` line 282):
$$f(\theta) = \int_{0}^{\infty} \hat{f}(\kappa) \exp(i \kappa \theta)\, d\kappa.$$ -/
noncomputable def laplaceWaveform (fHat : ℝ → ℂ) (θ : ℂ) : ℂ :=
  ∫ κ in Ioi (0 : ℝ), fHat κ * Complex.exp (I * (κ : ℂ) * θ)

lemma laplaceWaveform_def (fHat : ℝ → ℂ) (θ : ℂ) :
    laplaceWaveform fHat θ = ∫ κ in Ioi (0 : ℝ), fHat κ * Complex.exp (I * (κ : ℂ) * θ) := rfl

/-- Complex derivative of `laplaceWaveform` (`main.tex` line 285):
$$f'(\theta) = i \int_{0}^{\infty} \hat{f}(\kappa) \exp(i \kappa \theta) \kappa\, d\kappa$$
for every $\theta$ with $\mathrm{Im}\,\theta > -\delta$ whenever
$\|\hat{f}(\kappa)\| e^{\delta\kappa} \in L^1(0, \infty)$ ($\delta > 0$). -/
theorem hasDerivAt_laplaceWaveform {fHat : ℝ → ℂ} {δ : ℝ} (_hδ : 0 < δ)
    (hfHat : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * Real.exp (δ * κ)) (Ioi 0))
    {θ : ℂ} (hθ : -δ < θ.im) :
    HasDerivAt (laplaceWaveform fHat)
      (I * ∫ κ in Ioi (0 : ℝ), fHat κ * Complex.exp (I * (κ : ℂ) * θ) * (κ : ℂ)) θ := by
  by_cases hm : AEStronglyMeasurable fHat (volume.restrict (Ioi 0))
  · set ε : ℝ := (θ.im + δ) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let bound : ℝ → ℝ := fun κ ↦ ε⁻¹ * (‖fHat κ‖ * Real.exp (δ * κ))
    let F : ℂ → ℝ → ℂ := fun W κ ↦ fHat κ * Complex.exp (I * (κ : ℂ) * W)
    let F' : ℂ → ℝ → ℂ := fun W κ ↦ fHat κ * (Complex.exp (I * (κ : ℂ) * W) * (I * (κ : ℂ)))
    have hF_meas : ∀ᶠ W in 𝓝 θ, AEStronglyMeasurable (F W) (volume.restrict (Ioi 0)) := by
      filter_upwards with W; exact hm.mul (by fun_prop)
    have hF_int : IntegrableOn (F θ) (Ioi 0) := by
      refine hfHat.mono' (hm.mul (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
      have hκ_pos : 0 < κ := hκ
      dsimp only [F]; rw [norm_mul, Complex.norm_exp]
      have hre : (I * (κ : ℂ) * θ).re = -κ * θ.im := by
        simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
      rw [hre]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    have hF'_bound : ∀ᵐ κ ∂volume.restrict (Ioi 0), ∀ W ∈ Metric.ball θ ε, ‖F' W κ‖ ≤ bound κ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ W hW
      have hκ_pos : 0 < κ := hκ
      have hdist : ‖W - θ‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hW
      have hW_im : -δ + ε < W.im := by
        have h1 : |(W - θ).im| ≤ ‖W - θ‖ := abs_im_le_norm _
        simp only [sub_im] at h1
        have h2 : θ.im - ε < W.im := by linarith [neg_abs_le (W.im - θ.im)]
        dsimp [ε] at h2 ⊢; linarith
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ_pos]
      have hre : (I * (κ : ℂ) * W).re = -κ * W.im := by
        simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
      rw [hre]
      have hκ_le : κ ≤ ε⁻¹ * Real.exp (ε * κ) := by
        rw [← div_eq_inv_mul, le_div_iff₀' hε]; linarith [Real.add_one_le_exp (ε * κ)]
      have hexp_le : Real.exp (-κ * W.im) ≤ Real.exp ((δ - ε) * κ) := by
        rw [Real.exp_le_exp]; nlinarith
      calc ‖fHat κ‖ * (Real.exp (-κ * W.im) * κ)
          ≤ ‖fHat κ‖ * (Real.exp ((δ - ε) * κ) * (ε⁻¹ * Real.exp (ε * κ))) := by gcongr
        _ = ε⁻¹ * (‖fHat κ‖ * (Real.exp ((δ - ε) * κ) * Real.exp (ε * κ))) := by ring
        _ = ε⁻¹ * (‖fHat κ‖ * Real.exp (δ * κ)) := by rw [← Real.exp_add]; congr 3; ring
    have hF'_deriv : ∀ᵐ κ ∂volume.restrict (Ioi 0),
        ∀ W ∈ Metric.ball θ ε, HasDerivAt (fun Z : ℂ ↦ F Z κ) (F' W κ) W := by
      filter_upwards with κ W _
      dsimp only [F, F']
      have hlin : HasDerivAt (fun Z : ℂ ↦ I * (κ : ℂ) * Z) (I * (κ : ℂ)) W := by
        simpa using ((hasDerivAt_id W).const_mul (I * (κ : ℂ)))
      exact hlin.cexp.const_mul (fHat κ)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ hε)
      hF_meas hF_int (hm.mul (by fun_prop)) hF'_bound (hfHat.const_mul ε⁻¹) hF'_deriv).2
    have hpull : (∫ κ in Ioi (0 : ℝ), F' θ κ) =
        I * ∫ κ in Ioi (0 : ℝ), fHat κ * Complex.exp (I * (κ : ℂ) * θ) * (κ : ℂ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun κ _ ↦ by dsimp only [F']; ring
    rwa [hpull] at hd
  · have hzero1 : laplaceWaveform fHat = fun _ ↦ 0 := by
      ext W; rw [laplaceWaveform_def]; refine integral_undef fun hint ↦ hm ?_
      have hrec : fHat = fun κ : ℝ ↦
          (fHat κ * Complex.exp (I * (κ : ℂ) * W)) * Complex.exp (-(I * (κ : ℂ) * W)) := by
        ext κ; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      rw [hrec]; exact hint.aestronglyMeasurable.mul (by fun_prop)
    have hzero2 : (∫ κ in Ioi (0 : ℝ), fHat κ * Complex.exp (I * (κ : ℂ) * θ) * (κ : ℂ)) = 0 := by
      refine integral_undef fun hint ↦ hm ?_
      have hae : fHat =ᵐ[volume.restrict (Ioi 0)] fun κ : ℝ ↦
          (fHat κ * Complex.exp (I * (κ : ℂ) * θ) * (κ : ℂ)) *
            (Complex.exp (-(I * (κ : ℂ) * θ)) * (κ : ℂ)⁻¹) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
        have hκ_ne : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hκ)
        calc fHat κ = fHat κ * (Complex.exp (I * (κ : ℂ) * θ) * Complex.exp (-(I * (κ : ℂ) * θ))) *
              ((κ : ℂ) * (κ : ℂ)⁻¹) := by
              rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
                mul_inv_cancel₀ hκ_ne, mul_one]
          _ = (fHat κ * Complex.exp (I * (κ : ℂ) * θ) * (κ : ℂ)) *
              (Complex.exp (-(I * (κ : ℂ) * θ)) * (κ : ℂ)⁻¹) := by ring
      refine AEStronglyMeasurable.congr ?_ hae.symm
      exact hint.aestronglyMeasurable.mul ((Complex.measurable_exp.comp
        (((measurable_const.mul Complex.measurable_ofReal).mul measurable_const).neg)).mul
        Complex.measurable_ofReal.inv).aestronglyMeasurable
    rw [hzero1, hzero2, mul_zero]; exact hasDerivAt_const θ (0 : ℂ)

/-- Holomorphicity of `laplaceWaveform` on the half-plane `{θ : ℂ | -δ < θ.im}`
(`main.tex` line 283). -/
theorem differentiableOn_laplaceWaveform {fHat : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hfHat : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * Real.exp (δ * κ)) (Ioi 0)) :
    DifferentiableOn ℂ (laplaceWaveform fHat) {θ : ℂ | -δ < θ.im} :=
  fun _θ hθ ↦ (hasDerivAt_laplaceWaveform hδ hfHat hθ).differentiableAt.differentiableWithinAt

/-! ### Polar Domination and 2D Weyl Integrand (`main.tex` lines 281–320) -/

private lemma radial_exp_sub_integral {b κ : ℝ} (hb : 0 < b) (hκ : 0 < κ) :
    IntegrableOn
      (fun r : ℝ ↦ (r / Real.sqrt (r ^ 2 + κ ^ 2)) *
        Real.exp (-b * (Real.sqrt (r ^ 2 + κ ^ 2) - κ))) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), (r / Real.sqrt (r ^ 2 + κ ^ 2)) *
      Real.exp (-b * (Real.sqrt (r ^ 2 + κ ^ 2) - κ))) = b⁻¹ := by
  let g : ℝ → ℝ := fun r ↦
    (r / Real.sqrt (r ^ 2 + κ ^ 2)) * Real.exp (-b * (Real.sqrt (r ^ 2 + κ ^ 2) - κ))
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact (continuous_id.div (by fun_prop)
      (fun r ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity)))).mul (by fun_prop)
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hdom : IntegrableOn (fun r : ℝ ↦ Real.exp (b * κ) * Real.exp (-b * r)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -b < 0) 0).const_mul (Real.exp (b * κ))
    refine hdom.mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := hr
    have hrt_pos : 0 < Real.sqrt (r ^ 2 + κ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_of_nonneg (by dsimp only [g]; positivity)]
    dsimp only [g]
    have hsqrt : r ≤ Real.sqrt (r ^ 2 + κ ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg κ])
    have hratio : r / Real.sqrt (r ^ 2 + κ ^ 2) ≤ 1 := (div_le_one hrt_pos).mpr hsqrt
    have hexp : Real.exp (-b * (Real.sqrt (r ^ 2 + κ ^ 2) - κ)) ≤
        Real.exp (b * κ) * Real.exp (-b * r) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
    calc (r / Real.sqrt (r ^ 2 + κ ^ 2)) * Real.exp (-b * (Real.sqrt (r ^ 2 + κ ^ 2) - κ))
        ≤ 1 * (Real.exp (b * κ) * Real.exp (-b * r)) :=
          mul_le_mul hratio hexp (Real.exp_nonneg _) zero_le_one
      _ = Real.exp (b * κ) * Real.exp (-b * r) := one_mul _
  refine ⟨hg_int, ?_⟩
  let F : ℝ → ℝ := fun r ↦ -(b⁻¹) * Real.exp (-b * (Real.sqrt (r ^ 2 + κ ^ 2) - κ))
  have hF_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (g r) r := by
    intro r _
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + κ ^ 2))
        (r / Real.sqrt (r ^ 2 + κ ^ 2)) r := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hslope : ∀ t : ℝ, t ≠ 0 →
          t⁻¹ • (Real.sqrt ((r + t) ^ 2 + κ ^ 2) - Real.sqrt (r ^ 2 + κ ^ 2)) =
            (2 * r + t) / (Real.sqrt ((r + t) ^ 2 + κ ^ 2) + Real.sqrt (r ^ 2 + κ ^ 2)) := by
        intro t ht
        have hden : Real.sqrt ((r + t) ^ 2 + κ ^ 2) + Real.sqrt (r ^ 2 + κ ^ 2) ≠ 0 :=
          ne_of_gt (by positivity)
        rw [smul_eq_mul, inv_mul_eq_div, div_eq_div_iff ht hden]
        have hsq1 := Real.sq_sqrt (by positivity : 0 ≤ (r + t) ^ 2 + κ ^ 2)
        have hsq2 := Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + κ ^ 2)
        have hsub : Real.sqrt ((r + t) ^ 2 + κ ^ 2) ^ 2 - Real.sqrt (r ^ 2 + κ ^ 2) ^ 2 =
            t * (2 * r + t) := by rw [hsq1, hsq2]; ring
        linear_combination hsub
      have hlim : Tendsto
          (fun t : ℝ ↦ (2 * r + t) / (Real.sqrt ((r + t) ^ 2 + κ ^ 2) + Real.sqrt (r ^ 2 + κ ^ 2)))
          (𝓝[≠] 0) (nhds (r / Real.sqrt (r ^ 2 + κ ^ 2))) := by
        have hc : Continuous (fun t : ℝ ↦
            (2 * r + t) / (Real.sqrt ((r + t) ^ 2 + κ ^ 2) + Real.sqrt (r ^ 2 + κ ^ 2))) :=
          Continuous.div (by fun_prop) (by fun_prop) (fun t ↦ ne_of_gt (by positivity))
        convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
        have hden : Real.sqrt (r ^ 2 + κ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        simp only [add_zero]; field_simp [hden]; ring
      exact hlim.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hslope t ht).symm)
    have h4 := ((Real.hasDerivAt_exp _).comp r ((h2.sub_const κ).const_mul (-b))).const_mul (-(b⁻¹))
    convert h4 using 1
    · ext y; dsimp only [F, Function.comp]
    · dsimp only [g]; field_simp [ne_of_gt hb, ne_of_gt (Real.sqrt_pos.mpr (by positivity))]
  have hF_tendsto : Tendsto F atTop (nhds 0) := by
    have hrt_top : Tendsto (fun r : ℝ ↦ Real.sqrt (r ^ 2 + κ ^ 2)) atTop atTop :=
      tendsto_atTop_mono (fun r : ℝ ↦ by
        dsimp only [id]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg κ]))
        (tendsto_id : Tendsto (fun r : ℝ ↦ r) atTop atTop)
    have harg_bot : Tendsto (fun r : ℝ ↦ -b * (Real.sqrt (r ^ 2 + κ ^ 2) - κ)) atTop atBot := by
      have h1 := (hrt_top.atTop_add (tendsto_const_nhds (x := -κ))).const_mul_atTop hb
      exact (tendsto_neg_atTop_atBot.comp h1).congr fun r ↦ by dsimp only [Function.comp]; ring
    simpa [F] using (Real.tendsto_exp_atBot.comp harg_bot).const_mul (-(b⁻¹))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hg_int hF_tendsto
  have hF0 : F 0 = -(b⁻¹) := by
    dsimp only [F]
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (le_of_lt hκ), sub_self, mul_zero,
      Real.exp_zero, mul_one]
  rw [hftc, hF0, sub_neg_eq_add, zero_add]

private lemma mul_cos_sq_add_mul_sin_sq (r θ : ℝ) :
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
  calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = r ^ 2 := mul_one _

private lemma planar_exp_sub_integral {b κ : ℝ} (hb : 0 < b) (hκ : 0 < κ) :
    Integrable
      (fun p : ℝ × ℝ ↦ Real.exp (-b * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2) - κ)) /
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2)) ∧
    (∫ p : ℝ × ℝ, Real.exp (-b * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2) - κ)) /
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2)) = 2 * Real.pi / b := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-b * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2) - κ)) /
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2)
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun p ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hg_nonneg : ∀ p : ℝ × ℝ, 0 ≤ g p := fun p ↦ by dsimp only [g]; positivity
  obtain ⟨hrad_int, hrad_val⟩ := radial_exp_sub_integral hb hκ
  let rad : ℝ → ℝ := fun r ↦
    (r / Real.sqrt (r ^ 2 + κ ^ 2)) * Real.exp (-b * (Real.sqrt (r ^ 2 + κ ^ 2) - κ))
  have hpol_eq : ∀ p : ℝ × ℝ, p.1 • g (polarCoord.symm p) = rad p.1 * (1 : ℝ) := fun p ↦ by
    simp only [g, rad, polarCoord_symm_apply, smul_eq_mul, mul_cos_sq_add_mul_sin_sq]; ring
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ rad p.1 * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hrad_int.mul_prod (integrableOn_const (by simp))
  have hpol_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (polarCoord.symm p))
      polarCoord.target :=
    hprod_int.congr_fun (fun p _ ↦ (hpol_eq p).symm) (measurableSet_Ioi.prod measurableSet_Ioo)
  have hg_int : Integrable g := by
    refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
    have hlin := lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p))
    have hlin_eq : (∫⁻ p : ℝ × ℝ, ‖g p‖ₑ) =
        ∫⁻ p in polarCoord.target, ‖p.1 • g (polarCoord.symm p)‖ₑ := by
      have h1 : (∫⁻ p : ℝ × ℝ, ‖g p‖ₑ) = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g p) :=
        lintegral_congr fun p ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg p)]
      rw [h1, ← hlin]
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hp1_nonneg : 0 ≤ p.1 := le_of_lt hp.1
      simp only [smul_eq_mul]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hp1_nonneg (hg_nonneg _)),
        ENNReal.ofReal_mul hp1_nonneg]
    dsimp only [HasFiniteIntegral]
    rw [hlin_eq]
    exact hpol_int.2
  refine ⟨hg_int, ?_⟩
  rw [← integral_comp_polarCoord_symm g]
  have hcongr : (∫ p in polarCoord.target, p.1 • g (polarCoord.symm p)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        rad p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 :=
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ hpol_eq p
  rw [hcongr, Measure.volume_eq_prod,
    setIntegral_prod_mul rad (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi),
    hrad_val, setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  simp only [smul_eq_mul, mul_one]; ring

private noncomputable def weylIntegrand2D (b c t : ℝ) (R : SpaceVec) (κ : ℝ) (p : ℝ × ℝ) : ℂ :=
  let k : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2)
  Complex.exp (I * ((k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
    (κ : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
    (p.1 : ℂ) * (R 0 : ℂ) - (p.2 : ℂ) * (R 1 : ℂ))) / (k : ℂ)

private lemma norm_weylIntegrand2D (b c t : ℝ) (R : SpaceVec) {κ : ℝ} (_hκ : 0 < κ) (p : ℝ × ℝ) :
    ‖weylIntegrand2D b c t R κ p‖ =
      Real.exp (-b * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2) - κ)) /
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2) := by
  dsimp only [weylIntegrand2D]
  set k : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk_pos]
  have hre : (I * ((k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
      (κ : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
      (p.1 : ℂ) * (R 0 : ℂ) - (p.2 : ℂ) * (R 1 : ℂ))).re = -b * (k - κ) := by
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  rw [hre]

private lemma integrable_weylIntegrand2D {b : ℝ} (hb : 0 < b) (c t : ℝ) (R : SpaceVec)
    {κ : ℝ} (hκ : 0 < κ) :
    Integrable (weylIntegrand2D b c t R κ) := by
  obtain ⟨hint, _⟩ := planar_exp_sub_integral hb hκ
  refine hint.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable (Continuous.div (by fun_prop) (by fun_prop) ?_)
    intro p; exact ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  · filter_upwards with p; rw [norm_weylIntegrand2D b c t R hκ p]

private lemma integrableOn_prod_weylIntegrand2D {fHat : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hfHat : IntegrableOn fHat (Ioi 0)) (c t : ℝ) (R : SpaceVec) :
    IntegrableOn
      (fun q : ℝ × (ℝ × ℝ) ↦ fHat q.1 * weylIntegrand2D b c t R q.1 q.2)
      ((Ioi (0 : ℝ)) ×ˢ univ) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  refine (integrable_prod_iff ?_).mpr ⟨?_, ?_⟩
  · refine (hfHat.aestronglyMeasurable.comp_fst).mul ?_
    have hcont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ weylIntegrand2D b c t R q.1 q.2)
        ((Ioi (0 : ℝ)) ×ˢ univ) := by
      intro q hq
      have hκ_pos : 0 < q.1 := hq.1
      dsimp only [weylIntegrand2D]
      refine ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      exact ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ) ▸
      hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
    exact (integrable_weylIntegrand2D hb c t R hκ).const_mul (fHat κ)
  · have hdom : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * (2 * Real.pi / b)) (Ioi 0) :=
      hfHat.norm.mul_const _
    refine hdom.mono' ?_ ?_
    · exact (hfHat.norm.mul_const (2 * Real.pi / b)).aestronglyMeasurable.congr
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
          obtain ⟨_, hval⟩ := planar_exp_sub_integral hb hκ
          simp only [norm_mul, integral_const_mul, norm_weylIntegrand2D b c t R hκ, hval])
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
      obtain ⟨_, hval⟩ := planar_exp_sub_integral hb hκ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [norm_mul, integral_const_mul, norm_weylIntegrand2D b c t R hκ, hval, le_refl]

/-! ### Equivalence of `\eqref{RNDW}`, `\eqref{Fourier}`, `\eqref{Fourier3D}`, `\eqref{uk}`,
and `\eqref{uF1}` (`main.tex` lines 281–320) -/

/-- **Equivalence of the quasi-spherical wave `\eqref{RNDW}` and the 2D+1D Cartesian Fourier
monochromatic superposition `\eqref{Fourier}` (`main.tex` lines 281–309)**:
for any waveform $f(\theta) = \int_0^\infty \hat{f}(\kappa) e^{i\kappa\theta}\, d\kappa$ with
$\hat{f} \in L^1(0, \infty)$ and $c > 0$, $\tau > 0$ ($b = c\tau$),
$$\frac{f(\theta(t, \mathbf{R}))}{S(t, \mathbf{R})}
  = -\frac{i}{2\pi} \int_0^\infty \hat{f}(k_z)\, dk_z \int_{-\infty}^\infty dk_x
    \int_{-\infty}^\infty dk_y\,
    \frac{e^{i[k(ct + ib) - k_z(z + ib) - k_x x - k_y y]}}{k}.$$ -/
theorem quasiSphericalWave_laplaceWaveform_eq_cartesianFourier2D {fHat : ℝ → ℂ} {c τ : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (hfHat : IntegrableOn fHat (Ioi 0)) (t : ℝ) (R : SpaceVec) :
    quasiSphericalWave (laplaceWaveform fHat) c τ t R =
      cartesianFourier2D fHat (c * τ) c t R := by
  have _hmeas : AEStronglyMeasurable
      (fun κ : ℝ ↦ fHat κ * Complex.exp (I * (κ : ℂ) * quasiSphericalPhase c τ t R))
      (volume.restrict (Ioi 0)) := hfHat.aestronglyMeasurable.mul (by fun_prop)
  rw [quasiSphericalWave_def, laplaceWaveform_def, cartesianFourier2D_eq, ← integral_div]
  have hmode : ∀ κ ∈ Ioi (0 : ℝ),
      (fHat κ * Complex.exp (I * (κ : ℂ) * quasiSphericalPhase c τ t R)) /
          quasiSphericalS c τ t R =
        (-(I / (2 * (Real.pi : ℂ)))) *
          (fHat κ * ∫ kx : ℝ, ∫ ky : ℝ, weylIntegrand2D (c * τ) c t R κ (kx, ky)) := by
    intro κ hκ
    have hweyl := quasiSphericalExponentialMode_eq_weyl2D hκ hc hτ t R
    dsimp only at hweyl
    calc (fHat κ * Complex.exp (I * (κ : ℂ) * quasiSphericalPhase c τ t R)) /
            quasiSphericalS c τ t R
        = fHat κ *
            (Complex.exp (I * (κ : ℂ) * quasiSphericalPhase c τ t R) /
              quasiSphericalS c τ t R) := by ring
      _ = fHat κ * (-(I / (2 * (Real.pi : ℂ))) *
            ∫ kx : ℝ, ∫ ky : ℝ, weylIntegrand2D (c * τ) c t R κ (kx, ky)) := by rw [← hweyl]; rfl
      _ = (-(I / (2 * (Real.pi : ℂ)))) *
            (fHat κ * ∫ kx : ℝ, ∫ ky : ℝ, weylIntegrand2D (c * τ) c t R κ (kx, ky)) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hmode, integral_const_mul]
  rfl

private noncomputable def spaceVecEquivProd : SpaceVec ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

private lemma spaceVecEquivProd_measurePreserving :
    MeasurePreserving spaceVecEquivProd volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
      ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)))

private lemma spaceVecEquivProd_symm_apply (kz kx ky : ℝ) :
    spaceVecEquivProd.symm (kz, (kx, ky)) = mkSpaceVec kx ky kz := by
  ext i; fin_cases i <;> rfl

/-- **Equivalence of the 3D Cartesian Fourier integral `\eqref{Fourier3D}` (with axial factor
$z + ib$) and the 2D+1D Cartesian Fourier integral `\eqref{Fourier}` (`main.tex` lines
304–320)**: since $H(k_z) = 0$ for $k_z \le 0$ and $H(k_z) = 1$ for $k_z > 0$,
$$-\frac{i}{2\pi} \iiint_{\mathbb{R}^3} H(k_z) \hat{f}(k_z)
    \frac{e^{i[k(ct + ib) - k_z(z + ib) - k_x x - k_y y]}}{k}\, d^3\mathbf{k}
  = -\frac{i}{2\pi} \int_0^\infty \hat{f}(k_z)\, dk_z \int_{-\infty}^\infty dk_x
    \int_{-\infty}^\infty dk_y\, \frac{\cdots}{k}.$$ -/
theorem cartesianFourier3D_eq_cartesianFourier2D {fHat : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hfHat : IntegrableOn fHat (Ioi 0)) (c t : ℝ) (R : SpaceVec) :
    cartesianFourier3D fHat b c t R = cartesianFourier2D fHat b c t R := by
  rw [cartesianFourier3D_eq, cartesianFourier2D_eq]
  congr 1
  rw [← spaceVecEquivProd_measurePreserving.symm.integral_comp']
  let G : ℝ × (ℝ × ℝ) → ℂ := fun q ↦
    (heaviside q.1 : ℂ) * fHat q.1 * weylIntegrand2D b c t R q.1 q.2
  have hcomp_eq : ∀ q : ℝ × (ℝ × ℝ),
      (heaviside (spaceVecEquivProd.symm q 2) : ℂ) * fHat (spaceVecEquivProd.symm q 2) *
        (Complex.exp (I * ((‖spaceVecEquivProd.symm q‖ : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
          (spaceVecEquivProd.symm q 2 : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
          (spaceVecEquivProd.symm q 0 : ℂ) * (R 0 : ℂ) -
          (spaceVecEquivProd.symm q 1 : ℂ) * (R 1 : ℂ))) /
          (‖spaceVecEquivProd.symm q‖ : ℂ)) = G q := by
    rintro ⟨kz, kx, ky⟩
    rw [spaceVecEquivProd_symm_apply]
    have hnorm : ‖mkSpaceVec kx ky kz‖ = Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [mkSpaceVec_zero, mkSpaceVec_one, mkSpaceVec_two, Real.norm_eq_abs, sq_abs]
    dsimp only [G, weylIntegrand2D]
    rw [mkSpaceVec_zero, mkSpaceVec_one, mkSpaceVec_two, hnorm]
  have hG_int : Integrable G := by
    have hpos_int : IntegrableOn G ((Ioi (0 : ℝ)) ×ˢ univ) := by
      refine (integrableOn_prod_weylIntegrand2D hb hfHat c t R).congr_fun ?_
        (measurableSet_Ioi.prod MeasurableSet.univ)
      rintro ⟨kz, kx, ky⟩ hq
      dsimp only [G]; rw [heaviside_of_pos hq.1, Complex.ofReal_one, one_mul]
    have hneg_zero : EqOn G 0 ((Ioi (0 : ℝ)) ×ˢ univ)ᶜ := by
      rintro ⟨kz, kx, ky⟩ hq
      have hle : kz ≤ 0 := by simpa [not_lt] using hq
      dsimp only [G, Pi.zero_apply]
      rw [heaviside_of_nonpos hle, Complex.ofReal_zero, zero_mul, zero_mul]
    rw [← integrableOn_univ, ← union_compl_self ((Ioi (0 : ℝ)) ×ˢ univ)]
    exact hpos_int.union (integrableOn_zero.congr_fun hneg_zero.symm
      (measurableSet_Ioi.prod MeasurableSet.univ).compl)
  have hG_prod : Integrable G (volume.prod volume) :=
    Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ) ▸ hG_int
  have hG_iter : Integrable (fun kz : ℝ ↦ ∫ p : ℝ × ℝ, G (kz, p)) volume := by
    simpa only [Measure.volume_eq_prod (α := ℝ) (β := ℝ)] using hG_prod.integral_prod_left
  have hstep : (∫ q : ℝ × ℝ × ℝ, G q) =
      (∫ kz in Ioi (0 : ℝ), ∫ p : ℝ × ℝ, G (kz, p)) +
        ∫ kz in (Ioi (0 : ℝ))ᶜ, ∫ p : ℝ × ℝ, G (kz, p) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ), integral_prod G hG_prod,
      ← integral_add_compl measurableSet_Ioi hG_iter]
  rw [integral_congr_ae (Eventually.of_forall hcomp_eq), hstep, add_comm]
  have hcompl_zero : (∫ kz in (Ioi (0 : ℝ))ᶜ, ∫ p : ℝ × ℝ, G (kz, p)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun kz hkz ↦ ?_
    have hle : kz ≤ 0 := not_lt.mp hkz
    have hinner0 : (fun p : ℝ × ℝ ↦ G (kz, p)) = fun _ ↦ 0 := by
      ext p; dsimp only [G]; rw [heaviside_of_nonpos hle, Complex.ofReal_zero, zero_mul, zero_mul]
    rw [hinner0, integral_zero]
  rw [hcompl_zero, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioi fun kz hkz ↦ ?_
  have hinner_eq : (fun p : ℝ × ℝ ↦ G (kz, p)) =
      fun p : ℝ × ℝ ↦ fHat kz * weylIntegrand2D b c t R kz p := by
    ext p; dsimp only [G]; rw [heaviside_of_pos hkz, Complex.ofReal_one, one_mul]
  rw [hinner_eq, integral_const_mul, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    integral_prod _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸
      integrable_weylIntegrand2D hb c t R hkz)]
  simp only [weylIntegrand2D]

private lemma polarCoord_symm_mem_Ioi_prod_Ioi {u : ℝ × ℝ} (hu : u ∈ polarCoord.target) :
    polarCoord.symm u ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ↔
      u ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hk_pos : 0 < u.1 := hu.1
  have hχ_mem : u.2 ∈ Ioo (-Real.pi) Real.pi := hu.2
  change 0 < u.1 * Real.cos u.2 ∧ 0 < u.1 * Real.sin u.2 ↔
    0 < u.1 ∧ 0 < u.2 ∧ u.2 < Real.pi / 2
  rw [mul_pos_iff_of_pos_left hk_pos, mul_pos_iff_of_pos_left hk_pos]
  refine ⟨fun ⟨hcos, hsin⟩ ↦ ⟨hk_pos, ?_, ?_⟩, fun ⟨_, hχ0, hχpi⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra hle; push Not at hle
    have hsin_le := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (le_of_lt hχ_mem.1)
    linarith
  · by_contra hge; push Not at hge
    have hcos_le := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos, hχ_mem.2])
    linarith
  · exact cos_pos_of_mem_Ioo_zero_pi_div_two ⟨hχ0, hχpi⟩
  · exact Real.sin_pos_of_mem_Ioo ⟨hχ0, by linarith [Real.pi_pos, hχpi]⟩

private lemma aestronglyMeasurable_comp_mul_cos {fHat : ℝ → ℂ}
    (hfHat : AEStronglyMeasurable fHat (volume.restrict (Ioi (0 : ℝ)))) :
    AEStronglyMeasurable (fun u : ℝ × ℝ ↦ fHat (u.1 * Real.cos u.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2)))) := by
  let g₀ : ℝ → ℂ := hfHat.mk fHat
  refine (hfHat.measurable_mk.comp
    (measurable_fst.mul (Real.measurable_cos.comp measurable_snd))).aestronglyMeasurable.congr ?_
  let N : Set ℝ := toMeasurable volume {x ∈ Ioi (0 : ℝ) | fHat x ≠ g₀ x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
  have hN_vol : volume N = 0 := by
    rw [measure_toMeasurable]
    have hae := hfHat.ae_eq_mk
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi, ae_iff] at hae
    convert hae using 2; ext x; simp only [not_imp]; rfl
  have hpre_meas : MeasurableSet {u : ℝ × ℝ | u.1 * Real.cos u.2 ∈ N} :=
    hN_meas.preimage (by fun_prop)
  have hpre_null :
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))))
        {u : ℝ × ℝ | u.1 * Real.cos u.2 ∈ N} = 0 := by
    rw [Measure.prod_apply_symm hpre_meas]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with χ hχ
    have hcos_pos : 0 < Real.cos χ := cos_pos_of_mem_Ioo_zero_pi_div_two hχ
    have hcos_ne : Real.cos χ ≠ 0 := ne_of_gt hcos_pos
    have hsub_set : ((fun k : ℝ ↦ (k, χ)) ⁻¹' {u : ℝ × ℝ | u.1 * Real.cos u.2 ∈ N}) =
        (fun y : ℝ ↦ y * (Real.cos χ)⁻¹) '' N := by
      ext k
      simp only [mem_preimage, mem_ofPred_eq, mem_image]
      refine ⟨fun hk ↦ ⟨k * Real.cos χ, hk, ?_⟩, ?_⟩
      · field_simp [hcos_ne]
      · rintro ⟨y, hy, rfl⟩
        have heq : y * (Real.cos χ)⁻¹ * Real.cos χ = y := by field_simp [hcos_ne]
        rwa [heq]
    rw [Measure.restrict_apply (hpre_meas.preimage (by fun_prop)), hsub_set]
    have himg_vol : volume ((fun y : ℝ ↦ y * (Real.cos χ)⁻¹) '' N) = 0 := by
      have hlin := lintegral_image_eq_lintegral_abs_deriv_mul hN_meas
        (fun y _ ↦ ((hasDerivAt_id y).mul_const (Real.cos χ)⁻¹).hasDerivWithinAt)
        (fun x _ y _ hxy ↦ mul_right_cancel₀ (inv_ne_zero hcos_ne) hxy)
        (fun _ ↦ (1 : ENNReal))
      simp only [id_eq] at hlin
      rw [setLIntegral_one] at hlin
      rw [hlin, setLIntegral_measure_zero N _ hN_vol]
    exact measure_mono_null inter_subset_left himg_vol
  have hnot_mem : ∀ᵐ u ∂((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2)))),
      u.1 * Real.cos u.2 ∉ N := by
    rw [ae_iff]; simpa only [not_not] using hpre_null
  have hmem_prod : ∀ᵐ u ∂((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2)))),
      u ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
  filter_upwards [hnot_mem, hmem_prod] with u hnot hu
  have hnot' : u.1 * Real.cos u.2 ∉ {x ∈ Ioi (0 : ℝ) | fHat x ≠ g₀ x} :=
    fun h ↦ hnot (subset_toMeasurable volume _ h)
  have hpos_prod : u.1 * Real.cos u.2 ∈ Ioi (0 : ℝ) :=
    mul_pos hu.1 (cos_pos_of_mem_Ioo_zero_pi_div_two hu.2)
  by_contra hne
  exact hnot' ⟨hpos_prod, fun h ↦ hne h.symm⟩

private noncomputable def monoSphericalKernel (b c t : ℝ) (R : SpaceVec) (φ kz ρ : ℝ) : ℂ :=
  let k : ℝ := Real.sqrt (kz ^ 2 + ρ ^ 2)
  (ρ : ℂ) *
    (Complex.exp (I * ((k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
      (kz : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
      (ρ : ℂ) * (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)))) / (k : ℂ))

private lemma continuousOn_monoSphericalKernel_prod (b c t : ℝ) (R : SpaceVec) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ monoSphericalKernel b c t R p.1 p.2.1 p.2.2)
      (univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ)) := by
  intro p hp
  have hq1 : 0 < p.2.1 := hp.2.1
  dsimp only [monoSphericalKernel]
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (by fun_prop)
    (ContinuousAt.div ?_ ?_ ?_))
  · fun_prop
  · fun_prop
  · exact ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

private lemma continuousOn_monoSphericalKernel_slice (b c t : ℝ) (R : SpaceVec) (φ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ monoSphericalKernel b c t R φ q.1 q.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  intro q hq
  have hq1 : 0 < q.1 := hq.1
  dsimp only [monoSphericalKernel]
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (by fun_prop)
    (ContinuousAt.div ?_ ?_ ?_))
  · fun_prop
  · fun_prop
  · exact ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

private lemma norm_monoSphericalIntegrand (fHat : ℝ → ℂ) (b c t : ℝ) (R : SpaceVec) (φ : ℝ)
    {q : ℝ × ℝ} (_hq1 : 0 < q.1) (hq2 : 0 < q.2) :
    ‖fHat q.1 * monoSphericalKernel b c t R φ q.1 q.2‖ =
      ‖fHat q.1‖ *
        ((q.2 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
          Real.exp (-b * (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - q.1))) := by
  dsimp only [monoSphericalKernel]
  set k : ℝ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  rw [norm_mul, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq2, abs_of_pos hk_pos]
  have hre : (I * ((k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
      (q.1 : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
      (q.2 : ℂ) * (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)))).re =
      -b * (k - q.1) := by
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  rw [hre]
  ring

private lemma integrableOn_monoSphericalSlice {fHat : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hfHat : IntegrableOn fHat (Ioi 0)) (c t : ℝ) (R : SpaceVec) (φ : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ ↦ fHat q.1 * monoSphericalKernel b c t R φ q.1 q.2)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (integrable_prod_iff ?_).mpr ⟨?_, ?_⟩
  · have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ fHat q.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hfHat.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ monoSphericalKernel b c t R φ q.1 q.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((continuousOn_monoSphericalKernel_slice b c t R φ).mono
        (prod_mono_right (subset_univ _))).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioi)
    exact h1.mul h2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with kz hkz
    obtain ⟨hrad_int, _⟩ := radial_exp_sub_integral hb hkz
    refine (hrad_int.const_mul ‖fHat kz‖).mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun ρ : ℝ ↦ fHat kz * monoSphericalKernel b c t R φ kz ρ) (Ioi 0) := fun ρ _ ↦
        ((continuousOn_monoSphericalKernel_slice b c t R φ (kz, ρ) ⟨hkz, trivial⟩).comp
          (continuous_const.prodMk continuous_id).continuousWithinAt
          (fun _ _ ↦ ⟨hkz, trivial⟩)).const_mul (fHat kz)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      rw [norm_monoSphericalIntegrand fHat b c t R φ (q := (kz, ρ)) hkz hρ]
      dsimp only; rw [add_comm (kz ^ 2) (ρ ^ 2)]
  · have hdom : IntegrableOn (fun kz : ℝ ↦ ‖fHat kz‖ * b⁻¹) (Ioi 0) :=
      hfHat.norm.mul_const b⁻¹
    have hslice_eq : ∀ kz ∈ Ioi (0 : ℝ),
        (∫ ρ in Ioi (0 : ℝ), ‖fHat kz * monoSphericalKernel b c t R φ kz ρ‖) =
          ‖fHat kz‖ * b⁻¹ := by
      intro kz hkz
      obtain ⟨_, hrad_val⟩ := radial_exp_sub_integral hb hkz
      have hcongr : (∫ ρ in Ioi (0 : ℝ), ‖fHat kz * monoSphericalKernel b c t R φ kz ρ‖) =
          ∫ ρ in Ioi (0 : ℝ), ‖fHat kz‖ *
            ((ρ / Real.sqrt (kz ^ 2 + ρ ^ 2)) *
              Real.exp (-b * (Real.sqrt (kz ^ 2 + ρ ^ 2) - kz))) :=
        setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦
          norm_monoSphericalIntegrand fHat b c t R φ (q := (kz, ρ)) hkz hρ
      rw [hcongr, integral_const_mul]
      simp_rw [add_comm (kz ^ 2)]
      rw [hrad_val]
    refine hdom.mono' ?_ ?_
    · exact hdom.aestronglyMeasurable.congr
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with kz hkz
          exact (hslice_eq kz hkz).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with kz hkz
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _),
        hslice_eq kz hkz]

/-- **Equivalence of the spherical monochromatic integral `\eqref{uk}` and the Cartesian
monochromatic integral `\eqref{Fourier}` (`main.tex` lines 292–309)**:
passing between spherical coordinates $(k, \chi, \phi)$ ($0 < \chi < \pi/2$, $k > 0$) and
Cartesian coordinates $(k_x, k_y, k_z) = (k\sin\chi\cos\phi, k\sin\chi\sin\phi, k\cos\chi)$,
$$-\frac{i}{2\pi} \int_{-\pi}^{\pi} d\phi \int_{0}^{\pi/2} \sin\chi\, d\chi
    \int_0^\infty \hat{f}(k\cos\chi) e^{ik[\cdots]} k\, dk
  = -\frac{i}{2\pi} \int_0^\infty \hat{f}(k_z)\, dk_z \int_{-\infty}^\infty dk_x
    \int_{-\infty}^\infty dk_y\, \frac{\cdots}{k}.$$ -/
theorem sphericalMonochromaticIntegral_eq_cartesianFourier2D {fHat : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hfHat : IntegrableOn fHat (Ioi 0)) (c t : ℝ) (R : SpaceVec) :
    sphericalMonochromaticIntegral fHat b c t R = cartesianFourier2D fHat b c t R := by
  rw [sphericalMonochromaticIntegral_eq, cartesianFourier2D_eq]
  congr 1
  let H : ℝ → ℝ × ℝ → ℂ := fun φ q ↦ fHat q.1 * monoSphericalKernel b c t R φ q.1 q.2
  have hH_norm : ∀ φ : ℝ, ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ‖H φ q‖ = ‖fHat q.1‖ *
        ((q.2 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
          Real.exp (-b * (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - q.1))) :=
    fun φ _ hq ↦ norm_monoSphericalIntegrand fHat b c t R φ hq.1 hq.2
  have hH_int_prod : IntegrableOn (fun p : ℝ × (ℝ × ℝ) ↦ H p.1 p.2)
      ((Ioo (-Real.pi) Real.pi) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine (integrable_prod_iff ?_).mpr ⟨?_, ?_⟩
    · have h1 : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) ↦ fHat p.2.1)
          ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod
            (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))) := by
        have hf_snd : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ fHat q.1)
            (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact hfHat.aestronglyMeasurable.comp_fst
        exact hf_snd.comp_snd
      have h2 : AEStronglyMeasurable
          (fun p : ℝ × (ℝ × ℝ) ↦ monoSphericalKernel b c t R p.1 p.2.1 p.2.2)
          ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod
            (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))) := by
        have hsub : (Ioo (-Real.pi) Real.pi) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ⊆
            (univ : Set ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ univ) := by
          rintro ⟨_, _, _⟩ ⟨_, h1, _⟩; exact ⟨trivial, h1, trivial⟩
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ((continuousOn_monoSphericalKernel_prod b c t R).mono hsub).aestronglyMeasurable
          (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioi))
      exact h1.mul h2
    · filter_upwards with φ
      exact integrableOn_monoSphericalSlice hb hfHat c t R φ
    · have hconst_int : IntegrableOn
          (fun _ : ℝ ↦ ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ‖H 0 q‖)
          (Ioo (-Real.pi) Real.pi) :=
        integrableOn_const (by simp)
      refine hconst_int.mono' ?_ ?_
      · exact hconst_int.aestronglyMeasurable.congr
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ _
            refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun q hq ↦ ?_
            rw [hH_norm 0 q hq, hH_norm φ q hq])
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ _
        have hnonneg : 0 ≤ ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ‖H φ q‖ :=
          setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi) fun _ _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnonneg]
        have hcongr : (∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ‖H φ q‖) =
            ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ‖H 0 q‖ :=
          setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun q hq ↦ by
            rw [hH_norm φ q hq, hH_norm 0 q hq]
        rw [hcongr]
  have hH_prod' : Integrable (Function.uncurry H)
      ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hH_int_prod
    exact hH_int_prod
  have hrhs_step1 :
      (∫ kz in Ioi (0 : ℝ), fHat kz * ∫ kx : ℝ, ∫ ky : ℝ,
        weylIntegrand2D b c t R kz (kx, ky)) =
      ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ∫ φ in Ioo (-Real.pi) Real.pi, H φ q := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ),
      setIntegral_prod (fun q : ℝ × ℝ ↦ ∫ φ in Ioo (-Real.pi) Real.pi, H φ q)
        (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ (hH_prod'.swap).integral_prod_left)]
    refine setIntegral_congr_fun measurableSet_Ioi fun kz hkz ↦ ?_
    rw [← integral_prod _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸
        integrable_weylIntegrand2D hb c t R hkz),
      ← Measure.volume_eq_prod (α := ℝ) (β := ℝ),
      ← integral_comp_polarCoord_symm (weylIntegrand2D b c t R kz)]
    have hint_pol : IntegrableOn (fun u : ℝ × ℝ ↦
        u.1 • weylIntegrand2D b c t R kz (polarCoord.symm u)) polarCoord.target := by
      obtain ⟨hrad_int, _⟩ := radial_exp_sub_integral hb hkz
      have hprod : IntegrableOn (fun u : ℝ × ℝ ↦
          ((u.1 / Real.sqrt (u.1 ^ 2 + kz ^ 2)) *
            Real.exp (-b * (Real.sqrt (u.1 ^ 2 + kz ^ 2) - kz))) * (1 : ℝ))
          (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hrad_int.mul_prod (integrableOn_const (by simp))
      refine hprod.mono' ?_ ?_
      · have hcont : ContinuousOn (fun u : ℝ × ℝ ↦
            u.1 • weylIntegrand2D b c t R kz (polarCoord.symm u))
            (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
          have hkz_pos : 0 < kz := hkz
          have hcont_all : Continuous (fun v : ℝ × ℝ ↦
              v.1 • weylIntegrand2D b c t R kz (polarCoord.symm v)) := by
            simp only [weylIntegrand2D, polarCoord_symm_apply]
            refine Continuous.smul continuous_fst
              (Continuous.div (by fun_prop) (by fun_prop) fun v ↦
                ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
          exact hcont_all.continuousOn
        exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)
      · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with u hu
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu.1,
          norm_weylIntegrand2D b c t R hkz (polarCoord.symm u)]
        simp only [polarCoord_symm_apply, mul_cos_sq_add_mul_sin_sq]; ring_nf; exact le_rfl
    have hlhs_iter : (∫ u in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        u.1 • weylIntegrand2D b c t R kz (polarCoord.symm u)) =
        ∫ ρ in Ioi (0 : ℝ), ∫ φ in Ioo (-Real.pi) Real.pi,
          ρ • weylIntegrand2D b c t R kz (polarCoord.symm (ρ, φ)) := by
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
      exact setIntegral_prod _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_pol)
    change fHat kz * ∫ u in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      u.1 • weylIntegrand2D b c t R kz (polarCoord.symm u) =
      ∫ ρ in Ioi (0 : ℝ), ∫ φ in Ioo (-Real.pi) Real.pi, H φ (kz, ρ)
    rw [hlhs_iter, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    have hadd_comm : ρ ^ 2 + kz ^ 2 = kz ^ 2 + ρ ^ 2 := add_comm _ _
    simp only [H, monoSphericalKernel, weylIntegrand2D, polarCoord_symm_apply,
      mul_cos_sq_add_mul_sin_sq, hadd_comm, Complex.real_smul]
    push_cast; congr 4; ring
  change _ = ∫ kz in Ioi (0 : ℝ), fHat kz * ∫ kx : ℝ, ∫ ky : ℝ,
    weylIntegrand2D b c t R kz (kx, ky)
  rw [hrhs_step1, (integral_integral_swap hH_prod').symm]
  have hφ_int : ∀ φ ∈ Ioo (-Real.pi) Real.pi,
      (∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), H φ q) =
      ∫ χ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin χ : ℂ) *
          ∫ k in Ioi (0 : ℝ),
            fHat (k * Real.cos χ) *
              Complex.exp (I * (k : ℂ) * uF1PhaseNum b c t R χ φ) * (k : ℂ) := by
    intro φ _
    let H_ext : ℝ × ℝ → ℂ := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (H φ)
    have hind : (∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), H φ q) = ∫ q : ℝ × ℝ, H_ext q :=
      (integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)).symm
    rw [hind, ← integral_comp_polarCoord_symm H_ext]
    have hpol_congr : (∫ u in polarCoord.target, u.1 • H_ext (polarCoord.symm u)) =
        ∫ u in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2),
          u.1 • H φ (polarCoord.symm u) := by
      have hset : Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) ⊆ polarCoord.target := by
        rintro ⟨k, χ⟩ ⟨hk, hχ1, hχ2⟩
        exact ⟨hk, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcongr_tgt : (∫ u in polarCoord.target, u.1 • H_ext (polarCoord.symm u)) =
          ∫ u in polarCoord.target,
            (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)).indicator
              (fun u : ℝ × ℝ ↦ u.1 • H φ (polarCoord.symm u)) u := by
        refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun u hu ↦ ?_
        dsimp only [H_ext]
        by_cases hmem : polarCoord.symm u ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
        · have hmem' : u ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) :=
            (polarCoord_symm_mem_Ioi_prod_Ioi hu).mp hmem
          rw [indicator_of_mem hmem, indicator_of_mem hmem']
        · have hmem' : u ∉ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) :=
            fun h ↦ hmem ((polarCoord_symm_mem_Ioi_prod_Ioi hu).mpr h)
          rw [indicator_of_notMem hmem, indicator_of_notMem hmem', smul_zero]
      rw [hcongr_tgt, setIntegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        inter_eq_right.mpr hset]
    rw [hpol_congr, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      integral_Ioc_eq_integral_Ioo]
    have hHφ_on : IntegrableOn (H φ) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      integrableOn_monoSphericalSlice hb hfHat c t R φ
    have hH_ext_int : Integrable H_ext := by
      refine (integrableOn_iff_integrable_of_support_subset support_indicator_subset).mp
        ((integrableOn_indicator_iff
          (measurableSet_Ioi.prod measurableSet_Ioi).nullMeasurableSet).mpr ?_)
      rwa [inter_self]
    have hsub_int : IntegrableOn (fun u : ℝ × ℝ ↦ u.1 • H φ (polarCoord.symm u))
        (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have h1 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ (u.1 : ℂ))
            ((volume.restrict (Ioi (0 : ℝ))).prod
              (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2)))) :=
          (Complex.continuous_ofReal.comp continuous_fst).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ fHat (u.1 * Real.cos u.2))
            ((volume.restrict (Ioi (0 : ℝ))).prod
              (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2)))) :=
          aestronglyMeasurable_comp_mul_cos hfHat.aestronglyMeasurable
        have h3 : AEStronglyMeasurable
            (fun u : ℝ × ℝ ↦
              monoSphericalKernel b c t R φ (u.1 * Real.cos u.2) (u.1 * Real.sin u.2))
            ((volume.restrict (Ioi (0 : ℝ))).prod
              (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2)))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          have hmap_cont : ContinuousOn
              (fun u : ℝ × ℝ ↦ (u.1 * Real.cos u.2, u.1 * Real.sin u.2))
              (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)) :=
            Continuous.continuousOn (by fun_prop)
          exact ((continuousOn_monoSphericalKernel_slice b c t R φ).comp hmap_cont
            (fun v hv ↦ ⟨mul_pos hv.1 (cos_pos_of_mem_Ioo_zero_pi_div_two hv.2), trivial⟩)
            ).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)
        have heq : (fun u : ℝ × ℝ ↦ u.1 • H φ (polarCoord.symm u)) =
            fun u : ℝ × ℝ ↦ (u.1 : ℂ) * (fHat (u.1 * Real.cos u.2) *
              monoSphericalKernel b c t R φ (u.1 * Real.cos u.2) (u.1 * Real.sin u.2)) := by
          ext u; simp only [H, polarCoord_symm_apply, Complex.real_smul]
        rw [heq]; exact h1.mul (h2.mul h3)
      · have hlin := lintegral_comp_polarCoord_symm (fun q : ℝ × ℝ ↦ ‖H_ext q‖ₑ)
        have hset : Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) ⊆ polarCoord.target := by
          rintro ⟨k, χ⟩ ⟨hk, hχ1, hχ2⟩
          exact ⟨hk, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        calc (∫⁻ u in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2),
                ‖u.1 • H φ (polarCoord.symm u)‖ₑ)
            = ∫⁻ u in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2),
                ENNReal.ofReal u.1 • ‖H_ext (polarCoord.symm u)‖ₑ := by
              refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
                fun u hu ↦ ?_
              have hmem : polarCoord.symm u ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
                (polarCoord_symm_mem_Ioi_prod_Ioi (hset hu)).mpr hu
              dsimp only [H_ext]
              rw [indicator_of_mem hmem, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hu.1,
                smul_eq_mul]
          _ ≤ ∫⁻ u in polarCoord.target, ENNReal.ofReal u.1 • ‖H_ext (polarCoord.symm u)‖ₑ :=
              lintegral_mono_set hset
          _ = ∫⁻ q : ℝ × ℝ, ‖H_ext q‖ₑ := hlin
          _ < ⊤ := hH_ext_int.2
    have hsub_prod : Integrable (fun u : ℝ × ℝ ↦ u.1 • H φ (polarCoord.symm u))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2)))) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hsub_int
      exact hsub_int
    rw [IntegrableOn, Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict] at *
    rw [integral_prod_symm _ hsub_prod]
    refine setIntegral_congr_fun measurableSet_Ioo fun χ hχ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk_pos : 0 < k := hk
    have hsqrt_k : Real.sqrt ((k * Real.cos χ) ^ 2 + (k * Real.sin χ) ^ 2) = k := by
      rw [mul_cos_sq_add_mul_sin_sq, Real.sqrt_sq (le_of_lt hk_pos)]
    have hk_ne : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hk_pos)
    simp only [H, monoSphericalKernel, uF1PhaseNum, polarCoord_symm_apply, hsqrt_k,
      Complex.real_smul]
    have hphase : I * ((k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
        (k : ℂ) * (Real.cos χ : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
        (k : ℂ) * (Real.sin χ : ℂ) * (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ))) =
        I * (k : ℂ) * ((((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
          (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) * (Real.cos χ : ℂ) -
          (((R 0 * Real.cos φ + R 1 * Real.sin φ : ℝ) : ℂ)) * (Real.sin χ : ℂ)) := by ring
    push_cast at hphase ⊢; rw [hphase]; field_simp [hk_ne]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ (hφ_int φ hφ).symm

/-- **Equivalence of the non-stationary plane-wave integral `\eqref{uF1}` and the spherical
monochromatic integral `\eqref{uk}` (`main.tex` lines 287–297)**:
substituting $f'(\theta) = i \int_0^\infty \hat{f}(\kappa) e^{i\kappa\theta} \kappa\, d\kappa$
into `\eqref{uF1}` and changing variables $\kappa = k\cos\chi$ ($0 < \chi < \pi/2$),
$$-\frac{1}{2\pi} \int_{-\pi}^{\pi} d\phi \int_{0}^{\pi/2} \frac{\sin\chi}{\cos^2\chi}
    f'\!\left(\frac{\cdots}{\cos\chi}\right) d\chi
  = -\frac{i}{2\pi} \int_{-\pi}^{\pi} d\phi \int_{0}^{\pi/2} \sin\chi\, d\chi
    \int_0^\infty \hat{f}(k\cos\chi) e^{ik[\cdots]} k\, dk.$$ -/
theorem nonstationaryPlaneWaveIntegral_laplaceWaveform_eq_sphericalMonochromatic
    {fHat : ℝ → ℂ} {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hfHat_exp : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * Real.exp (δ * κ)) (Ioi 0))
    (c t : ℝ) (R : SpaceVec) :
    nonstationaryPlaneWaveIntegral (laplaceWaveform fHat) b c t R =
      sphericalMonochromaticIntegral fHat b c t R := by
  rw [nonstationaryPlaneWaveIntegral_eq, sphericalMonochromaticIntegral_eq]
  have hinner : ∀ φ : ℝ,
      (∫ χ in (0 : ℝ)..(Real.pi / 2),
        ((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
          deriv (laplaceWaveform fHat) (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ))) =
      I * ∫ χ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin χ : ℂ) *
          ∫ k in Ioi (0 : ℝ),
            fHat (k * Real.cos χ) *
              Complex.exp (I * (k : ℂ) * uF1PhaseNum b c t R χ φ) * (k : ℂ) := by
    intro φ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict
      (ae_mem_Ioo_of_uIoc (by positivity : (0 : ℝ) ≤ Real.pi / 2))] with χ hχ_mem hmem
    have hχ : χ ∈ Ioo (0 : ℝ) (Real.pi / 2) := hχ_mem hmem
    have hcos_pos : 0 < Real.cos χ := cos_pos_of_mem_Ioo_zero_pi_div_two hχ
    have hcos_ne : (Real.cos χ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hcos_pos)
    set θ₀ : ℂ := uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ)
    have hθ₀_im : -δ < θ₀.im := by
      have hnonneg : 0 ≤ θ₀.im := uF1Phase_im_nonneg hb c t R hcos_pos φ; linarith
    rw [(hasDerivAt_laplaceWaveform hδ hfHat_exp hθ₀_im).deriv]
    let φ_k : ℝ → ℝ := fun k ↦ k * Real.cos χ
    have h_img : φ_k '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext κ; simp only [mem_image, mem_Ioi, φ_k]
      refine ⟨fun ⟨k, hk, h⟩ ↦ h ▸ mul_pos hk hcos_pos, fun hκ ↦ ?_⟩
      refine ⟨κ * (Real.cos χ)⁻¹, mul_pos hκ (inv_pos.mpr hcos_pos), ?_⟩
      field_simp [ne_of_gt hcos_pos]
    have hderiv : ∀ k ∈ Ioi (0 : ℝ), HasDerivWithinAt φ_k (Real.cos χ) (Ioi 0) k := fun k _ ↦
      (((hasDerivAt_id k).mul_const (Real.cos χ)).hasDerivWithinAt).congr_deriv (one_mul _)
    have hinj : InjOn φ_k (Ioi (0 : ℝ)) := fun x _ y _ hxy ↦
      mul_right_cancel₀ (ne_of_gt hcos_pos) hxy
    have hsub_int :
        (∫ κ in Ioi (0 : ℝ), fHat κ * Complex.exp (I * (κ : ℂ) * θ₀) * (κ : ℂ)) =
          ((Real.cos χ : ℂ) ^ 2) *
            ∫ k in Ioi (0 : ℝ),
              fHat (k * Real.cos χ) *
                Complex.exp (I * (k : ℂ) * uF1PhaseNum b c t R χ φ) * (k : ℂ) := by
      rw [← h_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
        h_img, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      rw [abs_of_pos hcos_pos, Complex.real_smul]
      dsimp only [φ_k, θ₀]
      simp only [Complex.ofReal_mul]
      have harg : I * ((k : ℂ) * (Real.cos χ : ℂ)) *
          (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ)) =
          I * (k : ℂ) * uF1PhaseNum b c t R χ φ := by field_simp [hcos_ne]
      rw [harg]; ring
    rw [hsub_int]; field_simp [hcos_ne]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    have hexp : I * (k : ℂ) * uF1PhaseNum b c t R χ φ = I * uF1PhaseNum b c t R χ φ * (k : ℂ) := by
      ring
    rw [mul_comm k (Real.cos χ), hexp]
  have hout :
      (∫ φ in (-Real.pi)..Real.pi,
        ∫ χ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
            deriv (laplaceWaveform fHat) (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ))) =
      I * ∫ φ in (-Real.pi)..Real.pi,
        ∫ χ in (0 : ℝ)..(Real.pi / 2),
          (Real.sin χ : ℂ) *
            ∫ k in Ioi (0 : ℝ),
              fHat (k * Real.cos χ) *
                Complex.exp (I * (k : ℂ) * uF1PhaseNum b c t R χ φ) * (k : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ hinner φ
  change -((2 * (Real.pi : ℂ))⁻¹) *
      (∫ φ in (-Real.pi)..Real.pi,
        ∫ χ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sin χ : ℂ) / (Real.cos χ : ℂ) ^ 2) *
            deriv (laplaceWaveform fHat) (uF1PhaseNum b c t R χ φ / (Real.cos χ : ℂ))) =
    -(I / (2 * (Real.pi : ℂ))) *
      (∫ φ in (-Real.pi)..Real.pi,
        ∫ χ in (0 : ℝ)..(Real.pi / 2),
          (Real.sin χ : ℂ) *
            ∫ k in Ioi (0 : ℝ),
              fHat (k * Real.cos χ) *
                Complex.exp (I * (k : ℂ) * uF1PhaseNum b c t R χ φ) * (k : ℂ))
  rw [hout]; ring

/-! ### Source Erratum in `\eqref{Fourier3D}` (`main.tex` line 318) -/

/-- The printed 3D Cartesian Fourier expression in `main.tex` line 318 (`\eqref{Fourier3D}`),
which erroneously writes $k_z(z + i\zeta)$ instead of $k_z(z + ib)$ in the exponent. -/
noncomputable def cartesianFourier3DPrinted (fHat : ℝ → ℂ) (b ζ c t : ℝ) (R : SpaceVec) : ℂ :=
  -(I / (2 * (Real.pi : ℂ))) *
    ∫ kVec : SpaceVec,
      (heaviside (kVec 2) : ℂ) * fHat (kVec 2) *
        (Complex.exp (I * ((‖kVec‖ : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
          (kVec 2 : ℂ) * (((R 2 : ℝ) : ℂ) + I * (ζ : ℂ)) -
          (kVec 0 : ℂ) * (R 0 : ℂ) - (kVec 1 : ℂ) * (R 1 : ℂ))) / (‖kVec‖ : ℂ))

lemma cartesianFourier3DPrinted_def (fHat : ℝ → ℂ) (b ζ c t : ℝ) (R : SpaceVec) :
    cartesianFourier3DPrinted fHat b ζ c t R =
      -(I / (2 * (Real.pi : ℂ))) *
        ∫ kVec : SpaceVec,
          (heaviside (kVec 2) : ℂ) * fHat (kVec 2) *
            (Complex.exp (I * ((‖kVec‖ : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
              (kVec 2 : ℂ) * (((R 2 : ℝ) : ℂ) + I * (ζ : ℂ)) -
              (kVec 0 : ℂ) * (R 0 : ℂ) - (kVec 1 : ℂ) * (R 1 : ℂ))) / (‖kVec‖ : ℂ)) := rfl

private lemma integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-a * x)) = a⁻¹ := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0
  let F : ℝ → ℝ := fun x ↦ -(a⁻¹) * Real.exp (-a * x)
  have hF_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -a * y) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    have h2 : HasDerivAt F (-(a⁻¹) * (Real.exp (-a * x) * (-a))) x :=
      ((Real.hasDerivAt_exp _).comp x h1).const_mul (-(a⁻¹))
    convert h2 using 1; field_simp [ne_of_gt ha]
  have hF_tendsto : Tendsto F atTop (nhds 0) := by
    have h1 := (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop).const_mul_atTop ha
    have h2 : Tendsto (fun x : ℝ ↦ -a * x) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp h1).congr fun x ↦ by dsimp only [Function.comp, id]; ring
    simpa [F] using (Real.tendsto_exp_atBot.comp h2).const_mul (-(a⁻¹))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint hF_tendsto
  have hF0 : F 0 = -(a⁻¹) := by simp [F]
  rw [hftc, hF0, sub_neg_eq_add, zero_add]

private lemma counterexampleKernel_integrable_and_integral :
    Integrable (fun q : ℝ × (ℝ × ℝ) ↦
      heaviside q.1 * Real.exp (-q.1) *
        (Real.exp (-Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2 + q.1 ^ 2)) /
          Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2 + q.1 ^ 2))) ∧
    (∫ q : ℝ × (ℝ × ℝ),
      heaviside q.1 * Real.exp (-q.1) *
        (Real.exp (-Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2 + q.1 ^ 2)) /
          Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2 + q.1 ^ 2))) = Real.pi := by
  let gr : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    heaviside q.1 * Real.exp (-q.1) *
      (Real.exp (-Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2 + q.1 ^ 2)) /
        Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2 + q.1 ^ 2))
  have hslice_pos : ∀ {kz : ℝ} (_hkz : 0 < kz),
      (fun p : ℝ × ℝ ↦ gr (kz, p)) = fun p : ℝ × ℝ ↦
        Real.exp (-2 * kz) *
          (Real.exp (-1 * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + kz ^ 2) - kz)) /
            Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + kz ^ 2)) := by
    intro kz hkz; ext p; dsimp only [gr]
    rw [heaviside_of_pos hkz, one_mul]
    have hexp : Real.exp (-kz) * Real.exp (-Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + kz ^ 2)) =
        Real.exp (-2 * kz) *
          Real.exp (-1 * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + kz ^ 2) - kz)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← mul_div_assoc, hexp, mul_div_assoc]
  have hslice_int : ∀ {kz : ℝ} (hkz : 0 < kz),
      (∫ p : ℝ × ℝ, ‖gr (kz, p)‖) = (2 * Real.pi) * Real.exp (-2 * kz) := by
    intro kz hkz
    obtain ⟨_, hval_pl⟩ := planar_exp_sub_integral zero_lt_one hkz
    have hnorm : (fun p : ℝ × ℝ ↦ ‖gr (kz, p)‖) = fun p : ℝ × ℝ ↦ gr (kz, p) := by
      ext p; dsimp only [gr]
      rw [heaviside_of_pos hkz, one_mul]
      exact Real.norm_of_nonneg (by positivity)
    rw [hnorm, hslice_pos hkz, integral_const_mul, hval_pl]; ring
  have hpos_int : IntegrableOn gr ((Ioi (0 : ℝ)) ×ˢ univ) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    refine (integrable_prod_iff ?_).mpr ⟨?_, ?_⟩
    · have hcont : ContinuousOn gr ((Ioi (0 : ℝ)) ×ˢ univ) := by
        intro q hq
        have hkz : 0 < q.1 := hq.1
        have heq_on : EqOn gr (fun x : ℝ × (ℝ × ℝ) ↦ Real.exp (-x.1) *
            (Real.exp (-Real.sqrt (x.2.1 ^ 2 + x.2.2 ^ 2 + x.1 ^ 2)) /
              Real.sqrt (x.2.1 ^ 2 + x.2.2 ^ 2 + x.1 ^ 2))) ((Ioi (0 : ℝ)) ×ˢ univ) := by
          intro x hx; dsimp only [gr]; rw [heaviside_of_pos hx.1, one_mul]
        refine (ContinuousAt.continuousWithinAt ?_).congr heq_on (heq_on hq)
        refine ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
        exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      rw [Measure.restrict_prod_eq_prod_univ]
      exact Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ) ▸
        hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with kz hkz
      obtain ⟨hint_pl, _⟩ := planar_exp_sub_integral zero_lt_one hkz
      rw [hslice_pos hkz]; exact hint_pl.const_mul _
    · have hdom : IntegrableOn (fun kz : ℝ ↦ (2 * Real.pi) * Real.exp (-2 * kz)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul (2 * Real.pi)
      refine hdom.mono' ?_ ?_
      · exact hdom.aestronglyMeasurable.congr
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with kz hkz
            exact (hslice_int hkz).symm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with kz hkz
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hslice_int hkz]
  have hneg_zero : EqOn gr 0 ((Ioi (0 : ℝ)) ×ˢ univ)ᶜ := by
    rintro ⟨kz, kx, ky⟩ hq
    have hle : kz ≤ 0 := by simpa [not_lt] using hq
    dsimp only [gr, Pi.zero_apply]; rw [heaviside_of_nonpos hle, zero_mul, zero_mul]
  have hgr_int : Integrable gr := by
    rw [← integrableOn_univ, ← union_compl_self ((Ioi (0 : ℝ)) ×ˢ univ)]
    exact hpos_int.union (integrableOn_zero.congr_fun hneg_zero.symm
      (measurableSet_Ioi.prod MeasurableSet.univ).compl)
  refine ⟨hgr_int, ?_⟩
  have hgr_prod : Integrable gr (volume.prod volume) :=
    Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ) ▸ hgr_int
  have hgr_iter : Integrable (fun kz : ℝ ↦ ∫ p : ℝ × ℝ, gr (kz, p)) volume := by
    simpa only [Measure.volume_eq_prod (α := ℝ) (β := ℝ)] using hgr_prod.integral_prod_left
  have hstep : (∫ q : ℝ × ℝ × ℝ, gr q) =
      (∫ kz in Ioi (0 : ℝ), ∫ p : ℝ × ℝ, gr (kz, p)) +
        ∫ kz in (Ioi (0 : ℝ))ᶜ, ∫ p : ℝ × ℝ, gr (kz, p) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ), integral_prod _ hgr_prod,
      ← integral_add_compl measurableSet_Ioi hgr_iter]
  rw [hstep, add_comm]
  have hcompl_zero : (∫ kz in (Ioi (0 : ℝ))ᶜ, ∫ p : ℝ × ℝ, gr (kz, p)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun kz hkz ↦ ?_
    have hle : kz ≤ 0 := not_lt.mp hkz
    have hinner0 : (fun p : ℝ × ℝ ↦ gr (kz, p)) = fun _ ↦ 0 := by
      ext p; dsimp only [gr]; rw [heaviside_of_nonpos hle, zero_mul, zero_mul]
    rw [hinner0, integral_zero]
  have hpos_val : (∫ kz in Ioi (0 : ℝ), ∫ p : ℝ × ℝ, gr (kz, p)) = Real.pi := by
    have hcongr : (∫ kz in Ioi (0 : ℝ), ∫ p : ℝ × ℝ, gr (kz, p)) =
        ∫ kz in Ioi (0 : ℝ), (2 * Real.pi) * Real.exp (-2 * kz) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun kz hkz ↦ ?_
      obtain ⟨_, hval_pl⟩ := planar_exp_sub_integral zero_lt_one hkz
      rw [hslice_pos hkz, integral_const_mul, hval_pl]; ring
    rw [hcongr, integral_const_mul, integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 2)]; ring
  rw [hcompl_zero, zero_add, hpos_val]

/-- **Counterexample to the printed `\eqref{Fourier3D}` (`main.tex` line 318)**:
for $\hat{f}(\kappa) = e^{-\kappa}$
($f(\theta) = \int_0^\infty e^{-\kappa + i\kappa\theta}\, d\kappa$, where $f(0) = 1$),
$c = 1$, $\tau = 1$ ($b = c\tau = 1$), $\zeta = 0$, $t = 0$, and $\mathbf{R} = \mathbf{0}$,
the quasi-spherical wave evaluates to $f(0) / S(0, \mathbf{0}) = 1/i = -i$,
whereas the printed `\eqref{Fourier3D}` with $z + i\zeta = 0$ evaluates to $-i/2 \ne -i$. -/
theorem cartesianFourier3DPrinted_counterexample :
    let fHat : ℝ → ℂ := fun κ : ℝ ↦ ((Real.exp (-κ) : ℝ) : ℂ);
    cartesianFourier3DPrinted fHat 1 0 1 0 0 ≠
      quasiSphericalWave (laplaceWaveform fHat) 1 1 0 0 := by
  dsimp only
  let fHat : ℝ → ℂ := fun κ : ℝ ↦ ((Real.exp (-κ) : ℝ) : ℂ)
  have h_qsw : quasiSphericalWave (laplaceWaveform fHat) 1 1 0 0 = -I := by
    rw [quasiSphericalWave_def, laplaceWaveform_def]
    have hrad : quasiSphericalRadicand 1 1 0 (0 : SpaceVec) = 1 := by
      rw [quasiSphericalRadicand_def, complexTime_def]
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, ofReal_zero, ofReal_one, one_mul, zero_add, zero_sub]
      ring_nf; rw [I_sq]; ring
    have hS : quasiSphericalS 1 1 0 (0 : SpaceVec) = I := by
      rw [quasiSphericalS_def, hrad, Complex.sqrt_one, mul_one]
    have hθ : quasiSphericalPhase 1 1 0 (0 : SpaceVec) = 0 := by
      rw [quasiSphericalPhase_def, hS]
      simp only [PiLp.zero_apply, ofReal_zero, sub_zero, mul_one, ofReal_one, sub_self]
    rw [hS, hθ]
    have hlap : (∫ κ in Ioi (0 : ℝ), fHat κ * Complex.exp (I * (κ : ℂ) * 0)) = 1 := by
      have hcongr : (∫ κ in Ioi (0 : ℝ), fHat κ * Complex.exp (I * (κ : ℂ) * 0)) =
          ∫ κ in Ioi (0 : ℝ), ((Real.exp (-1 * κ) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun κ _ ↦ ?_
        dsimp only [fHat]; rw [mul_zero, Complex.exp_zero, mul_one, neg_one_mul]
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0)
      dsimp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcongr, hcomm, integral_Ioi_exp_neg_mul zero_lt_one, inv_one, Complex.ofReal_one]
    rw [hlap]; field_simp [I_ne_zero]; rw [I_sq]; ring
  have h_printed : cartesianFourier3DPrinted fHat 1 0 1 0 0 = -(I / 2) := by
    rw [cartesianFourier3DPrinted_def, ← spaceVecEquivProd_measurePreserving.symm.integral_comp']
    obtain ⟨hG_real_int, hG_real_val⟩ := counterexampleKernel_integrable_and_integral
    let G : ℝ × (ℝ × ℝ) → ℂ := fun q ↦
      ((heaviside q.1 * Real.exp (-q.1) *
        (Real.exp (-Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2 + q.1 ^ 2)) /
          Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2 + q.1 ^ 2)) : ℝ) : ℂ)
    have hcomp_eq : ∀ q : ℝ × (ℝ × ℝ),
        (heaviside (spaceVecEquivProd.symm q 2) : ℂ) * fHat (spaceVecEquivProd.symm q 2) *
          (Complex.exp (I * ((‖spaceVecEquivProd.symm q‖ : ℂ) *
            (((1 * 0 : ℝ) : ℂ) + I * ((1 : ℝ) : ℂ)) -
            (spaceVecEquivProd.symm q 2 : ℂ) * ((((0 : SpaceVec) 2 : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ)) -
            (spaceVecEquivProd.symm q 0 : ℂ) * ((0 : SpaceVec) 0 : ℂ) -
            (spaceVecEquivProd.symm q 1 : ℂ) * ((0 : SpaceVec) 1 : ℂ))) /
            (‖spaceVecEquivProd.symm q‖ : ℂ)) = G q := by
      rintro ⟨kz, kx, ky⟩
      rw [spaceVecEquivProd_symm_apply]
      have hnorm : ‖mkSpaceVec kx ky kz‖ = Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [mkSpaceVec_zero, mkSpaceVec_one, mkSpaceVec_two, Real.norm_eq_abs, sq_abs]
      dsimp only [G, fHat]
      rw [mkSpaceVec_zero, mkSpaceVec_one, mkSpaceVec_two, hnorm]
      simp only [PiLp.zero_apply, ofReal_zero, ofReal_one, add_zero, sub_zero, mul_zero,
        zero_add, mul_one]
      have hexp_eq : Complex.exp (I * (((Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) : ℝ) : ℂ) * I)) =
          ((Real.exp (-Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        calc I * (((Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) : ℝ) : ℂ) * I)
            = I ^ 2 * ((Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) : ℝ) : ℂ) := by ring
          _ = -1 * ((Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) : ℝ) : ℂ) := by rw [I_sq]
          _ = ((-Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hexp_eq]; push_cast; ring
    have hcomm := Complex.ofRealCLM.integral_comp_comm hG_real_int
    dsimp only [Complex.ofRealCLM_apply] at hcomm
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    rw [integral_congr_ae (Eventually.of_forall hcomp_eq), hcomm, hG_real_val]
    field_simp [hpi_ne]
  rw [h_qsw, h_printed]
  intro h_eq
  have him := congrArg Complex.im h_eq
  norm_num at him

end Papers.arxiv_2403_09694
