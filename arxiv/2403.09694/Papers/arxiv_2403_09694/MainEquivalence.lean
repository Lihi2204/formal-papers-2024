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

public import Papers.arxiv_2403_09694.FourierBesselDecomp
public import Papers.arxiv_2403_09694.MonochromaticDecomp

/-!
# Unified Equivalence of Unidirectional Quasi-Spherical Wave Representations

This module combines the results of `QuasiSphericalWave`, `Asymptotics`, `PlaneWaveDecomp`,
`WeylPlaneWaveDecomp`, `MonochromaticDecomp`, and `FourierBesselDecomp` to state and prove the
central equivalence theorem of Plachenov and Kiselev (`arXiv:2403.09694v1`, Abstract and
Conclusions):

For every exponentially decaying causal spectrum $\hat{f}$ on $(0, \infty)$ with Laplace-transform
waveform $f(\theta) = \int_0^\infty \hat{f}(\kappa) e^{i\kappa\theta}\, d\kappa$, the following
seven representations of the unidirectional pulse coincide identically for all $t \in \mathbb{R}$
and $\mathbf{R} = (x, y, z) \in \mathbb{R}^3$ (with $c > 0$, $\tau > 0$, and $b = c\tau$):
1. Quasi-spherical relatively undistorted wave `\eqref{RNDW}` (`quasiSphericalWave`);
2. Non-stationary forward-hemisphere plane-wave superposition `\eqref{uF1}`
   (`nonstationaryPlaneWaveIntegral`);
3. Spherical monochromatic plane-wave superposition `\eqref{uk}`
   (`sphericalMonochromaticIntegral`);
4. Iterated 2D+1D Cartesian monochromatic Fourier integral `\eqref{Fourier}`
   (`cartesianFourier2D`);
5. 3D Heaviside-truncated Cartesian Fourier integral `\eqref{Fourier3D}` (`cartesianFourier3D`);
6. Polar-angular and cylindrical monochromatic integrals `\eqref{cyl}`
   (`sphericalBesselIntegral`, `cylindricalWaveIntegral`);
7. Fourier–Bessel integral `\eqref{FouBess}` (`fourierBesselIntegral`) with weight
   $A(k_z, \omega) = -\frac{i}{c} e^{-(\omega/c - k_z) b} \hat{f}(k_z)$ (eq. (25)).

Furthermore, when $|f'(\theta)| = O(|\theta|^{-2})$ in the closed upper half-plane, these also
equal the full unit-sphere Blagoveshchenskii–Moses–Prosser integral `\eqref{plane}`
(`bmpSphereIntegral`). We conclude with a concrete non-degenerate instantiation on the causal
splash pulse `\eqref{IS}` ($\zeta < c\tau$).

## Main declarations

- `Papers.arxiv_2403_09694.quasiSphericalWave_all_representations`: main unified equivalence
  theorem (`main.tex` Abstract line 47 & Conclusions lines 350–351).
- `Papers.arxiv_2403_09694.splashPulse_eq_fourierBesselIntegral`: explicit Fourier–Bessel
  representation of the causal splash pulse `\eqref{IS}` (`main.tex` eqs. `\eqref{IS}`, (25)).

## Source correspondence

- `main.tex` Abstract (lines 46–48) and Section 4 Conclusions (lines 348–352):
  `quasiSphericalWave_all_representations`.
- `main.tex` eqs. `\eqref{IS}` (line 80) and (25) (line 345):
  `splashPulse_eq_fourierBesselIntegral`.

## Formalization Notes

None in this module (see `MonochromaticDecomp.lean` and `README.md#formalization-notes` for the
`\eqref{Fourier3D}`
exponent typo).
-/

@[expose] public section

namespace Papers.arxiv_2403_09694

open Complex MeasureTheory Set Filter

private lemma integrableOn_of_exp_weighted {fHat : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hfHat : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * Real.exp (δ * κ)) (Ioi 0))
    (hfHat_meas : AEStronglyMeasurable fHat (volume.restrict (Ioi 0))) :
    IntegrableOn fHat (Ioi 0) ∧
      IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * (1 + κ)) (Ioi 0) := by
  have h1 : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * (1 + κ)) (Ioi 0) := by
    refine (hfHat.const_mul (1 + δ⁻¹)).mono'
      (hfHat_meas.norm.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
    have hκ_pos : 0 < κ := hκ
    rw [Real.norm_of_nonneg (by positivity)]
    have hκ_le : κ ≤ δ⁻¹ * Real.exp (δ * κ) := by
      have hlin : δ * κ ≤ Real.exp (δ * κ) := by linarith [Real.add_one_le_exp (δ * κ)]
      rw [inv_mul_eq_div, le_div_iff₀' hδ]
      exact hlin
    have hone_le : (1 : ℝ) ≤ Real.exp (δ * κ) := Real.one_le_exp (by positivity)
    have hsum : 1 + κ ≤ (1 + δ⁻¹) * Real.exp (δ * κ) := by
      calc 1 + κ ≤ Real.exp (δ * κ) + δ⁻¹ * Real.exp (δ * κ) := add_le_add hone_le hκ_le
        _ = (1 + δ⁻¹) * Real.exp (δ * κ) := by ring
    calc ‖fHat κ‖ * (1 + κ) ≤ ‖fHat κ‖ * ((1 + δ⁻¹) * Real.exp (δ * κ)) :=
          mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = (1 + δ⁻¹) * (‖fHat κ‖ * Real.exp (δ * κ)) := by ring
  have h0 : IntegrableOn fHat (Ioi 0) := by
    refine h1.mono' hfHat_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
    have hκ_pos : 0 < κ := hκ
    calc ‖fHat κ‖ = ‖fHat κ‖ * 1 := (mul_one _).symm
      _ ≤ ‖fHat κ‖ * (1 + κ) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  exact ⟨h0, h1⟩

/-- **Main Unified Equivalence Theorem (`main.tex` Abstract line 47 & Conclusions lines 350–351)**:
for every causal spectrum $\hat{f}$ with exponential decay on $(0, \infty)$ and associated
Laplace-transform waveform $f(\theta) = \int_0^\infty \hat{f}(\kappa) e^{i\kappa\theta}\, d\kappa$,
the quasi-spherical wave `\eqref{RNDW}` satisfies the 3D wave equation `\eqref{we}` and equals
every integral representation derived in Sections 3.1–3.3:
- `\eqref{uF1}` (`nonstationaryPlaneWaveIntegral`),
- `\eqref{uk}` (`sphericalMonochromaticIntegral`),
- `\eqref{Fourier}` (`cartesianFourier2D`),
- `\eqref{Fourier3D}` (`cartesianFourier3D`, with $z + ib$),
- polar-angular and cylindrical integrals (`sphericalBesselIntegral`, `cylindricalWaveIntegral`
  `\eqref{cyl}`), and
- the Fourier–Bessel integral `\eqref{FouBess}` (`fourierBesselIntegral`) with weight
  $A(k_z, \omega) = -\frac{i}{c} e^{-(\omega/c - k_z) b} \hat{f}(k_z)$ (`fourierBesselWeight`). -/
theorem quasiSphericalWave_all_representations {fHat : ℝ → ℂ} {c τ δ : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (hδ : 0 < δ)
    (hfHat_exp : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * Real.exp (δ * κ)) (Ioi 0))
    (hfHat_meas : AEStronglyMeasurable fHat (volume.restrict (Ioi 0)))
    (t : ℝ) (R : SpaceVec) :
    let b : ℝ := c * τ;
    let f : ℂ → ℂ := laplaceWaveform fHat;
    waveOperator c (quasiSphericalWave f c τ) t R = 0 ∧
      quasiSphericalWave f c τ t R = nonstationaryPlaneWaveIntegral f b c t R ∧
      quasiSphericalWave f c τ t R = sphericalMonochromaticIntegral fHat b c t R ∧
      quasiSphericalWave f c τ t R = cartesianFourier2D fHat b c t R ∧
      quasiSphericalWave f c τ t R = cartesianFourier3D fHat b c t R ∧
      quasiSphericalWave f c τ t R = sphericalBesselIntegral fHat b c t R ∧
      quasiSphericalWave f c τ t R = cylindricalWaveIntegral fHat b c t R ∧
      quasiSphericalWave f c τ t R =
        fourierBesselIntegral (fourierBesselWeight fHat b c) c t R := by
  dsimp only
  set b : ℝ := c * τ
  set f : ℂ → ℂ := laplaceWaveform fHat
  have hb : 0 < b := mul_pos hc hτ
  obtain ⟨hfHat_int, hfHat_lin⟩ := integrableOn_of_exp_weighted hδ hfHat_exp hfHat_meas
  have hU_open : IsOpen {w : ℂ | -δ < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hU_sub : {w : ℂ | 0 ≤ w.im} ⊆ {w : ℂ | -δ < w.im} := fun w hw ↦ by
    change 0 ≤ w.im at hw
    change -δ < w.im
    linarith
  have hf_diff : DifferentiableOn ℂ f {w : ℂ | -δ < w.im} :=
    differentiableOn_laplaceWaveform hδ hfHat_exp
  have h_we : waveOperator c (quasiSphericalWave f c τ) t R = 0 :=
    waveOperator_quasiSphericalWave hc hτ hU_open hU_sub hf_diff t R
  have h_f2d : quasiSphericalWave f c τ t R = cartesianFourier2D fHat b c t R :=
    quasiSphericalWave_laplaceWaveform_eq_cartesianFourier2D hc hτ hfHat_int t R
  have h_f3d : cartesianFourier3D fHat b c t R = cartesianFourier2D fHat b c t R :=
    cartesianFourier3D_eq_cartesianFourier2D hb hfHat_int c t R
  have h_uk : sphericalMonochromaticIntegral fHat b c t R = cartesianFourier2D fHat b c t R :=
    sphericalMonochromaticIntegral_eq_cartesianFourier2D hb hfHat_int c t R
  have h_uf1 : nonstationaryPlaneWaveIntegral f b c t R =
      sphericalMonochromaticIntegral fHat b c t R :=
    nonstationaryPlaneWaveIntegral_laplaceWaveform_eq_sphericalMonochromatic hb hδ hfHat_exp c t R
  have h_sb : sphericalMonochromaticIntegral fHat b c t R =
      sphericalBesselIntegral fHat b c t R :=
    sphericalMonochromaticIntegral_eq_sphericalBesselIntegral hb hfHat_lin hfHat_meas c t R
  have h_cyl : sphericalBesselIntegral fHat b c t R =
      cylindricalWaveIntegral fHat b c t R :=
    sphericalBesselIntegral_eq_cylindricalWaveIntegral hb hfHat_lin hfHat_meas c t R
  have h_fb : cylindricalWaveIntegral fHat b c t R =
      fourierBesselIntegral (fourierBesselWeight fHat b c) c t R :=
    cylindricalWaveIntegral_eq_fourierBesselIntegral fHat b hc t R
  refine ⟨h_we, ?_, ?_, h_f2d, ?_, ?_, ?_, ?_⟩
  · exact h_f2d.trans (h_uk.symm.trans h_uf1.symm)
  · exact h_f2d.trans h_uk.symm
  · exact h_f2d.trans h_f3d.symm
  · exact (h_f2d.trans h_uk.symm).trans h_sb
  · exact ((h_f2d.trans h_uk.symm).trans h_sb).trans h_cyl
  · exact (((h_f2d.trans h_uk.symm).trans h_sb).trans h_cyl).trans h_fb

/-- **Explicit Fourier–Bessel representation of the causal splash pulse (`\eqref{IS}` and (25))**:
for any $c > 0$, $\tau > 0$, and $\zeta < c\tau$, the non-singular splash pulse
$u_{\mathrm{IS}}(t, \mathbf{R}) = 1 / (S (S - z_*))$ equals the negated Fourier–Bessel integral
with explicit weight $A(k_z, \omega) = c^{-1} e^{-(\omega\tau - k_z\zeta)}$. -/
theorem splashPulse_eq_fourierBesselIntegral {c τ ζ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hζ : ζ < c * τ) (t : ℝ) (R : SpaceVec) :
    splashPulsePartialFraction c τ ζ t R =
      -fourierBesselIntegral
        (fun kz ω : ℝ ↦ ((c : ℂ))⁻¹ * Complex.exp (-((ω * τ - kz * ζ : ℝ) : ℂ))) c t R := by
  set α : ℝ := c * τ - ζ
  have hα : 0 < α := sub_pos.mpr hζ
  let fHat : ℝ → ℂ := fun κ ↦ I * Complex.exp (-((α * κ : ℝ) : ℂ))
  have hfHat_meas : AEStronglyMeasurable fHat (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hfHat_exp : IntegrableOn (fun κ : ℝ ↦ ‖fHat κ‖ * Real.exp ((α / 2) * κ)) (Ioi 0) := by
    have hdom : IntegrableOn (fun κ : ℝ ↦ Real.exp (-(α / 2) * κ)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith : -(α / 2) < 0) 0
    refine hdom.congr_fun (fun κ _ ↦ ?_) measurableSet_Ioi
    dsimp only [fHat]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, neg_re, ofReal_re, ← Real.exp_add]
    congr 1
    ring
  have h_all := quasiSphericalWave_all_representations hc hτ (half_pos hα) hfHat_exp hfHat_meas t R
  have h_wave_eq : quasiSphericalWave (laplaceWaveform fHat) c τ t R =
      quasiSphericalWave (fun θ ↦ -1 / (θ + I * ((c * τ - ζ : ℝ) : ℂ))) c τ t R := by
    rw [quasiSphericalWave_def, quasiSphericalWave_def]
    congr 1
    rw [laplaceWaveform_def]
    exact (splashPulse_fourierBesselWeight_eq hc hτ hζ 0 0
      (im_quasiSphericalPhase_nonneg hc hτ t R)).2
  have h_fb_eq :
      fourierBesselIntegral (fourierBesselWeight fHat (c * τ) c) c t R =
        fourierBesselIntegral
          (fun kz ω : ℝ ↦ ((c : ℂ))⁻¹ * Complex.exp (-((ω * τ - kz * ζ : ℝ) : ℂ))) c t R := by
    rw [fourierBesselIntegral_def, fourierBesselIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
    congr 1
    refine intervalIntegral.integral_congr fun kz _ ↦ ?_
    have hw := (splashPulse_fourierBesselWeight_eq (θ := 0) hc hτ hζ kz ω (by simp)).1
    rw [hw]
  rw [splashPulsePartialFraction_eq_quasiSphericalWave, ← h_wave_eq, h_all.2.2.2.2.2.2.2, h_fb_eq]

end Papers.arxiv_2403_09694
