module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v2),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2401_17080.DistributionalKernels
public import Papers.arxiv_2401_17080.OdeAndErrata

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Solar Line-of-Sight Observable, Stochastic Power Spectrum, and Source Discrepancies

Formalizes the helioseismic line-of-sight observable and stochastic modal power spectrum of Ha
Pham, Florian Faucher, Damien Fournier, Hélène Barucq, and Laurent Gizon, *Assembling algorithm
for Green's tensors and absorbing boundary conditions for Galbrun's equation in radial symmetry*
(`arXiv:2401.17080v2`), under standard Lean axioms:

1. Surface line-of-sight Doppler velocity $\psi(\hat{\mathbf{x}}, \omega)$, radial specialization
   $\hat{\mathbf{l}} = \mathbf{e}_r$, cancellation of poloidal/toroidal VSH modes, and
   $\mathbb{S}^2$ modal extraction $\psi_\ell^m = -\mathrm{i}\omega a_\ell^m(r_{\mathrm{obs}})$.
2. Stochastic modal power spectrum $\mathcal{P}_\ell^m = \mathbb{E}[|\psi_\ell^m|^2]$ over measure
   spaces, repaired uncorrelated radial-poloidal covariance identity with prefactor
   $\omega^2 R_{\mathrm{S}}^4$, distributional single-depth radial excitation with covariance
   $\frac{1}{s^2}\delta(s - s')\delta(s - r_s)$, repaired synthetic power spectrum
   $\mathcal{P}_\ell^m(r_{\mathrm{obs}}) = \omega^2 R_{\mathrm{S}}^4 r_s^2
   |G_\ell^{\mathrm{PP}}(r_{\mathrm{obs}}, r_s)|^2$, and $R_{\mathrm{S}} = r_s = 1$ specialization.
3. Self-gravitating $R_{\mathrm{S}} = 2$ background `scaledCanonicalSolarBackground` and genuine
   counterexample `errata_powerSpectrum_Rsun4_and_rsSq` refuting omission of $R_{\mathrm{S}}^4$ or
   $r_s^2$.

## Main declarations

- `Papers.arxiv_2401_17080.losVelocity`, `radialLosVelocity`, `vshDisplacement`,
  `radialLosVelocity_vshDisplacement`, `sphericalHarmonicCoeff`,
  `sphericalHarmonicCoeff_radialLosVelocity_vshDisplacement`.
- `Papers.arxiv_2401_17080.modalPowerSpectrum`, `modalPowerSpectrum_of_los`,
  `SolarBackground.modalRadialResponse`, `SolarBackground.modalPowerSpectrum_uncorrelated_sources`.
- `Papers.arxiv_2401_17080.singleDepthRadialSource`, `singleDepthRadialSource_covariance`,
  `SolarBackground.singleDepthModalAmp`, `SolarBackground.modalPowerSpectrum_singleDepth`,
  `SolarBackground.modalPowerSpectrum_singleDepth_unit_surface`.
- `Papers.arxiv_2401_17080.scaledCanonicalSolarBackground`,
  `errata_powerSpectrum_Rsun4_and_rsSq`.

## Source correspondence

- `sections/4.numerics_02_spectrum.tex`, Section 6.1 (`subsection:connection-observables`),
  lines 50–89 (`eq:los_radial`, `coeffVHS_f_xi`, `aGPPB`, `synPS`).

## Formalization Notes

- `sections/4.numerics_02_spectrum.tex`, lines 67–83 (`synPS`): Squaring $a_\ell^m$ yields
  $R_{\mathrm{S}}^4$ rather than $R_{\mathrm{S}}^2$, and integrating
  $\frac{1}{s^2}\delta(s - s')\delta(s - r_s)$ against $s^2 (s')^2$ leaves $r_s^2$; see
  `errata_powerSpectrum_Rsun4_and_rsSq` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17080

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Real Topology

/-! ### 1. Line-of-sight Doppler velocity and spherical harmonic extraction -/

/-- Surface line-of-sight Doppler velocity observable $\psi(\hat{\mathbf{x}}, \omega) =
-\mathrm{i}\omega \langle \hat{\mathbf{l}}(\theta, \phi),
\boldsymbol{\xi}(r_{\mathrm{obs}}, \theta, \phi) \rangle$. -/
def losVelocity (ω : ℝ) (lVec : ℝ → ℝ → EuclideanSpace ℂ (Fin 3))
    (ξ : ℝ → ℝ → ℝ → EuclideanSpace ℂ (Fin 3)) (rObs θ φ : ℝ) : ℂ :=
  -Complex.I * (ω : ℂ) * inner ℂ (lVec θ φ) (ξ rObs θ φ)

theorem losVelocity_def (ω : ℝ) (lVec : ℝ → ℝ → EuclideanSpace ℂ (Fin 3))
    (ξ : ℝ → ℝ → ℝ → EuclideanSpace ℂ (Fin 3)) (rObs θ φ : ℝ) :
    losVelocity ω lVec ξ rObs θ φ =
      -Complex.I * (ω : ℂ) * inner ℂ (lVec θ φ) (ξ rObs θ φ) := by rfl

/-- Purely radial line-of-sight Doppler velocity specializing $\hat{\mathbf{l}} = \mathbf{e}_r$. -/
def radialLosVelocity (ω : ℝ) (ξ : ℝ → ℝ → ℝ → EuclideanSpace ℂ (Fin 3)) (rObs θ φ : ℝ) : ℂ :=
  losVelocity ω eR ξ rObs θ φ

theorem radialLosVelocity_def (ω : ℝ) (ξ : ℝ → ℝ → ℝ → EuclideanSpace ℂ (Fin 3))
    (rObs θ φ : ℝ) : radialLosVelocity ω ξ rObs θ φ = losVelocity ω eR ξ rObs θ φ := by rfl

theorem radialLosVelocity_eq (ω : ℝ) (ξ : ℝ → ℝ → ℝ → EuclideanSpace ℂ (Fin 3))
    (rObs θ φ : ℝ) : radialLosVelocity ω ξ rObs θ φ =
      -Complex.I * (ω : ℂ) * inner ℂ (eR θ φ) (ξ rObs θ φ) := by rfl

/-- Finite vector spherical harmonic 3D wave displacement expansion over $S \subset \mathbb{N}
\times \mathbb{Z}$. -/
def vshDisplacement (S : Finset (ℕ × ℤ)) (a b c : ℕ → ℤ → ℝ → ℂ)
    (r θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  ∑ p ∈ S, (a p.1 p.2 r • vshP p.1 p.2 θ φ + b p.1 p.2 r • vshB p.1 p.2 θ φ +
    c p.1 p.2 r • vshC p.1 p.2 θ φ)

theorem vshDisplacement_def (S : Finset (ℕ × ℤ)) (a b c : ℕ → ℤ → ℝ → ℂ) (r θ φ : ℝ) :
    vshDisplacement S a b c r θ φ = ∑ p ∈ S, (a p.1 p.2 r • vshP p.1 p.2 θ φ +
      b p.1 p.2 r • vshB p.1 p.2 θ φ + c p.1 p.2 r • vshC p.1 p.2 θ φ) := by rfl

/-- Radial projection of `vshDisplacement` annihilates all poloidal (`vshB`) and toroidal (`vshC`)
terms, leaving only the radial scalar harmonic expansion. -/
theorem inner_eR_vshDisplacement (S : Finset (ℕ × ℤ)) (a b c : ℕ → ℤ → ℝ → ℂ) (r θ φ : ℝ) :
    inner ℂ (eR θ φ) (vshDisplacement S a b c r θ φ) =
      ∑ p ∈ S, a p.1 p.2 r * SphericalHarmonic.sphericalHarmonic p.1 p.2 φ θ := by
  rw [vshDisplacement_def, inner_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    vshP_def, inner_smul_right, inner_eR_eR, inner_eR_vshB, inner_eR_vshC]; ring

/-- Pointwise radial line-of-sight Doppler velocity of a VSH displacement field reduces purely to
the radial modal amplitudes $a_\ell^m(r_{\mathrm{obs}})$. -/
theorem radialLosVelocity_vshDisplacement (ω : ℝ) (S : Finset (ℕ × ℤ))
    (a b c : ℕ → ℤ → ℝ → ℂ) (rObs θ φ : ℝ) :
    radialLosVelocity ω (vshDisplacement S a b c) rObs θ φ = -Complex.I * (ω : ℂ) *
      ∑ p ∈ S, a p.1 p.2 rObs * SphericalHarmonic.sphericalHarmonic p.1 p.2 φ θ := by
  rw [radialLosVelocity_eq, inner_eR_vshDisplacement]

/-- Spherical harmonic coefficient $\psi_\ell^m = \int_0^\pi \int_0^{2\pi} \psi(\theta, \phi)
\overline{Y_\ell^m(\theta, \phi)}\,\sin\theta\,\mathrm{d}\phi\,\mathrm{d}\theta$ of a surface
observable $\psi(\theta, \phi)$ in colatitude $\theta \in [0, \pi]$ and azimuth $\phi \in [0,
2\pi]$ (passing azimuth first and colatitude second to `SphericalHarmonic.sphericalInner`). -/
def sphericalHarmonicCoeff (ℓ : ℕ) (m : ℤ) (ψ : ℝ → ℝ → ℂ) : ℂ :=
  SphericalHarmonic.sphericalInner (fun φ θ ↦ ψ θ φ) (SphericalHarmonic.sphericalHarmonic ℓ m)

theorem sphericalHarmonicCoeff_def (ℓ : ℕ) (m : ℤ) (ψ : ℝ → ℝ → ℂ) :
    sphericalHarmonicCoeff ℓ m ψ = SphericalHarmonic.sphericalInner (fun φ θ ↦ ψ θ φ)
      (SphericalHarmonic.sphericalHarmonic ℓ m) := by rfl

@[simp] theorem sphericalHarmonicCoeff_zero (ℓ : ℕ) (m : ℤ) :
    sphericalHarmonicCoeff ℓ m (fun _ _ ↦ 0) = 0 := by
  rw [sphericalHarmonicCoeff_def, SphericalHarmonic.sphericalInner_zero_left]

/-- Scalar homogeneity of `sphericalHarmonicCoeff`. -/
theorem sphericalHarmonicCoeff_const_mul (ℓ : ℕ) (m : ℤ) (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    sphericalHarmonicCoeff ℓ m (fun θ φ ↦ c * ψ θ φ) = c * sphericalHarmonicCoeff ℓ m ψ := by
  rw [sphericalHarmonicCoeff_def, sphericalHarmonicCoeff_def,
    SphericalHarmonic.sphericalInner_def, SphericalHarmonic.sphericalInner_def]
  have hinner (θ : ℝ) : (∫ φ in (0 : ℝ)..(2 * π),
      c * ψ θ φ * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) * (Real.sin θ : ℂ) =
      c * ((∫ φ in (0 : ℝ)..(2 * π),
        ψ θ φ * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) * (Real.sin θ : ℂ)) := by
    rw [show (fun φ ↦ c * ψ θ φ * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) =
        fun φ ↦ c * (ψ θ φ * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) by ext φ; ring,
      intervalIntegral.integral_const_mul, mul_assoc]
  simp_rw [hinner, intervalIntegral.integral_const_mul]

private theorem continuous_sphericalHarmonic_colat_azim (n : ℕ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ SphericalHarmonic.sphericalHarmonic n m p.2 p.1) := by
  have hfac : (fun p : ℝ × ℝ ↦ SphericalHarmonic.sphericalHarmonic n m p.2 p.1) =
      fun p : ℝ × ℝ ↦ SphericalHarmonic.sphericalHarmonic n m 0 p.1 *
        Complex.exp (Complex.I * (m : ℂ) * (p.2 : ℂ)) := by
    ext ⟨θ, φ⟩
    rw [SphericalHarmonic.sphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def]; simp
  rw [hfac]
  exact ((SphericalHarmonic.continuous_sphericalHarmonic_phi n m 0).comp continuous_fst).mul
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))

private theorem continuous_sphericalHarmonic_azim (n : ℕ) (m : ℤ) (θ : ℝ) :
    Continuous (fun φ : ℝ ↦ SphericalHarmonic.sphericalHarmonic n m φ θ) := by
  have hfac : (fun φ : ℝ ↦ SphericalHarmonic.sphericalHarmonic n m φ θ) = fun φ : ℝ ↦
      SphericalHarmonic.sphericalHarmonic n m 0 θ *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
    ext φ; rw [SphericalHarmonic.sphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def]
    simp
  rw [hfac]
  exact continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private theorem continuous_inner_azim_integral (ℓ : ℕ) (m : ℤ) {ψ : ℝ → ℝ → ℂ}
    (hψ : Continuous (fun p : ℝ × ℝ ↦ ψ p.1 p.2)) :
    Continuous (fun θ : ℝ ↦ (∫ φ in (0 : ℝ)..(2 * π),
      ψ θ φ * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) * (Real.sin θ : ℂ)) := by
  have hprod : Continuous (fun p : ℝ × ℝ ↦
      ψ p.1 p.2 * star (SphericalHarmonic.sphericalHarmonic ℓ m p.2 p.1)) :=
    hψ.mul (continuous_star.comp (continuous_sphericalHarmonic_colat_azim ℓ m))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hprod 0
    (2 * π)).mul (Complex.continuous_ofReal.comp Real.continuous_sin)

/-- Additivity of `sphericalHarmonicCoeff` on jointly continuous surface observables. -/
theorem sphericalHarmonicCoeff_add (ℓ : ℕ) (m : ℤ) {ψ₁ ψ₂ : ℝ → ℝ → ℂ}
    (hψ₁ : Continuous (fun p : ℝ × ℝ ↦ ψ₁ p.1 p.2))
    (hψ₂ : Continuous (fun p : ℝ × ℝ ↦ ψ₂ p.1 p.2)) :
    sphericalHarmonicCoeff ℓ m (fun θ φ ↦ ψ₁ θ φ + ψ₂ θ φ) =
      sphericalHarmonicCoeff ℓ m ψ₁ + sphericalHarmonicCoeff ℓ m ψ₂ := by
  rw [sphericalHarmonicCoeff_def, sphericalHarmonicCoeff_def, sphericalHarmonicCoeff_def,
    SphericalHarmonic.sphericalInner_def, SphericalHarmonic.sphericalInner_def,
    SphericalHarmonic.sphericalInner_def]
  have hinner (θ : ℝ) : (∫ φ in (0 : ℝ)..(2 * π),
      (ψ₁ θ φ + ψ₂ θ φ) * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) * (Real.sin θ : ℂ) =
      (∫ φ in (0 : ℝ)..(2 * π),
        ψ₁ θ φ * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) * (Real.sin θ : ℂ) +
      (∫ φ in (0 : ℝ)..(2 * π),
        ψ₂ θ φ * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) * (Real.sin θ : ℂ) := by
    have hcY : Continuous (fun φ : ℝ ↦ star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) :=
      continuous_star.comp (continuous_sphericalHarmonic_azim ℓ m θ)
    have hc₁ : Continuous (fun φ : ℝ ↦ ψ₁ θ φ) := hψ₁.comp (continuous_const.prodMk continuous_id)
    have hc₂ : Continuous (fun φ : ℝ ↦ ψ₂ θ φ) := hψ₂.comp (continuous_const.prodMk continuous_id)
    rw [show (fun φ ↦ (ψ₁ θ φ + ψ₂ θ φ) * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)) =
        fun φ ↦ ψ₁ θ φ * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ) +
          ψ₂ θ φ * star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ) by ext φ; ring,
      intervalIntegral.integral_add ((hc₁.fun_mul hcY).intervalIntegrable 0 (2 * π))
        ((hc₂.fun_mul hcY).intervalIntegrable 0 (2 * π)), add_mul]
  simp_rw [hinner]
  exact intervalIntegral.integral_add
    ((continuous_inner_azim_integral ℓ m hψ₁).intervalIntegrable 0 π)
    ((continuous_inner_azim_integral ℓ m hψ₂).intervalIntegrable 0 π)

/-- Linearity of `sphericalHarmonicCoeff` over finite sums of jointly continuous observables. -/
theorem sphericalHarmonicCoeff_sum {ι : Type*} (ℓ : ℕ) (m : ℤ) (S : Finset ι)
    (f : ι → ℝ → ℝ → ℂ) (hf : ∀ i ∈ S, Continuous (fun p : ℝ × ℝ ↦ f i p.1 p.2)) :
    sphericalHarmonicCoeff ℓ m (fun θ φ ↦ ∑ i ∈ S, f i θ φ) =
      ∑ i ∈ S, sphericalHarmonicCoeff ℓ m (f i) := by
  suffices h : Continuous (fun p : ℝ × ℝ ↦ ∑ i ∈ S, f i p.1 p.2) ∧
      sphericalHarmonicCoeff ℓ m (fun θ φ ↦ ∑ i ∈ S, f i θ φ) =
        ∑ i ∈ S, sphericalHarmonicCoeff ℓ m (f i) from h.2
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert j s hj ih =>
    have hj_c : Continuous (fun p : ℝ × ℝ ↦ f j p.1 p.2) := hf j (Finset.mem_insert_self j s)
    obtain ⟨hs_c, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_c.add hs_c, by rw [sphericalHarmonicCoeff_add ℓ m hj_c hs_c, hs_eq]⟩

/-- Orthonormality extraction of modal radial velocity coefficients on $\mathbb{S}^2$: for any
finite mode set $S$ with $|m'| \le \ell'$ for all $(\ell', m') \in S$ and $(\ell, m) \in S$,
$\psi_\ell^m = -\mathrm{i}\omega a_\ell^m(r_{\mathrm{obs}})$. -/
theorem sphericalHarmonicCoeff_radialLosVelocity_vshDisplacement
    (ω : ℝ) {S : Finset (ℕ × ℤ)} (hS : ∀ p ∈ S, |p.2| ≤ (p.1 : ℤ))
    {ℓ : ℕ} {m : ℤ} (hℓm : (ℓ, m) ∈ S) (a b c : ℕ → ℤ → ℝ → ℂ) (rObs : ℝ) :
    sphericalHarmonicCoeff ℓ m (radialLosVelocity ω (vshDisplacement S a b c) rObs) =
      -Complex.I * (ω : ℂ) * a ℓ m rObs := by
  have hfun : radialLosVelocity ω (vshDisplacement S a b c) rObs = fun θ φ ↦ -Complex.I * (ω : ℂ) *
      ∑ p ∈ S, a p.1 p.2 rObs * SphericalHarmonic.sphericalHarmonic p.1 p.2 φ θ := by
    ext θ φ; exact radialLosVelocity_vshDisplacement ω S a b c rObs θ φ
  have hcont : ∀ p ∈ S, Continuous (fun q : ℝ × ℝ ↦
      a p.1 p.2 rObs * SphericalHarmonic.sphericalHarmonic p.1 p.2 q.2 q.1) := fun p _ ↦
    continuous_const.mul (continuous_sphericalHarmonic_colat_azim p.1 p.2)
  rw [hfun, sphericalHarmonicCoeff_const_mul, sphericalHarmonicCoeff_sum ℓ m S _ hcont]; congr 1
  have hterm : ∀ p ∈ S, sphericalHarmonicCoeff ℓ m
      (fun θ φ ↦ a p.1 p.2 rObs * SphericalHarmonic.sphericalHarmonic p.1 p.2 φ θ) =
      if p = (ℓ, m) then a ℓ m rObs else 0 := fun p hp ↦ by
    rw [sphericalHarmonicCoeff_const_mul, sphericalHarmonicCoeff_def,
      SphericalHarmonic.sphericalInner_sphericalHarmonic (hS p hp) (hS (ℓ, m) hℓm)]
    rcases eq_or_ne p (ℓ, m) with rfl | hne <;> simp [*]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (ℓ, m),
    ite_eq_left_iff.mpr fun h ↦ absurd hℓm h]

/-! ### 2. Stochastic modal power spectrum and source covariance formulas -/

private theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]; exact RCLike.conj_mul z

private theorem integral_complex_ofReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω → ℝ) : (∫ w, (φ w : ℂ) ∂μ) = Complex.ofReal (∫ w, φ w ∂μ) :=
  Complex.ofRealLI.integral_comp_comm (μ := μ) φ

/-- Modal power spectrum $\mathcal{P}_\ell^m = \int_\Omega \|\psi_\ell^m(w)\|^2\,\mathrm{d}\mu(w)$
over a measure space $(\Omega, \mu)$. -/
def modalPowerSpectrum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ψm : Ω → ℂ) : ℝ :=
  ∫ w, ‖ψm w‖ ^ 2 ∂μ

theorem modalPowerSpectrum_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ψm : Ω → ℂ) :
    modalPowerSpectrum μ ψm = ∫ w, ‖ψm w‖ ^ 2 ∂μ := by rfl

theorem modalPowerSpectrum_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ψm : Ω → ℂ) :
    0 ≤ modalPowerSpectrum μ ψm := integral_nonneg fun _ ↦ sq_nonneg _

/-- Frequency-squared relation $\mathcal{P}_\ell^m = \omega^2 \mathbb{E}[|a_\ell^m|^2]$ when
$\psi_\ell^m = -\mathrm{i}\omega a_\ell^m$. -/
theorem modalPowerSpectrum_of_los {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω : ℝ) (am : Ω → ℂ) :
    modalPowerSpectrum μ (fun w ↦ -Complex.I * (ω : ℂ) * am w) = ω ^ 2 * ∫ w, ‖am w‖ ^ 2 ∂μ := by
  rw [modalPowerSpectrum_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    mul_pow, Real.norm_eq_abs, sq_abs]

/-- End-to-end spherical harmonic modal power spectrum identity for random VSH wavefields:
$\mathbb{E}[|\psi_\ell^m|^2] = \omega^2 \mathbb{E}[|a_\ell^m(r_{\mathrm{obs}})|^2]$. -/
theorem modalPowerSpectrum_radialLosVelocity_vshDisplacement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ω : ℝ) {S : Finset (ℕ × ℤ)} (hS : ∀ p ∈ S, |p.2| ≤ (p.1 : ℤ))
    {ℓ : ℕ} {m : ℤ} (hℓm : (ℓ, m) ∈ S) (a b c : Ω → ℕ → ℤ → ℝ → ℂ) (rObs : ℝ) :
    modalPowerSpectrum μ (fun w ↦ sphericalHarmonicCoeff ℓ m
      (radialLosVelocity ω (vshDisplacement S (a w) (b w) (c w)) rObs)) =
      ω ^ 2 * ∫ w, ‖a w ℓ m rObs‖ ^ 2 ∂μ := by
  have hfun : (fun w ↦ sphericalHarmonicCoeff ℓ m
      (radialLosVelocity ω (vshDisplacement S (a w) (b w) (c w)) rObs)) =
      fun w ↦ -Complex.I * (ω : ℂ) * a w ℓ m rObs :=
    funext fun w ↦
      sphericalHarmonicCoeff_radialLosVelocity_vshDisplacement ω hS hℓm (a w) (b w) (c w) rObs
  rw [hfun, modalPowerSpectrum_of_los]

/-- Distributional single-depth radial source $\frac{\xi(w)}{r_s} \delta_{r_s} \in
\mathcal{D}'((0, \infty), \mathbb{C})$ driven by a random amplitude $\xi : \Omega \to \mathbb{C}$.
-/
def singleDepthRadialSource {Ω : Type*} (rSrc : ℝ) (ξ : Ω → ℂ) (w : Ω) : 𝓓'(Ioi0, ℂ) :=
  (ξ w / (rSrc : ℂ)) • diracIoi rSrc

theorem singleDepthRadialSource_def {Ω : Type*} (rSrc : ℝ) (ξ : Ω → ℂ) (w : Ω) :
    singleDepthRadialSource rSrc ξ w = (ξ w / (rSrc : ℂ)) • diracIoi rSrc := by rfl

@[simp] theorem complexPairing_singleDepthRadialSource {Ω : Type*} (rSrc : ℝ) (ξ : Ω → ℂ)
    (w : Ω) (φ : 𝓓(Ioi0, ℂ)) :
    (singleDepthRadialSource rSrc ξ w).complexPairing φ = (ξ w / (rSrc : ℂ)) * φ rSrc := by
  rw [singleDepthRadialSource_def, Distribution.complexPairing_smul, complexPairing_diracIoi]

/-- Distributional single-depth source covariance identity: when $\mathbb{E}[|\xi|^2] = 1$,
pairing $\frac{\xi(w)}{r_s} \delta_{r_s}$ against $\varphi_1, \varphi_2 \in
\mathcal{D}((0, \infty), \mathbb{C})$ yields
$\frac{1}{r_s^2} \overline{\varphi_1(r_s)} \varphi_2(r_s)$. -/
theorem singleDepthRadialSource_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (rSrc : ℝ) {ξ : Ω → ℂ} (hξ : ∫ w, ‖ξ w‖ ^ 2 ∂μ = 1) (φ₁ φ₂ : 𝓓(Ioi0, ℂ)) :
    ∫ w, star ((singleDepthRadialSource rSrc ξ w).complexPairing φ₁) *
        ((singleDepthRadialSource rSrc ξ w).complexPairing φ₂) ∂μ =
      (1 / (rSrc : ℂ) ^ 2) * star (φ₁ rSrc) * φ₂ rSrc := by
  have hpoint (w : Ω) : star ((singleDepthRadialSource rSrc ξ w).complexPairing φ₁) *
      ((singleDepthRadialSource rSrc ξ w).complexPairing φ₂) =
      ((‖ξ w‖ ^ 2 : ℝ) : ℂ) * ((1 / (rSrc : ℂ) ^ 2) * star (φ₁ rSrc) * φ₂ rSrc) := by
    rw [complexPairing_singleDepthRadialSource, complexPairing_singleDepthRadialSource,
      star_mul', star_div₀]
    have hr : star (rSrc : ℂ) = (rSrc : ℂ) := Complex.conj_ofReal rSrc
    rw [hr]
    linear_combination
      ((1 / (rSrc : ℂ) ^ 2) * star (φ₁ rSrc) * φ₂ rSrc) * star_mul_self_eq_norm_sq (ξ w)
  simp_rw [hpoint]; rw [integral_mul_const, integral_complex_ofReal, hξ, Complex.ofReal_one,
    one_mul]

private theorem integrable_and_fubini_weighted {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] (k₁ k₂ : ℝ → ℂ) (f₁ f₂ : Ω → ℝ → ℂ)
    (hInt : Integrable (fun p : Ω × ℝ × ℝ ↦
      star (k₁ p.2.1 * f₁ p.1 p.2.1 * (p.2.1 : ℂ) ^ 2) *
        (k₂ p.2.2 * f₂ p.1 p.2.2 * (p.2.2 : ℂ) ^ 2)) (μ.prod (volume.prod volume))) :
    Integrable (fun w ↦ star (∫ s, k₁ s * f₁ w s * (s : ℂ) ^ 2) *
        (∫ s', k₂ s' * f₂ w s' * (s' : ℂ) ^ 2)) μ ∧
      (∫ w, star (∫ s, k₁ s * f₁ w s * (s : ℂ) ^ 2) *
          (∫ s', k₂ s' * f₂ w s' * (s' : ℂ) ^ 2) ∂μ) =
        ∫ s, ∫ s', star (k₁ s) * k₂ s' * (∫ w, star (f₁ w s) * f₂ w s' ∂μ) *
          (s : ℂ) ^ 2 * (s' : ℂ) ^ 2 := by
  let U : Ω → ℝ → ℂ := fun w s ↦ k₁ s * f₁ w s * (s : ℂ) ^ 2
  let V : Ω → ℝ → ℂ := fun w s ↦ k₂ s * f₂ w s * (s : ℂ) ^ 2
  let K : Ω → ℝ × ℝ → ℂ := fun w q ↦ star (U w q.1) * V w q.2
  have hK : Integrable (Function.uncurry K) (μ.prod (volume.prod volume)) := hInt
  have hcongr : (fun w ↦ ∫ q, K w q ∂(volume.prod volume)) =ᵐ[μ]
      fun w ↦ star (∫ s, U w s) * (∫ s', V w s') := by
    filter_upwards [hK.prod_right_ae] with w hw
    have hprod_w : (∫ q, K w q ∂(volume.prod volume)) = ∫ s, ∫ s', K w (s, s') :=
      integral_prod (K w) hw
    have hconj : star (∫ s, U w s) = ∫ s, star (U w s) := integral_conj.symm
    rw [hprod_w, hconj]; dsimp only [K]
    have hmul (s : ℝ) : (∫ s', star (U w s) * V w s') = star (U w s) * ∫ s', V w s' :=
      integral_const_mul (star (U w s)) (V w)
    simp_rw [hmul, integral_mul_const]
  refine ⟨hK.integral_prod_left.congr hcongr, ?_⟩
  have hprod_right : (∫ y : ℝ × ℝ, ∫ x, K x y ∂μ ∂(volume.prod volume)) =
      ∫ s, ∫ s', ∫ w, K w (s, s') ∂μ :=
    integral_prod (fun y : ℝ × ℝ ↦ ∫ x, K x y ∂μ) hK.integral_prod_right
  rw [← integral_congr_ae hcongr, integral_integral_swap hK, hprod_right]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
  have hs : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
  have hker (w : Ω) : K w (s, s') =
      (star (k₁ s) * k₂ s' * (s : ℂ) ^ 2 * (s' : ℂ) ^ 2) * (star (f₁ w s) * f₂ w s') := by
    dsimp only [K, U, V]; simp only [star_mul', star_pow, hs]; ring
  dsimp only; simp_rw [hker, integral_const_mul]; ring

namespace SolarBackground

variable (B : SolarBackground)

/-- Modal radial displacement response to radial source $f$ and poloidal source $g$:
$a_\ell^m(r) = R_{\mathrm{S}}^2 \int_{\mathbb{R}} G_\ell^{\mathrm{PP}}(r, s) f(s) s^2\,\mathrm{d}s +
R_{\mathrm{S}}^2 \int_{\mathbb{R}} G_\ell^{\mathrm{PB}}(r, s) g(s) s^2\,\mathrm{d}s$. -/
def modalRadialResponse (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (f g : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPP ω ℓ ϕ ϕPlus r s * f s * (s : ℂ) ^ 2) +
    ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPB ω ℓ ϕ ϕPlus r s * g s * (s : ℂ) ^ 2)

theorem modalRadialResponse_def (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (f g : ℝ → ℂ) (r : ℝ) :
    B.modalRadialResponse ω ℓ ϕ ϕPlus f g r =
      ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPP ω ℓ ϕ ϕPlus r s * f s * (s : ℂ) ^ 2) +
        ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPB ω ℓ ϕ ϕPlus r s * g s * (s : ℂ) ^ 2) := by rfl

/-- Repaired uncorrelated radial-poloidal source covariance theorem: when
$\mathbb{E}[\overline{f(s)} g(s')] = 0$, the modal power spectrum equals the sum of the double
radial covariance integrals against $G_\ell^{\mathrm{PP}}$ and $G_\ell^{\mathrm{PB}}$ scaled by
$\omega^2 R_{\mathrm{S}}^4$. -/
theorem modalPowerSpectrum_uncorrelated_sources {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (f g : Ω → ℝ → ℂ) (r : ℝ)
    (hFF : Integrable (fun p : Ω × ℝ × ℝ ↦
      star (B.greenPP ω ℓ ϕ ϕPlus r p.2.1 * f p.1 p.2.1 * (p.2.1 : ℂ) ^ 2) *
        (B.greenPP ω ℓ ϕ ϕPlus r p.2.2 * f p.1 p.2.2 * (p.2.2 : ℂ) ^ 2))
      (μ.prod (volume.prod volume)))
    (hGG : Integrable (fun p : Ω × ℝ × ℝ ↦
      star (B.greenPB ω ℓ ϕ ϕPlus r p.2.1 * g p.1 p.2.1 * (p.2.1 : ℂ) ^ 2) *
        (B.greenPB ω ℓ ϕ ϕPlus r p.2.2 * g p.1 p.2.2 * (p.2.2 : ℂ) ^ 2))
      (μ.prod (volume.prod volume)))
    (hFG : Integrable (fun p : Ω × ℝ × ℝ ↦
      star (B.greenPP ω ℓ ϕ ϕPlus r p.2.1 * f p.1 p.2.1 * (p.2.1 : ℂ) ^ 2) *
        (B.greenPB ω ℓ ϕ ϕPlus r p.2.2 * g p.1 p.2.2 * (p.2.2 : ℂ) ^ 2))
      (μ.prod (volume.prod volume)))
    (h_uncorr : ∀ s s' : ℝ, (∫ w, star (f w s) * g w s' ∂μ) = 0) :
    ((modalPowerSpectrum μ (fun w ↦
        -Complex.I * (ω : ℂ) * B.modalRadialResponse ω ℓ ϕ ϕPlus (f w) (g w) r) : ℝ) : ℂ) =
      ((ω ^ 2 * B.Rsun ^ 4 : ℝ) : ℂ) *
        (∫ s, ∫ s', star (B.greenPP ω ℓ ϕ ϕPlus r s) * B.greenPP ω ℓ ϕ ϕPlus r s' *
          (∫ w, star (f w s) * f w s' ∂μ) * (s : ℂ) ^ 2 * (s' : ℂ) ^ 2) +
      ((ω ^ 2 * B.Rsun ^ 4 : ℝ) : ℂ) *
        (∫ s, ∫ s', star (B.greenPB ω ℓ ϕ ϕPlus r s) * B.greenPB ω ℓ ϕ ϕPlus r s' *
          (∫ w, star (g w s) * g w s' ∂μ) * (s : ℂ) ^ 2 * (s' : ℂ) ^ 2) := by
  let kP := B.greenPP ω ℓ ϕ ϕPlus r
  let kB := B.greenPB ω ℓ ϕ ϕPlus r
  obtain ⟨hiFF, eqFF⟩ := integrable_and_fubini_weighted kP kP f f hFF
  obtain ⟨hiGG, eqGG⟩ := integrable_and_fubini_weighted kB kB g g hGG
  obtain ⟨hiFG, eqFG⟩ := integrable_and_fubini_weighted kP kB f g hFG
  let IF : Ω → ℂ := fun w ↦ ∫ s, kP s * f w s * (s : ℂ) ^ 2
  let IG : Ω → ℂ := fun w ↦ ∫ s, kB s * g w s * (s : ℂ) ^ 2
  change Integrable (fun w ↦ star (IF w) * IF w) μ at hiFF
  change Integrable (fun w ↦ star (IG w) * IG w) μ at hiGG
  change Integrable (fun w ↦ star (IF w) * IG w) μ at hiFG
  have hiGF : Integrable (fun w ↦ star (star (IF w) * IG w)) μ :=
    RCLike.conjCLE.integrable_comp_iff.mpr hiFG
  have hi₁ : Integrable (fun w ↦ star (IF w) * IF w + star (IG w) * IG w) μ := hiFF.add hiGG
  have hi₂ : Integrable (fun w ↦ star (IF w) * IG w + star (star (IF w) * IG w)) μ :=
    hiFG.add hiGF
  have hR : star ((B.Rsun ^ 2 : ℝ) : ℂ) = ((B.Rsun ^ 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal (B.Rsun ^ 2)
  have hpoint (w : Ω) : ((‖B.modalRadialResponse ω ℓ ϕ ϕPlus (f w) (g w) r‖ ^ 2 : ℝ) : ℂ) =
      ((B.Rsun ^ 4 : ℝ) : ℂ) * ((star (IF w) * IF w + star (IG w) * IG w) +
        (star (IF w) * IG w + star (star (IF w) * IG w))) := by
    rw [← star_mul_self_eq_norm_sq, B.modalRadialResponse_def]
    change star (((B.Rsun ^ 2 : ℝ) : ℂ) * IF w + ((B.Rsun ^ 2 : ℝ) : ℂ) * IG w) *
        (((B.Rsun ^ 2 : ℝ) : ℂ) * IF w + ((B.Rsun ^ 2 : ℝ) : ℂ) * IG w) = _
    simp only [star_add, star_mul', star_star, hR]; push_cast; ring
  rw [modalPowerSpectrum_of_los, Complex.ofReal_mul, ← integral_complex_ofReal]
  simp_rw [hpoint, integral_const_mul]
  have hconj_int : (∫ w, star (star (IF w) * IG w) ∂μ) = star (∫ w, star (IF w) * IG w ∂μ) :=
    integral_conj
  rw [integral_add hi₁ hi₂, integral_add hiFF hiGG, integral_add hiFG hiGF, hconj_int]
  have hFG_zero : (∫ w, star (IF w) * IG w ∂μ) = 0 := by
    dsimp only [IF, IG]; rw [eqFG]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.zero_apply]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
    simp only [Pi.zero_apply, h_uncorr s s', mul_zero, zero_mul]
  rw [hFG_zero, star_zero, add_zero, add_zero]
  dsimp only [IF, IG, kP, kB] at eqFF eqGG ⊢
  rw [eqFF, eqGG]; push_cast; ring

/-- Single-depth modal radial displacement amplitude
$a_\ell^m(r_{\mathrm{obs}}, w) = R_{\mathrm{S}}^2 r_s \xi(w)
G_\ell^{\mathrm{PP}}(r_{\mathrm{obs}}, r_s)$. -/
def singleDepthModalAmp {Ω : Type*} (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ)
    (rObs rSrc : ℝ) (ξ : Ω → ℂ) (w : Ω) : ℂ :=
  ((B.Rsun ^ 2 : ℝ) : ℂ) * (rSrc : ℂ) * ξ w * B.greenPP ω ℓ ϕ ϕPlus rObs rSrc

theorem singleDepthModalAmp_def {Ω : Type*} (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ)
    (rObs rSrc : ℝ) (ξ : Ω → ℂ) (w : Ω) :
    B.singleDepthModalAmp ω ℓ ϕ ϕPlus rObs rSrc ξ w =
      ((B.Rsun ^ 2 : ℝ) : ℂ) * (rSrc : ℂ) * ξ w * B.greenPP ω ℓ ϕ ϕPlus rObs rSrc := by rfl

/-- Distributional pairing derivation of `singleDepthModalAmp`: evaluating
$R_{\mathrm{S}}^2 \langle \frac{\xi(w)}{r_s}\delta_{r_s}, \varphi \rangle$ on any test function
$\varphi \in \mathcal{D}((0, \infty), \mathbb{C})$ matching
$G_\ell^{\mathrm{PP}}(r_{\mathrm{obs}}, s) s^2$ at $s = r_s \ne 0$ gives `singleDepthModalAmp`. -/
theorem singleDepthModalAmp_eq_pairing {Ω : Type*} (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ)
    (rObs : ℝ) {rSrc : ℝ} (hrSrc : rSrc ≠ 0) (ξ : Ω → ℂ) (w : Ω)
    {φ : 𝓓(Ioi0, ℂ)} (hφ : φ rSrc = B.greenPP ω ℓ ϕ ϕPlus rObs rSrc * (rSrc : ℂ) ^ 2) :
    ((B.Rsun ^ 2 : ℝ) : ℂ) * (singleDepthRadialSource rSrc ξ w).complexPairing φ =
      B.singleDepthModalAmp ω ℓ ϕ ϕPlus rObs rSrc ξ w := by
  rw [complexPairing_singleDepthRadialSource, hφ, B.singleDepthModalAmp_def]
  have hrC : (rSrc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrSrc
  field_simp [hrC]

/-- Repaired single-depth synthetic power spectrum identity: when $\mathbb{E}[|\xi|^2] = 1$,
$\mathcal{P}_\ell^m(r_{\mathrm{obs}}) = \omega^2 R_{\mathrm{S}}^4 r_s^2
\|G_\ell^{\mathrm{PP}}(r_{\mathrm{obs}}, r_s)\|^2$. -/
theorem modalPowerSpectrum_singleDepth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (rObs rSrc : ℝ) {ξ : Ω → ℂ}
    (hξ : ∫ w, ‖ξ w‖ ^ 2 ∂μ = 1) :
    modalPowerSpectrum μ
      (fun w ↦ -Complex.I * (ω : ℂ) * B.singleDepthModalAmp ω ℓ ϕ ϕPlus rObs rSrc ξ w) =
      ω ^ 2 * B.Rsun ^ 4 * rSrc ^ 2 * ‖B.greenPP ω ℓ ϕ ϕPlus rObs rSrc‖ ^ 2 := by
  rw [modalPowerSpectrum_of_los]
  have hpoint (w : Ω) : ‖B.singleDepthModalAmp ω ℓ ϕ ϕPlus rObs rSrc ξ w‖ ^ 2 =
      (B.Rsun ^ 4 * rSrc ^ 2 * ‖B.greenPP ω ℓ ϕ ϕPlus rObs rSrc‖ ^ 2) * ‖ξ w‖ ^ 2 := by
    rw [B.singleDepthModalAmp_def, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg B.Rsun), Real.norm_eq_abs, mul_pow,
      mul_pow, mul_pow, sq_abs]; ring
  simp_rw [hpoint, integral_const_mul, hξ, mul_one]; ring

/-- Normalized unit-radius specialization of `modalPowerSpectrum_singleDepth`: when
$R_{\mathrm{S}} = 1$ and $r_s = 1$, the repaired formula coincides numerically with
$\omega^2 R_{\mathrm{S}}^2 \|G_\ell^{\mathrm{PP}}(r_{\mathrm{obs}}, 1)\|^2$. -/
theorem modalPowerSpectrum_singleDepth_unit_surface {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (rObs : ℝ) {rSrc : ℝ}
    (hRsun : B.Rsun = 1) (hrSrc : rSrc = 1) {ξ : Ω → ℂ} (hξ : ∫ w, ‖ξ w‖ ^ 2 ∂μ = 1) :
    modalPowerSpectrum μ
      (fun w ↦ -Complex.I * (ω : ℂ) * B.singleDepthModalAmp ω ℓ ϕ ϕPlus rObs rSrc ξ w) =
      ω ^ 2 * B.Rsun ^ 2 * ‖B.greenPP ω ℓ ϕ ϕPlus rObs 1‖ ^ 2 := by
  rw [B.modalPowerSpectrum_singleDepth μ ω ℓ ϕ ϕPlus rObs rSrc hξ, hRsun, hrSrc]; ring

end SolarBackground

/-! ### 3. Self-gravitating $R_{\mathrm{S}} = 2$ background and Errata 6 counterexample -/

private theorem scaled_hydrostaticDeviation_eq (ρ₀ γ p₀ c₀ : ℝ → ℝ) (r : ℝ) :
    hydrostaticDeviation (1 / (16 * Real.pi)) 2 ρ₀ γ p₀ c₀ r =
      hydrostaticDeviation (1 / (4 * Real.pi)) 1 ρ₀ γ p₀ c₀ r := by
  rw [hydrostaticDeviation_def, hydrostaticDeviation_def, gravPotentialDeriv_def,
    gravPotentialDeriv_def]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hscale : 4 * Real.pi * (1 / (16 * Real.pi)) * (2 : ℝ) ^ 2 =
      4 * Real.pi * (1 / (4 * Real.pi)) * (1 : ℝ) ^ 2 := by field_simp [hpi]; ring
  rw [hscale]

/-- Self-gravitating (`G = (16π)⁻¹ > 0`) stratified `SolarBackground` model with solar radius
$R_{\mathrm{S}} = 2$, keeping $4\pi G R_{\mathrm{S}}^2 = 1$ so the radial Poisson potential
derivative and hydrostatic structure match `canonicalSolarBackground`. -/
def scaledCanonicalSolarBackground : SolarBackground :=
  { canonicalSolarBackground with
    Rsun := 2
    G := 1 / (16 * Real.pi)
    Rsun_pos := by norm_num
    G_nonneg := by positivity
    hydrostatic_interior := fun r hr ↦ by
      rw [scaled_hydrostaticDeviation_eq]; exact canonicalSolarBackground.hydrostatic_interior r hr
    hydrostatic_nonpos := fun r hr ↦ by
      rw [scaled_hydrostaticDeviation_eq]; exact canonicalSolarBackground.hydrostatic_nonpos r hr
    hydrostatic_antitone := fun _ hr₁ _ hr₂ hle ↦ by
      rw [scaled_hydrostaticDeviation_eq, scaled_hydrostaticDeviation_eq]
      exact canonicalSolarBackground.hydrostatic_antitone hr₁ hr₂ hle }

private theorem Lorigin_add_of_contDiffOn (B : SolarBackground) (ω : ℝ) (ℓ : ℕ)
    {u₁ u₂ : ℝ → ℂ} (hu₁ : ContDiffOn ℝ 2 u₁ (Set.Ioi 0))
    (hu₂ : ContDiffOn ℝ 2 u₂ (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    B.Lorigin ω ℓ (fun s ↦ u₁ s + u₂ s) r = B.Lorigin ω ℓ u₁ r + B.Lorigin ω ℓ u₂ r := by
  have hd₁ : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ u₁ t := fun t ht ↦
    (hu₁.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num)
  have hd₂ : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ u₂ t := fun t ht ↦
    (hu₂.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num)
  have hd₁' : DifferentiableAt ℝ (deriv u₁) r :=
    ((hu₁.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
      (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
  have hd₂' : DifferentiableAt ℝ (deriv u₂) r :=
    ((hu₂.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
      (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
  have hderiv_ev : deriv (fun s ↦ u₁ s + u₂ s) =ᶠ[nhds r] fun s ↦ deriv u₁ s + deriv u₂ s := by
    filter_upwards [Ioi_mem_nhds hr] with t ht using deriv_fun_add (hd₁ t ht) (hd₂ t ht)
  have hd_sum' : DifferentiableAt ℝ (deriv (fun s ↦ u₁ s + u₂ s)) r :=
    (hd₁'.fun_add hd₂').congr_of_eventuallyEq hderiv_ev
  rw [B.Lorigin_eq_LoriginStd ω ℓ hr hd_sum', B.Lorigin_eq_LoriginStd ω ℓ hr hd₁',
    B.Lorigin_eq_LoriginStd ω ℓ hr hd₂', B.LoriginStd_def, B.LoriginStd_def, B.LoriginStd_def,
    hderiv_ev.deriv_eq, deriv_fun_add hd₁' hd₂', hderiv_ev.eq_of_nhds]; ring

private theorem exists_nonzero_at_two_origFundBasis :
    ∃ ϕ ϕPlus : ℝ → ℂ, ContDiffOn ℝ 2 ϕ (Set.Ioi 0) ∧ ContDiffOn ℝ 2 ϕPlus (Set.Ioi 0) ∧
      (∀ r > 0, scaledCanonicalSolarBackground.Lorigin 1 1 ϕ r = 0) ∧
      (∀ r > 0, scaledCanonicalSolarBackground.Lorigin 1 1 ϕPlus r = 0) ∧
      (∀ r > 0, wronskian ϕ ϕPlus r ≠ 0) ∧ ϕ 2 ≠ 0 ∧ ϕPlus 2 ≠ 0 := by
  let B := scaledCanonicalSolarBackground
  have hω : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : ∀ r > 0, 0 < B.Gamma 1 r := fun _ _ ↦ by change (0 : ℝ) < 1; norm_num
  let u₁ := B.origFundSol1 1 1; let u₂ := B.origFundSol2 1 1
  have hu₁ : ContDiffOn ℝ 2 u₁ (Set.Ioi 0) := B.contDiffOn_origFundSol1 1 1 hω hΓ
  have hu₂ : ContDiffOn ℝ 2 u₂ (Set.Ioi 0) := B.contDiffOn_origFundSol2 1 1 hω hΓ
  have hL₁ : ∀ r > 0, B.Lorigin 1 1 u₁ r = 0 :=
    fun _ hr ↦ B.Lorigin_origFundSol1_eq_zero 1 1 hr hω hΓ
  have hL₂ : ∀ r > 0, B.Lorigin 1 1 u₂ r = 0 :=
    fun _ hr ↦ B.Lorigin_origFundSol2_eq_zero 1 1 hr hω hΓ
  have hW : ∀ r > 0, wronskian u₁ u₂ r ≠ 0 :=
    fun _ hr ↦ B.wronskian_origFundSol_ne_zero 1 1 hr hω hΓ
  have hd₁ : ∀ r > 0, DifferentiableAt ℝ u₁ r := fun _ hr ↦
    (hu₁.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)
  have hd₂ : ∀ r > 0, DifferentiableAt ℝ u₂ r := fun _ hr ↦
    (hu₂.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)
  have hnot_both : ¬(u₁ 2 = 0 ∧ u₂ 2 = 0) := fun ⟨hz₁, hz₂⟩ ↦
    hW 2 (by norm_num) (by rw [wronskian_def, hz₁, hz₂]; ring)
  by_cases hz₁ : u₁ 2 = 0
  · have hz₂ : u₂ 2 ≠ 0 := fun h ↦ hnot_both ⟨hz₁, h⟩
    refine ⟨fun r ↦ u₁ r + u₂ r, u₂, hu₁.add hu₂, hu₂, fun r hr ↦ ?_, hL₂, fun r hr ↦ ?_,
      by simp [hz₁, hz₂], hz₂⟩
    · rw [Lorigin_add_of_contDiffOn B 1 1 hu₁ hu₂ hr, hL₁ r hr, hL₂ r hr, add_zero]
    · rw [wronskian_def, deriv_fun_add (hd₁ r hr) (hd₂ r hr)]
      convert hW r hr using 1; rw [wronskian_def]; ring
  · by_cases hz₂ : u₂ 2 = 0
    · refine ⟨u₁, fun r ↦ u₁ r + u₂ r, hu₁, hu₁.add hu₂, hL₁, fun r hr ↦ ?_, fun r hr ↦ ?_,
        hz₁, by simp [hz₁, hz₂]⟩
      · rw [Lorigin_add_of_contDiffOn B 1 1 hu₁ hu₂ hr, hL₁ r hr, hL₂ r hr, add_zero]
      · rw [wronskian_def, deriv_fun_add (hd₁ r hr) (hd₂ r hr)]
        convert hW r hr using 1; rw [wronskian_def]; ring
    · exact ⟨u₁, u₂, hu₁, hu₂, hL₁, hL₂, hW, hz₁, hz₂⟩

/-- Genuine-carrier counterexample refuting omission of either $R_{\mathrm{S}}^4$ or $r_s^2$ in the
single-depth modal power spectrum: on the self-gravitating `scaledCanonicalSolarBackground`
($G = (16\pi)^{-1} > 0$, $R_{\mathrm{S}} = 2$) and the probability space
`(Bool, Measure.dirac true)` at $(\omega, \ell, r_{\mathrm{obs}}, r_s) = (1, 1, 2, 2)$, there exist
global $C^2$ homogeneous solutions $(\phi, \phi^+)$ of $\mathfrak{L}_1 u = 0$ on $(0, \infty)$ with
nonvanishing Wronskian and $G_1^{\mathrm{PP}}(2, 2) \ne 0$ whose power spectrum equals
$\omega^2 R_{\mathrm{S}}^4 r_s^2 \|G_1^{\mathrm{PP}}(2, 2)\|^2$ and strictly differs from
$\omega^2 R_{\mathrm{S}}^2 \|G_1^{\mathrm{PP}}(2, 2)\|^2$,
$\omega^2 R_{\mathrm{S}}^4 \|G_1^{\mathrm{PP}}(2, 2)\|^2$, and
$\omega^2 R_{\mathrm{S}}^2 r_s^2 \|G_1^{\mathrm{PP}}(2, 2)\|^2$. -/
theorem errata_powerSpectrum_Rsun4_and_rsSq :
    let B := scaledCanonicalSolarBackground
    0 < B.G ∧ B.Rsun = 2 ∧
      IsProbabilityMeasure (Measure.dirac true) ∧
      (∫ _ : Bool, ‖(1 : ℂ)‖ ^ 2 ∂Measure.dirac true) = 1 ∧
      ∃ ϕ ϕPlus : ℝ → ℂ,
        ContDiffOn ℝ 2 ϕ (Set.Ioi 0) ∧ ContDiffOn ℝ 2 ϕPlus (Set.Ioi 0) ∧
        (∀ r > 0, B.Lorigin 1 1 ϕ r = 0) ∧ (∀ r > 0, B.Lorigin 1 1 ϕPlus r = 0) ∧
        (∀ r > 0, wronskian ϕ ϕPlus r ≠ 0) ∧
        let P := modalPowerSpectrum (Measure.dirac true)
          (fun w : Bool ↦ -Complex.I * ((1 : ℝ) : ℂ) *
            B.singleDepthModalAmp 1 1 ϕ ϕPlus 2 2 (fun _ ↦ (1 : ℂ)) w)
        let G22 := B.greenPP 1 1 ϕ ϕPlus 2 2
        G22 ≠ 0 ∧
        P = (1 : ℝ) ^ 2 * B.Rsun ^ 4 * (2 : ℝ) ^ 2 * ‖G22‖ ^ 2 ∧
        P ≠ (1 : ℝ) ^ 2 * B.Rsun ^ 2 * ‖G22‖ ^ 2 ∧
        P ≠ (1 : ℝ) ^ 2 * B.Rsun ^ 4 * ‖G22‖ ^ 2 ∧
        P ≠ (1 : ℝ) ^ 2 * B.Rsun ^ 2 * (2 : ℝ) ^ 2 * ‖G22‖ ^ 2 := by
  let B := scaledCanonicalSolarBackground
  have hG : 0 < B.G := by change 0 < 1 / (16 * Real.pi); positivity
  have hRsun : B.Rsun = 2 := rfl
  have hprob : IsProbabilityMeasure (Measure.dirac true) := inferInstance
  have hξ : (∫ _ : Bool, ‖(1 : ℂ)‖ ^ 2 ∂Measure.dirac true) = 1 := by rw [integral_dirac]; simp
  obtain ⟨ϕ, ϕPlus, hϕ, hϕPlus, hLϕ, hLϕPlus, hW, hϕ2, hϕPlus2⟩ :=
    exists_nonzero_at_two_origFundBasis
  have hΓ2 : 0 < B.Gamma 1 2 := by change (0 : ℝ) < 1; norm_num
  have hF0 : B.F0 1 2 ≠ 0 := B.F0_ne_zero_of_pos zero_lt_one (by norm_num) hΓ2
  have hFell : B.Fell 1 1 2 ≠ 0 := B.Fell_ne_zero_of_pos (ℓ := 1) zero_lt_one (by norm_num) hΓ2
  have hq1 : B.qTilde1 1 1 2 ≠ 0 := by
    rw [B.qTilde1_eq 1 1 hF0]; exact neg_ne_zero.mpr (div_ne_zero hF0 hFell)
  have hden_pos : 0 < B.c0 2 ^ 2 * B.rho0 2 * 2 ^ 2 := by
    have hc : 0 < B.c0 2 := B.c0_pos 2 (by norm_num)
    have hρ : 0 < B.rho0 2 := B.rho0_pos 2 (by norm_num)
    positivity
  have hG22 : B.greenPP 1 1 ϕ ϕPlus 2 2 ≠ 0 := by
    rw [B.greenPP_diag]
    exact div_ne_zero
      (div_ne_zero (mul_ne_zero hϕ2 hϕPlus2) (mul_ne_zero hq1 (hW 2 (by norm_num))))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos))
  have hP := B.modalPowerSpectrum_singleDepth (Measure.dirac true) 1 1 ϕ ϕPlus 2 2 hξ
  have hnorm_pos : 0 < ‖B.greenPP 1 1 ϕ ϕPlus 2 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG22)
  refine ⟨hG, hRsun, hprob, hξ, ϕ, ϕPlus, hϕ, hϕPlus, hLϕ, hLϕPlus, hW, hG22, hP, ?_, ?_, ?_⟩ <;>
    (rw [hP, hRsun]; intro heq; linarith)

end Papers.arxiv_2401_17080
