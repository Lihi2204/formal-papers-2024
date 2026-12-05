module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ticao Zhang, Dennis Hui, Mehrnaz Afshang,
   Mohammad Mozaffari, "Towards Green Communication: Soft Decoding Scheme for OOK Signals in
   Zero-Energy Devices", arXiv:2405.01785 (v1), https://arxiv.org/abs/2405.01785v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.Probability.Distributions.Rayleigh
public import PaperLib.Probability.Distributions.Rice
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2405_01785.ExactLLR
public import Papers.arxiv_2405_01785.SystemModel

import PaperLib.InformationTheory.FisherInformation.ConstellationAWGN
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Probabilistic Channel Law, Polar Jacobian Repair, and Radon–Nikodym Theorem 1

Connects the Section II-A complex baseband channel model of Ticao Zhang, Dennis Hui, Mehrnaz
Afshang, and Mohammad Mozaffari, *Towards Green Communication: Soft Decoding Scheme for OOK Signals
in Zero-Energy Devices*, `arXiv:2405.01785v1` (`main.tex`,
lines 169–172):
$$r_i(t) = h_i x_i(t) e^{j\theta_i(t)} + n_i(t), \quad
  n_i(t) \sim \mathcal{CN}(0, \sigma^2), \quad
  \theta_i(t) \sim \mathrm{Unif}[0, 2\pi],$$
to the phase-marginalized planar density (`ExactLLR.sampleAmplitudeLikelihood`, Equations (2)–(3),
`main.tex:221-238`), the true 1D Rician/Rayleigh amplitude laws (`ProbabilityTheory.riceMeasure`,
`ProbabilityTheory.rayleighMeasure`), non-normalization proofs for Equations (2)–(3) as 1D
amplitude PDFs with sharp Rician/Rayleigh repairs, and the $2T$-sample Radon–Nikodym and Bayes
posterior forms of Theorem 1, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_01785

open MeasureTheory Complex
open scoped ENNReal

noncomputable section

/-! ### Part 1: Complex Channel Law & Phase Marginalization -/

/-- Uniform transmitter-phase probability measure on `(0, 2 * π]` (Section II-A, line 172). -/
def uniformPhaseMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Set.Ioc 0 (2 * Real.pi))

theorem uniformPhaseMeasure_def :
    uniformPhaseMeasure =
      ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Set.Ioc 0 (2 * Real.pi)) := by rfl

instance instIsProbabilityMeasureUniformPhaseMeasure :
    IsProbabilityMeasure uniformPhaseMeasure := by
  refine ⟨?_⟩
  rw [uniformPhaseMeasure_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    one_div_mul_cancel (by positivity), ENNReal.ofReal_one]

theorem isProbabilityMeasure_uniformPhaseMeasure :
    IsProbabilityMeasure uniformPhaseMeasure := inferInstance

/-- Conditional complex channel law for $r = h a e^{j\theta} + n$, $n \sim \mathcal{CN}(0,\sigma^2)$
given transmitter phase $\theta$ (Section II-A, lines 171–172). -/
def sampleComplexLawGivenPhase (σ : ℝ) (h : ℂ) (a θ : ℝ) : Measure ℂ :=
  InformationTheory.complexGaussian1D
    (h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (σ ^ 2)

theorem sampleComplexLawGivenPhase_def (σ : ℝ) (h : ℂ) (a θ : ℝ) :
    sampleComplexLawGivenPhase σ h a θ =
      InformationTheory.complexGaussian1D
        (h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (σ ^ 2) := by rfl

/-- Given transmitter phase $\theta$, the received sample amplitude $|r|$ follows the Rician law
with noncentrality $|a| \|h\|$ and scale $\sigma / \sqrt{2}$. -/
theorem map_norm_sampleComplexLawGivenPhase {σ : ℝ} (hσ : 0 < σ) (h : ℂ) (a θ : ℝ) :
    (sampleComplexLawGivenPhase σ h a θ).map (fun z : ℂ ↦ ‖z‖) =
      ProbabilityTheory.riceMeasure (|a| * ‖h‖) (σ / Real.sqrt 2) := by
  let m : ℂ := h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hcomp : (fun z : ℂ ↦ ‖z‖) = (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) ∘
      InformationTheory.complexToR2 := funext fun z ↦ (InformationTheory.norm_complexToR2 z).symm
  have hσ2 : σ ^ 2 / 2 = (σ / Real.sqrt 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : ‖InformationTheory.complexToR2 m‖ = |a| * ‖h‖ := by
    rw [InformationTheory.norm_complexToR2]
    dsimp [m]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_comm]
  rw [sampleComplexLawGivenPhase_def, hcomp,
    ← Measure.map_map continuous_norm.measurable InformationTheory.complexToR2.measurable,
    InformationTheory.map_complexToR2_complexGaussian1D m (sq_nonneg σ), hσ2,
    ProbabilityTheory.map_norm_multivariateGaussian_eq_riceMeasure _
      (div_pos hσ (Real.sqrt_pos.mpr two_pos)), hnorm]

private lemma measurable_sampleComplexLawGivenPhase (σ : ℝ) (h : ℂ) (a : ℝ) :
    Measurable (sampleComplexLawGivenPhase σ h a) := by
  have hm : Continuous fun θ : ℝ ↦ h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by fun_prop
  by_cases hσ : σ = 0
  · subst hσ
    rw [show sampleComplexLawGivenPhase 0 h a = fun θ : ℝ ↦
        Measure.dirac (h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) from funext fun θ ↦ by
      rw [sampleComplexLawGivenPhase_def, zero_pow two_ne_zero,
        InformationTheory.complexGaussian1D_zero_var]]
    exact Measure.measurable_dirac.comp hm.measurable
  · have hv : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    rw [show sampleComplexLawGivenPhase σ h a = fun θ : ℝ ↦
        volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal
          (InformationTheory.complexAWGNKernelDensity (σ ^ 2)
            (z - h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) from funext fun θ ↦ by
      rw [sampleComplexLawGivenPhase_def, InformationTheory.complexGaussian1D_eq_withDensity _ hv]]
    refine measurable_withDensity ?_
    exact ((InformationTheory.continuous_complexAWGNKernelDensity (σ ^ 2)).comp
      (continuous_snd.sub (hm.comp continuous_fst))).measurable.ennreal_ofReal

/-- Phase-marginalized complex channel law of a received sample $r$
(Section II-A, lines 171–172). -/
def sampleComplexLaw (σ : ℝ) (h : ℂ) (a : ℝ) : Measure ℂ :=
  uniformPhaseMeasure.bind (fun θ ↦ sampleComplexLawGivenPhase σ h a θ)

theorem sampleComplexLaw_def (σ : ℝ) (h : ℂ) (a : ℝ) :
    sampleComplexLaw σ h a =
      uniformPhaseMeasure.bind (fun θ ↦ sampleComplexLawGivenPhase σ h a θ) := by rfl

theorem isProbabilityMeasure_sampleComplexLaw (σ : ℝ) (h : ℂ) (a : ℝ) :
    IsProbabilityMeasure (sampleComplexLaw σ h a) := by
  refine ⟨?_⟩
  rw [sampleComplexLaw_def, Measure.bind_apply MeasurableSet.univ
    (measurable_sampleComplexLawGivenPhase σ h a).aemeasurable]
  simp_rw [show ∀ θ : ℝ, sampleComplexLawGivenPhase σ h a θ Set.univ = 1 from fun θ ↦ by
    rw [sampleComplexLawGivenPhase_def]; exact measure_univ, lintegral_one, measure_univ]

private lemma phase_integral_complexAWGNKernelDensity (σ : ℝ) (h : ℂ) (a : ℝ) (z : ℂ) (φ : ℝ) :
    (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), InformationTheory.complexAWGNKernelDensity (σ ^ 2)
          ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
            h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (1 / (Real.pi * σ ^ 2)) * Real.exp (-(‖z‖ ^ 2 + a ^ 2 * ‖h‖ ^ 2) / σ ^ 2) *
        Real.besselI 0 (2 * a * ‖z‖ * ‖h‖ / σ ^ 2) := by
  have hcongr : ∀ θ : ℝ,
      InformationTheory.complexAWGNKernelDensity (σ ^ 2)
        ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
          h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((1 / (Real.pi * σ ^ 2)) * Real.exp (-(‖z‖ ^ 2 + a ^ 2 * ‖h‖ ^ 2) / σ ^ 2)) *
        Real.exp ((2 * a * ‖z‖ * ‖h‖ / σ ^ 2) * Real.cos (φ - θ - h.arg)) := fun θ ↦ by
    rw [InformationTheory.complexAWGNKernelDensity_apply, Complex.normSq_eq_norm_sq,
      norm_polar_sub_sq ‖z‖ a h φ θ,
      show -(‖z‖ ^ 2 + a ^ 2 * ‖h‖ ^ 2 - 2 * a * ‖z‖ * ‖h‖ * Real.cos (φ - θ - h.arg)) / σ ^ 2 =
        -(‖z‖ ^ 2 + a ^ 2 * ‖h‖ ^ 2) / σ ^ 2 +
          (2 * a * ‖z‖ * ‖h‖ / σ ^ 2) * Real.cos (φ - θ - h.arg) by ring,
      Real.exp_add, one_div]
    ring
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const_mul,
    (integral_exp_mul_cos_sub (2 * a * ‖z‖ * ‖h‖ / σ ^ 2) h.arg φ).1.trans
      (integral_exp_mul_cos_sub (2 * a * ‖z‖ * ‖h‖ / σ ^ 2) h.arg φ).2]
  calc (1 / (2 * Real.pi)) *
        (((1 / (Real.pi * σ ^ 2)) * Real.exp (-(‖z‖ ^ 2 + a ^ 2 * ‖h‖ ^ 2) / σ ^ 2)) *
          (2 * Real.pi * Real.besselI 0 (2 * a * ‖z‖ * ‖h‖ / σ ^ 2)))
      = ((1 / (2 * Real.pi)) * (2 * Real.pi)) *
          ((1 / (Real.pi * σ ^ 2)) * Real.exp (-(‖z‖ ^ 2 + a ^ 2 * ‖h‖ ^ 2) / σ ^ 2) *
            Real.besselI 0 (2 * a * ‖z‖ * ‖h‖ / σ ^ 2)) := by ring
    _ = _ := by rw [one_div_mul_cancel (by positivity : 2 * Real.pi ≠ 0), one_mul]

private lemma sampleAmplitudeLikelihood_eq_phase_integral (σ : ℝ) (h : ℂ) (a : ℝ) (z : ℂ) :
    sampleAmplitudeLikelihood σ h a z =
      (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), InformationTheory.complexAWGNKernelDensity (σ ^ 2)
          (z - h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have harg := phase_integral_complexAWGNKernelDensity σ h a z z.arg
  rw [Complex.norm_mul_exp_arg_mul_I z] at harg
  rw [harg]
  have hdef : sampleAmplitudeLikelihood σ h a z =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / (Real.pi * σ ^ 2)) *
          Real.exp (-‖(‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
              h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 / σ ^ 2) *
          uniformPhaseDensity * uniformPhaseDensity := rfl
  rw [hdef]
  have hinner : ∀ φ : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / (Real.pi * σ ^ 2)) *
          Real.exp (-‖(‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
              h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 / σ ^ 2) *
          uniformPhaseDensity * uniformPhaseDensity) =
      ((1 / (Real.pi * σ ^ 2)) * Real.exp (-(‖z‖ ^ 2 + a ^ 2 * ‖h‖ ^ 2) / σ ^ 2) *
        Real.besselI 0 (2 * a * ‖z‖ * ‖h‖ / σ ^ 2)) * uniformPhaseDensity := fun φ ↦ by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    congr 1
    simp_rw [show ∀ θ : ℝ,
        (1 / (Real.pi * σ ^ 2)) *
          Real.exp (-‖(‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
              h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 / σ ^ 2) =
        InformationTheory.complexAWGNKernelDensity (σ ^ 2)
          ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
            h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) from fun θ ↦ by
      rw [InformationTheory.complexAWGNKernelDensity_apply, Complex.normSq_eq_norm_sq, one_div]]
    rw [mul_comm, uniformPhaseDensity_def, phase_integral_complexAWGNKernelDensity σ h a z φ]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_uniformPhaseDensity, mul_one]

/-- The paper's `sampleAmplitudeLikelihood` (Equations (2)–(3), `main.tex:221-238`) is the exact
2D complex-plane Lebesgue density of `sampleComplexLaw σ h a`. -/
theorem sampleComplexLaw_eq_withDensity {σ : ℝ} (hσ : 0 < σ) (h : ℂ) (a : ℝ) :
    sampleComplexLaw σ h a =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (sampleAmplitudeLikelihood σ h a z)) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let k : ℝ → ℂ → ℝ := fun θ z ↦ InformationTheory.complexAWGNKernelDensity (σ ^ 2)
    (z - h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hk_cont : Continuous k.uncurry :=
    (InformationTheory.continuous_complexAWGNKernelDensity (σ ^ 2)).comp
      (continuous_snd.sub (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))))
  have hlaw : sampleComplexLaw σ h a =
      uniformPhaseMeasure.bind (fun θ ↦ volume.withDensity (fun z ↦ ENNReal.ofReal (k θ z))) := by
    rw [sampleComplexLaw_def]; congr 1; funext θ
    rw [sampleComplexLawGivenPhase_def, InformationTheory.complexGaussian1D_eq_withDensity _ hv]
  rw [hlaw, Measure.bind_withDensity uniformPhaseMeasure volume hk_cont.measurable.ennreal_ofReal]
  congr 1; funext z
  rw [uniformPhaseMeasure_def, lintegral_smul_measure, smul_eq_mul]
  have hint_z : IntegrableOn (fun θ : ℝ ↦ k θ z) (Set.Ioc 0 (2 * Real.pi)) :=
    ((hk_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hnonneg : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), 0 ≤ k θ z :=
    ae_of_all _ fun θ ↦ InformationTheory.complexAWGNKernelDensity_nonneg hv.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_z hnonneg, ← ENNReal.ofReal_mul (by positivity),
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← sampleAmplitudeLikelihood_eq_phase_integral σ h a z]

/-! ### Part 2: Exact 1D Rician/Rayleigh Amplitude Law & Polar Jacobian Relation -/

/-- Exact 1D received sample amplitude law (pushforward of `sampleComplexLaw` along `z ↦ ‖z‖`). -/
def sampleAmplitudeLaw (σ : ℝ) (h : ℂ) (a : ℝ) : Measure ℝ :=
  (sampleComplexLaw σ h a).map (fun z : ℂ ↦ ‖z‖)

theorem sampleAmplitudeLaw_def (σ : ℝ) (h : ℂ) (a : ℝ) :
    sampleAmplitudeLaw σ h a = (sampleComplexLaw σ h a).map (fun z : ℂ ↦ ‖z‖) := by rfl

/-- The exact 1D amplitude law is `ProbabilityTheory.riceMeasure (|a| * ‖h‖) (σ / √2)`. -/
theorem sampleAmplitudeLaw_eq_riceMeasure {σ : ℝ} (hσ : 0 < σ) (h : ℂ) (a : ℝ) :
    sampleAmplitudeLaw σ h a = ProbabilityTheory.riceMeasure (|a| * ‖h‖) (σ / Real.sqrt 2) := by
  rw [sampleAmplitudeLaw_def, sampleComplexLaw_def,
    Measure.map_bind (measurable_sampleComplexLawGivenPhase σ h a).aemeasurable
      continuous_norm.measurable.aemeasurable]
  simp_rw [map_norm_sampleComplexLawGivenPhase hσ h a, Measure.bind_const, measure_univ, one_smul]

/-- Active-chip ($a = 1$) 1D amplitude law is Rician with noncentrality `‖h‖`, scale `σ / √2`. -/
theorem sampleAmplitudeLaw_one {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    sampleAmplitudeLaw σ h 1 = ProbabilityTheory.riceMeasure ‖h‖ (σ / Real.sqrt 2) := by
  rw [sampleAmplitudeLaw_eq_riceMeasure hσ h 1, abs_one, one_mul]

/-- Inactive-chip ($a = 0$) 1D amplitude law is Rayleigh with scale `σ / √2`. -/
theorem sampleAmplitudeLaw_zero {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    sampleAmplitudeLaw σ h 0 = ProbabilityTheory.rayleighMeasure (σ / Real.sqrt 2) := by
  rw [sampleAmplitudeLaw_eq_riceMeasure hσ h 0, abs_zero, zero_mul,
    ProbabilityTheory.riceMeasure_zero_noncentrality]

theorem isProbabilityMeasure_sampleAmplitudeLaw {σ : ℝ} (hσ : 0 < σ) (h : ℂ) (a : ℝ) :
    IsProbabilityMeasure (sampleAmplitudeLaw σ h a) := by
  rw [sampleAmplitudeLaw_eq_riceMeasure hσ h a]
  exact ProbabilityTheory.isProbabilityMeasure_riceMeasure (by positivity) (by positivity)

/-- Polar Jacobian relation for nonzero complex received sample $r \ne 0$ in the active chip. -/
theorem ricePDFReal_norm_eq_two_pi_mul {σ : ℝ} (hσ : 0 < σ) (h : ℂ) {r : ℂ} (hr : r ≠ 0) :
    ProbabilityTheory.ricePDFReal ‖h‖ (σ / Real.sqrt 2) ‖r‖ =
      2 * Real.pi * ‖r‖ * sampleAmplitudeLikelihood σ h 1 r := by
  rw [ProbabilityTheory.ricePDFReal_of_pos (norm_nonneg h) (div_pos hσ (Real.sqrt_pos.mpr two_pos))
      (norm_pos_iff.mpr hr),
    sampleAmplitudeLikelihood_one_eq_besselI, div_pow, Real.sq_sqrt (by norm_num)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hσ0 : σ ≠ 0 := hσ.ne'
  rw [show ‖r‖ / (σ ^ 2 / 2) = 2 * Real.pi * ‖r‖ * (1 / (Real.pi * σ ^ 2)) by
      field_simp [hpi, hσ0],
    show -(‖r‖ ^ 2 + ‖h‖ ^ 2) / (2 * (σ ^ 2 / 2)) = -(‖r‖ ^ 2 + ‖h‖ ^ 2) / σ ^ 2 by
      field_simp [hσ0],
    show ‖r‖ * ‖h‖ / (σ ^ 2 / 2) = 2 * ‖r‖ * ‖h‖ / σ ^ 2 by field_simp [hσ0]]
  ring

/-- Polar Jacobian relation for nonzero complex received sample $r \ne 0$ in the inactive chip. -/
theorem rayleighPDFReal_norm_eq_two_pi_mul {σ : ℝ} (hσ : 0 < σ) (h : ℂ) {r : ℂ} (hr : r ≠ 0) :
    ProbabilityTheory.rayleighPDFReal (σ / Real.sqrt 2) ‖r‖ =
      2 * Real.pi * ‖r‖ * sampleAmplitudeLikelihood σ h 0 r := by
  rw [ProbabilityTheory.rayleighPDFReal_of_pos (div_pos hσ (Real.sqrt_pos.mpr two_pos))
      (norm_pos_iff.mpr hr),
    sampleAmplitudeLikelihood_zero_eq, div_pow, Real.sq_sqrt (by norm_num)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp [hpi, hσ0]

/-- Polar Jacobian relation between the true 1D Rician PDF and Equation (2) at
radius $\rho > 0$. -/
theorem ricePDFReal_eq_two_pi_mul_sampleAmplitudeLikelihood_one {σ : ℝ} (hσ : 0 < σ) (h : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ProbabilityTheory.ricePDFReal ‖h‖ (σ / Real.sqrt 2) ρ =
      2 * Real.pi * ρ * sampleAmplitudeLikelihood σ h 1 (ρ : ℂ) := by
  simpa only [Complex.norm_of_nonneg hρ.le] using
    ricePDFReal_norm_eq_two_pi_mul hσ h (Complex.ofReal_ne_zero.mpr hρ.ne')

/-- Polar Jacobian relation between the true 1D Rayleigh PDF and Equation (3) at
radius $\rho > 0$. -/
theorem rayleighPDFReal_eq_two_pi_mul_sampleAmplitudeLikelihood_zero {σ : ℝ} (hσ : 0 < σ) (h : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ProbabilityTheory.rayleighPDFReal (σ / Real.sqrt 2) ρ =
      2 * Real.pi * ρ * sampleAmplitudeLikelihood σ h 0 (ρ : ℂ) := by
  simpa only [Complex.norm_of_nonneg hρ.le] using
    rayleighPDFReal_norm_eq_two_pi_mul hσ h (Complex.ofReal_ne_zero.mpr hρ.ne')

/-! ### Part 3: Non-Normalization of Eqs. (2)–(3) as 1D Amplitude PDFs & Sharp Repair -/

private lemma inv_pi_sq_mul_sqrt_gaussian {σ : ℝ} (hσ : 0 < σ) :
    (1 / (Real.pi * σ ^ 2)) * Real.sqrt (Real.pi / (1 / σ ^ 2)) = 1 / (σ * Real.sqrt Real.pi) := by
  rw [show Real.pi / (1 / σ ^ 2) = Real.pi * σ ^ 2 by rw [one_div, div_inv_eq_mul],
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le, mul_comm (Real.sqrt Real.pi) σ]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc (1 / (Real.pi * σ ^ 2)) * (σ * Real.sqrt Real.pi)
      = (σ * Real.sqrt Real.pi) / ((Real.sqrt Real.pi * Real.sqrt Real.pi) * σ ^ 2) := by
          nth_rw 1 [(Real.mul_self_sqrt Real.pi_pos.le).symm]; ring
    _ = 1 / (σ * Real.sqrt Real.pi) := by field_simp [hσ.ne', hsqrt]

private lemma one_lt_sqrt_pi : 1 < Real.sqrt Real.pi := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])

/-- Exact integral of Equation (3) (`\label{eq:p0}`, `main.tex:233-238`) over $(0, \infty)$:
it integrates to $\frac{1}{2\sigma\sqrt{\pi}}$ rather than $1$. -/
theorem integral_Ioi_sampleAmplitudeLikelihood_zero {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    ∫ ρ in Set.Ioi (0 : ℝ), sampleAmplitudeLikelihood σ h 0 (ρ : ℂ) =
      1 / (2 * σ * Real.sqrt Real.pi) := by
  simp_rw [show ∀ ρ : ℝ, sampleAmplitudeLikelihood σ h 0 (ρ : ℂ) =
      (1 / (Real.pi * σ ^ 2)) * Real.exp (-(1 / σ ^ 2) * ρ ^ 2) from fun ρ ↦ by
    rw [sampleAmplitudeLikelihood_zero_eq,
      show -‖(ρ : ℂ)‖ ^ 2 / σ ^ 2 = -(1 / σ ^ 2) * ρ ^ 2 by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring]]
  rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi (1 / σ ^ 2),
    mul_div_assoc', inv_pi_sq_mul_sqrt_gaussian hσ]
  ring

/-- Non-normalization of Equation (3) as a 1D amplitude PDF on $(0, \infty)$ for
any $\sigma \ne \frac{1}{2\sqrt{\pi}}$. -/
theorem eq_p0_not_amplitude_pdf {σ : ℝ} (hσ : 0 < σ)
    (hσ_ne : σ ≠ 1 / (2 * Real.sqrt Real.pi)) (h : ℂ) :
    (∫ ρ in Set.Ioi (0 : ℝ), sampleAmplitudeLikelihood σ h 0 (ρ : ℂ)) ≠ 1 := by
  rw [integral_Ioi_sampleAmplitudeLikelihood_zero hσ h]
  intro heq
  apply hσ_ne
  have hmul : 2 * σ * Real.sqrt Real.pi = 1 := ((div_eq_one_iff_eq (by positivity)).mp heq).symm
  field_simp; linarith

/-- Concrete AWGN counterexample ($\sigma = 1, h = 1$) showing Equation (3) is
not a 1D amplitude PDF. -/
theorem eq_p0_not_amplitude_pdf_awgn :
    (∫ ρ in Set.Ioi (0 : ℝ), sampleAmplitudeLikelihood 1 (1 : ℂ) 0 (ρ : ℂ)) ≠ 1 :=
  eq_p0_not_amplitude_pdf one_pos (by
    have hlt : 1 / (2 * Real.sqrt Real.pi) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [one_lt_sqrt_pi]
    exact hlt.ne') 1

/-- Upper bound on the $(0, \infty)$ integral of Equation (2) (`\label{eq:p1}`, `main.tex:223-227`):
$\int_0^\infty P(|r| = \rho \mid \bar{x} = 1, h) \, d\rho \le \frac{1}{\sigma \sqrt{\pi}}$. -/
theorem integral_Ioi_sampleAmplitudeLikelihood_one_le {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    ∫ ρ in Set.Ioi (0 : ℝ), sampleAmplitudeLikelihood σ h 1 (ρ : ℂ) ≤
      1 / (σ * Real.sqrt Real.pi) := by
  let g : ℝ → ℝ := fun ρ ↦ (1 / (Real.pi * σ ^ 2)) * Real.exp (-(ρ - ‖h‖) ^ 2 / σ ^ 2)
  have hg_eq : ∀ ρ : ℝ, Real.exp (-(ρ - ‖h‖) ^ 2 / σ ^ 2) =
      Real.exp (-(1 / σ ^ 2) * (ρ - ‖h‖) ^ 2) := fun ρ ↦ by congr 1; ring
  have hg_int : Integrable g := by
    dsimp [g]; simp_rw [hg_eq]
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).comp_sub_right
      ‖h‖).const_mul _
  have hbound : ∀ ρ ∈ Set.Ioi (0 : ℝ), sampleAmplitudeLikelihood σ h 1 (ρ : ℂ) ≤ g ρ :=
    fun ρ hρ ↦ by
      have hρ0 : 0 ≤ ρ := le_of_lt hρ
      rw [sampleAmplitudeLikelihood_one_eq_besselI, Complex.norm_of_nonneg hρ0]
      have hb0 : 0 ≤ 2 * ρ * ‖h‖ / σ ^ 2 := by positivity
      have hb : Real.besselI 0 (2 * ρ * ‖h‖ / σ ^ 2) ≤ Real.exp (2 * ρ * ‖h‖ / σ ^ 2) :=
        (le_abs_self _).trans ((Real.abs_besselI_zero_le_exp_abs _).trans_eq
          (by rw [abs_of_nonneg hb0]))
      refine (mul_le_mul_of_nonneg_left hb (by positivity :
        0 ≤ (1 / (Real.pi * σ ^ 2)) * Real.exp (-(ρ ^ 2 + ‖h‖ ^ 2) / σ ^ 2))).trans_eq ?_
      dsimp [g]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hf_cont : Continuous fun ρ : ℝ ↦ sampleAmplitudeLikelihood σ h 1 (ρ : ℂ) := by
    rw [show (fun ρ : ℝ ↦ sampleAmplitudeLikelihood σ h 1 (ρ : ℂ)) = fun ρ : ℝ ↦
        (1 / (Real.pi * σ ^ 2)) * Real.exp (-(|ρ| ^ 2 + ‖h‖ ^ 2) / σ ^ 2) *
          Real.besselI 0 (2 * |ρ| * ‖h‖ / σ ^ 2) from funext fun ρ ↦ by
      rw [sampleAmplitudeLikelihood_one_eq_besselI, Complex.norm_real, Real.norm_eq_abs]]
    have hI0 : Continuous (Real.besselI (0 : ℕ)) := Real.continuous_besselI_natCast 0
    simp only [Nat.cast_zero] at hI0
    exact (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_abs.pow 2).add continuous_const).neg.div_const (σ ^ 2)))).mul
      (hI0.comp (((continuous_const.mul continuous_abs).mul continuous_const).div_const (σ ^ 2)))
  have hf_int : IntegrableOn (fun ρ : ℝ ↦ sampleAmplitudeLikelihood σ h 1 (ρ : ℂ))
      (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' hg_int.integrableOn hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Real.norm_of_nonneg (sampleAmplitudeLikelihood_one_pos hσ.ne' h (ρ : ℂ)).le]
    exact hbound ρ hρ
  refine ((setIntegral_mono_on hf_int hg_int.integrableOn measurableSet_Ioi hbound).trans
    (setIntegral_le_integral hg_int (ae_of_all _ fun ρ ↦ by dsimp [g]; positivity))).trans_eq ?_
  dsimp [g]
  simp_rw [hg_eq]
  rw [MeasureTheory.integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(1 / σ ^ 2) * x ^ 2)) ‖h‖,
    integral_gaussian (1 / σ ^ 2), inv_pi_sq_mul_sqrt_gaussian hσ]

/-- Non-normalization of Equation (2) as a 1D amplitude PDF on $(0, \infty)$ for
any $\sigma > \frac{1}{\sqrt{\pi}}$. -/
theorem eq_p1_not_amplitude_pdf {σ : ℝ} (hσ : 1 / Real.sqrt Real.pi < σ) (h : ℂ) :
    (∫ ρ in Set.Ioi (0 : ℝ), sampleAmplitudeLikelihood σ h 1 (ρ : ℂ)) ≠ 1 := by
  have hσ_pos : 0 < σ := lt_trans (by positivity) hσ
  have hlt : 1 / (σ * Real.sqrt Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]
    calc (1 : ℝ) = (1 / Real.sqrt Real.pi) * Real.sqrt Real.pi :=
          (one_div_mul_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne').symm
      _ < σ * Real.sqrt Real.pi := mul_lt_mul_of_pos_right hσ (Real.sqrt_pos.mpr Real.pi_pos)
  exact ((integral_Ioi_sampleAmplitudeLikelihood_one_le hσ_pos h).trans_lt hlt).ne

/-- Concrete AWGN counterexample ($\sigma = 1, h = 1$) showing Equation (2) is
not a 1D amplitude PDF. -/
theorem eq_p1_not_amplitude_pdf_awgn :
    (∫ ρ in Set.Ioi (0 : ℝ), sampleAmplitudeLikelihood 1 (1 : ℂ) 1 (ρ : ℂ)) ≠ 1 :=
  eq_p1_not_amplitude_pdf ((div_lt_one (Real.sqrt_pos.mpr Real.pi_pos)).mpr one_lt_sqrt_pi) 1

/-- Sharp normalization repair for Equation (2): the true Rician amplitude PDF integrates to `1` on
$(0, \infty)$. -/
theorem integral_Ioi_ricePDFReal_eq_one {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    ∫ ρ in Set.Ioi (0 : ℝ), ProbabilityTheory.ricePDFReal ‖h‖ (σ / Real.sqrt 2) ρ = 1 := by
  rw [← integral_indicator measurableSet_Ioi,
    show Set.indicator (Set.Ioi (0 : ℝ)) (ProbabilityTheory.ricePDFReal ‖h‖ (σ / Real.sqrt 2)) =
      ProbabilityTheory.ricePDFReal ‖h‖ (σ / Real.sqrt 2) from funext fun ρ ↦ by
        by_cases hρ : 0 < ρ
        · exact Set.indicator_of_mem hρ _
        · rw [Set.indicator_of_notMem hρ, ProbabilityTheory.ricePDFReal_of_nonpos (not_lt.mp hρ)]]
  exact ProbabilityTheory.integral_ricePDFReal (norm_nonneg h)
    (div_pos hσ (Real.sqrt_pos.mpr two_pos))

/-- Sharp normalization repair for Equation (3): the true Rayleigh amplitude PDF integrates to `1`
on $(0, \infty)$. -/
theorem integral_Ioi_rayleighPDFReal_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ ρ in Set.Ioi (0 : ℝ), ProbabilityTheory.rayleighPDFReal (σ / Real.sqrt 2) ρ = 1 := by
  simpa only [ProbabilityTheory.ricePDFReal_zero_noncentrality, norm_zero] using
    integral_Ioi_ricePDFReal_eq_one hσ (0 : ℂ)

/-! ### Part 4: Joint $2T$-Sample Amplitude Law, Radon–Nikodym Derivative, and Theorem 1 -/

/-- Joint $2T$-sample amplitude product probability measure over one Manchester bit period. -/
def bitPeriodAmplitudeLaw {T : ℕ} (σ : ℝ) (h : ℂ) (b : Bool) : Measure (Fin (2 * T) → ℝ) :=
  Measure.pi (fun s : Fin (2 * T) ↦ sampleAmplitudeLaw σ h (manchesterBitWaveform b s))

theorem bitPeriodAmplitudeLaw_def {T : ℕ} (σ : ℝ) (h : ℂ) (b : Bool) :
    bitPeriodAmplitudeLaw (T := T) σ h b =
      Measure.pi (fun s : Fin (2 * T) ↦ sampleAmplitudeLaw σ h (manchesterBitWaveform b s)) := by
  rfl

theorem isProbabilityMeasure_bitPeriodAmplitudeLaw {T : ℕ} {σ : ℝ} (hσ : 0 < σ) (h : ℂ)
    (b : Bool) :
    IsProbabilityMeasure (bitPeriodAmplitudeLaw (T := T) σ h b) := by
  let _ : ∀ s : Fin (2 * T),
      IsProbabilityMeasure (sampleAmplitudeLaw σ h (manchesterBitWaveform b s)) :=
    fun s ↦ isProbabilityMeasure_sampleAmplitudeLaw hσ h (manchesterBitWaveform b s)
  rw [bitPeriodAmplitudeLaw_def]; infer_instance

/-- Joint $2T$-sample amplitude Lebesgue PDF for bit `b : Bool`. -/
def bitPeriodAmplitudePDFReal {T : ℕ} (σ : ℝ) (h : ℂ) (b : Bool) (ρ : Fin (2 * T) → ℝ) : ℝ :=
  ∏ s : Fin (2 * T),
    ProbabilityTheory.ricePDFReal (manchesterBitWaveform b s * ‖h‖) (σ / Real.sqrt 2) (ρ s)

theorem bitPeriodAmplitudePDFReal_def {T : ℕ} (σ : ℝ) (h : ℂ) (b : Bool) (ρ : Fin (2 * T) → ℝ) :
    bitPeriodAmplitudePDFReal σ h b ρ =
      ∏ s : Fin (2 * T), ProbabilityTheory.ricePDFReal
        (manchesterBitWaveform b s * ‖h‖) (σ / Real.sqrt 2) (ρ s) := by rfl

private lemma continuous_besselI_zero_weight (σ : ℝ) (h : ℂ) :
    Continuous fun x : ℝ ↦ Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2) := by
  have hI0 : Continuous (Real.besselI (0 : ℕ)) := Real.continuous_besselI_natCast 0
  simp only [Nat.cast_zero] at hI0
  exact continuous_const.mul (hI0.comp (by fun_prop))

private lemma riceMeasure_eq_withDensity_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    ProbabilityTheory.riceMeasure ‖h‖ (σ / Real.sqrt 2) =
      (ProbabilityTheory.rayleighMeasure (σ / Real.sqrt 2)).withDensity
        (fun x : ℝ ↦ ENNReal.ofReal
          (Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2))) := by
  have hσs : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr two_pos)
  rw [ProbabilityTheory.riceMeasure_def, ProbabilityTheory.rayleighMeasure_def,
    ← MeasureTheory.withDensity_mul volume
      (ProbabilityTheory.measurable_rayleighPDF (σ / Real.sqrt 2))
      (continuous_besselI_zero_weight σ h).measurable.ennreal_ofReal]
  congr 1; funext x
  rw [Pi.mul_apply, ProbabilityTheory.ricePDF_eq_ofReal, ProbabilityTheory.rayleighPDF_eq_ofReal,
    ← ENNReal.ofReal_mul (ProbabilityTheory.rayleighPDFReal_nonneg _ _)]
  congr 1
  by_cases hx : 0 < x
  · rw [ProbabilityTheory.ricePDFReal_of_pos (norm_nonneg h) hσs hx,
      ProbabilityTheory.rayleighPDFReal_of_pos hσs hx, div_pow, Real.sq_sqrt (by norm_num),
      show -(x ^ 2 + ‖h‖ ^ 2) / (2 * (σ ^ 2 / 2)) =
        -x ^ 2 / (2 * (σ ^ 2 / 2)) + (-‖h‖ ^ 2 / σ ^ 2) by field_simp [hσ.ne']; ring,
      Real.exp_add, show x * ‖h‖ / (σ ^ 2 / 2) = 2 * x * ‖h‖ / σ ^ 2 by field_simp [hσ.ne']]
    ring
  · rw [ProbabilityTheory.ricePDFReal_of_nonpos (not_lt.mp hx),
      ProbabilityTheory.rayleighPDFReal_of_nonpos (not_lt.mp hx), zero_mul]

private lemma rayleighMeasure_eq_withDensity_riceMeasure {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    ProbabilityTheory.rayleighMeasure (σ / Real.sqrt 2) =
      (ProbabilityTheory.riceMeasure ‖h‖ (σ / Real.sqrt 2)).withDensity
        (fun x : ℝ ↦ ENNReal.ofReal
          ((Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2))⁻¹)) := by
  have hw₁ : Measurable fun x : ℝ ↦ ENNReal.ofReal
      (Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2)) :=
    (continuous_besselI_zero_weight σ h).measurable.ennreal_ofReal
  have hw₂ : Measurable fun x : ℝ ↦ ENNReal.ofReal
      ((Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2))⁻¹) :=
    ((continuous_besselI_zero_weight σ h).inv₀ fun x ↦
      mul_ne_zero (Real.exp_ne_zero _) (Real.besselI_zero_left_pos _).ne').measurable.ennreal_ofReal
  rw [riceMeasure_eq_withDensity_rayleighMeasure hσ h, ← MeasureTheory.withDensity_mul _ hw₁ hw₂]
  have hmul :
      (fun x : ℝ ↦ ENNReal.ofReal
        (Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2))) *
      (fun x : ℝ ↦ ENNReal.ofReal
        ((Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2))⁻¹)) = 1 :=
    funext fun x ↦ by
      have hpos : 0 < Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2) :=
        mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)
      rw [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
        ENNReal.ofReal_one]
  rw [hmul, MeasureTheory.withDensity_one]

/-- The $2T$-sample amplitude law for bit `true` equals the law for bit `false` weighted by the
exact Bessel likelihood ratio (all polar Jacobian and fading-energy factors cancel). -/
theorem bitPeriodAmplitudeLaw_true_eq_withDensity_false {T : ℕ} {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    bitPeriodAmplitudeLaw (T := T) σ h true =
      (bitPeriodAmplitudeLaw (T := T) σ h false).withDensity (fun ρ ↦ ENNReal.ofReal
        ((∏ t : Fin T, Real.besselI 0 (2 * ρ (firstHalfIdx t) * ‖h‖ / σ ^ 2)) /
          (∏ t : Fin T, Real.besselI 0 (2 * ρ (secondHalfIdx t) * ‖h‖ / σ ^ 2)))) := by
  let μF : Fin (2 * T) → Measure ℝ :=
    fun s ↦ sampleAmplitudeLaw σ h (manchesterBitWaveform false s)
  let c : Fin (2 * T) → ℝ → ℝ := fun s x ↦
    if s.1 < T then Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2)
    else (Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * x * ‖h‖ / σ ^ 2))⁻¹
  let f : Fin (2 * T) → ℝ → ℝ≥0∞ := fun s x ↦ ENNReal.ofReal (c s x)
  have hc_pos : ∀ s x, 0 < c s x := fun s x ↦ by
    dsimp [c]; split_ifs
    · exact mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)
    · exact inv_pos.mpr (mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _))
  have hf_meas : ∀ s, Measurable (f s) := fun s ↦ by
    dsimp [f, c]; split_ifs
    · exact (continuous_besselI_zero_weight σ h).measurable.ennreal_ofReal
    · exact ((continuous_besselI_zero_weight σ h).inv₀ fun x ↦
        mul_ne_zero (Real.exp_ne_zero _)
          (Real.besselI_zero_left_pos _).ne').measurable.ennreal_ofReal
  have hfactor : ∀ s : Fin (2 * T),
      sampleAmplitudeLaw σ h (manchesterBitWaveform true s) = (μF s).withDensity (f s) := by
    intro s; dsimp [μF, f, c]
    by_cases hs : s.1 < T
    · have hs_eq : s = firstHalfIdx ⟨s.1, hs⟩ := Fin.ext rfl
      simp only [hs, ↓reduceIte]
      rw [hs_eq, manchesterBitWaveform_firstHalfIdx, manchesterBitWaveform_firstHalfIdx,
        manchesterFirstChip_true, manchesterFirstChip_false,
        sampleAmplitudeLaw_one hσ h, sampleAmplitudeLaw_zero hσ h]
      exact riceMeasure_eq_withDensity_rayleighMeasure hσ h
    · have hs_eq : s = secondHalfIdx ⟨s.1 - T, by omega⟩ := by
        ext; simp [coe_secondHalfIdx]; omega
      simp only [hs, ↓reduceIte]
      rw [hs_eq, manchesterBitWaveform_secondHalfIdx, manchesterBitWaveform_secondHalfIdx,
        manchesterSecondChip_true, manchesterSecondChip_false,
        sampleAmplitudeLaw_zero hσ h, sampleAmplitudeLaw_one hσ h]
      exact rayleighMeasure_eq_withDensity_riceMeasure hσ h
  have hσ_F : ∀ s, IsProbabilityMeasure (μF s) :=
    fun s ↦ isProbabilityMeasure_sampleAmplitudeLaw hσ h (manchesterBitWaveform false s)
  have hσ_T : ∀ s, SigmaFinite ((μF s).withDensity (f s)) := fun s ↦ by
    rw [← hfactor s]
    let _ := isProbabilityMeasure_sampleAmplitudeLaw hσ h (manchesterBitWaveform true s)
    infer_instance
  rw [bitPeriodAmplitudeLaw_def, bitPeriodAmplitudeLaw_def, funext hfactor,
    TauCeti.pi_withDensity μF hf_meas]
  congr 1; funext ρ
  rw [← ENNReal.ofReal_prod_of_nonneg fun s _ ↦ (hc_pos s (ρ s)).le]
  congr 1
  rw [prod_bitPeriod (fun s ↦ c s (ρ s))]
  have h1 : (∏ t : Fin T, c (firstHalfIdx t) (ρ (firstHalfIdx t))) =
      Real.exp (-‖h‖ ^ 2 / σ ^ 2) ^ T *
        ∏ t : Fin T, Real.besselI 0 (2 * ρ (firstHalfIdx t) * ‖h‖ / σ ^ 2) := by
    simp_rw [show ∀ t : Fin T, c (firstHalfIdx t) (ρ (firstHalfIdx t)) =
        Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * ρ (firstHalfIdx t) * ‖h‖ / σ ^ 2) from
      fun t ↦ by simp [c, t.2]]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : (∏ t : Fin T, c (secondHalfIdx t) (ρ (secondHalfIdx t))) =
      (Real.exp (-‖h‖ ^ 2 / σ ^ 2) ^ T *
        ∏ t : Fin T, Real.besselI 0 (2 * ρ (secondHalfIdx t) * ‖h‖ / σ ^ 2))⁻¹ := by
    simp_rw [show ∀ t : Fin T, c (secondHalfIdx t) (ρ (secondHalfIdx t)) =
        (Real.exp (-‖h‖ ^ 2 / σ ^ 2) *
          Real.besselI 0 (2 * ρ (secondHalfIdx t) * ‖h‖ / σ ^ 2))⁻¹ from
      fun t ↦ by simp [c, coe_secondHalfIdx]]
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [h1, h2, ← div_eq_mul_inv, mul_div_mul_left _ _ (pow_ne_zero T (Real.exp_ne_zero _))]

theorem bitPeriodAmplitudeLaw_true_ac_false {T : ℕ} {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    bitPeriodAmplitudeLaw (T := T) σ h true ≪ bitPeriodAmplitudeLaw (T := T) σ h false := by
  rw [bitPeriodAmplitudeLaw_true_eq_withDensity_false hσ h]
  exact withDensity_absolutelyContinuous _ _

/-- Exact Radon–Nikodym derivative of the `b = true` $2T$-sample amplitude law with respect to
the `b = false` law. -/
theorem rnDeriv_bitPeriodAmplitudeLaw {T : ℕ} {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    (bitPeriodAmplitudeLaw (T := T) σ h true).rnDeriv
        (bitPeriodAmplitudeLaw (T := T) σ h false) =ᵐ[bitPeriodAmplitudeLaw (T := T) σ h false]
      fun ρ ↦ ENNReal.ofReal
        ((∏ t : Fin T, Real.besselI 0 (2 * ρ (firstHalfIdx t) * ‖h‖ / σ ^ 2)) /
          (∏ t : Fin T, Real.besselI 0 (2 * ρ (secondHalfIdx t) * ‖h‖ / σ ^ 2))) := by
  let _ := isProbabilityMeasure_bitPeriodAmplitudeLaw (T := T) hσ h false
  rw [bitPeriodAmplitudeLaw_true_eq_withDensity_false hσ h]
  have hI0 : Continuous (Real.besselI (0 : ℕ)) := Real.continuous_besselI_natCast 0
  simp only [Nat.cast_zero] at hI0
  refine Measure.rnDeriv_withDensity _ (Measurable.ennreal_ofReal (Measurable.div ?_ ?_))
  · exact Finset.measurable_prod _ fun t _ ↦ hI0.measurable.comp
      (((measurable_const.mul (measurable_pi_apply _)).mul measurable_const).div_const _)
  · exact Finset.measurable_prod _ fun t _ ↦ hI0.measurable.comp
      (((measurable_const.mul (measurable_pi_apply _)).mul measurable_const).div_const _)

/-- Exact log Radon–Nikodym derivative recovering Theorem 1 almost everywhere on amplitude
vectors. -/
theorem log_rnDeriv_bitPeriodAmplitudeLaw {T : ℕ} {σ : ℝ} (hσ : 0 < σ) (h : ℂ) :
    ∀ᵐ ρ ∂bitPeriodAmplitudeLaw (T := T) σ h false,
      Real.log (((bitPeriodAmplitudeLaw (T := T) σ h true).rnDeriv
        (bitPeriodAmplitudeLaw (T := T) σ h false) ρ).toReal) =
      (∑ t : Fin T, Real.log (Real.besselI 0 (2 * ρ (firstHalfIdx t) * ‖h‖ / σ ^ 2))) -
        (∑ t : Fin T, Real.log (Real.besselI 0 (2 * ρ (secondHalfIdx t) * ‖h‖ / σ ^ 2))) := by
  filter_upwards [rnDeriv_bitPeriodAmplitudeLaw (T := T) hσ h] with ρ hρ
  rw [hρ]
  have hp1 : 0 < ∏ t : Fin T, Real.besselI 0 (2 * ρ (firstHalfIdx t) * ‖h‖ / σ ^ 2) :=
    Finset.prod_pos fun t _ ↦ Real.besselI_zero_left_pos _
  have hp2 : 0 < ∏ t : Fin T, Real.besselI 0 (2 * ρ (secondHalfIdx t) * ‖h‖ / σ ^ 2) :=
    Finset.prod_pos fun t _ ↦ Real.besselI_zero_left_pos _
  rw [ENNReal.toReal_ofReal (div_pos hp1 hp2).le, Real.log_div hp1.ne' hp2.ne',
    Real.log_prod fun t _ ↦ (Real.besselI_zero_left_pos _).ne',
    Real.log_prod fun t _ ↦ (Real.besselI_zero_left_pos _).ne']

/-- Bayes bit posterior from the true $2T$-sample Rician/Rayleigh amplitude PDF. -/
def amplitudeBitPosterior {T : ℕ} (p₁ σ : ℝ) (h : ℂ) (b : Bool) (r : Fin (2 * T) → ℂ) : ℝ :=
  ((if b then p₁ else 1 - p₁) * bitPeriodAmplitudePDFReal σ h b (fun s ↦ ‖r s‖)) /
    (p₁ * bitPeriodAmplitudePDFReal σ h true (fun s ↦ ‖r s‖) +
      (1 - p₁) * bitPeriodAmplitudePDFReal σ h false (fun s ↦ ‖r s‖))

theorem amplitudeBitPosterior_def {T : ℕ} (p₁ σ : ℝ) (h : ℂ) (b : Bool) (r : Fin (2 * T) → ℂ) :
    amplitudeBitPosterior p₁ σ h b r =
      ((if b then p₁ else 1 - p₁) * bitPeriodAmplitudePDFReal σ h b (fun s ↦ ‖r s‖)) /
        (p₁ * bitPeriodAmplitudePDFReal σ h true (fun s ↦ ‖r s‖) +
          (1 - p₁) * bitPeriodAmplitudePDFReal σ h false (fun s ↦ ‖r s‖)) := by rfl

/-- Posterior log-likelihood ratio from the true Rician/Rayleigh amplitude PDF. -/
def amplitudePosteriorLLR {T : ℕ} (p₁ σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) : ℝ :=
  Real.log (amplitudeBitPosterior p₁ σ h true r / amplitudeBitPosterior p₁ σ h false r)

theorem amplitudePosteriorLLR_def {T : ℕ} (p₁ σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) :
    amplitudePosteriorLLR p₁ σ h r =
      Real.log (amplitudeBitPosterior p₁ σ h true r / amplitudeBitPosterior p₁ σ h false r) := by
  rfl

private lemma bitPeriodAmplitudePDFReal_eq_jacobian_mul_likelihood {T : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (h : ℂ) (b : Bool) {r : Fin (2 * T) → ℂ} (hr : ∀ s : Fin (2 * T), r s ≠ 0) :
    bitPeriodAmplitudePDFReal σ h b (fun s ↦ ‖r s‖) =
      (∏ s : Fin (2 * T), (2 * Real.pi * ‖r s‖)) * bitPeriodLikelihood σ h b r := by
  rw [bitPeriodAmplitudePDFReal_def, prod_bitPeriod, prod_bitPeriod]
  simp_rw [manchesterBitWaveform_firstHalfIdx, manchesterBitWaveform_secondHalfIdx]
  cases b
  · rw [bitPeriodLikelihood_false_eq]
    simp_rw [manchesterFirstChip_false, manchesterSecondChip_false, zero_mul, one_mul,
      ProbabilityTheory.ricePDFReal_zero_noncentrality,
      rayleighPDFReal_norm_eq_two_pi_mul hσ h (hr _), ricePDFReal_norm_eq_two_pi_mul hσ h (hr _),
      Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  · rw [bitPeriodLikelihood_true_eq]
    simp_rw [manchesterFirstChip_true, manchesterSecondChip_true, zero_mul, one_mul,
      ProbabilityTheory.ricePDFReal_zero_noncentrality,
      ricePDFReal_norm_eq_two_pi_mul hσ h (hr _), rayleighPDFReal_norm_eq_two_pi_mul hσ h (hr _),
      Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

/-- Cancellation of polar Jacobian and fading-energy factors in the true $2T$-sample amplitude PDF
ratio. -/
theorem bitPeriodAmplitudePDFReal_ratio_eq_prod_besselI {T : ℕ} {σ : ℝ} (hσ : 0 < σ) (h : ℂ)
    {r : Fin (2 * T) → ℂ} (hr : ∀ s : Fin (2 * T), r s ≠ 0) :
    bitPeriodAmplitudePDFReal σ h true (fun s ↦ ‖r s‖) /
        bitPeriodAmplitudePDFReal σ h false (fun s ↦ ‖r s‖) =
      (∏ t : Fin T, Real.besselI 0 (2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2)) /
        (∏ t : Fin T, Real.besselI 0 (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2)) := by
  have hjac : (∏ s : Fin (2 * T), (2 * Real.pi * ‖r s‖)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ by have := norm_pos_iff.mpr (hr s); positivity
  rw [bitPeriodAmplitudePDFReal_eq_jacobian_mul_likelihood hσ h true hr,
    bitPeriodAmplitudePDFReal_eq_jacobian_mul_likelihood hσ h false hr,
    mul_div_mul_left _ _ hjac, bitPeriodLikelihood_ratio_eq_prod_besselI hσ.ne' h r]

/-- **Theorem 1 via true 1D amplitude PDFs**: under equal bit priors
$P(b_i = 1) = P(b_i = 0) = 1/2$, the missing polar-coordinate Jacobian factors $2\pi\|r_i(t)\|$
cancel identically in the Bayes posterior ratio, so `amplitudePosteriorLLR (1 / 2) σ h r` equals
`exactLLR σ h r`. -/
theorem amplitudePosteriorLLR_half_eq_exactLLR {T : ℕ} {σ : ℝ} (hσ : 0 < σ) (h : ℂ)
    {r : Fin (2 * T) → ℂ} (hr : ∀ s : Fin (2 * T), r s ≠ 0) :
    amplitudePosteriorLLR (1 / 2) σ h r = exactLLR σ h r := by
  have hjac : 0 < ∏ s : Fin (2 * T), (2 * Real.pi * ‖r s‖) :=
    Finset.prod_pos fun s _ ↦ by have := norm_pos_iff.mpr (hr s); positivity
  have hpos : ∀ b : Bool, 0 < bitPeriodAmplitudePDFReal σ h b (fun s ↦ ‖r s‖) := fun b ↦ by
    rw [bitPeriodAmplitudePDFReal_eq_jacobian_mul_likelihood hσ h b hr]
    exact mul_pos hjac (bitPeriodLikelihood_pos hσ.ne' h b r)
  have hZ : 1 / 2 * bitPeriodAmplitudePDFReal σ h true (fun s ↦ ‖r s‖) +
      (1 - 1 / 2) * bitPeriodAmplitudePDFReal σ h false (fun s ↦ ‖r s‖) ≠ 0 := by
    have := hpos true; have := hpos false; positivity
  rw [amplitudePosteriorLLR_def, amplitudeBitPosterior_def, amplitudeBitPosterior_def]
  simp only [↓reduceIte, Bool.false_eq_true, div_div_div_cancel_right₀ hZ]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
    bitPeriodAmplitudePDFReal_eq_jacobian_mul_likelihood hσ h true hr,
    bitPeriodAmplitudePDFReal_eq_jacobian_mul_likelihood hσ h false hr,
    mul_div_mul_left _ _ hjac.ne', log_bitPeriodLikelihood_ratio_eq_exactLLR hσ.ne' h r]

end

end Papers.arxiv_2405_01785
