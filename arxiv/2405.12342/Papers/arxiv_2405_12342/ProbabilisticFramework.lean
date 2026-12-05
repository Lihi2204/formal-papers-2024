module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Covington, Nan Chen, Stephen
   Wiggins, Evelyn Lunasin, "Probabilistic Eddy Identification with Uncertainty Quantification",
   arXiv:2405.12342, https://arxiv.org/abs/2405.12342. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12342.OkuboWeiss
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Probabilistic Eddy Identification, Expected Okubo–Weiss Decomposition, and Separation Theorems

This module formalizes the probabilistic eddy identification and uncertainty quantification
framework over random and finite-ensemble planar velocity fields on `EuclideanSpace ℝ (Fin 2)`
inside `Papers.arxiv_2405_12342`:

1. **Posterior mean velocity, fluctuation decomposition, and derivative commutation**:
   `posteriorMeanVel`, `velFluctuation`, `integral_velFluctuation_eq_zero`,
   `hasFDerivAt_posteriorMeanVel`, commutation of spatial partial derivatives with Bochner
   expectation, zero-mean fluctuation partial derivatives, and the finite-ensemble counterparts
   `ensembleMeanVel` and `ensembleFluctuation`.
2. **Exact expected Okubo–Weiss decomposition (general, incompressible, and finite-ensemble)**:
   pointwise fluctuation expansion `okuboWeiss_eq_mean_add_fluctuation_terms`, general expectation
   decomposition `integral_okuboWeiss_eq` and `integral_okuboWeiss_eq_add_integral_fluctuation`,
   incompressible expectation simplification `integral_okuboWeiss_of_ae_pointwiseDiv_eq_zero`, and
   finite-ensemble identity `ensembleMean_okuboWeiss_eq`.
3. **Probabilistic eddy counts, occurrence probabilities, confidence classification, and tracking**:
   `eddyCoreSet`, `eddyCoreCount`, `HasEddyCoreWithin`, `eddyOccurrenceProb`,
   `ensembleOccurrenceProb` (with unbiasedness `integral_ensembleOccurrenceProb`),
   `IsConfidenceIdentified`, `IsTrackedEddyPath`, and `trackedPathDuration`.
4. **Analytical separation witnesses on smooth solenoidal Rademacher Gaussian vortices**
   (over `TauCeti.Probability.rademacherMeasure`, formalized to demonstrate the deterministic
   underestimation phenomena of Sections 4.3–4.6): `rademacherGaussianEddy`,
   `rademacherEddyTimeSeries`, `rademacherGaussianEddy_posteriorMean_zero_and_expected_ow_neg`,
   `rademacherGaussianEddy_confidence_vs_deterministic`, and
   `rademacherGaussianEddy_lifetime_separation`.

## Main declarations

* `Papers.arxiv_2405_12342.posteriorMeanVel`, `Papers.arxiv_2405_12342.velFluctuation`,
  `Papers.arxiv_2405_12342.integral_velFluctuation_eq_zero`,
  `Papers.arxiv_2405_12342.hasFDerivAt_posteriorMeanVel`,
  `Papers.arxiv_2405_12342.ensembleMeanVel`, `Papers.arxiv_2405_12342.ensembleFluctuation`,
  `Papers.arxiv_2405_12342.fderiv_ensembleMeanVel`
* `Papers.arxiv_2405_12342.okuboWeiss_eq_mean_add_fluctuation_terms`,
  `Papers.arxiv_2405_12342.integrable_okuboWeiss`,
  `Papers.arxiv_2405_12342.integral_okuboWeiss_eq`,
  `Papers.arxiv_2405_12342.integral_okuboWeiss_eq_add_integral_fluctuation`,
  `Papers.arxiv_2405_12342.pointwiseDiv_posteriorMeanVel_eq_zero`,
  `Papers.arxiv_2405_12342.integral_okuboWeiss_of_ae_pointwiseDiv_eq_zero`,
  `Papers.arxiv_2405_12342.integral_okuboWeiss_eq_integral_mean_of_ae_pointwiseDiv_eq_zero`,
  `Papers.arxiv_2405_12342.ensembleMean_okuboWeiss_eq`
* `Papers.arxiv_2405_12342.eddyCoreSet`, `Papers.arxiv_2405_12342.eddyCoreCount`,
  `Papers.arxiv_2405_12342.HasEddyCoreWithin`,
  `Papers.arxiv_2405_12342.eddyOccurrenceProb`,
  `Papers.arxiv_2405_12342.ensembleOccurrenceProb`,
  `Papers.arxiv_2405_12342.integral_ensembleOccurrenceProb`,
  `Papers.arxiv_2405_12342.IsConfidenceIdentified`,
  `Papers.arxiv_2405_12342.IsTrackedEddyPath`, `Papers.arxiv_2405_12342.trackedPathDuration`
* `Papers.arxiv_2405_12342.rademacherGaussianEddy`,
  `Papers.arxiv_2405_12342.eddyCoreCount_gaussianEddyVel_eq_one`,
  `Papers.arxiv_2405_12342.rademacherGaussianEddy_posteriorMean_zero_and_expected_ow_neg`,
  `Papers.arxiv_2405_12342.rademacherGaussianEddy_confidence_vs_deterministic`,
  `Papers.arxiv_2405_12342.rademacherEddyTimeSeries`,
  `Papers.arxiv_2405_12342.rademacherGaussianEddy_lifetime_separation`

## Source correspondence

* Source file: `draft_PhysicaD.tex` (`arXiv:2405.12342`).
* Section 3 (, , lines 186–222):
  `posteriorMeanVel`, `velFluctuation`, `ensembleMeanVel`, `ensembleFluctuation`.
* Section 4.3 (, `\eqref{eqn:evofow}`, lines 267–286):
  `integral_okuboWeiss_eq`, `integral_okuboWeiss_eq_add_integral_fluctuation` (plus the
  analytical separation witness `rademacherGaussianEddy_posteriorMean_zero_and_expected_ow_neg`).
* Section 4.4 (lines 288–299): `eddyCoreSet`, `eddyCoreCount` (plus witnesses
  `eddyCoreCount_gaussianEddyVel_eq_one`, `integral_eddyCoreCount_rademacherGaussianEddy`).
* Section 4.5 (lines 303–318): `HasEddyCoreWithin`, `eddyOccurrenceProb`,
  `ensembleOccurrenceProb`, `integral_ensembleOccurrenceProb`, `IsConfidenceIdentified` (plus
  witness `rademacherGaussianEddy_confidence_vs_deterministic`).
* Section 4.6 (, lines 321–356): `IsTrackedEddyPath`,
  `trackedPathDuration` (plus witnesses `rademacherEddyTimeSeries`,
  `rademacherGaussianEddy_lifetime_separation`).
* Appendix E (, lines 602–644):
  `integral_velPartialUX_velFluctuation_eq_zero`, `integral_velPartialUY_velFluctuation_eq_zero`,
  `integral_velPartialVX_velFluctuation_eq_zero`, `integral_velPartialVY_velFluctuation_eq_zero`,
  `okuboWeiss_eq_mean_add_fluctuation_terms`, `integral_okuboWeiss_eq`,
  `pointwiseDiv_posteriorMeanVel_eq_zero`, `integral_okuboWeiss_of_ae_pointwiseDiv_eq_zero`,
  `integral_okuboWeiss_eq_integral_mean_of_ae_pointwiseDiv_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_12342

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Posterior Mean Velocity, Fluctuations, Ensemble Mean, and Derivative Commutation -/

section PosteriorMeanDefs
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (U : Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ω : Ω)
  (x : EuclideanSpace ℝ (Fin 2))

/-- Pointwise posterior mean velocity $\bar{u}(x) = \int_\Omega U(\omega)(x)\,d\mu(\omega)$. -/
def posteriorMeanVel : EuclideanSpace ℝ (Fin 2) := ∫ ω', U ω' x ∂μ
theorem posteriorMeanVel_def : posteriorMeanVel μ U x = ∫ ω', U ω' x ∂μ := by rfl

@[simp, grind =] theorem posteriorMeanVel_zero : posteriorMeanVel μ 0 x = 0 := by
  simp [posteriorMeanVel_def]

/-- Velocity fluctuation field $u'(\omega, x) = U(\omega)(x) - \bar{u}(x)$. -/
def velFluctuation : EuclideanSpace ℝ (Fin 2) := U ω x - posteriorMeanVel μ U x
theorem velFluctuation_def : velFluctuation μ U ω x = U ω x - posteriorMeanVel μ U x := by rfl

/-- Function-level mean-fluctuation subtraction $u'(\omega) = U(\omega) - \bar{u}$. -/
theorem velFluctuation_eq_sub : velFluctuation μ U ω = U ω - posteriorMeanVel μ U := by rfl

@[simp, grind =] theorem posteriorMeanVel_add_velFluctuation :
    posteriorMeanVel μ U x + velFluctuation μ U ω x = U ω x := add_sub_cancel _ _

end PosteriorMeanDefs

@[simp] theorem posteriorMeanVel_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : posteriorMeanVel μ (fun _ ↦ u) x = u x := by
  simp [posteriorMeanVel_def]

section PosteriorMeanCalculus
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}

/-- Under a probability measure $\mu$, the pointwise velocity fluctuation has expectation zero
whenever $\omega \mapsto U(\omega)(x)$ is integrable. -/
theorem integral_velFluctuation_eq_zero [IsProbabilityMeasure μ]
    (hU : Integrable (fun ω ↦ U ω x) μ) : ∫ ω, velFluctuation μ U ω x ∂μ = 0 := by
  simp_rw [velFluctuation_def]
  rw [integral_sub hU (integrable_const _), integral_const, probReal_univ, one_smul,
    ← posteriorMeanVel_def, sub_self]

/-- **Leibniz differentiation under expectation** for `posteriorMeanVel`: under dominated a.e.
Fréchet differentiability on $s \in \mathcal{N}(x)$, `posteriorMeanVel μ U` has Fréchet derivative
$\int_\Omega D(U(\omega))(x)\,d\mu(\omega)$ at $x$. -/
theorem hasFDerivAt_posteriorMeanVel {s : Set (EuclideanSpace ℝ (Fin 2))} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 x) (hU_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun ω ↦ U ω y) μ)
    (hU_int : Integrable (fun ω ↦ U ω x) μ)
    (hfderiv_meas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ (U ω) x) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ y ∈ s, ‖fderiv ℝ (U ω) y‖ ≤ bound ω)
    (h_bound_int : Integrable bound μ) (h_diff : ∀ᵐ ω ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (U ω) y) :
    HasFDerivAt (posteriorMeanVel μ U) (∫ ω, fderiv ℝ (U ω) x ∂μ) x := by
  rw [funext (posteriorMeanVel_def μ U)]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hU_meas hU_int hfderiv_meas h_bound
    h_bound_int (h_diff.mono fun _ hω y hy ↦ (hω y hy).hasFDerivAt)

/-- Dominated Fréchet differentiability yields differentiability of `posteriorMeanVel μ U` at $x$
and $D(\bar{u})(x) = \int_\Omega D(U(\omega))(x)\,d\mu(\omega)$. -/
theorem fderiv_posteriorMeanVel_of_dominated {s : Set (EuclideanSpace ℝ (Fin 2))} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 x) (hU_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun ω ↦ U ω y) μ)
    (hU_int : Integrable (fun ω ↦ U ω x) μ)
    (hfderiv_meas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ (U ω) x) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ y ∈ s, ‖fderiv ℝ (U ω) y‖ ≤ bound ω)
    (h_bound_int : Integrable bound μ) (h_diff : ∀ᵐ ω ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (U ω) y) :
    DifferentiableAt ℝ (posteriorMeanVel μ U) x ∧
      fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ := by
  have hd := hasFDerivAt_posteriorMeanVel hs hU_meas hU_int hfderiv_meas h_bound h_bound_int h_diff
  exact ⟨hd.differentiableAt, hd.fderiv⟩

private def fderivEntryCLM (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v)

private lemma fderivEntryCLM_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2)
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    fderivEntryCLM v i L = (L v) i := rfl

private lemma fderivEntry_posteriorMeanVel (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    (fderiv ℝ (posteriorMeanVel μ U) x v) i = ∫ ω, (fderiv ℝ (U ω) x v) i ∂μ := by
  rw [← fderivEntryCLM_apply, hfderiv, ← (fderivEntryCLM v i).integral_comp_comm hint]; rfl

/-- Expectation commutation $(\bar{u})_x(x) = \int_\Omega u_x(\omega, x)\,d\mu(\omega)$. -/
theorem velPartialUX_posteriorMeanVel
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    velPartialUX (posteriorMeanVel μ U) x = ∫ ω, velPartialUX (U ω) x ∂μ := by
  simp_rw [velPartialUX_def]; exact fderivEntry_posteriorMeanVel planarBasisX 0 hfderiv hint

/-- Expectation commutation $(\bar{u})_y(x) = \int_\Omega u_y(\omega, x)\,d\mu(\omega)$. -/
theorem velPartialUY_posteriorMeanVel
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    velPartialUY (posteriorMeanVel μ U) x = ∫ ω, velPartialUY (U ω) x ∂μ := by
  simp_rw [velPartialUY_def]; exact fderivEntry_posteriorMeanVel planarBasisY 0 hfderiv hint

/-- Expectation commutation $(\bar{v})_x(x) = \int_\Omega v_x(\omega, x)\,d\mu(\omega)$. -/
theorem velPartialVX_posteriorMeanVel
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    velPartialVX (posteriorMeanVel μ U) x = ∫ ω, velPartialVX (U ω) x ∂μ := by
  simp_rw [velPartialVX_def]; exact fderivEntry_posteriorMeanVel planarBasisX 1 hfderiv hint

/-- Expectation commutation $(\bar{v})_y(x) = \int_\Omega v_y(\omega, x)\,d\mu(\omega)$. -/
theorem velPartialVY_posteriorMeanVel
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    velPartialVY (posteriorMeanVel μ U) x = ∫ ω, velPartialVY (U ω) x ∂μ := by
  simp_rw [velPartialVY_def]; exact fderivEntry_posteriorMeanVel planarBasisY 1 hfderiv hint

private lemma velPartial_sub {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    velPartialUX (u - v) x = velPartialUX u x - velPartialUX v x ∧
    velPartialUY (u - v) x = velPartialUY u x - velPartialUY v x ∧
    velPartialVX (u - v) x = velPartialVX u x - velPartialVX v x ∧
    velPartialVY (u - v) x = velPartialVY u x - velPartialVY v x := by
  rw [sub_eq_add_neg]
  exact ⟨by rw [velPartialUX_add hu hv.neg, velPartialUX_neg, ← sub_eq_add_neg],
    by rw [velPartialUY_add hu hv.neg, velPartialUY_neg, ← sub_eq_add_neg],
    by rw [velPartialVX_add hu hv.neg, velPartialVX_neg, ← sub_eq_add_neg],
    by rw [velPartialVY_add hu hv.neg, velPartialVY_neg, ← sub_eq_add_neg]⟩

/-- Fluctuation partial derivative $u_x' = u_x - \bar{u}_x$. -/
theorem velPartialUX_velFluctuation {ω : Ω} (hU : DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x) :
    velPartialUX (velFluctuation μ U ω) x =
      velPartialUX (U ω) x - velPartialUX (posteriorMeanVel μ U) x := (velPartial_sub hU hMean).1

/-- Fluctuation partial derivative $u_y' = u_y - \bar{u}_y$. -/
theorem velPartialUY_velFluctuation {ω : Ω} (hU : DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x) :
    velPartialUY (velFluctuation μ U ω) x =
      velPartialUY (U ω) x - velPartialUY (posteriorMeanVel μ U) x := (velPartial_sub hU hMean).2.1

/-- Fluctuation partial derivative $v_x' = v_x - \bar{v}_x$. -/
theorem velPartialVX_velFluctuation {ω : Ω} (hU : DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x) :
    velPartialVX (velFluctuation μ U ω) x =
      velPartialVX (U ω) x - velPartialVX (posteriorMeanVel μ U) x :=
  (velPartial_sub hU hMean).2.2.1

/-- Fluctuation partial derivative $v_y' = v_y - \bar{v}_y$. -/
theorem velPartialVY_velFluctuation {ω : Ω} (hU : DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x) :
    velPartialVY (velFluctuation μ U ω) x =
      velPartialVY (U ω) x - velPartialVY (posteriorMeanVel μ U) x :=
  (velPartial_sub hU hMean).2.2.2

private lemma integral_fderivEntry_velFluctuation_eq_zero [IsProbabilityMeasure μ]
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    ∫ ω, (fderiv ℝ (velFluctuation μ U ω) x v) i ∂μ = 0 := by
  have hae : ∀ᵐ ω ∂μ, (fderiv ℝ (velFluctuation μ U ω) x v) i =
      (fderiv ℝ (U ω) x v) i - (fderiv ℝ (posteriorMeanVel μ U) x v) i := by
    filter_upwards [hdiff] with ω hω; rw [velFluctuation_eq_sub, fderiv_sub hω hMean]; simp
  have hint_entry : Integrable (fun ω ↦ (fderiv ℝ (U ω) x v) i) μ :=
    (fderivEntryCLM v i).integrable_comp hint
  rw [integral_congr_ae hae, integral_sub hint_entry (integrable_const _), integral_const,
    probReal_univ, one_smul, fderivEntry_posteriorMeanVel v i hfderiv hint, sub_self]

/-- Zero-mean fluctuation partial derivative $\mathbb{E}[u_x'] = 0$. -/
theorem integral_velPartialUX_velFluctuation_eq_zero [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    ∫ ω, velPartialUX (velFluctuation μ U ω) x ∂μ = 0 := by
  simp_rw [velPartialUX_def]
  exact integral_fderivEntry_velFluctuation_eq_zero planarBasisX 0 hdiff hMean hfderiv hint

/-- Zero-mean fluctuation partial derivative $\mathbb{E}[u_y'] = 0$. -/
theorem integral_velPartialUY_velFluctuation_eq_zero [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    ∫ ω, velPartialUY (velFluctuation μ U ω) x ∂μ = 0 := by
  simp_rw [velPartialUY_def]
  exact integral_fderivEntry_velFluctuation_eq_zero planarBasisY 0 hdiff hMean hfderiv hint

/-- Zero-mean fluctuation partial derivative $\mathbb{E}[v_x'] = 0$. -/
theorem integral_velPartialVX_velFluctuation_eq_zero [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    ∫ ω, velPartialVX (velFluctuation μ U ω) x ∂μ = 0 := by
  simp_rw [velPartialVX_def]
  exact integral_fderivEntry_velFluctuation_eq_zero planarBasisX 1 hdiff hMean hfderiv hint

/-- Zero-mean fluctuation partial derivative $\mathbb{E}[v_y'] = 0$. -/
theorem integral_velPartialVY_velFluctuation_eq_zero [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ) :
    ∫ ω, velPartialVY (velFluctuation μ U ω) x ∂μ = 0 := by
  simp_rw [velPartialVY_def]
  exact integral_fderivEntry_velFluctuation_eq_zero planarBasisY 1 hdiff hMean hfderiv hint

end PosteriorMeanCalculus

section FiniteEnsembleMean
variable {N : ℕ}

/-- Finite-ensemble empirical mean velocity field $\bar{u}_N(x) = N^{-1} \sum_{i=1}^N u_i(x)$. -/
def ensembleMeanVel (ens : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (N : ℝ)⁻¹ • ∑ i, ens i x
theorem ensembleMeanVel_def (ens : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ensembleMeanVel ens x = (N : ℝ)⁻¹ • ∑ i, ens i x := by rfl

/-- Finite-ensemble velocity fluctuation $u_i'(x) = u_i(x) - \bar{u}_N(x)$. -/
def ensembleFluctuation (ens : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (i : Fin N) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ens i x - ensembleMeanVel ens x
theorem ensembleFluctuation_def (ens : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (i : Fin N) (x : EuclideanSpace ℝ (Fin 2)) :
    ensembleFluctuation ens i x = ens i x - ensembleMeanVel ens x := by rfl

/-- Differentiability of `ensembleMeanVel ens` at $x$ from memberwise differentiability. -/
theorem differentiableAt_ensembleMeanVel
    {ens : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hd : ∀ i, DifferentiableAt ℝ (ens i) x) :
    DifferentiableAt ℝ (ensembleMeanVel ens) x := by
  rw [funext (ensembleMeanVel_def ens)]
  exact (DifferentiableAt.fun_sum fun i _ ↦ hd i).const_smul (N : ℝ)⁻¹

/-- **Exact finite-ensemble derivative-mean commutation**: when every ensemble member is
differentiable at $x$, $D(\bar{u}_N)(x) = N^{-1} \sum_{i=1}^N D(u_i)(x)$. -/
theorem fderiv_ensembleMeanVel
    {ens : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hd : ∀ i, DifferentiableAt ℝ (ens i) x) :
    fderiv ℝ (ensembleMeanVel ens) x = (N : ℝ)⁻¹ • ∑ i, fderiv ℝ (ens i) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i, ens i y) (∑ i, fderiv ℝ (ens i) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hd i).hasFDerivAt
  rw [funext (ensembleMeanVel_def ens)]; exact (hsum.const_smul (N : ℝ)⁻¹).fderiv

/-- For $N > 0$, the finite-ensemble velocity fluctuations sum to zero at every point $x$. -/
theorem sum_ensembleFluctuation_eq_zero (hN : 0 < N)
    (ens : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ∑ i, ensembleFluctuation ens i x = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [ensembleFluctuation_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ensembleMeanVel_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN0, one_smul,
    sub_self]

end FiniteEnsembleMean

/-! ### 2. Exact Expected Okubo–Weiss Decomposition (General, Solenoidal, and Finite-Ensemble) -/

/-- **Pointwise mean-fluctuation expansion of the Okubo–Weiss parameter.** For velocity fields
$u, \bar{u}$ differentiable at $x$ with $u' = u - \bar{u}$, $\mathrm{OW}(u)(x)$ splits into
$\mathrm{OW}(\bar{u})(x)$, bilinear mean-fluctuation cross terms, and the quadratic fluctuation
terms $(u_x')^2 - 2 u_x' v_y' + (v_y')^2 + 4 v_x' u_y'$. -/
theorem okuboWeiss_eq_mean_add_fluctuation_terms
    {u uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (huBar : DifferentiableAt ℝ uBar x) :
    okuboWeiss u x = okuboWeiss uBar x +
      (2 * (velPartialUX uBar x - velPartialVY uBar x) *
          (velPartialUX (u - uBar) x - velPartialVY (u - uBar) x) +
        4 * velPartialVX uBar x * velPartialUY (u - uBar) x +
        4 * velPartialUY uBar x * velPartialVX (u - uBar) x) +
      (velPartialUX (u - uBar) x ^ 2 -
        2 * velPartialUX (u - uBar) x * velPartialVY (u - uBar) x +
        velPartialVY (u - uBar) x ^ 2 +
        4 * velPartialVX (u - uBar) x * velPartialUY (u - uBar) x) := by
  obtain ⟨hux, huy, hvx, hvy⟩ := velPartial_sub hu huBar
  rw [okuboWeiss_eq_expanded u x, okuboWeiss_eq_expanded uBar x, hux, huy, hvx, hvy]; ring

/-- Compact pointwise mean-fluctuation decomposition with `okuboWeiss (u - uBar) x`. -/
theorem okuboWeiss_eq_mean_add_okuboWeiss_sub
    {u uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (huBar : DifferentiableAt ℝ uBar x) :
    okuboWeiss u x = okuboWeiss uBar x +
      (2 * (velPartialUX uBar x - velPartialVY uBar x) *
          (velPartialUX (u - uBar) x - velPartialVY (u - uBar) x) +
        4 * velPartialVX uBar x * velPartialUY (u - uBar) x +
        4 * velPartialUY uBar x * velPartialVX (u - uBar) x) +
      okuboWeiss (u - uBar) x := by
  rw [okuboWeiss_eq_mean_add_fluctuation_terms hu huBar, okuboWeiss_eq_expanded (u - uBar) x]

section ExpectedOkuboWeiss
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}

private lemma memLp_velPartials {V : Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hLp : MemLp (fun ω ↦ fderiv ℝ (V ω) x) 2 μ) :
    MemLp (fun ω ↦ velPartialUX (V ω) x) 2 μ ∧ MemLp (fun ω ↦ velPartialUY (V ω) x) 2 μ ∧
    MemLp (fun ω ↦ velPartialVX (V ω) x) 2 μ ∧ MemLp (fun ω ↦ velPartialVY (V ω) x) 2 μ :=
  ⟨by simp_rw [velPartialUX_def]; exact (fderivEntryCLM planarBasisX 0).comp_memLp' hLp,
   by simp_rw [velPartialUY_def]; exact (fderivEntryCLM planarBasisY 0).comp_memLp' hLp,
   by simp_rw [velPartialVX_def]; exact (fderivEntryCLM planarBasisX 1).comp_memLp' hLp,
   by simp_rw [velPartialVY_def]; exact (fderivEntryCLM planarBasisY 1).comp_memLp' hLp⟩

private lemma integrable_mul_of_memLp_two {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  simpa [RCLike.inner_apply, mul_comm] using hg.integrable_inner (𝕜 := ℝ) hf

private lemma integrable_ow_quadratic_terms
    {V : Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hLp : MemLp (fun ω ↦ fderiv ℝ (V ω) x) 2 μ) :
    Integrable (fun ω ↦ velPartialUX (V ω) x ^ 2) μ ∧
    Integrable (fun ω ↦ velPartialUX (V ω) x * velPartialVY (V ω) x) μ ∧
    Integrable (fun ω ↦ velPartialVY (V ω) x ^ 2) μ ∧
    Integrable (fun ω ↦ velPartialVX (V ω) x * velPartialUY (V ω) x) μ := by
  obtain ⟨hux, huy, hvx, hvy⟩ := memLp_velPartials hLp
  exact ⟨hux.integrable_sq, integrable_mul_of_memLp_two hux hvy, hvy.integrable_sq,
    integrable_mul_of_memLp_two hvx huy⟩

/-- Square-integrability of $\omega \mapsto D(U(\omega))(x)$ guarantees integrability of
$\omega \mapsto \mathrm{OW}(U(\omega))(x)$. -/
theorem integrable_okuboWeiss (hLp : MemLp (fun ω ↦ fderiv ℝ (U ω) x) 2 μ) :
    Integrable (fun ω ↦ okuboWeiss (U ω) x) μ := by
  obtain ⟨h1, h2, h3, h4⟩ := integrable_ow_quadratic_terms hLp
  simp_rw [okuboWeiss_eq_expanded]
  have h2' : Integrable (fun ω ↦ 2 * velPartialUX (U ω) x * velPartialVY (U ω) x) μ := by
    simpa [mul_assoc] using h2.const_mul 2
  have h4' : Integrable (fun ω ↦ 4 * velPartialVX (U ω) x * velPartialUY (U ω) x) μ := by
    simpa [mul_assoc] using h4.const_mul 4
  exact ((h1.sub h2').add h3).add h4'

private lemma integral_okuboWeiss_expanded_of_memLp
    {V : Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hLp : MemLp (fun ω ↦ fderiv ℝ (V ω) x) 2 μ) :
    ∫ ω, okuboWeiss (V ω) x ∂μ =
      ∫ ω, velPartialUX (V ω) x ^ 2 ∂μ -
        2 * ∫ ω, velPartialUX (V ω) x * velPartialVY (V ω) x ∂μ +
        ∫ ω, velPartialVY (V ω) x ^ 2 ∂μ +
        4 * ∫ ω, velPartialVX (V ω) x * velPartialUY (V ω) x ∂μ := by
  obtain ⟨h1, h2, h3, h4⟩ := integrable_ow_quadratic_terms hLp
  have h2' : Integrable (fun ω ↦ 2 * velPartialUX (V ω) x * velPartialVY (V ω) x) μ := by
    simpa [mul_assoc] using h2.const_mul 2
  have h4' : Integrable (fun ω ↦ 4 * velPartialVX (V ω) x * velPartialUY (V ω) x) μ := by
    simpa [mul_assoc] using h4.const_mul 4
  have h12 : Integrable (fun ω ↦ velPartialUX (V ω) x ^ 2 -
      2 * velPartialUX (V ω) x * velPartialVY (V ω) x) μ := h1.sub h2'
  have h123 : Integrable (fun ω ↦ velPartialUX (V ω) x ^ 2 -
      2 * velPartialUX (V ω) x * velPartialVY (V ω) x + velPartialVY (V ω) x ^ 2) μ := h12.add h3
  simp_rw [okuboWeiss_eq_expanded]
  rw [integral_add h123 h4', integral_add h12 h3, integral_sub h1 h2']
  simp_rw [mul_assoc, integral_const_mul]

private lemma memLp_fderiv_velFluctuation [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hLp : MemLp (fun ω ↦ fderiv ℝ (U ω) x) 2 μ) :
    MemLp (fun ω ↦ fderiv ℝ (velFluctuation μ U ω) x) 2 μ := by
  have hae : (fun ω ↦ fderiv ℝ (U ω) x - fderiv ℝ (posteriorMeanVel μ U) x) =ᵐ[μ]
      fun ω ↦ fderiv ℝ (velFluctuation μ U ω) x := by
    filter_upwards [hdiff] with ω hω; rw [velFluctuation_eq_sub, fderiv_sub hω hMean]
  exact (hLp.sub (memLp_const _)).ae_eq hae

/-- Under $\mu$-a.e. differentiability at $x$ and $L^2(\mu)$ Fréchet derivatives, the fluctuation
Okubo–Weiss parameter $\omega \mapsto \mathrm{OW}(u'(\omega))(x)$ is integrable. -/
theorem integrable_okuboWeiss_velFluctuation [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hLp : MemLp (fun ω ↦ fderiv ℝ (U ω) x) 2 μ) :
    Integrable (fun ω ↦ okuboWeiss (velFluctuation μ U ω) x) μ :=
  integrable_okuboWeiss (memLp_fderiv_velFluctuation hdiff hMean hLp)

/-- **Mean-plus-expected-fluctuation Okubo–Weiss identity**:
$\mathbb{E}[\mathrm{OW}(U)(x)] = \mathrm{OW}(\bar{u})(x) + \mathbb{E}[\mathrm{OW}(u')(x)]$. -/
theorem integral_okuboWeiss_eq_add_integral_fluctuation [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hLp : MemLp (fun ω ↦ fderiv ℝ (U ω) x) 2 μ) :
    ∫ ω, okuboWeiss (U ω) x ∂μ =
      okuboWeiss (posteriorMeanVel μ U) x + ∫ ω, okuboWeiss (velFluctuation μ U ω) x ∂μ := by
  have hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ := hLp.integrable one_le_two
  obtain ⟨hf_ux, hf_uy, hf_vx, hf_vy⟩ :=
    memLp_velPartials (memLp_fderiv_velFluctuation hdiff hMean hLp)
  have hi_ux := hf_ux.integrable one_le_two
  have hi_uy := hf_uy.integrable one_le_two
  have hi_vx := hf_vx.integrable one_le_two
  have hi_vy := hf_vy.integrable one_le_two
  set c_sn := 2 * (velPartialUX (posteriorMeanVel μ U) x - velPartialVY (posteriorMeanVel μ U) x)
  set c_vx := 4 * velPartialVX (posteriorMeanVel μ U) x
  set c_uy := 4 * velPartialUY (posteriorMeanVel μ U) x
  let cross (ω : Ω) : ℝ :=
    c_sn * (velPartialUX (velFluctuation μ U ω) x - velPartialVY (velFluctuation μ U ω) x) +
      c_vx * velPartialUY (velFluctuation μ U ω) x + c_uy * velPartialVX (velFluctuation μ U ω) x
  have hae : ∀ᵐ ω ∂μ, okuboWeiss (U ω) x =
      okuboWeiss (posteriorMeanVel μ U) x + cross ω + okuboWeiss (velFluctuation μ U ω) x := by
    filter_upwards [hdiff] with ω hω
    rw [okuboWeiss_eq_mean_add_okuboWeiss_sub hω hMean, ← velFluctuation_eq_sub]
  have hc1 : Integrable (fun ω ↦
      c_sn * (velPartialUX (velFluctuation μ U ω) x - velPartialVY (velFluctuation μ U ω) x)) μ :=
    (hi_ux.sub hi_vy).const_mul c_sn
  have hc2 := hi_uy.const_mul c_vx
  have hc3 := hi_vx.const_mul c_uy
  have hc12 : Integrable (fun ω ↦
      c_sn * (velPartialUX (velFluctuation μ U ω) x - velPartialVY (velFluctuation μ U ω) x) +
        c_vx * velPartialUY (velFluctuation μ U ω) x) μ := hc1.add hc2
  have hint_cross : Integrable cross μ := hc12.add hc3
  have hint_fluc := integrable_okuboWeiss_velFluctuation hdiff hMean hLp
  have hmc : Integrable (fun ω ↦ okuboWeiss (posteriorMeanVel μ U) x + cross ω) μ :=
    (integrable_const _).add hint_cross
  have hcross_zero : ∫ ω, cross ω ∂μ = 0 := by
    change ∫ ω, (c_sn *
        (velPartialUX (velFluctuation μ U ω) x - velPartialVY (velFluctuation μ U ω) x) +
        c_vx * velPartialUY (velFluctuation μ U ω) x) +
      c_uy * velPartialVX (velFluctuation μ U ω) x ∂μ = 0
    rw [integral_add hc12 hc3, integral_add hc1 hc2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_sub hi_ux hi_vy,
      integral_velPartialUX_velFluctuation_eq_zero hdiff hMean hfderiv hint,
      integral_velPartialUY_velFluctuation_eq_zero hdiff hMean hfderiv hint,
      integral_velPartialVX_velFluctuation_eq_zero hdiff hMean hfderiv hint,
      integral_velPartialVY_velFluctuation_eq_zero hdiff hMean hfderiv hint]; ring
  rw [integral_congr_ae hae, integral_add hmc hint_fluc,
    integral_add (integrable_const _) hint_cross, integral_const, probReal_univ, one_smul,
    hcross_zero, add_zero]

/-- **Expected Okubo–Weiss decomposition.** Under a probability measure $\mu$, if $U(\omega)$ is
differentiable at $x$ for $\mu$-a.e. $\omega$, the posterior mean $\bar{u}$ is differentiable at
$x$ with $D(\bar{u})(x) = \int_\Omega D(U(\omega))(x)\,d\mu(\omega)$, and
$\omega \mapsto D(U(\omega))(x)$ belongs to $L^2(\mu)$, then
$$\mathbb{E}[\mathrm{OW}(U)(x)] = \mathrm{OW}(\bar{u})(x) + \mathbb{E}[(u_x')^2]
  - 2\,\mathbb{E}[u_x' v_y'] + \mathbb{E}[(v_y')^2] + 4\,\mathbb{E}[v_x' u_y'].$$ -/
theorem integral_okuboWeiss_eq [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hLp : MemLp (fun ω ↦ fderiv ℝ (U ω) x) 2 μ) :
    ∫ ω, okuboWeiss (U ω) x ∂μ = okuboWeiss (posteriorMeanVel μ U) x +
      (∫ ω, velPartialUX (velFluctuation μ U ω) x ^ 2 ∂μ -
        2 * ∫ ω, velPartialUX (velFluctuation μ U ω) x *
          velPartialVY (velFluctuation μ U ω) x ∂μ +
        ∫ ω, velPartialVY (velFluctuation μ U ω) x ^ 2 ∂μ +
        4 * ∫ ω, velPartialVX (velFluctuation μ U ω) x *
          velPartialUY (velFluctuation μ U ω) x ∂μ) := by
  rw [integral_okuboWeiss_eq_add_integral_fluctuation hdiff hMean hfderiv hLp,
    integral_okuboWeiss_expanded_of_memLp (memLp_fderiv_velFluctuation hdiff hMean hLp)]

/-- Almost-everywhere vanishing pointwise divergence of $U(\omega)$ at $x$ implies vanishing
pointwise divergence of the posterior mean velocity $\bar{u}$ at $x$. -/
theorem pointwiseDiv_posteriorMeanVel_eq_zero
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ)
    (hdiv : ∀ᵐ ω ∂μ, TauCeti.PDE.pointwiseDiv (U ω) x = 0) :
    TauCeti.PDE.pointwiseDiv (posteriorMeanVel μ U) x = 0 := by
  have hi_ux : Integrable (fun ω ↦ velPartialUX (U ω) x) μ := by
    simp_rw [velPartialUX_def]; exact (fderivEntryCLM planarBasisX 0).integrable_comp hint
  have hi_vy : Integrable (fun ω ↦ velPartialVY (U ω) x) μ := by
    simp_rw [velPartialVY_def]; exact (fderivEntryCLM planarBasisY 1).integrable_comp hint
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
    ← velPartialUX_def, ← velPartialVY_def, velPartialUX_posteriorMeanVel hfderiv hint,
    velPartialVY_posteriorMeanVel hfderiv hint, ← integral_add hi_ux hi_vy]
  have hae : (fun ω ↦ velPartialUX (U ω) x + velPartialVY (U ω) x) =ᵐ[μ] 0 :=
    hdiv.mono fun ω hω ↦ by
      rwa [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
        ← velPartialUX_def, ← velPartialVY_def] at hω
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

/-- **Incompressible expected Okubo–Weiss decomposition.** When $U(\omega)$ has $\mu$-a.e.
vanishing pointwise divergence at $x$, the posterior mean $\bar{u}$ also satisfies
$\mathrm{div}\,\bar{u}(x) = 0$ and
$\mathbb{E}[\mathrm{OW}(U)(x)] = \mathrm{OW}(\bar{u})(x) + 4\,\mathbb{E}[(u_x')^2]
  + 4\,\mathbb{E}[v_x' u_y']$. -/
theorem integral_okuboWeiss_of_ae_pointwiseDiv_eq_zero [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hLp : MemLp (fun ω ↦ fderiv ℝ (U ω) x) 2 μ)
    (hdiv : ∀ᵐ ω ∂μ, TauCeti.PDE.pointwiseDiv (U ω) x = 0) :
    TauCeti.PDE.pointwiseDiv (posteriorMeanVel μ U) x = 0 ∧
      ∫ ω, okuboWeiss (U ω) x ∂μ = okuboWeiss (posteriorMeanVel μ U) x +
        4 * ∫ ω, velPartialUX (velFluctuation μ U ω) x ^ 2 ∂μ +
        4 * ∫ ω, velPartialVX (velFluctuation μ U ω) x *
          velPartialUY (velFluctuation μ U ω) x ∂μ := by
  have hint : Integrable (fun ω ↦ fderiv ℝ (U ω) x) μ := hLp.integrable one_le_two
  have hdiv_mean := pointwiseDiv_posteriorMeanVel_eq_zero hfderiv hint hdiv
  refine ⟨hdiv_mean, ?_⟩
  have hmean_sum :
      velPartialUX (posteriorMeanVel μ U) x + velPartialVY (posteriorMeanVel μ U) x = 0 := by
    rwa [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
      ← velPartialUX_def, ← velPartialVY_def] at hdiv_mean
  have hvy_ae : ∀ᵐ ω ∂μ,
      velPartialVY (velFluctuation μ U ω) x = -velPartialUX (velFluctuation μ U ω) x := by
    filter_upwards [hdiff, hdiv] with ω hω hω_div
    rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
      ← velPartialUX_def, ← velPartialVY_def] at hω_div
    rw [velPartialUX_velFluctuation hω hMean, velPartialVY_velFluctuation hω hMean]; linarith
  have hvy_sq : ∫ ω, velPartialVY (velFluctuation μ U ω) x ^ 2 ∂μ =
      ∫ ω, velPartialUX (velFluctuation μ U ω) x ^ 2 ∂μ :=
    integral_congr_ae (hvy_ae.mono fun _ h ↦ by dsimp only; rw [h, neg_sq])
  have hux_vy : ∫ ω, velPartialUX (velFluctuation μ U ω) x *
        velPartialVY (velFluctuation μ U ω) x ∂μ =
      -∫ ω, velPartialUX (velFluctuation μ U ω) x ^ 2 ∂μ := by
    have hae : (fun ω ↦ velPartialUX (velFluctuation μ U ω) x *
          velPartialVY (velFluctuation μ U ω) x) =ᵐ[μ]
        fun ω ↦ -(velPartialUX (velFluctuation μ U ω) x ^ 2) :=
      hvy_ae.mono fun _ h ↦ by dsimp only; rw [h]; ring
    rw [integral_congr_ae hae, integral_neg]
  rw [integral_okuboWeiss_eq hdiff hMean hfderiv hLp, hvy_sq, hux_vy]; ring

/-- Incompressible expected Okubo–Weiss identity written with $\mathbb{E}[\mathrm{OW}(\bar{u})(x)]$
as the leading term. -/
theorem integral_okuboWeiss_eq_integral_mean_of_ae_pointwiseDiv_eq_zero [IsProbabilityMeasure μ]
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (U ω) x)
    (hMean : DifferentiableAt ℝ (posteriorMeanVel μ U) x)
    (hfderiv : fderiv ℝ (posteriorMeanVel μ U) x = ∫ ω, fderiv ℝ (U ω) x ∂μ)
    (hLp : MemLp (fun ω ↦ fderiv ℝ (U ω) x) 2 μ)
    (hdiv : ∀ᵐ ω ∂μ, TauCeti.PDE.pointwiseDiv (U ω) x = 0) :
    ∫ ω, okuboWeiss (U ω) x ∂μ =
      (∫ _, okuboWeiss (posteriorMeanVel μ U) x ∂μ) +
        4 * ∫ ω, velPartialUX (velFluctuation μ U ω) x ^ 2 ∂μ +
        4 * ∫ ω, velPartialVX (velFluctuation μ U ω) x *
          velPartialUY (velFluctuation μ U ω) x ∂μ := by
  rw [integral_const, probReal_univ, one_smul]
  exact (integral_okuboWeiss_of_ae_pointwiseDiv_eq_zero hdiff hMean hfderiv hLp hdiv).2

end ExpectedOkuboWeiss

section EnsembleOkuboWeiss
variable {N : ℕ} {ens : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {x : EuclideanSpace ℝ (Fin 2)}

private lemma sum_fderivEntry_ensembleFluctuation_eq_zero (hN : 0 < N)
    (hd : ∀ i, DifferentiableAt ℝ (ens i) x) (v : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    ∑ i, (fderiv ℝ (ensembleFluctuation ens i) x v) j = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmean := differentiableAt_ensembleMeanVel hd
  have hstep : ∀ i, (fderiv ℝ (ensembleFluctuation ens i) x v) j =
      (fderiv ℝ (ens i) x v) j - (fderiv ℝ (ensembleMeanVel ens) x v) j := fun i ↦ by
    have hfun : ensembleFluctuation ens i = ens i - ensembleMeanVel ens := rfl
    rw [hfun, fderiv_sub (hd i) hmean]; simp
  have hmean_entry : (fderiv ℝ (ensembleMeanVel ens) x v) j =
      (N : ℝ)⁻¹ * ∑ i, (fderiv ℝ (ens i) x v) j := by
    rw [← fderivEntryCLM_apply, fderiv_ensembleMeanVel hd, map_smul, map_sum]; rfl
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hmean_entry,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul, sub_self]

/-- Compact finite-ensemble Okubo–Weiss identity expressing the fluctuation sum via `okuboWeiss`. -/
theorem ensembleMean_okuboWeiss_eq_add_fluctuation (hN : 0 < N)
    (hd : ∀ i, DifferentiableAt ℝ (ens i) x) :
    (N : ℝ)⁻¹ * ∑ i, okuboWeiss (ens i) x =
      okuboWeiss (ensembleMeanVel ens) x +
        (N : ℝ)⁻¹ * ∑ i, okuboWeiss (ensembleFluctuation ens i) x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmean := differentiableAt_ensembleMeanVel hd
  have hux0 : ∑ i, velPartialUX (ensembleFluctuation ens i) x = 0 := by
    simp_rw [velPartialUX_def]; exact sum_fderivEntry_ensembleFluctuation_eq_zero hN hd _ 0
  have huy0 : ∑ i, velPartialUY (ensembleFluctuation ens i) x = 0 := by
    simp_rw [velPartialUY_def]; exact sum_fderivEntry_ensembleFluctuation_eq_zero hN hd _ 0
  have hvx0 : ∑ i, velPartialVX (ensembleFluctuation ens i) x = 0 := by
    simp_rw [velPartialVX_def]; exact sum_fderivEntry_ensembleFluctuation_eq_zero hN hd _ 1
  have hvy0 : ∑ i, velPartialVY (ensembleFluctuation ens i) x = 0 := by
    simp_rw [velPartialVY_def]; exact sum_fderivEntry_ensembleFluctuation_eq_zero hN hd _ 1
  have hpt : ∀ i, okuboWeiss (ens i) x = okuboWeiss (ensembleMeanVel ens) x +
      (2 * (velPartialUX (ensembleMeanVel ens) x - velPartialVY (ensembleMeanVel ens) x) *
          velPartialUX (ensembleFluctuation ens i) x -
        2 * (velPartialUX (ensembleMeanVel ens) x - velPartialVY (ensembleMeanVel ens) x) *
          velPartialVY (ensembleFluctuation ens i) x +
        4 * velPartialVX (ensembleMeanVel ens) x * velPartialUY (ensembleFluctuation ens i) x +
        4 * velPartialUY (ensembleMeanVel ens) x * velPartialVX (ensembleFluctuation ens i) x) +
      okuboWeiss (ensembleFluctuation ens i) x := fun i ↦ by
    have hexp := okuboWeiss_eq_mean_add_okuboWeiss_sub (hd i) hmean
    have hfl : ens i - ensembleMeanVel ens = ensembleFluctuation ens i := rfl
    rw [hexp, hfl]; ring
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hux0, huy0, hvx0, hvy0, mul_zero, add_zero,
    sub_zero]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- **Exact finite-ensemble Okubo–Weiss decomposition**: for $N > 0$ and ensemble members
differentiable at $x$, the empirical mean of $\mathrm{OW}(u_i)(x)$ equals
$\mathrm{OW}(\bar{u}_N)(x)$ plus the empirical fluctuation moments. -/
theorem ensembleMean_okuboWeiss_eq (hN : 0 < N) (hd : ∀ i, DifferentiableAt ℝ (ens i) x) :
    (N : ℝ)⁻¹ * ∑ i, okuboWeiss (ens i) x = okuboWeiss (ensembleMeanVel ens) x +
      ((N : ℝ)⁻¹ * ∑ i, velPartialUX (ensembleFluctuation ens i) x ^ 2 -
        2 * ((N : ℝ)⁻¹ * ∑ i, velPartialUX (ensembleFluctuation ens i) x *
          velPartialVY (ensembleFluctuation ens i) x) +
        (N : ℝ)⁻¹ * ∑ i, velPartialVY (ensembleFluctuation ens i) x ^ 2 +
        4 * ((N : ℝ)⁻¹ * ∑ i, velPartialVX (ensembleFluctuation ens i) x *
          velPartialUY (ensembleFluctuation ens i) x)) := by
  rw [ensembleMean_okuboWeiss_eq_add_fluctuation hN hd]; congr 1
  simp_rw [okuboWeiss_eq_expanded, mul_assoc]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

end EnsembleOkuboWeiss

/-! ### 3. Eddy Counts, Occurrence Probability, Confidence Thresholding, and Core Tracking -/

section EddyCountDefs
variable (D : Set (EuclideanSpace ℝ (Fin 2)))
  (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ)

/-- Set of eddy cores of $u$ at threshold $\tau$ inside $D \subseteq \mathbb{R}^2$. -/
def eddyCoreSet : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ D | IsEddyCore u τ x}
theorem eddyCoreSet_def : eddyCoreSet D u τ = {x ∈ D | IsEddyCore u τ x} := by rfl

/-- Cardinality of `eddyCoreSet D u τ` as a natural number (`0` if infinite). -/
def eddyCoreCount : ℕ := Nat.card (eddyCoreSet D u τ)
theorem eddyCoreCount_def : eddyCoreCount D u τ = Nat.card (eddyCoreSet D u τ) := by rfl
end EddyCountDefs

section EddyCountLemmas
variable {D : Set (EuclideanSpace ℝ (Fin 2))}
  {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {τ : ℝ}

@[simp, grind =] theorem mem_eddyCoreSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ eddyCoreSet D u τ ↔ x ∈ D ∧ IsEddyCore u τ x := by rfl

/-- When $u$ has no eddy cores in $D$ at threshold $\tau$, `eddyCoreCount D u τ = 0`. -/
theorem eddyCoreCount_zero_of_forall_not_isEddyCore (h : ∀ x ∈ D, ¬ IsEddyCore u τ x) :
    eddyCoreCount D u τ = 0 := by
  have hempty : eddyCoreSet D u τ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ h x hx.1 hx.2
  rw [eddyCoreCount_def, hempty]; simp

/-- When $x_0 \in D$ is the unique eddy core of $u$ in $D$ at threshold $\tau$,
`eddyCoreCount D u τ = 1`. -/
theorem eddyCoreCount_eq_one_of_unique {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ D) (hcore : IsEddyCore u τ x₀) (huniq : ∀ x ∈ D, IsEddyCore u τ x → x = x₀) :
    eddyCoreCount D u τ = 1 := by
  have hsing : eddyCoreSet D u τ = {x₀} := by
    ext x; simp only [mem_eddyCoreSet_iff, mem_singleton_iff]
    exact ⟨fun ⟨hxD, hxc⟩ ↦ huniq x hxD hxc, fun h ↦ h ▸ ⟨hx₀, hcore⟩⟩
  rw [eddyCoreCount_def, hsing, Nat.card_unique]
end EddyCountLemmas

section OccurrenceDefs
/-- Predicate asserting that $u$ possesses at least one eddy core at threshold $\tau$ within closed
search radius $r$ of a prescribed location $x_0$. -/
def HasEddyCoreWithin (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∃ x ∈ Metric.closedBall x₀ r, IsEddyCore u τ x
theorem hasEddyCoreWithin_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    HasEddyCoreWithin u τ x₀ r = (∃ x ∈ Metric.closedBall x₀ r, IsEddyCore u τ x) := by rfl

@[simp, grind =] theorem hasEddyCoreWithin_iff
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    HasEddyCoreWithin u τ x₀ r ↔ ∃ x ∈ Metric.closedBall x₀ r, IsEddyCore u τ x := by rfl

/-- Monotonicity of `HasEddyCoreWithin` in the search radius $r$. -/
theorem HasEddyCoreWithin.mono_radius {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (h : HasEddyCoreWithin u τ x₀ r₁) : HasEddyCoreWithin u τ x₀ r₂ := by
  obtain ⟨x, hx, hcore⟩ := h; exact ⟨x, Metric.closedBall_subset_closedBall hr hx, hcore⟩

/-- Monotonicity of `HasEddyCoreWithin` in the OW cutoff threshold $\tau$. -/
theorem HasEddyCoreWithin.mono_threshold {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ₁ τ₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hτ : τ₁ ≤ τ₂)
    (h : HasEddyCoreWithin u τ₁ x₀ r) : HasEddyCoreWithin u τ₂ x₀ r := by
  obtain ⟨x, hx, hcore⟩ := h; rw [isEddyCore_iff] at hcore
  exact ⟨x, hx, isEddyCore_iff.mpr ⟨hcore.1, hcore.2.trans_le hτ⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (U : Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)

/-- Probability $\mu(\{\omega \mid \mathrm{HasEddyCoreWithin}(U(\omega), \tau, x_0, r)\})$ that $U$
exhibits an eddy core within distance $r$ of $x_0$. -/
def eddyOccurrenceProb : ℝ := μ.real {ω | HasEddyCoreWithin (U ω) τ x₀ r}
theorem eddyOccurrenceProb_def :
    eddyOccurrenceProb μ U τ x₀ r = μ.real {ω | HasEddyCoreWithin (U ω) τ x₀ r} := by rfl

/-- Eddy occurrence probability is always nonnegative. -/
@[simp] theorem eddyOccurrenceProb_nonneg : 0 ≤ eddyOccurrenceProb μ U τ x₀ r := by
  rw [eddyOccurrenceProb_def]; exact measureReal_nonneg

/-- Under a probability measure $\mu$, `eddyOccurrenceProb μ U τ x₀ r ≤ 1`. -/
theorem eddyOccurrenceProb_le_one [IsProbabilityMeasure μ] : eddyOccurrenceProb μ U τ x₀ r ≤ 1 := by
  rw [eddyOccurrenceProb_def]
  exact (measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ

/-- Monotonicity of `eddyOccurrenceProb` in the search radius $r$ under a finite measure. -/
theorem eddyOccurrenceProb_mono_radius [IsFiniteMeasure μ] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    eddyOccurrenceProb μ U τ x₀ r₁ ≤ eddyOccurrenceProb μ U τ x₀ r₂ := by
  rw [eddyOccurrenceProb_def, eddyOccurrenceProb_def]
  exact measureReal_mono (fun _ h ↦ h.mono_radius hr) (measure_ne_top μ _)

/-- Confidence-thresholded probabilistic eddy classification: `p_th ≤ eddyOccurrenceProb`. -/
def IsConfidenceIdentified (p_th : ℝ) : Prop := p_th ≤ eddyOccurrenceProb μ U τ x₀ r
theorem isConfidenceIdentified_def (p_th : ℝ) :
    IsConfidenceIdentified μ U τ x₀ r p_th = (p_th ≤ eddyOccurrenceProb μ U τ x₀ r) := by rfl
end OccurrenceDefs

section ConfidenceLemmas
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {r p_th : ℝ}

@[simp, grind =] theorem isConfidenceIdentified_iff :
    IsConfidenceIdentified μ U τ x₀ r p_th ↔ p_th ≤ eddyOccurrenceProb μ U τ x₀ r := by rfl

/-- Monotonicity of confidence-thresholded eddy identification in the search radius $r$. -/
theorem IsConfidenceIdentified.mono_radius [IsFiniteMeasure μ] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (h : IsConfidenceIdentified μ U τ x₀ r₁ p_th) : IsConfidenceIdentified μ U τ x₀ r₂ p_th :=
  h.trans (eddyOccurrenceProb_mono_radius μ U τ x₀ hr)
end ConfidenceLemmas

section EnsembleOccurrence
variable {N : ℕ} (ens : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)

/-- Empirical eddy occurrence ratio across a finite ensemble of $N$ velocity realizations. -/
def ensembleOccurrenceProb : ℝ := by
  classical exact ((Finset.univ.filter fun i ↦ HasEddyCoreWithin (ens i) τ x₀ r).card : ℝ) / N
theorem ensembleOccurrenceProb_def [DecidablePred fun i ↦ HasEddyCoreWithin (ens i) τ x₀ r] :
    ensembleOccurrenceProb ens τ x₀ r =
      ((Finset.univ.filter fun i ↦ HasEddyCoreWithin (ens i) τ x₀ r).card : ℝ) / N := by
  unfold ensembleOccurrenceProb; congr

/-- Indicator-sum representation of `ensembleOccurrenceProb` without decidability binders. -/
theorem ensembleOccurrenceProb_eq_sum_indicator :
    ensembleOccurrenceProb ens τ x₀ r =
      (∑ i : Fin N,
        {j : Fin N | HasEddyCoreWithin (ens j) τ x₀ r}.indicator (1 : Fin N → ℝ) i) / N := by
  classical
  rw [ensembleOccurrenceProb_def, Finset.card_filter]; congr 1; rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : HasEddyCoreWithin (ens i) τ x₀ r
  · have hmem : i ∈ {j : Fin N | HasEddyCoreWithin (ens j) τ x₀ r} := hi
    rw [Set.indicator_of_mem hmem]
    simp only [hasEddyCoreWithin_iff, Metric.mem_closedBall, isEddyCore_iff] at hi; simp [hi]
  · have hnmem : i ∉ {j : Fin N | HasEddyCoreWithin (ens j) τ x₀ r} := hi
    rw [Set.indicator_of_notMem hnmem]
    simp only [hasEddyCoreWithin_iff, Metric.mem_closedBall, isEddyCore_iff] at hi; simp [hi]

/-- The empirical occurrence probability is always nonnegative. -/
@[simp] theorem ensembleOccurrenceProb_nonneg : 0 ≤ ensembleOccurrenceProb ens τ x₀ r := by
  classical rw [ensembleOccurrenceProb_def]; positivity

/-- The empirical occurrence probability never exceeds $1$. -/
theorem ensembleOccurrenceProb_le_one : ensembleOccurrenceProb ens τ x₀ r ≤ 1 := by
  classical
  rw [ensembleOccurrenceProb_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hle : ((Finset.univ.filter fun i ↦ HasEddyCoreWithin (ens i) τ x₀ r).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin N)) _).trans_eq (by simp)
    exact (div_le_one (Nat.cast_pos.mpr hN)).mpr hle
end EnsembleOccurrence

/-- **Unbiasedness of the finite-ensemble occurrence estimator.** For $N > 0$ random realizations
$U_0, \dots, U_{N-1}$ with measurable occurrence events and common marginal occurrence probability
`eddyOccurrenceProb μ (U i₀) τ x₀ r`, the expectation of `ensembleOccurrenceProb` equals
`eddyOccurrenceProb μ (U i₀) τ x₀ r`. -/
theorem integral_ensembleOccurrenceProb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {U : Fin N → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (i₀ : Fin N)
    (hmeas : ∀ i, MeasurableSet {ω | HasEddyCoreWithin (U i ω) τ x₀ r})
    (hid : ∀ i, eddyOccurrenceProb μ (U i) τ x₀ r = eddyOccurrenceProb μ (U i₀) τ x₀ r) :
    ∫ ω, ensembleOccurrenceProb (fun i ↦ U i ω) τ x₀ r ∂μ =
      eddyOccurrenceProb μ (U i₀) τ x₀ r := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [ensembleOccurrenceProb_eq_sum_indicator]
  have hind_eq : ∀ (i : Fin N) (ω : Ω),
      {j : Fin N | HasEddyCoreWithin (U j ω) τ x₀ r}.indicator (1 : Fin N → ℝ) i =
        {ω' : Ω | HasEddyCoreWithin (U i ω') τ x₀ r}.indicator (1 : Ω → ℝ) ω := fun i ω ↦ by
    by_cases h : HasEddyCoreWithin (U i ω) τ x₀ r
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  simp_rw [hind_eq]
  have hint : ∀ i : Fin N,
      Integrable (fun ω ↦ {ω' : Ω | HasEddyCoreWithin (U i ω') τ x₀ r}.indicator (1 : Ω → ℝ) ω)
        μ := fun i ↦ (integrable_const (1 : ℝ)).indicator (hmeas i)
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hterm : ∀ i : Fin N,
      ∫ ω, {ω' : Ω | HasEddyCoreWithin (U i ω') τ x₀ r}.indicator (1 : Ω → ℝ) ω ∂μ =
        eddyOccurrenceProb μ (U i₀) τ x₀ r := fun i ↦ by
    rw [integral_indicator_one (hmeas i), ← eddyOccurrenceProb_def, hid i]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hN0]

section DiscreteTimeTracking
/-- Discrete-time **tracked eddy core path** $\gamma : \mathbb{Z} \to \mathbb{R}^2$ over a snapshot
window $[t_{\min}, t_{\max}]$ anchored at $(x_0, t_0)$ with initial search distance $d_0$ and
inter-snapshot tracking distance $d_{\mathrm{track}}$. -/
def IsTrackedEddyPath (uSeq : ℤ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t₀ : ℤ) (d₀ dTrack : ℝ)
    (tMin tMax : ℤ) (γ : ℤ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (tMin ≤ t₀ ∧ t₀ ≤ tMax) ∧ dist (γ t₀) x₀ ≤ d₀ ∧
    (∀ t, tMin ≤ t → t ≤ tMax → IsEddyCore (uSeq t) τ (γ t)) ∧
    ∀ t, tMin ≤ t → t < tMax → dist (γ (t + 1)) (γ t) ≤ dTrack
theorem isTrackedEddyPath_def (uSeq : ℤ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t₀ : ℤ) (d₀ dTrack : ℝ)
    (tMin tMax : ℤ) (γ : ℤ → EuclideanSpace ℝ (Fin 2)) :
    IsTrackedEddyPath uSeq τ x₀ t₀ d₀ dTrack tMin tMax γ =
      ((tMin ≤ t₀ ∧ t₀ ≤ tMax) ∧ dist (γ t₀) x₀ ≤ d₀ ∧
        (∀ t, tMin ≤ t → t ≤ tMax → IsEddyCore (uSeq t) τ (γ t)) ∧
        ∀ t, tMin ≤ t → t < tMax → dist (γ (t + 1)) (γ t) ≤ dTrack) := by rfl

@[simp, grind =] theorem isTrackedEddyPath_iff
    {uSeq : ℤ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {t₀ : ℤ} {d₀ dTrack : ℝ}
    {tMin tMax : ℤ} {γ : ℤ → EuclideanSpace ℝ (Fin 2)} :
    IsTrackedEddyPath uSeq τ x₀ t₀ d₀ dTrack tMin tMax γ ↔
      (tMin ≤ t₀ ∧ t₀ ≤ tMax) ∧ dist (γ t₀) x₀ ≤ d₀ ∧
        (∀ t, tMin ≤ t → t ≤ tMax → IsEddyCore (uSeq t) τ (γ t)) ∧
        ∀ t, tMin ≤ t → t < tMax → dist (γ (t + 1)) (γ t) ≤ dTrack := by rfl

/-- Every tracked eddy core path witnesses `HasEddyCoreWithin (uSeq t₀) τ x₀ d₀` at $t_0$. -/
theorem IsTrackedEddyPath.hasEddyCoreWithin_init
    {uSeq : ℤ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {t₀ : ℤ} {d₀ dTrack : ℝ}
    {tMin tMax : ℤ} {γ : ℤ → EuclideanSpace ℝ (Fin 2)}
    (h : IsTrackedEddyPath uSeq τ x₀ t₀ d₀ dTrack tMin tMax γ) :
    HasEddyCoreWithin (uSeq t₀) τ x₀ d₀ :=
  ⟨γ t₀, Metric.mem_closedBall.mpr h.2.1, h.2.2.1 t₀ h.1.1 h.1.2⟩

/-- Restriction of a tracked eddy path to any sub-window $[t_{\min}', t_{\max}']$ containing $t_0$.
-/
theorem IsTrackedEddyPath.subinterval
    {uSeq : ℤ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {t₀ : ℤ} {d₀ dTrack : ℝ}
    {tMin tMax tMin' tMax' : ℤ} {γ : ℤ → EuclideanSpace ℝ (Fin 2)}
    (h : IsTrackedEddyPath uSeq τ x₀ t₀ d₀ dTrack tMin tMax γ)
    (hmin : tMin ≤ tMin') (ht₀_min : tMin' ≤ t₀) (ht₀_max : t₀ ≤ tMax') (hmax : tMax' ≤ tMax) :
    IsTrackedEddyPath uSeq τ x₀ t₀ d₀ dTrack tMin' tMax' γ :=
  ⟨⟨ht₀_min, ht₀_max⟩, h.2.1,
    fun t ht1 ht2 ↦ h.2.2.1 t (hmin.trans ht1) (ht2.trans hmax),
    fun t ht1 ht2 ↦ h.2.2.2 t (hmin.trans ht1) (ht2.trans_le hmax)⟩

/-- Number of discrete snapshots $(t_{\max} + 1 - t_{\min})$ spanned by $[t_{\min}, t_{\max}]$. -/
def trackedPathDuration (tMin tMax : ℤ) : ℕ := (tMax + 1 - tMin).toNat
theorem trackedPathDuration_def (tMin tMax : ℤ) :
    trackedPathDuration tMin tMax = (tMax + 1 - tMin).toNat := by rfl

@[simp, grind =] theorem trackedPathDuration_self (t : ℤ) : trackedPathDuration t t = 1 := by
  rw [trackedPathDuration_def]; omega

/-- Every valid interval $t_{\min} \le t_{\max}$ has duration at least $1$ snapshot. -/
theorem one_le_trackedPathDuration {tMin tMax : ℤ} (h : tMin ≤ tMax) :
    1 ≤ trackedPathDuration tMin tMax := by rw [trackedPathDuration_def]; omega

/-- Exact integer cast of `trackedPathDuration tMin tMax` when $t_{\min} \le t_{\max}$. -/
theorem coe_trackedPathDuration {tMin tMax : ℤ} (h : tMin ≤ tMax) :
    (trackedPathDuration tMin tMax : ℤ) = tMax + 1 - tMin := by rw [trackedPathDuration_def]; omega

/-- Inclusion of discrete tracking intervals is monotone in `trackedPathDuration`. -/
theorem trackedPathDuration_mono {tMin₁ tMax₁ tMin₂ tMax₂ : ℤ}
    (h₁ : tMin₁ ≤ tMax₁) (hmin : tMin₂ ≤ tMin₁) (hmax : tMax₁ ≤ tMax₂) :
    trackedPathDuration tMin₁ tMax₁ ≤ trackedPathDuration tMin₂ tMax₂ := by
  rw [trackedPathDuration_def, trackedPathDuration_def]; omega
end DiscreteTimeTracking

/-! ### 4. Separation Theorems on Smooth Solenoidal Rademacher Gaussian Vortices -/

/-- Rademacher-amplitude smooth solenoidal Gaussian vortex ensemble
$s \mapsto u_{\mathrm{Gauss}}(s A)$ driven by `TauCeti.Probability.rademacherMeasure` on
$\mathbb{R}$, representing a zero-mean cyclonic/anticyclonic eddy anomaly. -/
def rademacherGaussianEddy (A s : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  gaussianEddyVel (s * A)
theorem rademacherGaussianEddy_def (A s : ℝ) :
    rademacherGaussianEddy A s = gaussianEddyVel (s * A) := by rfl

@[simp, grind =] theorem rademacherGaussianEddy_one (A : ℝ) :
    rademacherGaussianEddy A 1 = gaussianEddyVel A := by
  simp [rademacherGaussianEddy_def]
@[simp, grind =] theorem rademacherGaussianEddy_neg_one (A : ℝ) :
    rademacherGaussianEddy A (-1) = gaussianEddyVel (-A) := by
  simp [rademacherGaussianEddy_def]

private lemma gaussianEddyVel_neg_amp (A : ℝ) : gaussianEddyVel (-A) = -gaussianEddyVel A := by
  ext x i; fin_cases i <;> simp [gaussianEddyVel_apply_zero, gaussianEddyVel_apply_one]

/-- Every realization of `rademacherGaussianEddy A` is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_rademacherGaussianEddy (A s : ℝ) :
    ContDiff ℝ ⊤ (rademacherGaussianEddy A s) := by
  rw [rademacherGaussianEddy_def]; exact contDiff_gaussianEddyVel _

/-- Every realization of `rademacherGaussianEddy A` is classically divergence-free on
$\mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_rademacherGaussianEddy (A s : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (rademacherGaussianEddy A s) := by
  rw [rademacherGaussianEddy_def]; exact isClassicalDivergenceFreeOn_gaussianEddyVel _

/-- The posterior mean velocity of `rademacherGaussianEddy A` under
`TauCeti.Probability.rademacherMeasure` vanishes identically on $\mathbb{R}^2$. -/
@[simp, grind =] theorem posteriorMeanVel_rademacherGaussianEddy (A : ℝ) :
    posteriorMeanVel TauCeti.Probability.rademacherMeasure (rademacherGaussianEddy A) = 0 := by
  ext x
  rw [posteriorMeanVel_def, TauCeti.Probability.integral_rademacherMeasure,
    rademacherGaussianEddy_neg_one, rademacherGaussianEddy_one, gaussianEddyVel_neg_amp]
  simp

/-- Spatial Okubo–Weiss profile of `rademacherGaussianEddy A s` scales quadratically in $s$, so
both Rademacher realizations $s = \pm 1$ share the exact profile of `gaussianEddyVel A`. -/
theorem okuboWeiss_rademacherGaussianEddy (A s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss (rademacherGaussianEddy A s) x = s ^ 2 * okuboWeiss (gaussianEddyVel A) x := by
  rw [rademacherGaussianEddy_def, okuboWeiss_gaussianEddyVel, okuboWeiss_gaussianEddyVel]; ring

/-- For $A \ne 0$ and $\tau < 0$, the origin $0 \in \mathbb{R}^2$ is the only possible eddy core of
`gaussianEddyVel A` on $\mathbb{R}^2$. -/
theorem eq_zero_of_isEddyCore_gaussianEddyVel {A τ : ℝ} (hA : A ≠ 0) (hτ : τ < 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : IsEddyCore (gaussianEddyVel A) τ x) : x = 0 := by
  by_contra hx0
  rw [isEddyCore_iff] at hx; obtain ⟨hmin, hlt⟩ := hx
  have hnorm_lt : ‖x‖ < 1 := by
    have hmem := eddySublevelSet_gaussianEddyVel_subset_ball A hτ (mem_eddySublevelSet_iff.mpr hlt)
    simpa [Metric.mem_ball, dist_zero_right] using hmem
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ, hδ, hball⟩ := hmin
  set t : ℝ := max (1 / 2) (1 - δ / (2 * ‖x‖))
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt_one : t < 1 :=
    max_lt (by norm_num) (by linarith [show 0 < δ / (2 * ‖x‖) by positivity])
  have hdist : dist (t • x) x < δ := by
    have heq : t • x - x = (t - 1) • x := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
    have h1t : 1 - t ≤ δ / (2 * ‖x‖) := by linarith [le_max_right (1 / 2) (1 - δ / (2 * ‖x‖))]
    calc (1 - t) * ‖x‖ ≤ (δ / (2 * ‖x‖)) * ‖x‖ := mul_le_mul_of_nonneg_right h1t hnorm_pos.le
      _ = δ / 2 := by field_simp [hnorm_pos.ne']
      _ < δ := half_lt_self hδ
  have hle_ow := hball hdist
  set s₁ : ℝ := ‖t • x‖ ^ 2
  set s₂ : ℝ := ‖x‖ ^ 2
  have hs₁_lt_s₂ : s₁ < s₂ := by
    dsimp [s₁, s₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow]
    exact mul_lt_of_lt_one_left (sq_pos_of_pos hnorm_pos) (by nlinarith)
  have hs₂_lt_one : s₂ < 1 := by dsimp [s₂]; nlinarith
  have hprod_lt : (1 - s₂) * Real.exp (-s₂) < (1 - s₁) * Real.exp (-s₁) :=
    mul_lt_mul'' (by linarith) (Real.exp_lt_exp.mpr (by linarith)) (by linarith)
      (Real.exp_pos _).le
  have hA2 : 0 < 4 * A ^ 2 := by positivity
  rw [okuboWeiss_gaussianEddyVel, okuboWeiss_gaussianEddyVel] at hle_ow
  change -4 * A ^ 2 * (1 - s₂) * Real.exp (-s₂) ≤
      -4 * A ^ 2 * (1 - s₁) * Real.exp (-s₁) at hle_ow
  nlinarith

/-- For $A \ne 0$ and $\tau \in (-4 A^2, 0)$, `gaussianEddyVel A` has exact eddy count $1$ on
$\mathbb{R}^2$. -/
theorem eddyCoreCount_gaussianEddyVel_eq_one {A τ : ℝ} (hA : A ≠ 0)
    (hτ_gt : -4 * A ^ 2 < τ) (hτ_lt : τ < 0) : eddyCoreCount univ (gaussianEddyVel A) τ = 1 :=
  eddyCoreCount_eq_one_of_unique (mem_univ 0)
    (isStrictEddyCore_gaussianEddyVel_zero hA hτ_gt).isEddyCore
    (fun _ _ hxc ↦ eq_zero_of_isEddyCore_gaussianEddyVel hA hτ_lt hxc)

/-- Both Rademacher realizations $s \in \{-1, 1\}$ of `rademacherGaussianEddy A` have eddy count
$1$ on $\mathbb{R}^2$ for $A \ne 0$ and $\tau \in (-4 A^2, 0)$. -/
theorem eddyCoreCount_rademacherGaussianEddy_eq_one {A τ : ℝ} (hA : A ≠ 0)
    (hτ_gt : -4 * A ^ 2 < τ) (hτ_lt : τ < 0) {s : ℝ} (hs : s = -1 ∨ s = 1) :
    eddyCoreCount univ (rademacherGaussianEddy A s) τ = 1 := by
  rcases hs with rfl | rfl
  · rw [rademacherGaussianEddy_neg_one]
    exact eddyCoreCount_gaussianEddyVel_eq_one (neg_ne_zero.mpr hA) (by simpa using hτ_gt) hτ_lt
  · rw [rademacherGaussianEddy_one]
    exact eddyCoreCount_gaussianEddyVel_eq_one hA hτ_gt hτ_lt

/-- Expected eddy count of `rademacherGaussianEddy A` under `TauCeti.Probability.rademacherMeasure`
equals $1$ for $A \ne 0$ and $\tau \in (-4 A^2, 0)$. -/
theorem integral_eddyCoreCount_rademacherGaussianEddy {A τ : ℝ} (hA : A ≠ 0)
    (hτ_gt : -4 * A ^ 2 < τ) (hτ_lt : τ < 0) :
    ∫ s, (eddyCoreCount univ (rademacherGaussianEddy A s) τ : ℝ)
      ∂TauCeti.Probability.rademacherMeasure = 1 := by
  rw [TauCeti.Probability.integral_rademacherMeasure,
    eddyCoreCount_rademacherGaussianEddy_eq_one hA hτ_gt hτ_lt (Or.inl rfl),
    eddyCoreCount_rademacherGaussianEddy_eq_one hA hτ_gt hτ_lt (Or.inr rfl)]
  norm_num

/-- **Zero-mean anomaly Okubo–Weiss underestimation.** For $A \ne 0$, every realization of
`rademacherGaussianEddy A` is $C^\infty$ and classically divergence-free on $\mathbb{R}^2$, and the
posterior mean velocity vanishes identically ($\mathrm{OW}(\bar{u}) \equiv 0$), whereas the
expected Okubo–Weiss value at the core under `TauCeti.Probability.rademacherMeasure` is
$\mathbb{E}[\mathrm{OW}(U)(0)] = -4 A^2 < 0$. -/
theorem rademacherGaussianEddy_posteriorMean_zero_and_expected_ow_neg {A : ℝ} (hA : A ≠ 0) :
    (∀ s, ContDiff ℝ ⊤ (rademacherGaussianEddy A s)) ∧
    (∀ s, TauCeti.PDE.IsClassicalDivergenceFreeOn univ (rademacherGaussianEddy A s)) ∧
    posteriorMeanVel TauCeti.Probability.rademacherMeasure (rademacherGaussianEddy A) = 0 ∧
    (∀ x, okuboWeiss
      (posteriorMeanVel TauCeti.Probability.rademacherMeasure (rademacherGaussianEddy A)) x = 0) ∧
    ∫ s, okuboWeiss (rademacherGaussianEddy A s) 0 ∂TauCeti.Probability.rademacherMeasure =
      -4 * A ^ 2 ∧
    ∫ s, okuboWeiss (rademacherGaussianEddy A s) 0 ∂TauCeti.Probability.rademacherMeasure < 0 := by
  have hint :
      ∫ s, okuboWeiss (rademacherGaussianEddy A s) 0 ∂TauCeti.Probability.rademacherMeasure =
        -4 * A ^ 2 := by
    rw [TauCeti.Probability.integral_rademacherMeasure, okuboWeiss_rademacherGaussianEddy,
      okuboWeiss_rademacherGaussianEddy, okuboWeiss_gaussianEddyVel_zero]
    simp only [smul_eq_mul]; ring
  refine ⟨contDiff_rademacherGaussianEddy A, isClassicalDivergenceFreeOn_rademacherGaussianEddy A,
    posteriorMeanVel_rademacherGaussianEddy A, fun x ↦ by simp, hint, ?_⟩
  rw [hint]; linarith [sq_pos_of_ne_zero hA]

private lemma not_isEddyCore_zero_of_neg {τ : ℝ} (hτ : τ < 0) (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsEddyCore 0 τ x := by
  rw [isEddyCore_iff, okuboWeiss_zero]; exact fun ⟨_, h⟩ ↦ (not_lt_of_ge hτ.le) h

private lemma rademacherMeasure_pair_eq_one :
    TauCeti.Probability.rademacherMeasure {(-1 : ℝ), 1} = 1 := by
  rw [show ({(-1 : ℝ), 1} : Set ℝ) = {(-1 : ℝ)} ∪ {(1 : ℝ)} from rfl,
    measure_union (Set.disjoint_singleton.mpr (by norm_num)) (MeasurableSet.singleton _),
    TauCeti.Probability.rademacherMeasure_singleton,
    TauCeti.Probability.rademacherMeasure_singleton]
  simp only [true_or, or_true, ↓reduceIte]
  exact ENNReal.add_halves 1

/-- **Confidence-thresholded occurrence vs deterministic posterior-mean separation.** For $A \ne 0$,
$\tau \in (-4 A^2, 0)$, $r \ge 0$, and $p_{\mathrm{th}} \le 1$, `rademacherGaussianEddy A` under
`TauCeti.Probability.rademacherMeasure` achieves occurrence probability $1$ (hence
`IsConfidenceIdentified`) around $0$, whereas the posterior mean velocity detects no eddy within
radius $r$ and has global `eddyCoreCount` equal to $0$. -/
theorem rademacherGaussianEddy_confidence_vs_deterministic {A τ r p_th : ℝ}
    (hA : A ≠ 0) (hτ_gt : -4 * A ^ 2 < τ) (hτ_lt : τ < 0) (hr : 0 ≤ r) (hp : p_th ≤ 1) :
    eddyOccurrenceProb TauCeti.Probability.rademacherMeasure (rademacherGaussianEddy A) τ 0 r = 1 ∧
    IsConfidenceIdentified TauCeti.Probability.rademacherMeasure
      (rademacherGaussianEddy A) τ 0 r p_th ∧
    ¬ HasEddyCoreWithin
      (posteriorMeanVel TauCeti.Probability.rademacherMeasure (rademacherGaussianEddy A)) τ 0 r ∧
    eddyCoreCount univ
      (posteriorMeanVel TauCeti.Probability.rademacherMeasure (rademacherGaussianEddy A)) τ = 0 :=
  by
  have hsub : {(-1 : ℝ), 1} ⊆ {s | HasEddyCoreWithin (rademacherGaussianEddy A s) τ 0 r} := by
    rintro s (rfl | rfl)
    · refine ⟨0, Metric.mem_closedBall_self hr, ?_⟩
      rw [rademacherGaussianEddy_neg_one]
      exact (isStrictEddyCore_gaussianEddyVel_zero (neg_ne_zero.mpr hA)
        (by simpa using hτ_gt)).isEddyCore
    · refine ⟨0, Metric.mem_closedBall_self hr, ?_⟩
      rw [rademacherGaussianEddy_one]
      exact (isStrictEddyCore_gaussianEddyVel_zero hA hτ_gt).isEddyCore
  have hmeas : TauCeti.Probability.rademacherMeasure
      {s | HasEddyCoreWithin (rademacherGaussianEddy A s) τ 0 r} = 1 :=
    le_antisymm prob_le_one (rademacherMeasure_pair_eq_one ▸ measure_mono hsub)
  have hprob : eddyOccurrenceProb TauCeti.Probability.rademacherMeasure
      (rademacherGaussianEddy A) τ 0 r = 1 := by
    rw [eddyOccurrenceProb_def, Measure.real, hmeas, ENNReal.toReal_one]
  refine ⟨hprob, by rw [isConfidenceIdentified_iff, hprob]; exact hp, ?_, ?_⟩
  · rw [posteriorMeanVel_rademacherGaussianEddy, hasEddyCoreWithin_iff]
    exact fun ⟨x, _, hxc⟩ ↦ not_isEddyCore_zero_of_neg hτ_lt x hxc
  · rw [posteriorMeanVel_rademacherGaussianEddy]
    exact eddyCoreCount_zero_of_forall_not_isEddyCore fun x _ ↦ not_isEddyCore_zero_of_neg hτ_lt x

/-- Three-snapshot random smooth solenoidal velocity sequence that equals `gaussianEddyVel A` for
$t \ne 1$ and undergoes zero-mean sign uncertainty `rademacherGaussianEddy A s` at $t = 1$. -/
def rademacherEddyTimeSeries (A s : ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  if t = 1 then rademacherGaussianEddy A s else gaussianEddyVel A
theorem rademacherEddyTimeSeries_def (A s : ℝ) (t : ℤ) :
    rademacherEddyTimeSeries A s t =
      if t = 1 then rademacherGaussianEddy A s else gaussianEddyVel A := by rfl

/-- **Multi-snapshot eddy lifetime separation.** For $A \ne 0$, $\tau \in (-4 A^2, 0)$,
$d_0 \ge 0$, and $d_{\mathrm{track}} \ge 0$:
1. Both Rademacher realizations $s \in \{-1, 1\}$ of `rademacherEddyTimeSeries A` admit the
   stationary tracked eddy path $\gamma \equiv 0$ across $[0, 2]$ anchored at $(x_0 = 0, t_0 = 0)$
   with duration `trackedPathDuration 0 2 = 3`.
2. For the posterior-mean velocity sequence under `TauCeti.Probability.rademacherMeasure`, the
   $t = 1$ snapshot vanishes identically and has no eddy cores anywhere on $\mathbb{R}^2$, so no
   tracked path anchored at $t_0 = 0$ can reach $t = 1$ (every tracked path satisfies
   $t_{\max} = 0$, giving forward duration $1 < 3$). -/
theorem rademacherGaussianEddy_lifetime_separation {A τ d₀ dTrack : ℝ}
    (hA : A ≠ 0) (hτ_gt : -4 * A ^ 2 < τ) (hτ_lt : τ < 0) (hd₀ : 0 ≤ d₀) (hdTrack : 0 ≤ dTrack) :
    (∀ s, s = -1 ∨ s = 1 →
      IsTrackedEddyPath (rademacherEddyTimeSeries A s) τ 0 0 d₀ dTrack 0 2 (fun _ ↦ 0)) ∧
    trackedPathDuration 0 2 = 3 ∧
    posteriorMeanVel TauCeti.Probability.rademacherMeasure
      (fun s ↦ rademacherEddyTimeSeries A s 1) = 0 ∧
    (∀ x, ¬ IsEddyCore
      (posteriorMeanVel TauCeti.Probability.rademacherMeasure
        (fun s ↦ rademacherEddyTimeSeries A s 1)) τ x) ∧
    IsTrackedEddyPath
      (fun t ↦ posteriorMeanVel TauCeti.Probability.rademacherMeasure
        (fun s ↦ rademacherEddyTimeSeries A s t))
      τ 0 0 d₀ dTrack 0 0 (fun _ ↦ 0) ∧
    trackedPathDuration 0 0 = 1 ∧
    ∀ tMin tMax γ,
      IsTrackedEddyPath
        (fun t ↦ posteriorMeanVel TauCeti.Probability.rademacherMeasure
          (fun s ↦ rademacherEddyTimeSeries A s t))
        τ 0 0 d₀ dTrack tMin tMax γ → tMax = 0 := by
  have hcore_real : ∀ s, s = -1 ∨ s = 1 → ∀ t,
      IsEddyCore (rademacherEddyTimeSeries A s t) τ 0 := fun s hs t ↦ by
    rw [rademacherEddyTimeSeries_def]; split_ifs
    · rcases hs with rfl | rfl
      · rw [rademacherGaussianEddy_neg_one]
        exact (isStrictEddyCore_gaussianEddyVel_zero (neg_ne_zero.mpr hA)
          (by simpa using hτ_gt)).isEddyCore
      · rw [rademacherGaussianEddy_one]
        exact (isStrictEddyCore_gaussianEddyVel_zero hA hτ_gt).isEddyCore
    · exact (isStrictEddyCore_gaussianEddyVel_zero hA hτ_gt).isEddyCore
  have hmean_one :
      posteriorMeanVel TauCeti.Probability.rademacherMeasure
        (fun s ↦ rademacherEddyTimeSeries A s 1) = 0 := by
    simp [rademacherEddyTimeSeries_def]
  have hmean_zero :
      posteriorMeanVel TauCeti.Probability.rademacherMeasure
        (fun s ↦ rademacherEddyTimeSeries A s 0) = gaussianEddyVel A := by
    ext x; simp [rademacherEddyTimeSeries_def]
  refine ⟨?_, by decide, hmean_one, ?_, ?_, by decide, ?_⟩
  · intro s hs
    exact ⟨⟨by omega, by omega⟩, by simpa using hd₀, fun t _ _ ↦ hcore_real s hs t,
      fun _ _ _ ↦ by simpa using hdTrack⟩
  · intro x; rw [hmean_one]; exact not_isEddyCore_zero_of_neg hτ_lt x
  · refine ⟨⟨le_rfl, le_rfl⟩, by simpa using hd₀, fun t ht1 ht2 ↦ ?_,
      fun t ht1 ht2 ↦ absurd ht2 (not_lt_of_ge ht1)⟩
    have ht0 : t = 0 := le_antisymm ht2 ht1
    subst ht0; dsimp only; rw [hmean_zero]
    exact (isStrictEddyCore_gaussianEddyVel_zero hA hτ_gt).isEddyCore
  · intro tMin tMax γ htr
    have h0_le : 0 ≤ tMax := htr.1.2
    by_contra hne
    have h1_le : 1 ≤ tMax := by omega
    have hcore1 := htr.2.2.1 1 (htr.1.1.trans (by omega)) h1_le
    dsimp only at hcore1; rw [hmean_one] at hcore1
    exact not_isEddyCore_zero_of_neg hτ_lt (γ 1) hcore1

end Papers.arxiv_2405_12342

end
