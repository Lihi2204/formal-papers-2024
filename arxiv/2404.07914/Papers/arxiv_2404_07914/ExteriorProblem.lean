module

/- Source paper attribution (adapted work):
   Adapted from: Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis,
   "Convergence, divergence, and inherent oscillations in MFS solutions of
   two-dimensional Laplace-Neumann problems", arXiv:2404.07914 (2024-04-11),
   https://arxiv.org/abs/2404.07914. Copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/
public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2404_07914.PoissonIntegrals

/-!
# Exterior Circular Laplace-Neumann Problem Formulation (`arXiv:2404.07914`, Section 3)

This module formalizes the exterior two-dimensional magnetostatic Laplace-Neumann problem for a
perfectly permeable circular cylinder ($\mu = \infty$, radius $\rho_{\mathrm{cyl}}$) illuminated
by an external line current $I$ at $(\rho_{\mathrm{fil}}, 0)$ with $\rho_{\mathrm{fil}} >
\rho_{\mathrm{cyl}} > 0$, from Section 3 (`\label{Problemdesciption}`, lines 213–269) of
Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis, *Convergence, divergence, and
inherent oscillations in MFS solutions of two-dimensional Laplace-Neumann problems*
(`arXiv:2404.07914v1`).

## Main declarations

* **Polar geometry and radial derivatives**: `Papers.arxiv_2404_07914.polarToComplex`,
  `Papers.arxiv_2404_07914.polarToComplex_def`, `Papers.arxiv_2404_07914.polarToComplex_apply`,
  `Papers.arxiv_2404_07914.norm_polarToComplex`,
  `Papers.arxiv_2404_07914.norm_polarToComplex_sub_ofReal`,
  `Papers.arxiv_2404_07914.norm_polarToComplex_sub_polarToComplex`,
  `Papers.arxiv_2404_07914.polarToComplex_ne_zero`,
  `Papers.arxiv_2404_07914.hasDerivAt_polarToComplex`,
  `Papers.arxiv_2404_07914.hasDerivAt_comp_polarToComplex`,
  `Papers.arxiv_2404_07914.fderiv_polarToComplex_radial`.
* **Incident potential**: `Papers.arxiv_2404_07914.extIncidentPotential`,
  `Papers.arxiv_2404_07914.extIncidentPotential_def`,
  `Papers.arxiv_2404_07914.extIncidentPotential_apply`,
  `Papers.arxiv_2404_07914.extIncidentPotential_polar`,
  `Papers.arxiv_2404_07914.extIncidentPotential_toComplex`,
  `Papers.arxiv_2404_07914.harmonicOnNhd_extIncidentPotential`,
  `Papers.arxiv_2404_07914.laplacian_extIncidentPotential`,
  `Papers.arxiv_2404_07914.radialDeriv_extIncidentPotential`.
* **Neumann self-consistency condition**: `Papers.arxiv_2404_07914.extSelfConsistency_eq_zero`.
* **Critical radius, exact scattered potential, and total potential**:
  `Papers.arxiv_2404_07914.criticalRadius`, `Papers.arxiv_2404_07914.criticalRadius_def`,
  `Papers.arxiv_2404_07914.criticalRadius_pos`,
  `Papers.arxiv_2404_07914.criticalRadius_lt_of_lt`,
  `Papers.arxiv_2404_07914.extExactScatteredPotential`,
  `Papers.arxiv_2404_07914.extExactScatteredPotential_def`,
  `Papers.arxiv_2404_07914.extExactScatteredPotential_polar`,
  `Papers.arxiv_2404_07914.extExactScatteredPotential_toComplex`,
  `Papers.arxiv_2404_07914.harmonicOnNhd_extExactScatteredPotential`,
  `Papers.arxiv_2404_07914.harmonicOnNhd_extExactScatteredPotential_exterior`,
  `Papers.arxiv_2404_07914.laplacian_extExactScatteredPotential_of_lt_norm`,
  `Papers.arxiv_2404_07914.tendsto_extExactScatteredPotential_cocompact`,
  `Papers.arxiv_2404_07914.extExactScatteredPotential_neumannBC`,
  `Papers.arxiv_2404_07914.extTotalPotential`,
  `Papers.arxiv_2404_07914.harmonicOnNhd_extTotalPotential_exterior`,
  `Papers.arxiv_2404_07914.laplacian_extTotalPotential_of_lt_norm`,
  `Papers.arxiv_2404_07914.tendsto_extTotalPotential_sub_extIncidentPotential_cocompact`,
  `Papers.arxiv_2404_07914.radialDeriv_extTotalPotential_eq_zero`,
  `Papers.arxiv_2404_07914.deriv_radial_extTotalPotential_eq_zero`,
  `Papers.arxiv_2404_07914.radialDeriv_extTotalPotential_eq_zero_of_norm_eq`,
  `Papers.arxiv_2404_07914.extExteriorProblem_witness`.

## Source correspondence

`ex_article.tex`, Section 3:
* Lines 215–216: polar coordinates `polarToComplex`, radial derivative calculus
  `hasDerivAt_polarToComplex`, `hasDerivAt_comp_polarToComplex`, `fderiv_polarToComplex_radial`.
* `\eqref{Az_inc}`, `\eqref{Rfil}` (lines 226–233): `extIncidentPotential`,
  `extIncidentPotential_polar`, `extIncidentPotential_toComplex`,
  `harmonicOnNhd_extIncidentPotential`, `laplacian_extIncidentPotential`,
  `radialDeriv_extIncidentPotential`.
* `\eqref{scc_external2}` (lines 243–246): `extSelfConsistency_eq_zero`.
* `\eqref{bc0}`, `\eqref{Asc-exactsolution}`, `\eqref{rho-cri}` (lines 225, 235–258):
  `criticalRadius`, `criticalRadius_pos`, `criticalRadius_lt_of_lt`,
  `extExactScatteredPotential`, `extExactScatteredPotential_polar`,
  `extExactScatteredPotential_toComplex`, `harmonicOnNhd_extExactScatteredPotential`,
  `harmonicOnNhd_extExactScatteredPotential_exterior`,
  `laplacian_extExactScatteredPotential_of_lt_norm`,
  `tendsto_extExactScatteredPotential_cocompact`, `extExactScatteredPotential_neumannBC`,
  `extTotalPotential`, `harmonicOnNhd_extTotalPotential_exterior`,
  `laplacian_extTotalPotential_of_lt_norm`,
  `tendsto_extTotalPotential_sub_extIncidentPotential_cocompact`,
  `radialDeriv_extTotalPotential_eq_zero`, `deriv_radial_extTotalPotential_eq_zero`,
  `radialDeriv_extTotalPotential_eq_zero_of_norm_eq`.

## Formalization Notes

* Formalization note (Section 3, `\eqref{Az_inc}`, `\eqref{scc_external2}`, `\eqref{rho-cri}`):
  Positivity of the cylinder radius `0 < ρ_cyl` and reference distance `0 < d_ref` is implicit
  in the physical problem statement and is stated explicitly in the Lean hypotheses.
* Formalization note (Section 3, `\eqref{Asc-exactsolution}`):
  The polar logarithm representation `extExactScatteredPotential_polar` requires `0 < ρ` and
  `(ρ, φ) ≠ (ρ_cri, 0)` (which hold automatically on the exterior domain `ρ ≥ ρ_cyl` whenever
  `0 < ρ_cyl < ρ_fil`); at the omitted image poles `{0, ρ_cri}`, `Real.log 0 = 0` would otherwise
  disagree with the separated logarithmic difference.
-/

@[expose] public section

namespace Papers.arxiv_2404_07914

open scoped Interval Laplacian Real Topology

open Filter InnerProductSpace MeasureTheory

/-! ### Section 1: Polar Coordinates and Radial Directional Derivative Calculus -/

section PolarGeometry

/-- Map polar coordinates `(ρ, φ)` to the complex plane `ρ * exp (φ * I)`. -/
noncomputable def polarToComplex (ρ φ : ℝ) : ℂ :=
  (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

/-- Definitional expansion of `Papers.arxiv_2404_07914.polarToComplex`. -/
theorem polarToComplex_def (ρ φ : ℝ) :
    polarToComplex ρ φ = (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.polarToComplex`. -/
@[simp, grind =]
theorem polarToComplex_apply (ρ φ : ℝ) :
    polarToComplex ρ φ = (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := rfl

/-- Real part of `polarToComplex ρ φ`. -/
theorem polarToComplex_re (ρ φ : ℝ) : (polarToComplex ρ φ).re = ρ * Real.cos φ := by
  rw [polarToComplex_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re]
  ring

/-- Imaginary part of `polarToComplex ρ φ`. -/
theorem polarToComplex_im (ρ φ : ℝ) : (polarToComplex ρ φ).im = ρ * Real.sin φ := by
  rw [polarToComplex_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- Identification of `polarToComplex ρ φ` with `circleMap 0 ρ φ`. -/
theorem polarToComplex_eq_circleMap (ρ φ : ℝ) :
    polarToComplex ρ φ = circleMap 0 ρ φ := by
  rw [polarToComplex_def, circleMap_zero]

/-- Bridge identifying `polarToComplex ρ φ` with `BoundaryElement.toComplex` applied to
`(ρ cos φ, ρ sin φ) ∈ EuclideanSpace ℝ (Fin 2)`. -/
theorem polarToComplex_eq_toComplex (ρ φ : ℝ) :
    polarToComplex ρ φ = BoundaryElement.toComplex !₂[ρ * Real.cos φ, ρ * Real.sin φ] := by
  apply Complex.ext
  · rw [polarToComplex_re, BoundaryElement.toComplex_re]
    rfl
  · rw [polarToComplex_im, BoundaryElement.toComplex_im]
    rfl

/-- Norm of `polarToComplex ρ φ` is `|ρ|`. -/
theorem norm_polarToComplex (ρ φ : ℝ) : ‖polarToComplex ρ φ‖ = |ρ| := by
  rw [polarToComplex_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For `0 ≤ ρ`, `‖polarToComplex ρ φ‖ = ρ`. -/
theorem norm_polarToComplex_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    ‖polarToComplex ρ φ‖ = ρ := by
  rw [norm_polarToComplex, abs_of_nonneg hρ]

/-- `polarToComplex ρ φ` is nonzero whenever `ρ ≠ 0`. -/
theorem polarToComplex_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (φ : ℝ) :
    polarToComplex ρ φ ≠ 0 := by
  rw [polarToComplex_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ) (Complex.exp_ne_zero _)

/-- `polarToComplex ρ φ` is distinct from `(a : ℂ)` whenever `|ρ| ≠ |a|`. -/
theorem polarToComplex_ne_ofReal_of_abs_ne {ρ a : ℝ} (h : |ρ| ≠ |a|) (φ : ℝ) :
    polarToComplex ρ φ ≠ (a : ℂ) := by
  intro heq
  apply h
  have hnorm := congrArg norm heq
  rw [norm_polarToComplex, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- Distance between `polarToComplex ρ φ` and a real point `(a : ℂ)`. -/
theorem norm_polarToComplex_sub_ofReal (ρ φ a : ℝ) :
    ‖polarToComplex ρ φ - (a : ℂ)‖ = Real.sqrt (ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos φ) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    polarToComplex_re, polarToComplex_im, sub_zero]
  have hcs := Real.sin_sq_add_cos_sq φ
  have halg : (ρ * Real.cos φ - a) * (ρ * Real.cos φ - a) + (ρ * Real.sin φ) * (ρ * Real.sin φ) =
      ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos φ := by
    calc (ρ * Real.cos φ - a) * (ρ * Real.cos φ - a) + (ρ * Real.sin φ) * (ρ * Real.sin φ)
        = ρ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + a ^ 2 - 2 * ρ * a * Real.cos φ := by ring
      _ = ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos φ := by rw [hcs]; ring
  rw [halg]

/-- Distance between two points in polar coordinates `(ρ₁, φ₁)` and `(ρ₂, φ₂)`. -/
theorem norm_polarToComplex_sub_polarToComplex (ρ₁ φ₁ ρ₂ φ₂ : ℝ) :
    ‖polarToComplex ρ₁ φ₁ - polarToComplex ρ₂ φ₂‖ =
      Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (φ₁ - φ₂)) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, polarToComplex_re, polarToComplex_im]
  have hcs1 := Real.sin_sq_add_cos_sq φ₁
  have hcs2 := Real.sin_sq_add_cos_sq φ₂
  have hsub := Real.cos_sub φ₁ φ₂
  have halg : (ρ₁ * Real.cos φ₁ - ρ₂ * Real.cos φ₂) * (ρ₁ * Real.cos φ₁ - ρ₂ * Real.cos φ₂) +
        (ρ₁ * Real.sin φ₁ - ρ₂ * Real.sin φ₂) * (ρ₁ * Real.sin φ₁ - ρ₂ * Real.sin φ₂) =
      ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (φ₁ - φ₂) := by
    calc (ρ₁ * Real.cos φ₁ - ρ₂ * Real.cos φ₂) * (ρ₁ * Real.cos φ₁ - ρ₂ * Real.cos φ₂) +
          (ρ₁ * Real.sin φ₁ - ρ₂ * Real.sin φ₂) * (ρ₁ * Real.sin φ₁ - ρ₂ * Real.sin φ₂)
        = ρ₁ ^ 2 * (Real.sin φ₁ ^ 2 + Real.cos φ₁ ^ 2) +
            ρ₂ ^ 2 * (Real.sin φ₂ ^ 2 + Real.cos φ₂ ^ 2) -
            2 * ρ₁ * ρ₂ * (Real.cos φ₁ * Real.cos φ₂ + Real.sin φ₁ * Real.sin φ₂) := by ring
      _ = ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (φ₁ - φ₂) := by
          rw [hcs1, hcs2, ← hsub]; ring
  rw [halg]

/-- Derivative of `r ↦ polarToComplex r φ` with respect to the radial coordinate `r`. -/
theorem hasDerivAt_polarToComplex (ρ φ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ polarToComplex r φ) (Complex.exp ((φ : ℂ) * Complex.I)) ρ := by
  have hreal : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 ρ := Complex.ofRealCLM.hasDerivAt
  have hmul := hreal.mul_const (Complex.exp ((φ : ℂ) * Complex.I))
  simpa [polarToComplex_def] using hmul

/-- Chain rule along a ray of fixed angle `φ`: if `f` has Fréchet derivative `L` at
`polarToComplex ρ φ`, then `r ↦ f (polarToComplex r φ)` has derivative `L (exp (φ * I))` at `ρ`. -/
theorem hasDerivAt_comp_polarToComplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {L : ℂ →L[ℝ] E} {ρ φ : ℝ}
    (hf : HasFDerivAt f L (polarToComplex ρ φ)) :
    HasDerivAt (fun r : ℝ ↦ f (polarToComplex r φ))
      (L (Complex.exp ((φ : ℂ) * Complex.I))) ρ :=
  hf.comp_hasDerivAt ρ (hasDerivAt_polarToComplex ρ φ)

/-- Identification of the radial directional Fréchet derivative with the real radial derivative
`deriv (fun r ↦ f (polarToComplex r φ)) ρ` when `f` is `ℝ`-differentiable at
`polarToComplex ρ φ`. -/
theorem fderiv_polarToComplex_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {ρ φ : ℝ} (hf : DifferentiableAt ℝ f (polarToComplex ρ φ)) :
    fderiv ℝ f (polarToComplex ρ φ) (Complex.exp ((φ : ℂ) * Complex.I)) =
      deriv (fun r : ℝ ↦ f (polarToComplex r φ)) ρ :=
  (hasDerivAt_comp_polarToComplex hf.hasFDerivAt).deriv.symm

private lemma inner_polarToComplex_sub_ofReal_exp (ρ φ a : ℝ) :
    inner ℝ (polarToComplex ρ φ - (a : ℂ)) (Complex.exp ((φ : ℂ) * Complex.I)) =
      ρ - a * Real.cos φ := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, polarToComplex_re, polarToComplex_im, sub_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hcs := Real.sin_sq_add_cos_sq φ
  calc Real.cos φ * (ρ * Real.cos φ - a) - Real.sin φ * -(ρ * Real.sin φ)
      = ρ * (Real.sin φ ^ 2 + Real.cos φ ^ 2) - a * Real.cos φ := by ring
    _ = ρ - a * Real.cos φ := by rw [hcs]; ring

private lemma norm_sq_polarToComplex_sub_ofReal (ρ φ a : ℝ) :
    ‖polarToComplex ρ φ - (a : ℂ)‖ ^ 2 = ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos φ := by
  rw [norm_polarToComplex_sub_ofReal, Real.sq_sqrt]
  have hcs := Real.sin_sq_add_cos_sq φ
  have hnonneg : 0 ≤ (ρ * Real.cos φ - a) ^ 2 + (ρ * Real.sin φ) ^ 2 := by positivity
  have heq : (ρ * Real.cos φ - a) ^ 2 + (ρ * Real.sin φ) ^ 2 =
      ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos φ := by
    calc (ρ * Real.cos φ - a) ^ 2 + (ρ * Real.sin φ) ^ 2
        = ρ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + a ^ 2 - 2 * ρ * a * Real.cos φ := by ring
      _ = ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos φ := by rw [hcs]; ring
  linarith

private lemma fderiv_planarNewtonianKernel_sub_ofReal_polar (ρ φ a : ℝ) :
    fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (w - (a : ℂ)))
        (polarToComplex ρ φ) (Complex.exp ((φ : ℂ) * Complex.I)) =
      -(2 * Real.pi)⁻¹ * ((ρ - a * Real.cos φ) / (ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos φ)) := by
  rw [TauCeti.fderiv_planarNewtonianKernel_sub_apply, norm_sq_polarToComplex_sub_ofReal,
    inner_polarToComplex_sub_ofReal_exp, div_eq_mul_inv]
  ring

private lemma polarToComplex_norm_arg (z : ℂ) :
    polarToComplex ‖z‖ (Complex.arg z) = z := by
  rw [polarToComplex_def]
  exact Complex.norm_mul_exp_arg_mul_I z

private lemma exp_arg_mul_I_eq_inv_smul {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ = r) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = (r⁻¹ : ℝ) • z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.real_smul, Complex.ofReal_inv]
  calc Complex.exp ((Complex.arg z : ℂ) * Complex.I)
      = (r : ℂ)⁻¹ * ((r : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
          field_simp [hrC]
    _ = (r : ℂ)⁻¹ * z := by rw [h]

end PolarGeometry

/-! ### Section 2: Incident Vector Potential (`\eqref{Az_inc}`, `\eqref{Rfil}`) -/

section IncidentPotential

/-- Incident magnetostatic vector potential `A_z^{inc}` (`\eqref{Az_inc}`) produced by the line
current `I` at `(rfil, 0)` with permeability `μ₀` and reference distance `dref`. -/
noncomputable def extIncidentPotential (μ₀ I rfil dref : ℝ) (z : ℂ) : ℝ :=
  μ₀ * I * (TauCeti.planarNewtonianKernel (z - (rfil : ℂ)) + (2 * Real.pi)⁻¹ * Real.log dref)

/-- Definitional expansion of `Papers.arxiv_2404_07914.extIncidentPotential`. -/
theorem extIncidentPotential_def (μ₀ I rfil dref : ℝ) (z : ℂ) :
    extIncidentPotential μ₀ I rfil dref z =
      μ₀ * I * (TauCeti.planarNewtonianKernel (z - (rfil : ℂ)) +
        (2 * Real.pi)⁻¹ * Real.log dref) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.extIncidentPotential`. -/
@[simp, grind =]
theorem extIncidentPotential_apply (μ₀ I rfil dref : ℝ) (z : ℂ) :
    extIncidentPotential μ₀ I rfil dref z =
      μ₀ * I * (TauCeti.planarNewtonianKernel (z - (rfil : ℂ)) +
        (2 * Real.pi)⁻¹ * Real.log dref) := rfl

/-- Polar representation `\eqref{Az_inc}`–`\eqref{Rfil}` of `extIncidentPotential` away from the
filament pole `(rfil, 0)` for `0 < dref`. -/
theorem extIncidentPotential_polar {μ₀ I rfil dref ρ φ : ℝ} (hdref : 0 < dref)
    (hne : polarToComplex ρ φ ≠ (rfil : ℂ)) :
    extIncidentPotential μ₀ I rfil dref (polarToComplex ρ φ) =
      -(μ₀ * I / (2 * Real.pi)) *
        Real.log (Real.sqrt (ρ ^ 2 + rfil ^ 2 - 2 * ρ * rfil * Real.cos φ) / dref) := by
  have hdist_pos : 0 < ‖polarToComplex ρ φ - (rfil : ℂ)‖ := norm_sub_pos_iff.mpr hne
  rw [norm_polarToComplex_sub_ofReal] at hdist_pos
  rw [extIncidentPotential_def, TauCeti.planarNewtonianKernel_def, norm_polarToComplex_sub_ofReal,
    Real.log_div hdist_pos.ne' hdref.ne', div_eq_mul_inv]
  ring

/-- Bridge expressing `extIncidentPotential` on `EuclideanSpace ℝ (Fin 2)` (via
`BoundaryElement.toComplex`) in terms of `BoundaryElement.singleLayerKernel`. -/
theorem extIncidentPotential_toComplex (μ₀ I rfil dref : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    extIncidentPotential μ₀ I rfil dref (BoundaryElement.toComplex x) =
      μ₀ * I * (BoundaryElement.singleLayerKernel x !₂[rfil, 0] +
        (2 * Real.pi)⁻¹ * Real.log dref) := by
  have hfil : BoundaryElement.toComplex !₂[rfil, 0] = (rfil : ℂ) := by
    apply Complex.ext
    · rw [BoundaryElement.toComplex_re, Complex.ofReal_re]
      rfl
    · rw [BoundaryElement.toComplex_im, Complex.ofReal_im]
      rfl
  rw [extIncidentPotential_def, BoundaryElement.singleLayerKernel_eq_planarNewtonianKernel, hfil]

/-- The incident vector potential `extIncidentPotential` is harmonic away from the filament pole
`(rfil : ℂ)`. -/
theorem harmonicOnNhd_extIncidentPotential (μ₀ I rfil dref : ℝ) :
    HarmonicOnNhd (extIncidentPotential μ₀ I rfil dref) {(rfil : ℂ)}ᶜ := by
  have hfun : extIncidentPotential μ₀ I rfil dref =
      (μ₀ * I) • ((fun z : ℂ ↦ TauCeti.planarNewtonianKernel (z - (rfil : ℂ))) +
        fun _ : ℂ ↦ (2 * Real.pi)⁻¹ * Real.log dref) := by
    ext z
    simp
  rw [hfun]
  exact ((TauCeti.harmonicOnNhd_planarNewtonianKernel_sub (rfil : ℂ)).add
    (harmonicOnNhd_const _)).const_smul

/-- Pointwise Laplace equation `Δ A_z^{inc} = 0` away from `(rfil : ℂ)`. -/
theorem laplacian_extIncidentPotential {μ₀ I rfil dref : ℝ} {z : ℂ} (hz : z ≠ (rfil : ℂ)) :
    Δ (extIncidentPotential μ₀ I rfil dref) z = 0 :=
  (harmonicOnNhd_extIncidentPotential μ₀ I rfil dref z
    (Set.mem_compl_singleton_iff.mpr hz)).2.self_of_nhds

/-- Fréchet derivative of `extIncidentPotential` away from the filament pole `(rfil : ℂ)`. -/
theorem hasFDerivAt_extIncidentPotential {μ₀ I rfil dref : ℝ} {z : ℂ} (hz : z ≠ (rfil : ℂ)) :
    HasFDerivAt (extIncidentPotential μ₀ I rfil dref)
      ((μ₀ * I) • ((-(2 * Real.pi)⁻¹ * (‖z - (rfil : ℂ)‖ ^ 2)⁻¹) •
        innerSL ℝ (z - (rfil : ℂ)))) z := by
  have hkern := ((TauCeti.hasFDerivAt_planarNewtonianKernel_sub hz).add_const
    ((2 * Real.pi)⁻¹ * Real.log dref)).const_mul (μ₀ * I)
  have hfun : (fun y ↦ μ₀ * I *
      (TauCeti.planarNewtonianKernel (y - (rfil : ℂ)) + (2 * Real.pi)⁻¹ * Real.log dref)) =
      extIncidentPotential μ₀ I rfil dref :=
    funext fun y ↦ (extIncidentPotential_def _ _ _ _ y).symm
  rw [hfun] at hkern
  exact hkern

/-- `extIncidentPotential` is `ℝ`-differentiable away from `(rfil : ℂ)`. -/
theorem differentiableAt_extIncidentPotential {μ₀ I rfil dref : ℝ} {z : ℂ}
    (hz : z ≠ (rfil : ℂ)) :
    DifferentiableAt ℝ (extIncidentPotential μ₀ I rfil dref) z :=
  (hasFDerivAt_extIncidentPotential (μ₀ := μ₀) (I := I) (dref := dref) hz).differentiableAt

/-- Radial directional derivative of `extIncidentPotential` at `polarToComplex ρ φ ≠ (rfil : ℂ)`. -/
theorem radialDeriv_extIncidentPotential {μ₀ I rfil dref ρ φ : ℝ}
    (hne : polarToComplex ρ φ ≠ (rfil : ℂ)) :
    fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex ρ φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) =
      -(μ₀ * I / (2 * Real.pi)) *
        ((ρ - rfil * Real.cos φ) / (ρ ^ 2 + rfil ^ 2 - 2 * ρ * rfil * Real.cos φ)) := by
  have hf := (hasFDerivAt_extIncidentPotential (μ₀ := μ₀) (I := I) (dref := dref) hne).fderiv
  rw [hf, smul_apply, smul_eq_mul]
  have hsub := TauCeti.fderiv_planarNewtonianKernel_sub_apply (polarToComplex ρ φ) (rfil : ℂ)
    (Complex.exp ((φ : ℂ) * Complex.I))
  have hsub' := fderiv_planarNewtonianKernel_sub_ofReal_polar ρ φ rfil
  rw [hsub] at hsub'
  rw [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [hsub', div_eq_mul_inv]
  ring

end IncidentPotential

/-! ### Section 3: Neumann Self-Consistency Condition (`\eqref{scc_external2}`) -/

section SelfConsistency

private lemma polarToComplex_rcyl_ne_rfil {rcyl rfil : ℝ} (hrcyl : 0 < rcyl) (hlt : rcyl < rfil)
    (φ : ℝ) : polarToComplex rcyl φ ≠ (rfil : ℂ) :=
  polarToComplex_ne_ofReal_of_abs_ne (by
    rw [abs_of_pos hrcyl, abs_of_pos (lt_trans hrcyl hlt)]
    exact hlt.ne) φ

/-- Neumann self-consistency condition (`\eqref{scc_external2}`): for `0 < rcyl < rfil`,
`0 < dref`, and arbitrary `μ₀, I : ℝ`, the total normal-derivative flux of `-A_z^{inc}` around
the cylinder boundary `ρ = rcyl` vanishes, verified via
`poissonKernelIntegral_zero_zero_two_pi_of_one_lt`. -/
theorem extSelfConsistency_eq_zero {μ₀ I rcyl rfil dref : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (_hdref : 0 < dref) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (-fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl φ)
        (Complex.exp ((φ : ℂ) * Complex.I))) * rcyl = 0 := by
  have hrfil : 0 < rfil := lt_trans hrcyl hlt
  let x : ℝ := rfil / rcyl
  have hx : 1 < x := (one_lt_div hrcyl).mpr hlt
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hne : ∀ φ : ℝ, polarToComplex rcyl φ ≠ (rfil : ℂ) :=
    polarToComplex_rcyl_ne_rfil hrcyl hlt
  have heq : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      (-fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl φ)
        (Complex.exp ((φ : ℂ) * Complex.I))) * rcyl =
        (μ₀ * I / (2 * Real.pi)) *
          ((1 - x * Real.cos φ) / (x ^ 2 - 2 * x * Real.cos φ + 1)) := by
    intro φ _
    rw [radialDeriv_extIncidentPotential (hne φ)]
    have hd1 : rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ ≠ 0 := by
      have hsq : 0 < (rcyl - rfil) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
      have hle : 2 * rcyl * rfil * Real.cos φ ≤ 2 * rcyl * rfil * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one φ) (by positivity)
      linarith [show rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ ≥
        (rcyl - rfil) ^ 2 by nlinarith]
    have hd2 : x ^ 2 - 2 * x * Real.cos φ + 1 ≠ 0 := by
      have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne')
      have hle : 2 * x * Real.cos φ ≤ 2 * x * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one φ) (by positivity)
      linarith [show x ^ 2 - 2 * x * Real.cos φ + 1 ≥ (x - 1) ^ 2 by nlinarith]
    have hfrac : (rcyl * (rcyl - rfil * Real.cos φ)) /
          (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ) =
        (1 - x * Real.cos φ) / (x ^ 2 - 2 * x * Real.cos φ + 1) := by
      rw [div_eq_div_iff hd1 hd2]
      simp only [x]
      field_simp [hrcyl.ne']
      ring
    calc (-(-(μ₀ * I / (2 * Real.pi)) *
            ((rcyl - rfil * Real.cos φ) /
              (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ)))) * rcyl
        = (μ₀ * I / (2 * Real.pi)) * ((rcyl * (rcyl - rfil * Real.cos φ)) /
            (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ)) := by ring
      _ = (μ₀ * I / (2 * Real.pi)) *
            ((1 - x * Real.cos φ) / (x ^ 2 - 2 * x * Real.cos φ + 1)) := by rw [hfrac]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
    poissonKernelIntegral_zero_zero_two_pi_of_one_lt hx, mul_zero]

end SelfConsistency

/-! ### Section 4: Critical Radius, Exact Scattered Potential, and Boundary Condition -/

section ExactSolution

/-- Critical image radius `ρ_cri = ρ_cyl ^ 2 / ρ_fil` (`\eqref{rho-cri}`). -/
noncomputable def criticalRadius (rcyl rfil : ℝ) : ℝ :=
  rcyl ^ 2 / rfil

/-- Definitional expansion of `Papers.arxiv_2404_07914.criticalRadius`. -/
theorem criticalRadius_def (rcyl rfil : ℝ) :
    criticalRadius rcyl rfil = rcyl ^ 2 / rfil := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.criticalRadius`. -/
@[simp, grind =]
theorem criticalRadius_apply (rcyl rfil : ℝ) :
    criticalRadius rcyl rfil = rcyl ^ 2 / rfil := rfl

/-- Positivity of `criticalRadius rcyl rfil` when `0 < rcyl` and `0 < rfil`. -/
theorem criticalRadius_pos {rcyl rfil : ℝ} (hrcyl : 0 < rcyl) (hrfil : 0 < rfil) :
    0 < criticalRadius rcyl rfil := by
  rw [criticalRadius_def]
  exact div_pos (sq_pos_of_pos hrcyl) hrfil

/-- For `0 < rcyl < rfil`, the critical radius satisfies `criticalRadius rcyl rfil < rcyl`. -/
theorem criticalRadius_lt_of_lt {rcyl rfil : ℝ} (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) :
    criticalRadius rcyl rfil < rcyl := by
  rw [criticalRadius_def, div_lt_iff₀ (lt_trans hrcyl hlt)]
  nlinarith

private lemma polarToComplex_rcyl_ne_criticalRadius {rcyl rfil : ℝ} (hrcyl : 0 < rcyl)
    (hlt : rcyl < rfil) (φ : ℝ) : polarToComplex rcyl φ ≠ (criticalRadius rcyl rfil : ℂ) := by
  have hcri_pos : 0 < criticalRadius rcyl rfil :=
    criticalRadius_pos hrcyl (lt_trans hrcyl hlt)
  have hcri_lt : criticalRadius rcyl rfil < rcyl := criticalRadius_lt_of_lt hrcyl hlt
  exact polarToComplex_ne_ofReal_of_abs_ne (by
    rw [abs_of_pos hrcyl, abs_of_pos hcri_pos]
    exact hcri_lt.ne') φ

/-- Exact scattered magnetostatic vector potential `A_z^{sc}` (`\eqref{Asc-exactsolution}`),
generated by image line currents `+I` at `(ρ_cri, 0)` and `-I` at the origin `0`. -/
noncomputable def extExactScatteredPotential (μ₀ I rcyl rfil : ℝ) (z : ℂ) : ℝ :=
  μ₀ * I * (TauCeti.planarNewtonianKernel (z - (criticalRadius rcyl rfil : ℂ)) -
    TauCeti.planarNewtonianKernel z)

/-- Definitional expansion of `Papers.arxiv_2404_07914.extExactScatteredPotential`. -/
theorem extExactScatteredPotential_def (μ₀ I rcyl rfil : ℝ) (z : ℂ) :
    extExactScatteredPotential μ₀ I rcyl rfil z =
      μ₀ * I * (TauCeti.planarNewtonianKernel (z - (criticalRadius rcyl rfil : ℂ)) -
        TauCeti.planarNewtonianKernel z) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.extExactScatteredPotential`. -/
@[simp, grind =]
theorem extExactScatteredPotential_apply (μ₀ I rcyl rfil : ℝ) (z : ℂ) :
    extExactScatteredPotential μ₀ I rcyl rfil z =
      μ₀ * I * (TauCeti.planarNewtonianKernel (z - (criticalRadius rcyl rfil : ℂ)) -
        TauCeti.planarNewtonianKernel z) := rfl

/-- Polar representation `\eqref{Asc-exactsolution}` of `extExactScatteredPotential` for `0 < ρ`
and `polarToComplex ρ φ ≠ (criticalRadius rcyl rfil : ℂ)`. -/
theorem extExactScatteredPotential_polar {μ₀ I rcyl rfil ρ φ : ℝ} (hρ : 0 < ρ)
    (hne : polarToComplex ρ φ ≠ (criticalRadius rcyl rfil : ℂ)) :
    extExactScatteredPotential μ₀ I rcyl rfil (polarToComplex ρ φ) =
      -(μ₀ * I / (2 * Real.pi)) *
        Real.log (Real.sqrt (ρ ^ 2 + criticalRadius rcyl rfil ^ 2 -
          2 * ρ * criticalRadius rcyl rfil * Real.cos φ) / ρ) := by
  have hdist_pos : 0 < ‖polarToComplex ρ φ - (criticalRadius rcyl rfil : ℂ)‖ :=
    norm_sub_pos_iff.mpr hne
  rw [norm_polarToComplex_sub_ofReal] at hdist_pos
  rw [extExactScatteredPotential_def, TauCeti.planarNewtonianKernel_def,
    TauCeti.planarNewtonianKernel_def, norm_polarToComplex_sub_ofReal,
    norm_polarToComplex_of_nonneg hρ.le, Real.log_div hdist_pos.ne' hρ.ne', div_eq_mul_inv]
  ring

/-- Polar representation `\eqref{Asc-exactsolution}` on the closed exterior domain `rcyl ≤ ρ`
for `0 < rcyl < rfil`. -/
theorem extExactScatteredPotential_polar_of_rcyl_le {μ₀ I rcyl rfil ρ φ : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (hρ : rcyl ≤ ρ) :
    extExactScatteredPotential μ₀ I rcyl rfil (polarToComplex ρ φ) =
      -(μ₀ * I / (2 * Real.pi)) *
        Real.log (Real.sqrt (ρ ^ 2 + criticalRadius rcyl rfil ^ 2 -
          2 * ρ * criticalRadius rcyl rfil * Real.cos φ) / ρ) := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hrcyl hρ
  have hcri_pos : 0 < criticalRadius rcyl rfil :=
    criticalRadius_pos hrcyl (lt_trans hrcyl hlt)
  have hcri_lt : criticalRadius rcyl rfil < ρ :=
    lt_of_lt_of_le (criticalRadius_lt_of_lt hrcyl hlt) hρ
  have hne : polarToComplex ρ φ ≠ (criticalRadius rcyl rfil : ℂ) :=
    polarToComplex_ne_ofReal_of_abs_ne (by
      rw [abs_of_pos hρ_pos, abs_of_pos hcri_pos]
      exact hcri_lt.ne') φ
  exact extExactScatteredPotential_polar hρ_pos hne

/-- Bridge expressing `extExactScatteredPotential` on `EuclideanSpace ℝ (Fin 2)` (via
`BoundaryElement.toComplex`) in terms of `BoundaryElement.singleLayerKernel`. -/
theorem extExactScatteredPotential_toComplex (μ₀ I rcyl rfil : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    extExactScatteredPotential μ₀ I rcyl rfil (BoundaryElement.toComplex x) =
      μ₀ * I * (BoundaryElement.singleLayerKernel x !₂[criticalRadius rcyl rfil, 0] -
        BoundaryElement.singleLayerKernel x 0) := by
  have hcri : BoundaryElement.toComplex !₂[criticalRadius rcyl rfil, 0] =
      (criticalRadius rcyl rfil : ℂ) := by
    apply Complex.ext
    · rw [BoundaryElement.toComplex_re, Complex.ofReal_re]
      rfl
    · rw [BoundaryElement.toComplex_im, Complex.ofReal_im]
      rfl
  rw [extExactScatteredPotential_def, BoundaryElement.singleLayerKernel_eq_planarNewtonianKernel,
    BoundaryElement.singleLayerKernel_eq_planarNewtonianKernel, hcri,
    BoundaryElement.toComplex_zero, sub_zero]

/-- `extExactScatteredPotential` is harmonic away from the two image poles `0` and
`(criticalRadius rcyl rfil : ℂ)`. -/
theorem harmonicOnNhd_extExactScatteredPotential (μ₀ I rcyl rfil : ℝ) :
    HarmonicOnNhd (extExactScatteredPotential μ₀ I rcyl rfil)
      ({(0 : ℂ), (criticalRadius rcyl rfil : ℂ)}ᶜ) := by
  intro z hz
  have hz0 : z ≠ 0 := fun h0 ↦ hz (Or.inl h0)
  have hzcri : z ≠ (criticalRadius rcyl rfil : ℂ) := fun hcri ↦ hz (Or.inr hcri)
  have hfun : extExactScatteredPotential μ₀ I rcyl rfil =
      (μ₀ * I) • ((fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - (criticalRadius rcyl rfil : ℂ))) -
        TauCeti.planarNewtonianKernel) := by
    ext w
    simp
  rw [hfun]
  exact ((TauCeti.harmonicAt_planarNewtonianKernel_sub hzcri).sub
    (TauCeti.harmonicAt_planarNewtonianKernel hz0)).const_smul

/-- For `0 < rcyl < rfil`, `extExactScatteredPotential` is harmonic on the exterior region
`{z : ℂ | rcyl < ‖z‖}`. -/
theorem harmonicOnNhd_extExactScatteredPotential_exterior {μ₀ I rcyl rfil : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) :
    HarmonicOnNhd (extExactScatteredPotential μ₀ I rcyl rfil) {z : ℂ | rcyl < ‖z‖} := by
  refine (harmonicOnNhd_extExactScatteredPotential μ₀ I rcyl rfil).mono fun z hz ↦ ?_
  have hz_gt : rcyl < ‖z‖ := hz
  have hcri_pos : 0 < criticalRadius rcyl rfil :=
    criticalRadius_pos hrcyl (lt_trans hrcyl hlt)
  have hcri_lt : criticalRadius rcyl rfil < rcyl := criticalRadius_lt_of_lt hrcyl hlt
  intro hmem
  rcases hmem with rfl | rfl
  · simp at hz_gt
    linarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcri_pos] at hz_gt
    linarith

/-- Pointwise Laplace equation `Δ A_z^{sc} = 0` on the exterior region `rcyl < ‖z‖` when
`0 < rcyl < rfil`. -/
theorem laplacian_extExactScatteredPotential_of_lt_norm {μ₀ I rcyl rfil : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) {z : ℂ} (hz : rcyl < ‖z‖) :
    Δ (extExactScatteredPotential μ₀ I rcyl rfil) z = 0 :=
  (harmonicOnNhd_extExactScatteredPotential_exterior hrcyl hlt z hz).2.self_of_nhds

/-- Decay at infinity (`A_z^{sc}(z) → 0` as `z → ∞`) via
`TauCeti.tendsto_planarNewtonianKernel_sub_sub_cocompact`. -/
theorem tendsto_extExactScatteredPotential_cocompact (μ₀ I rcyl rfil : ℝ) :
    Tendsto (extExactScatteredPotential μ₀ I rcyl rfil) (cocompact ℂ) (𝓝 0) := by
  have h := (TauCeti.tendsto_planarNewtonianKernel_sub_sub_cocompact
    (criticalRadius rcyl rfil : ℂ)).const_mul (μ₀ * I)
  have hzero : μ₀ * I * 0 = 0 := mul_zero _
  have hfun : (fun z ↦ μ₀ * I *
      (TauCeti.planarNewtonianKernel (z - (criticalRadius rcyl rfil : ℂ)) -
        TauCeti.planarNewtonianKernel z)) = extExactScatteredPotential μ₀ I rcyl rfil :=
    funext fun z ↦ (extExactScatteredPotential_def _ _ _ _ z).symm
  rw [hfun, hzero] at h
  exact h

/-- Fréchet derivative of `extExactScatteredPotential` away from the poles `0` and
`(criticalRadius rcyl rfil : ℂ)`. -/
theorem hasFDerivAt_extExactScatteredPotential {μ₀ I rcyl rfil : ℝ} {z : ℂ}
    (hz0 : z ≠ 0) (hzcri : z ≠ (criticalRadius rcyl rfil : ℂ)) :
    HasFDerivAt (extExactScatteredPotential μ₀ I rcyl rfil)
      ((μ₀ * I) • ((-(2 * Real.pi)⁻¹ * (‖z - (criticalRadius rcyl rfil : ℂ)‖ ^ 2)⁻¹) •
          innerSL ℝ (z - (criticalRadius rcyl rfil : ℂ)) -
        (-(2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹) • innerSL ℝ z)) z := by
  have hdiff := ((TauCeti.hasFDerivAt_planarNewtonianKernel_sub hzcri).sub
    (TauCeti.hasFDerivAt_planarNewtonianKernel hz0)).const_mul (μ₀ * I)
  have hfun : (fun y ↦ μ₀ * I *
      (((fun w ↦ TauCeti.planarNewtonianKernel (w - (criticalRadius rcyl rfil : ℂ))) -
        TauCeti.planarNewtonianKernel) y)) = extExactScatteredPotential μ₀ I rcyl rfil := by
    funext y
    simp
  rw [hfun] at hdiff
  exact hdiff

/-- `extExactScatteredPotential` is `ℝ`-differentiable away from `0` and
`(criticalRadius rcyl rfil : ℂ)`. -/
theorem differentiableAt_extExactScatteredPotential {μ₀ I rcyl rfil : ℝ} {z : ℂ}
    (hz0 : z ≠ 0) (hzcri : z ≠ (criticalRadius rcyl rfil : ℂ)) :
    DifferentiableAt ℝ (extExactScatteredPotential μ₀ I rcyl rfil) z :=
  (hasFDerivAt_extExactScatteredPotential (μ₀ := μ₀) (I := I) hz0 hzcri).differentiableAt

/-- Radial directional derivative of `extExactScatteredPotential` away from `0` and
`(criticalRadius rcyl rfil : ℂ)`. -/
theorem radialDeriv_extExactScatteredPotential {μ₀ I rcyl rfil ρ φ : ℝ}
    (hρ : ρ ≠ 0) (hne : polarToComplex ρ φ ≠ (criticalRadius rcyl rfil : ℂ)) :
    fderiv ℝ (extExactScatteredPotential μ₀ I rcyl rfil) (polarToComplex ρ φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) =
      -(μ₀ * I / (2 * Real.pi)) *
        ((ρ - criticalRadius rcyl rfil * Real.cos φ) /
          (ρ ^ 2 + criticalRadius rcyl rfil ^ 2 -
            2 * ρ * criticalRadius rcyl rfil * Real.cos φ) - 1 / ρ) := by
  have hz0 : polarToComplex ρ φ ≠ 0 := polarToComplex_ne_zero hρ φ
  have hf := (hasFDerivAt_extExactScatteredPotential (μ₀ := μ₀) (I := I) hz0 hne).fderiv
  rw [hf, smul_apply, smul_eq_mul, sub_apply]
  have hsub1 := TauCeti.fderiv_planarNewtonianKernel_sub_apply (polarToComplex ρ φ)
    (criticalRadius rcyl rfil : ℂ) (Complex.exp ((φ : ℂ) * Complex.I))
  have hsub1' := fderiv_planarNewtonianKernel_sub_ofReal_polar ρ φ (criticalRadius rcyl rfil)
  rw [hsub1] at hsub1'
  have hsub2 := TauCeti.fderiv_planarNewtonianKernel_apply (polarToComplex ρ φ)
    (Complex.exp ((φ : ℂ) * Complex.I))
  have hsub2' := fderiv_planarNewtonianKernel_sub_ofReal_polar ρ φ 0
  simp only [Complex.ofReal_zero, sub_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hsub2'
  change fderiv ℝ TauCeti.planarNewtonianKernel (polarToComplex ρ φ)
      (Complex.exp ((φ : ℂ) * Complex.I)) = _ at hsub2'
  rw [hsub2] at hsub2'
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, innerSL_apply_apply, innerSL_apply_apply]
  rw [hsub1', hsub2']
  have h1ρ : ρ / ρ ^ 2 = 1 / ρ := by
    field_simp [hρ]
  rw [h1ρ, div_eq_mul_inv]
  ring

/-- Nonhomogeneous Neumann boundary condition (`\eqref{bc0}`) on the cylinder `ρ = rcyl`: for
`0 < rcyl < rfil`, the radial derivative of `extExactScatteredPotential` cancels that of
`extIncidentPotential` at every angle `φ`. -/
theorem extExactScatteredPotential_neumannBC {μ₀ I rcyl rfil dref : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (φ : ℝ) :
    fderiv ℝ (extExactScatteredPotential μ₀ I rcyl rfil) (polarToComplex rcyl φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) =
      -fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) := by
  have hrfil : 0 < rfil := lt_trans hrcyl hlt
  have hcri_lt : criticalRadius rcyl rfil < rcyl := criticalRadius_lt_of_lt hrcyl hlt
  have hne_fil := polarToComplex_rcyl_ne_rfil hrcyl hlt φ
  have hne_cri := polarToComplex_rcyl_ne_criticalRadius hrcyl hlt φ
  rw [radialDeriv_extExactScatteredPotential hrcyl.ne' hne_cri,
    radialDeriv_extIncidentPotential hne_fil]
  have hd_cri : rcyl ^ 2 + criticalRadius rcyl rfil ^ 2 -
      2 * rcyl * criticalRadius rcyl rfil * Real.cos φ ≠ 0 := by
    have hsq : 0 < (rcyl - criticalRadius rcyl rfil) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hcri_lt.ne')
    have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
    have hle : 2 * rcyl * criticalRadius rcyl rfil * Real.cos φ ≤
        2 * rcyl * criticalRadius rcyl rfil * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one φ) (by positivity)
    linarith [show rcyl ^ 2 + criticalRadius rcyl rfil ^ 2 -
      2 * rcyl * criticalRadius rcyl rfil * Real.cos φ ≥
        (rcyl - criticalRadius rcyl rfil) ^ 2 by nlinarith]
  have hd_fil : rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ ≠ 0 := by
    have hsq : 0 < (rcyl - rfil) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
    have hle : 2 * rcyl * rfil * Real.cos φ ≤ 2 * rcyl * rfil * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one φ) (by positivity)
    linarith [show rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ ≥
      (rcyl - rfil) ^ 2 by nlinarith]
  have hfrac : (rcyl - criticalRadius rcyl rfil * Real.cos φ) /
        (rcyl ^ 2 + criticalRadius rcyl rfil ^ 2 -
          2 * rcyl * criticalRadius rcyl rfil * Real.cos φ) - 1 / rcyl =
      -((rcyl - rfil * Real.cos φ) / (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ)) := by
    rw [div_sub_div _ _ hd_cri hrcyl.ne', neg_div',
      div_eq_div_iff (mul_ne_zero hd_cri hrcyl.ne') hd_fil]
    simp only [criticalRadius_def]
    field_simp [hrfil.ne']
    ring
  rw [hfrac]
  ring

/-- Total magnetostatic vector potential `A_z^{tot} = A_z^{inc} + A_z^{sc}`. -/
noncomputable def extTotalPotential (μ₀ I rcyl rfil dref : ℝ) (z : ℂ) : ℝ :=
  extIncidentPotential μ₀ I rfil dref z + extExactScatteredPotential μ₀ I rcyl rfil z

/-- Definitional expansion of `Papers.arxiv_2404_07914.extTotalPotential`. -/
theorem extTotalPotential_def (μ₀ I rcyl rfil dref : ℝ) (z : ℂ) :
    extTotalPotential μ₀ I rcyl rfil dref z =
      extIncidentPotential μ₀ I rfil dref z + extExactScatteredPotential μ₀ I rcyl rfil z := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.extTotalPotential`. -/
@[simp, grind =]
theorem extTotalPotential_apply (μ₀ I rcyl rfil dref : ℝ) (z : ℂ) :
    extTotalPotential μ₀ I rcyl rfil dref z =
      extIncidentPotential μ₀ I rfil dref z + extExactScatteredPotential μ₀ I rcyl rfil z := rfl

/-- For `0 < rcyl < rfil`, `extTotalPotential` is harmonic on the exterior region excluding the
filament pole, `{z : ℂ | rcyl < ‖z‖ ∧ z ≠ (rfil : ℂ)}`. -/
theorem harmonicOnNhd_extTotalPotential_exterior {μ₀ I rcyl rfil dref : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) :
    HarmonicOnNhd (extTotalPotential μ₀ I rcyl rfil dref)
      {z : ℂ | rcyl < ‖z‖ ∧ z ≠ (rfil : ℂ)} := by
  have hfun : extTotalPotential μ₀ I rcyl rfil dref =
      extIncidentPotential μ₀ I rfil dref + extExactScatteredPotential μ₀ I rcyl rfil := rfl
  rw [hfun]
  have h1 : HarmonicOnNhd (extIncidentPotential μ₀ I rfil dref)
      {z : ℂ | rcyl < ‖z‖ ∧ z ≠ (rfil : ℂ)} :=
    (harmonicOnNhd_extIncidentPotential μ₀ I rfil dref).mono fun _ hz ↦
      Set.mem_compl_singleton_iff.mpr hz.2
  have h2 : HarmonicOnNhd (extExactScatteredPotential μ₀ I rcyl rfil)
      {z : ℂ | rcyl < ‖z‖ ∧ z ≠ (rfil : ℂ)} :=
    (harmonicOnNhd_extExactScatteredPotential_exterior hrcyl hlt).mono fun _ hz ↦ hz.1
  exact h1.add h2

/-- Pointwise Laplace equation `Δ A_z^{tot} = 0` on `{z : ℂ | rcyl < ‖z‖ ∧ z ≠ (rfil : ℂ)}`
when `0 < rcyl < rfil`. -/
theorem laplacian_extTotalPotential_of_lt_norm {μ₀ I rcyl rfil dref : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) {z : ℂ} (hz : rcyl < ‖z‖) (hfil : z ≠ (rfil : ℂ)) :
    Δ (extTotalPotential μ₀ I rcyl rfil dref) z = 0 :=
  (harmonicOnNhd_extTotalPotential_exterior hrcyl hlt z ⟨hz, hfil⟩).2.self_of_nhds

/-- Asymptotic behavior at infinity: `A_z^{tot}(z) - A_z^{inc}(z) → 0` as `z → ∞`. -/
theorem tendsto_extTotalPotential_sub_extIncidentPotential_cocompact
    (μ₀ I rcyl rfil dref : ℝ) :
    Tendsto (fun z : ℂ ↦ extTotalPotential μ₀ I rcyl rfil dref z -
        extIncidentPotential μ₀ I rfil dref z) (cocompact ℂ) (𝓝 0) := by
  have hfun : (fun z : ℂ ↦ extTotalPotential μ₀ I rcyl rfil dref z -
      extIncidentPotential μ₀ I rfil dref z) = extExactScatteredPotential μ₀ I rcyl rfil := by
    funext z
    rw [extTotalPotential_def, add_sub_cancel_left]
  rw [hfun]
  exact tendsto_extExactScatteredPotential_cocompact μ₀ I rcyl rfil

/-- Homogeneous Neumann boundary condition `∂ A_z^{tot} / ∂ ρ = 0` at `polarToComplex rcyl φ`. -/
theorem radialDeriv_extTotalPotential_eq_zero {μ₀ I rcyl rfil dref : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (φ : ℝ) :
    fderiv ℝ (extTotalPotential μ₀ I rcyl rfil dref) (polarToComplex rcyl φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) = 0 := by
  have hz0 : polarToComplex rcyl φ ≠ 0 := polarToComplex_ne_zero hrcyl.ne' φ
  have hne_fil := polarToComplex_rcyl_ne_rfil hrcyl hlt φ
  have hne_cri := polarToComplex_rcyl_ne_criticalRadius hrcyl hlt φ
  have hdiff1 := differentiableAt_extIncidentPotential (μ₀ := μ₀) (I := I) (dref := dref) hne_fil
  have hdiff2 := differentiableAt_extExactScatteredPotential (μ₀ := μ₀) (I := I) hz0 hne_cri
  have hsum : extTotalPotential μ₀ I rcyl rfil dref =
      extIncidentPotential μ₀ I rfil dref + extExactScatteredPotential μ₀ I rcyl rfil := rfl
  rw [hsum, fderiv_add hdiff1 hdiff2, add_apply,
    extExactScatteredPotential_neumannBC hrcyl hlt φ, add_neg_cancel]

/-- Real radial derivative form of the homogeneous Neumann boundary condition:
`deriv (fun r ↦ extTotalPotential μ₀ I rcyl rfil dref (polarToComplex r φ)) rcyl = 0`. -/
theorem deriv_radial_extTotalPotential_eq_zero {μ₀ I rcyl rfil dref : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (φ : ℝ) :
    deriv (fun r : ℝ ↦ extTotalPotential μ₀ I rcyl rfil dref (polarToComplex r φ)) rcyl = 0 := by
  have hz0 : polarToComplex rcyl φ ≠ 0 := polarToComplex_ne_zero hrcyl.ne' φ
  have hne_fil := polarToComplex_rcyl_ne_rfil hrcyl hlt φ
  have hne_cri := polarToComplex_rcyl_ne_criticalRadius hrcyl hlt φ
  have hdiff : DifferentiableAt ℝ (extTotalPotential μ₀ I rcyl rfil dref)
      (polarToComplex rcyl φ) :=
    (differentiableAt_extIncidentPotential hne_fil).add
      (differentiableAt_extExactScatteredPotential hz0 hne_cri)
  rw [← fderiv_polarToComplex_radial hdiff, radialDeriv_extTotalPotential_eq_zero hrcyl hlt φ]

/-- Coordinate-free circle formulation of the homogeneous Neumann boundary condition: on
`‖z‖ = rcyl`, the outward unit normal derivative `fderiv ℝ A_z^{tot} z ((rcyl⁻¹ : ℝ) • z)`
vanishes. -/
theorem radialDeriv_extTotalPotential_eq_zero_of_norm_eq {μ₀ I rcyl rfil dref : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) {z : ℂ} (hz : ‖z‖ = rcyl) :
    fderiv ℝ (extTotalPotential μ₀ I rcyl rfil dref) z ((rcyl⁻¹ : ℝ) • z) = 0 := by
  have hpt : polarToComplex rcyl (Complex.arg z) = z := by
    rw [← hz]
    exact polarToComplex_norm_arg z
  have hdir : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = (rcyl⁻¹ : ℝ) • z :=
    exp_arg_mul_I_eq_inv_smul hrcyl hz
  have hzero := radialDeriv_extTotalPotential_eq_zero (μ₀ := μ₀) (I := I) (dref := dref)
    hrcyl hlt (Complex.arg z)
  rwa [hpt, hdir] at hzero

/-- Intended-domain witness verifying all Section 3 hypotheses and conclusions simultaneously on
`rcyl = 8`, `rfil = 10`, `dref = 1`, `μ₀ = 1`, `I = 1`, including non-vanishing incident Neumann
flux `(4 * π)⁻¹ ≠ 0` at `φ = 0`, exterior harmonicity, decay at infinity, self-consistency, and
boundary cancellation. -/
theorem extExteriorProblem_witness :
    (0 : ℝ) < 8 ∧ (8 : ℝ) < 10 ∧ (0 : ℝ) < 1 ∧
    criticalRadius 8 10 = 32 / 5 ∧
    extIncidentPotential 1 1 10 1 (polarToComplex 8 0) = -(1 / (2 * Real.pi)) * Real.log 2 ∧
    extExactScatteredPotential 1 1 8 10 (polarToComplex 8 0) =
      -(1 / (2 * Real.pi)) * Real.log (1 / 5) ∧
    HarmonicOnNhd (extExactScatteredPotential 1 1 8 10) {z : ℂ | 8 < ‖z‖} ∧
    HarmonicOnNhd (extTotalPotential 1 1 8 10 1) {z : ℂ | 8 < ‖z‖ ∧ z ≠ (10 : ℂ)} ∧
    Tendsto (extExactScatteredPotential 1 1 8 10) (cocompact ℂ) (𝓝 0) ∧
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (-fderiv ℝ (extIncidentPotential 1 1 10 1) (polarToComplex 8 φ)
        (Complex.exp ((φ : ℂ) * Complex.I))) * 8 = 0) ∧
    fderiv ℝ (extIncidentPotential 1 1 10 1) (polarToComplex 8 0)
        (Complex.exp ((0 : ℂ) * Complex.I)) = (4 * Real.pi)⁻¹ ∧
    (∀ φ : ℝ, fderiv ℝ (extExactScatteredPotential 1 1 8 10) (polarToComplex 8 φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) =
      -fderiv ℝ (extIncidentPotential 1 1 10 1) (polarToComplex 8 φ)
        (Complex.exp ((φ : ℂ) * Complex.I))) ∧
    (∀ φ : ℝ, fderiv ℝ (extTotalPotential 1 1 8 10 1) (polarToComplex 8 φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) = 0) := by
  have hrcyl : (0 : ℝ) < 8 := by norm_num
  have hlt : (8 : ℝ) < 10 := by norm_num
  have hdref : (0 : ℝ) < 1 := by norm_num
  have hcri : criticalRadius 8 10 = 32 / 5 := by
    rw [criticalRadius_def]
    norm_num
  have hne_fil0 : polarToComplex 8 0 ≠ ((10 : ℝ) : ℂ) :=
    polarToComplex_ne_ofReal_of_abs_ne (by norm_num) 0
  have hinc0 : extIncidentPotential 1 1 10 1 (polarToComplex 8 0) =
      -(1 / (2 * Real.pi)) * Real.log 2 := by
    rw [extIncidentPotential_polar hdref hne_fil0]
    have hsq4 : Real.sqrt (8 ^ 2 + 10 ^ 2 - 2 * 8 * 10 * Real.cos 0) = 2 := by
      rw [Real.cos_zero]
      rw [show (8 : ℝ) ^ 2 + 10 ^ 2 - 2 * 8 * 10 * 1 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq4]
    norm_num
  have hsc0 : extExactScatteredPotential 1 1 8 10 (polarToComplex 8 0) =
      -(1 / (2 * Real.pi)) * Real.log (1 / 5) := by
    rw [extExactScatteredPotential_polar_of_rcyl_le hrcyl hlt le_rfl, hcri]
    have hsq64 : Real.sqrt (8 ^ 2 + (32 / 5 : ℝ) ^ 2 - 2 * 8 * (32 / 5) * Real.cos 0) = 8 / 5 := by
      rw [Real.cos_zero]
      rw [show (8 : ℝ) ^ 2 + (32 / 5 : ℝ) ^ 2 - 2 * 8 * (32 / 5) * 1 = (8 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq64]
    norm_num
  have hflux0 : fderiv ℝ (extIncidentPotential 1 1 10 1) (polarToComplex 8 0)
      (Complex.exp ((0 : ℂ) * Complex.I)) = (4 * Real.pi)⁻¹ := by
    rw [← Complex.ofReal_zero, radialDeriv_extIncidentPotential hne_fil0]
    norm_num
    field_simp
    ring
  refine ⟨hrcyl, hlt, hdref, hcri, hinc0, hsc0,
    harmonicOnNhd_extExactScatteredPotential_exterior hrcyl hlt,
    harmonicOnNhd_extTotalPotential_exterior hrcyl hlt,
    tendsto_extExactScatteredPotential_cocompact 1 1 8 10,
    extSelfConsistency_eq_zero hrcyl hlt hdref,
    hflux0,
    fun φ ↦ extExactScatteredPotential_neumannBC hrcyl hlt φ,
    fun φ ↦ radialDeriv_extTotalPotential_eq_zero hrcyl hlt φ⟩

end ExactSolution

end Papers.arxiv_2404_07914
