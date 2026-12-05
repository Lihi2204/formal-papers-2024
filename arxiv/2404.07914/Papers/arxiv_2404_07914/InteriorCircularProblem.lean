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

public import Papers.arxiv_2404_07914.ExteriorMASBoundedAsymptotics
public import Papers.arxiv_2404_07914.ExteriorMASTraditional

import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2404_07914.PoissonIntegrals

/-!
# Interior Circular Cavity Laplace-Neumann Problem and MAS (`arXiv:2404.07914`)

Formalization of Section 7.3 (`\label{internal_problem}`, lines 561–651) and Case 1 surface
current density convergence $K_z(\phi)$ (Section 4.2 line 348, Section 5 line 465, Section 7.3
line 638) of G. D. Kolezas, G. Fikioris, and J. A. Roumeliotis, *Convergence, divergence, and
inherent oscillations in MFS solutions of two-dimensional Laplace-Neumann problems*
(`arXiv:2404.07914v1`).

## Main declarations and source correspondence (`ex_article.tex`)

* **Section 7.3 (`\label{internal_problem}`, lines 561–595), `\eqref{neumann-internal-circular}`,
  `\eqref{self-consistency-internal-circular}`, `\eqref{Ascinterior}`**: `criticalRadius_gt_of_lt`,
  `intSelfConsistency_eq_zero`, `intExactScatteredPotential`, `intExactScatteredPotential_polar`,
  `harmonicOnNhd_intExactScatteredPotential_interior`, `intExactScatteredPotential_neumannBC`,
  `intTotalPotential`, `radialDeriv_intTotalPotential_eq`.
* **Section 7.3 (`\eqref{AscNin}`–`\eqref{AscN1inexact}`, lines 597–611)**: `intTradMASPotential`,
  `intSysFirstRow`, `intSysRhs`, `intTradMASPotential_neumannCollocation_iff`,
  `circDFT_intSysFirstRow_eq`, `circDFT_intSysRhs_eq`, `intCurrentDFT`, `intCurrent`,
  `intSys_eq_iff`, `intCurrentDFT_eq_extBoundedCurrentDFT_inv`,
  `intCurrent_eq_extBoundedCurrent_inv`, `hasSum_intMASPotential_bilateral`.
* **Section 7.3 (`\eqref{asyI0_internal}`–`\eqref{AscN1insecondterm}`, lines 612–651) & lines 348,
  465**: `tendsto_intCurrentDFT_zero`, `tendsto_intCurrentDFT_pos`,
  `tendsto_intMASPotential_nonZeroSeries`, `surfaceCurrentDensity`,
  `tendsto_extBoundedSurfaceCurrentDensity_physical`,
  `tendsto_extTradSurfaceCurrentDensity_physical`, `tendsto_intSurfaceCurrentDensity_physical`,
  `tendsto_intMASPotential_physical`, `tendsto_intCurrent_unphysical_mean`,
  `intCurrent_unphysical_oscillation_lower`, `tendsto_abs_intMASPotential_unphysical_atTop`,
  `tendsto_intMASPotential_unphysical_exceptional_dref`, `tendsto_fderiv_intMASPotential`,
  `intInteriorProblem_witness`.

## Formalization Notes

* Formalization note (Section 7.3, lines 597, 602): prose `(\ell = 0, \ldots, N)` and
  `(p = 0, \ldots, N)` are minor upper-index typos for `0, \ldots, N - 1`, matching `\eqref{AscNin}`
  and the `N × N` circulant system (`Fin N`).
* Formalization note (Section 7.3, line 642): for `rcri < raux`, `\eqref{asyILodd}` with
  `t = raux / rcri > 1` inherits the non-uniformity near `m ≈ (N - 1) / 2` noted for exterior MAS.
-/

@[expose] public section

namespace Papers.arxiv_2404_07914

open scoped BigOperators Interval Laplacian Real Topology
open Complex Filter InnerProductSpace MeasureTheory

/-! ### Section 1: Interior Circular Cavity Formulation (`\eqref{neumann-internal-circular}`) -/

section InteriorCavityFormulation

/-- For `0 < rfil < rcyl`, `rcri = rcyl ^ 2 / rfil` lies strictly outside (`rcyl < rcri`). -/
theorem criticalRadius_gt_of_lt {rcyl rfil : ℝ} (hrfil : 0 < rfil) (hlt : rfil < rcyl) :
    rcyl < criticalRadius rcyl rfil := by
  have hrcyl : 0 < rcyl := lt_trans hrfil hlt
  rw [criticalRadius_def, lt_div_iff₀ hrfil]; nlinarith

private lemma polarToComplex_norm_arg (z : ℂ) : polarToComplex ‖z‖ (Complex.arg z) = z := by
  rw [polarToComplex_def]; exact Complex.norm_mul_exp_arg_mul_I z

private lemma ne_polarToComplex_of_norm_lt {r : ℝ} {z : ℂ} (hr : 0 ≤ r) (hz : ‖z‖ < r) (φ : ℝ) :
    z ≠ polarToComplex r φ := fun heq ↦ by
  have hn := congrArg norm heq; rw [norm_polarToComplex_of_nonneg hr] at hn; linarith

private lemma polarToComplex_rcyl_ne_rfil_int {rfil rcyl : ℝ} (hrfil : 0 < rfil)
    (hlt : rfil < rcyl) (φ : ℝ) : polarToComplex rcyl φ ≠ (rfil : ℂ) :=
  polarToComplex_ne_ofReal_of_abs_ne
    (by rw [abs_of_pos (lt_trans hrfil hlt), abs_of_pos hrfil]; exact hlt.ne') φ

private lemma polarToComplex_rcyl_ne_criticalRadius_int {rfil rcyl : ℝ} (hrfil : 0 < rfil)
    (hlt : rfil < rcyl) (φ : ℝ) : polarToComplex rcyl φ ≠ (criticalRadius rcyl rfil : ℂ) := by
  have hrcyl : 0 < rcyl := lt_trans hrfil hlt
  exact polarToComplex_ne_ofReal_of_abs_ne (by
    rw [abs_of_pos hrcyl, abs_of_pos (criticalRadius_pos hrcyl hrfil)]
    exact (criticalRadius_gt_of_lt hrfil hlt).ne) φ

private lemma circle_denom_ne_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) (θ : ℝ) :
    a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ ≠ 0 := by
  have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hle := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * a * b) (Real.cos_le_one θ)
  nlinarith

/-- Neumann self-consistency `\eqref{self-consistency-internal-circular}` (`0 < rfil < rcyl`). -/
theorem intSelfConsistency_eq_zero {μ₀ I rfil rcyl dref : ℝ} (hrfil : 0 < rfil)
    (hlt : rfil < rcyl) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (-fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) - μ₀ * I / (2 * Real.pi * rcyl)) * rcyl = 0 := by
  have hrcyl : 0 < rcyl := lt_trans hrfil hlt; set x : ℝ := rfil / rcyl
  have hx0 : 0 ≤ x := div_nonneg hrfil.le hrcyl.le; have hx1 : x < 1 := (div_lt_one hrcyl).mpr hlt
  have hd2 : ∀ φ : ℝ, x ^ 2 - 2 * x * Real.cos φ + 1 ≠ 0 := fun φ h0 ↦
    circle_denom_ne_zero hx0 zero_le_one hx1.ne φ (by linarith)
  have heq : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      (-fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) - μ₀ * I / (2 * Real.pi * rcyl)) * rcyl =
      (μ₀ * I / (2 * Real.pi)) *
        ((1 - x * Real.cos φ) / (x ^ 2 - 2 * x * Real.cos φ + 1) - 1) := fun φ _ ↦ by
    rw [radialDeriv_extIncidentPotential (polarToComplex_rcyl_ne_rfil_int hrfil hlt φ)]
    have hfrac : (rcyl * (rcyl - rfil * Real.cos φ)) /
        (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ) =
        (1 - x * Real.cos φ) / (x ^ 2 - 2 * x * Real.cos φ + 1) := by
      rw [div_eq_div_iff (circle_denom_ne_zero hrcyl.le hrfil.le hlt.ne' φ) (hd2 φ)]
      dsimp only [x]; field_simp [hrcyl.ne']; ring
    rw [← hfrac]; field_simp [hrcyl.ne', Real.pi_ne_zero]
  have hint1 : IntervalIntegrable
      (fun φ : ℝ ↦ (1 - x * Real.cos φ) / (x ^ 2 - 2 * x * Real.cos φ + 1)) volume
      0 (2 * Real.pi) := (Continuous.div (by fun_prop) (by fun_prop) hd2).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    poissonKernelIntegral_zero_zero_two_pi_of_lt_one hx0 hx1]; simp

/-- Exact scattered vector potential `A_z^{sc}` (`\eqref{Ascinterior}`, `0 < rfil < rcyl`). -/
noncomputable def intExactScatteredPotential (μ₀ I rcyl rfil A₀ : ℝ) (z : ℂ) : ℝ :=
  A₀ + μ₀ * I * (TauCeti.planarNewtonianKernel (z - (criticalRadius rcyl rfil : ℂ)) +
    (2 * Real.pi)⁻¹ * Real.log (criticalRadius rcyl rfil))

/-- Definitional expansion of `Papers.arxiv_2404_07914.intExactScatteredPotential`. -/
theorem intExactScatteredPotential_def (μ₀ I rcyl rfil A₀ : ℝ) (z : ℂ) :
    intExactScatteredPotential μ₀ I rcyl rfil A₀ z =
      A₀ + μ₀ * I * (TauCeti.planarNewtonianKernel (z - (criticalRadius rcyl rfil : ℂ)) +
        (2 * Real.pi)⁻¹ * Real.log (criticalRadius rcyl rfil)) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.intExactScatteredPotential`. -/
@[simp, grind =]
theorem intExactScatteredPotential_apply (μ₀ I rcyl rfil A₀ : ℝ) (z : ℂ) :
    intExactScatteredPotential μ₀ I rcyl rfil A₀ z =
      A₀ + μ₀ * I * (TauCeti.planarNewtonianKernel (z - (criticalRadius rcyl rfil : ℂ)) +
        (2 * Real.pi)⁻¹ * Real.log (criticalRadius rcyl rfil)) := rfl

/-- Polar representation `\eqref{Ascinterior}` of `intExactScatteredPotential` on `0 ≤ ρ ≤ rcyl`. -/
theorem intExactScatteredPotential_polar {μ₀ I rcyl rfil A₀ ρ φ : ℝ}
    (hrfil : 0 < rfil) (hlt : rfil < rcyl) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ rcyl) :
    intExactScatteredPotential μ₀ I rcyl rfil A₀ (polarToComplex ρ φ) =
      A₀ - (μ₀ * I / (2 * Real.pi)) *
        Real.log (Real.sqrt (ρ ^ 2 + criticalRadius rcyl rfil ^ 2 -
          2 * ρ * criticalRadius rcyl rfil * Real.cos φ) / criticalRadius rcyl rfil) := by
  have hrcyl : 0 < rcyl := lt_trans hrfil hlt
  have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
  have hcri_gt : rcyl < criticalRadius rcyl rfil := criticalRadius_gt_of_lt hrfil hlt
  have hne : polarToComplex ρ φ ≠ (criticalRadius rcyl rfil : ℂ) := fun heq ↦ by
    have hn := congrArg norm heq
    rw [norm_polarToComplex_of_nonneg hρ0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hcri_pos] at hn; linarith
  have hdist_pos := norm_sub_pos_iff.mpr hne; rw [norm_polarToComplex_sub_ofReal] at hdist_pos
  rw [intExactScatteredPotential_def, TauCeti.planarNewtonianKernel_def,
    norm_polarToComplex_sub_ofReal, Real.log_div hdist_pos.ne' hcri_pos.ne', div_eq_mul_inv]; ring

/-- Harmonicity of `intExactScatteredPotential` on `{z : ℂ | ‖z‖ < rcyl}` (`0 < rfil < rcyl`). -/
theorem harmonicOnNhd_intExactScatteredPotential_interior {μ₀ I rcyl rfil A₀ : ℝ}
    (hrfil : 0 < rfil) (hlt : rfil < rcyl) :
    HarmonicOnNhd (intExactScatteredPotential μ₀ I rcyl rfil A₀) {z : ℂ | ‖z‖ < rcyl} := by
  have hrcyl : 0 < rcyl := lt_trans hrfil hlt
  have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
  have hcri_gt : rcyl < criticalRadius rcyl rfil := criticalRadius_gt_of_lt hrfil hlt
  intro z hz; have hz_lt : ‖z‖ < rcyl := hz
  have hzcri : z ≠ (criticalRadius rcyl rfil : ℂ) := fun heq ↦ by
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcri_pos] at hz_lt; linarith
  have hfun : intExactScatteredPotential μ₀ I rcyl rfil A₀ = (fun _ : ℂ ↦ A₀) + (μ₀ * I) •
      ((fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - (criticalRadius rcyl rfil : ℂ))) +
        fun _ : ℂ ↦ (2 * Real.pi)⁻¹ * Real.log (criticalRadius rcyl rfil)) := by ext w; simp; ring
  rw [hfun]; exact (harmonicAt_const A₀).add
    (((TauCeti.harmonicAt_planarNewtonianKernel_sub hzcri).add (harmonicAt_const _)).const_smul)

private lemma hasFDerivAt_intExactScatteredPotential {μ₀ I rcyl rfil A₀ : ℝ} {z : ℂ}
    (hzcri : z ≠ (criticalRadius rcyl rfil : ℂ)) :
    HasFDerivAt (intExactScatteredPotential μ₀ I rcyl rfil A₀)
      ((μ₀ * I) • ((-(2 * Real.pi)⁻¹ * (‖z - (criticalRadius rcyl rfil : ℂ)‖ ^ 2)⁻¹) •
        innerSL ℝ (z - (criticalRadius rcyl rfil : ℂ)))) z :=
  ((TauCeti.hasFDerivAt_planarNewtonianKernel_sub hzcri).add_const
    ((2 * Real.pi)⁻¹ * Real.log (criticalRadius rcyl rfil))).const_mul (μ₀ * I) |>.const_add A₀

/-- Nonhomogeneous Neumann boundary condition `\eqref{neumann-internal-circular}` on `ρ = rcyl`. -/
theorem intExactScatteredPotential_neumannBC {μ₀ I rcyl rfil A₀ dref : ℝ}
    (hrfil : 0 < rfil) (hlt : rfil < rcyl) (φ : ℝ) :
    fderiv ℝ (intExactScatteredPotential μ₀ I rcyl rfil A₀) (polarToComplex rcyl φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) =
      -fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl φ)
          (Complex.exp ((φ : ℂ) * Complex.I)) - μ₀ * I / (2 * Real.pi * rcyl) := by
  have hrcyl : 0 < rcyl := lt_trans hrfil hlt
  have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
  have hcri_gt : rcyl < criticalRadius rcyl rfil := criticalRadius_gt_of_lt hrfil hlt
  rw [(hasFDerivAt_intExactScatteredPotential (μ₀ := μ₀) (I := I) (A₀ := A₀)
      (polarToComplex_rcyl_ne_criticalRadius_int hrfil hlt φ)).fderiv,
    smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, innerSL_apply_apply,
    radialDeriv_extIncidentPotential (polarToComplex_rcyl_ne_rfil_int hrfil hlt φ)]
  have hinner : inner ℝ (polarToComplex rcyl φ - (criticalRadius rcyl rfil : ℂ))
      (Complex.exp ((φ : ℂ) * Complex.I)) = rcyl - criticalRadius rcyl rfil * Real.cos φ := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, polarToComplex_def, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero, zero_mul, add_zero]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hd_cri := circle_denom_ne_zero hrcyl.le hcri_pos.le hcri_gt.ne φ
  have hd_fil := circle_denom_ne_zero hrcyl.le hrfil.le hlt.ne' φ
  have hnorm : ‖polarToComplex rcyl φ - (criticalRadius rcyl rfil : ℂ)‖ ^ 2 =
      rcyl ^ 2 + criticalRadius rcyl rfil ^ 2 -
        2 * rcyl * criticalRadius rcyl rfil * Real.cos φ := by
    rw [norm_polarToComplex_sub_ofReal, Real.sq_sqrt]
    have hsq : 0 ≤ (rcyl - criticalRadius rcyl rfil) ^ 2 := by positivity
    have hle := mul_le_of_le_one_right
      (by positivity : 0 ≤ 2 * rcyl * criticalRadius rcyl rfil) (Real.cos_le_one φ)
    nlinarith
  have hfrac : (rcyl - criticalRadius rcyl rfil * Real.cos φ) /
        (rcyl ^ 2 + criticalRadius rcyl rfil ^ 2 -
          2 * rcyl * criticalRadius rcyl rfil * Real.cos φ) =
      1 / rcyl - (rcyl - rfil * Real.cos φ) /
        (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos φ) := by
    rw [div_sub_div _ _ hrcyl.ne' hd_fil, div_eq_div_iff hd_cri (mul_ne_zero hrcyl.ne' hd_fil)]
    simp only [criticalRadius_def]; field_simp [hrfil.ne']; ring
  rw [hinner, hnorm, mul_assoc (-(2 * Real.pi)⁻¹), ← div_eq_inv_mul, hfrac]
  field_simp [hrcyl.ne', Real.pi_ne_zero]; ring

/-- Total interior magnetostatic vector potential `A_z^{tot} = A_z^{inc} + A_z^{sc}` (line 563). -/
noncomputable def intTotalPotential (μ₀ I rcyl rfil A₀ dref : ℝ) (z : ℂ) : ℝ :=
  extIncidentPotential μ₀ I rfil dref z + intExactScatteredPotential μ₀ I rcyl rfil A₀ z

/-- Definitional expansion of `Papers.arxiv_2404_07914.intTotalPotential`. -/
theorem intTotalPotential_def (μ₀ I rcyl rfil A₀ dref : ℝ) (z : ℂ) :
    intTotalPotential μ₀ I rcyl rfil A₀ dref z =
      extIncidentPotential μ₀ I rfil dref z + intExactScatteredPotential μ₀ I rcyl rfil A₀ z := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.intTotalPotential`. -/
@[simp, grind =]
theorem intTotalPotential_apply (μ₀ I rcyl rfil A₀ dref : ℝ) (z : ℂ) :
    intTotalPotential μ₀ I rcyl rfil A₀ dref z =
      extIncidentPotential μ₀ I rfil dref z + intExactScatteredPotential μ₀ I rcyl rfil A₀ z := rfl

/-- Total interior radial derivative `∂ A_z^{tot} / ∂ ρ = -μ₀ I / (2π rcyl)` at `ρ = rcyl - 0`. -/
theorem radialDeriv_intTotalPotential_eq {μ₀ I rcyl rfil A₀ dref : ℝ}
    (hrfil : 0 < rfil) (hlt : rfil < rcyl) (φ : ℝ) :
    fderiv ℝ (intTotalPotential μ₀ I rcyl rfil A₀ dref) (polarToComplex rcyl φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) = -(μ₀ * I / (2 * Real.pi * rcyl)) := by
  have hdiff1 : DifferentiableAt ℝ (extIncidentPotential μ₀ I rfil dref)
      (polarToComplex rcyl φ) := (((TauCeti.hasFDerivAt_planarNewtonianKernel_sub
    (polarToComplex_rcyl_ne_rfil_int hrfil hlt φ)).add_const
    ((2 * Real.pi)⁻¹ * Real.log dref)).const_mul (μ₀ * I)).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (intExactScatteredPotential μ₀ I rcyl rfil A₀)
      (polarToComplex rcyl φ) := (hasFDerivAt_intExactScatteredPotential (μ₀ := μ₀) (I := I)
    (A₀ := A₀) (polarToComplex_rcyl_ne_criticalRadius_int hrfil hlt φ)).differentiableAt
  rw [show intTotalPotential μ₀ I rcyl rfil A₀ dref =
      extIncidentPotential μ₀ I rfil dref + intExactScatteredPotential μ₀ I rcyl rfil A₀ from rfl,
    fderiv_add hdiff1 hdiff2, add_apply, intExactScatteredPotential_neumannBC hrfil hlt φ]; ring

end InteriorCavityFormulation

/-! ### Section 2: Interior MAS Setup, Circulant System, Exact DFT & Bilateral Series -/

section InteriorMASSetup

/-- Interior traditional-fundamental-solution MAS potential `A_{z,N}^{sc}` (`\eqref{AscNin}`). -/
noncomputable def intTradMASPotential (N : ℕ) (μ₀ raux dref : ℝ) (Ivec : Fin N → ℝ)
    (z : ℂ) : ℝ :=
  μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
    (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) +
      (2 * Real.pi)⁻¹ * Real.log dref)

/-- Definitional expansion of `Papers.arxiv_2404_07914.intTradMASPotential`. -/
theorem intTradMASPotential_def (N : ℕ) (μ₀ raux dref : ℝ) (Ivec : Fin N → ℝ) (z : ℂ) :
    intTradMASPotential N μ₀ raux dref Ivec z = μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
      (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) +
        (2 * Real.pi)⁻¹ * Real.log dref) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.intTradMASPotential`. -/
@[simp, grind =]
theorem intTradMASPotential_apply (N : ℕ) (μ₀ raux dref : ℝ) (Ivec : Fin N → ℝ) (z : ℂ) :
    intTradMASPotential N μ₀ raux dref Ivec z = μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
      (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) +
        (2 * Real.pi)⁻¹ * Real.log dref) := rfl

/-- Polar representation `\eqref{AscNin}` of `intTradMASPotential` for `0 < dref`. -/
theorem intTradMASPotential_polar {N : ℕ} {μ₀ raux dref ρ φ : ℝ} {Ivec : Fin N → ℝ}
    (hdref : 0 < dref)
    (hne : ∀ ℓ : Fin N, polarToComplex ρ φ ≠ polarToComplex raux (masAngle N ℓ)) :
    intTradMASPotential N μ₀ raux dref Ivec (polarToComplex ρ φ) =
      -(μ₀ / (2 * Real.pi)) * ∑ ℓ : Fin N, Ivec ℓ *
        Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) /
          dref) := by
  simpa [intTradMASPotential_def, extTradMASPotential_def] using
    extTradMASPotential_polar (N := N) (μ₀ := μ₀) (raux := raux) (ρ := ρ) (φ := φ)
      (Ivec := Ivec) hdref hne

/-- Harmonicity of `intTradMASPotential` on `{z : ℂ | ‖z‖ < raux}` for `0 < raux`. -/
theorem harmonicOnNhd_intTradMASPotential_interior (N : ℕ) (μ₀ : ℝ) {raux : ℝ} (hraux : 0 < raux)
    (dref : ℝ) (Ivec : Fin N → ℝ) :
    HarmonicOnNhd (intTradMASPotential N μ₀ raux dref Ivec) {z : ℂ | ‖z‖ < raux} := by
  intro z hz; have hzne := fun ℓ ↦ ne_polarToComplex_of_norm_lt hraux.le hz (masAngle N ℓ)
  have hfun : intTradMASPotential N μ₀ raux dref Ivec = (μ₀ : ℝ) • ∑ ℓ : Fin N, Ivec ℓ •
      ((fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - polarToComplex raux (masAngle N ℓ))) +
        fun _ : ℂ ↦ (2 * Real.pi)⁻¹ * Real.log dref) := by ext w; simp [Finset.mul_sum, mul_add]
  rw [hfun]
  have hsum : ∀ s : Finset (Fin N), HarmonicAt (∑ ℓ ∈ s, Ivec ℓ •
      ((fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - polarToComplex raux (masAngle N ℓ))) +
        fun _ : ℂ ↦ (2 * Real.pi)⁻¹ * Real.log dref)) z := fun s ↦
    Finset.induction_on s (harmonicAt_const 0) fun a s ha ih ↦ by
      rw [Finset.sum_insert ha]
      exact (((TauCeti.harmonicAt_planarNewtonianKernel_sub (hzne a)).add
        (harmonicAt_const _)).const_smul).add ih
  exact (hsum Finset.univ).const_smul

/-- First row `B^{in}_p` of the interior MAS circulant matrix (`rcyl < raux`). -/
noncomputable def intSysFirstRow (N : ℕ) (rcyl raux : ℝ) (p : Fin N) : ℝ :=
  (rcyl ^ 2 - rcyl * raux * Real.cos (masAngle N p)) /
    (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N p))

/-- Definitional expansion of `Papers.arxiv_2404_07914.intSysFirstRow`. -/
theorem intSysFirstRow_def (N : ℕ) (rcyl raux : ℝ) (p : Fin N) :
    intSysFirstRow N rcyl raux p = (rcyl ^ 2 - rcyl * raux * Real.cos (masAngle N p)) /
      (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N p)) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.intSysFirstRow`. -/
@[simp, grind =]
theorem intSysFirstRow_apply (N : ℕ) (rcyl raux : ℝ) (p : Fin N) :
    intSysFirstRow N rcyl raux p = (rcyl ^ 2 - rcyl * raux * Real.cos (masAngle N p)) /
      (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N p)) := rfl

/-- Evenness `B^{in}_{-p} = B^{in}_p` of `intSysFirstRow`. -/
theorem intSysFirstRow_neg {N : ℕ} [NeZero N] (rcyl raux : ℝ) (p : Fin N) :
    intSysFirstRow N rcyl raux (-p) = intSysFirstRow N rcyl raux p := by
  have hcos : Real.cos (masAngle N (-p)) = Real.cos (masAngle N p) := by
    by_cases hp0 : p = 0
    · subst hp0; simp
    · have hp_neg : (-p : Fin N).val = N - p.val := by
        rw [Fin.val_neg' p, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N))
          (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hp0)))]
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [masAngle_def, masAngle_def, hp_neg, Nat.cast_sub p.isLt.le,
        show 2 * Real.pi * ((N : ℝ) - (p : ℝ)) / (N : ℝ) =
          -(2 * Real.pi * (p : ℝ) / (N : ℝ)) + 2 * Real.pi by field_simp [hN]; ring,
        Real.cos_add_two_pi, Real.cos_neg]
  rw [intSysFirstRow_apply, intSysFirstRow_apply, hcos]

/-- Right-hand side `D^{in}_p` of the interior MAS circulant system (`0 < rfil < rcyl`). -/
noncomputable def intSysRhs (N : ℕ) (I rcyl rfil : ℝ) (p : Fin N) : ℝ :=
  I * ((rfil ^ 2 - rcyl * rfil * Real.cos (masAngle N p)) /
    (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos (masAngle N p)))

/-- Definitional expansion of `Papers.arxiv_2404_07914.intSysRhs`. -/
theorem intSysRhs_def (N : ℕ) (I rcyl rfil : ℝ) (p : Fin N) :
    intSysRhs N I rcyl rfil p = I * ((rfil ^ 2 - rcyl * rfil * Real.cos (masAngle N p)) /
      (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos (masAngle N p))) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.intSysRhs`. -/
@[simp, grind =]
theorem intSysRhs_apply (N : ℕ) (I rcyl rfil : ℝ) (p : Fin N) :
    intSysRhs N I rcyl rfil p = I * ((rfil ^ 2 - rcyl * rfil * Real.cos (masAngle N p)) /
      (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos (masAngle N p))) := rfl

private lemma cos_sub_masAngle_eq_int {N : ℕ} [NeZero N] (p ℓ : Fin N) :
    Real.cos (masAngle N p - masAngle N ℓ) = Real.cos (masAngle N (ℓ - p)) := by
  rw [← Real.cos_neg (masAngle N p - masAngle N ℓ), neg_sub]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hle : (p : ℕ) ≤ (ℓ : ℕ)
  · rw [masAngle_def, masAngle_def, masAngle_def, Fin.coe_sub_iff_le.mpr hle, Nat.cast_sub hle]
    congr 1; field_simp [hN]
  · have hlt : (ℓ : ℕ) < (p : ℕ) := lt_of_not_ge hle
    have hleN : (p : ℕ) ≤ N + (ℓ : ℕ) := by omega
    rw [masAngle_def, masAngle_def, masAngle_def, Fin.coe_sub_iff_lt.mpr hlt,
      Nat.cast_sub hleN, Nat.cast_add,
      show 2 * Real.pi * ((N : ℝ) + (ℓ : ℝ) - (p : ℝ)) / (N : ℝ) =
        2 * Real.pi * (ℓ : ℝ) / (N : ℝ) - 2 * Real.pi * (p : ℝ) / (N : ℝ) + 2 * Real.pi by
          field_simp [hN]; ring, Real.cos_add_two_pi]

private lemma radialDeriv_intTradMASPotential {N : ℕ} [NeZero N] {μ₀ raux rcyl dref : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < raux) (Ivec : Fin N → ℝ) (p : Fin N) :
    fderiv ℝ (intTradMASPotential N μ₀ raux dref Ivec) (polarToComplex rcyl (masAngle N p))
        (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
      -(μ₀ / (2 * Real.pi * rcyl)) *
        Matrix.mulVec (Matrix.rowCirculant (intSysFirstRow N rcyl raux)) Ivec p := by
  have hraux : 0 < raux := lt_trans hrcyl hlt; set z : ℂ := polarToComplex rcyl (masAngle N p)
  have hzne : ∀ ℓ : Fin N, z ≠ polarToComplex raux (masAngle N ℓ) := fun ℓ ↦
    ne_polarToComplex_of_norm_lt hraux.le
      (by dsimp only [z]; rw [norm_polarToComplex_of_nonneg hrcyl.le]; exact hlt) (masAngle N ℓ)
  have hhas : HasFDerivAt (intTradMASPotential N μ₀ raux dref Ivec)
      (μ₀ • ∑ ℓ : Fin N, Ivec ℓ • ((-(2 * Real.pi)⁻¹ *
        (‖z - polarToComplex raux (masAngle N ℓ)‖ ^ 2)⁻¹) •
        innerSL ℝ (z - polarToComplex raux (masAngle N ℓ)))) z :=
    HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun ℓ _ ↦ HasFDerivAt.const_mul
      ((TauCeti.hasFDerivAt_planarNewtonianKernel_sub (hzne ℓ)).add_const _) _) _
  rw [hhas.fderiv]; simp only [smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply]
  change μ₀ * ∑ ℓ : Fin N, Ivec ℓ * (-(2 * Real.pi)⁻¹ *
      (‖z - polarToComplex raux (masAngle N ℓ)‖ ^ 2)⁻¹ *
      inner ℝ (z - polarToComplex raux (masAngle N ℓ))
        (Complex.exp ((masAngle N p : ℂ) * Complex.I))) =
    -(μ₀ / (2 * Real.pi * rcyl)) * ∑ ℓ : Fin N,
      Matrix.rowCirculant (intSysFirstRow N rcyl raux) p ℓ * Ivec ℓ
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.rowCirculant_apply, intSysFirstRow_apply]
  have hinnerℓ : inner ℝ (z - polarToComplex raux (masAngle N ℓ))
      (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
      rcyl - raux * Real.cos (masAngle N (ℓ - p)) := by
    dsimp only [z]; rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      polarToComplex_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero, zero_mul, add_zero]
    calc _ = rcyl * (Real.sin (masAngle N p) ^ 2 + Real.cos (masAngle N p) ^ 2) -
            raux * (Real.cos (masAngle N p) * Real.cos (masAngle N ℓ) +
              Real.sin (masAngle N p) * Real.sin (masAngle N ℓ)) := by ring
      _ = rcyl - raux * Real.cos (masAngle N (ℓ - p)) := by
            rw [Real.sin_sq_add_cos_sq, ← Real.cos_sub, cos_sub_masAngle_eq_int]; ring
  have hden := circle_denom_ne_zero hrcyl.le hraux.le hlt.ne (masAngle N (ℓ - p))
  have hnormℓ : ‖z - polarToComplex raux (masAngle N ℓ)‖ ^ 2 =
      rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N (ℓ - p)) := by
    dsimp only [z]
    rw [norm_polarToComplex_sub_polarToComplex, cos_sub_masAngle_eq_int, Real.sq_sqrt]
    have hsq : 0 ≤ (rcyl - raux) ^ 2 := by positivity
    have hle := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * rcyl * raux)
      (Real.cos_le_one (masAngle N (ℓ - p)))
    nlinarith
  rw [hinnerℓ, hnormℓ]; field_simp [hrcyl.ne', hden, Real.pi_ne_zero]

/-- Collocation equivalence (Section 7.3, line 602) for `\eqref{neumann-internal-circular}`. -/
theorem intTradMASPotential_neumannCollocation_iff {N : ℕ} [NeZero N]
    {μ₀ I rfil rcyl raux dref : ℝ} (hμ : μ₀ ≠ 0) (hrfil : 0 < rfil) (h1 : rfil < rcyl)
    (h2 : rcyl < raux) (Ivec : Fin N → ℝ) :
    (∀ p : Fin N,
      fderiv ℝ (intTradMASPotential N μ₀ raux dref Ivec) (polarToComplex rcyl (masAngle N p))
          (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
        -fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl (masAngle N p))
            (Complex.exp ((masAngle N p : ℂ) * Complex.I)) - μ₀ * I / (2 * Real.pi * rcyl)) ↔
      Matrix.mulVec (Matrix.rowCirculant (intSysFirstRow N rcyl raux)) Ivec =
        intSysRhs N I rcyl rfil := by
  have hrcyl : 0 < rcyl := lt_trans hrfil h1
  have hc : -(μ₀ / (2 * Real.pi * rcyl)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hμ (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      hrcyl.ne'))
  have hrhs : ∀ p : Fin N,
      -fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl (masAngle N p))
          (Complex.exp ((masAngle N p : ℂ) * Complex.I)) - μ₀ * I / (2 * Real.pi * rcyl) =
      -(μ₀ / (2 * Real.pi * rcyl)) * intSysRhs N I rcyl rfil p := fun p ↦ by
    rw [radialDeriv_extIncidentPotential (polarToComplex_rcyl_ne_rfil_int hrfil h1 (masAngle N p)),
      intSysRhs_apply]
    have hd := circle_denom_ne_zero hrcyl.le hrfil.le h1.ne' (masAngle N p)
    field_simp [hrcyl.ne', Real.pi_ne_zero, hd]; ring
  simp_rw [radialDeriv_intTradMASPotential hrcyl h2 Ivec, hrhs, mul_right_inj' hc, funext_iff]

/-- Exact closed-form DFT of `intSysFirstRow` for `0 < rcyl < raux`. -/
theorem circDFT_intSysFirstRow_eq {N : ℕ} [NeZero N] {rcyl raux : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < raux) (m : ZMod N) :
    circDFT N (fun p ↦ (intSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m =
      if m.val = 0 then ((-(rcyl / raux) ^ N / (1 - (rcyl / raux) ^ N) : ℝ) : ℂ)
      else ((-(1 / 2 : ℝ) * (((rcyl / raux) ^ (N - m.val) + (rcyl / raux) ^ m.val) /
        (1 - (rcyl / raux) ^ N)) : ℝ) : ℂ) := by
  have hraux : 0 < raux := lt_trans hrcyl hlt
  have hrel : (fun p : ZMod N ↦ (intSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) =
      (fun _ : ZMod N ↦ (1 : ℂ)) -
        fun p : ZMod N ↦ (extTradSysFirstRow N raux rcyl ⟨p.val, ZMod.val_lt p⟩ : ℂ) := by
    ext p; rw [Pi.sub_apply, intSysFirstRow_apply, extTradSysFirstRow_apply]
    have hd := circle_denom_ne_zero hrcyl.le hraux.le hlt.ne (masAngle N ⟨p.val, ZMod.val_lt p⟩)
    have hd' := circle_denom_ne_zero hraux.le hrcyl.le hlt.ne' (masAngle N ⟨p.val, ZMod.val_lt p⟩)
    exact_mod_cast (by rw [one_sub_div hd', div_eq_div_iff hd hd']; ring)
  have hdft_one : circDFT N (fun _ : ZMod N ↦ (1 : ℂ)) m = if m.val = 0 then 1 else 0 := by
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); rw [circDFT_eq_sum_range]
    have hsum_neg : ∑ p ∈ Finset.range N, (1 : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))) =
        ∑ p ∈ Finset.range N, Complex.exp
          (2 * Real.pi * Complex.I * ((-(m.val : ℤ) : ℤ) : ℂ) * (p : ℂ) / (N : ℂ)) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [one_mul]; congr 1; push_cast; ring
    rw [hsum_neg, sum_exp_two_pi_mul_I_div (N := N) (-(m.val : ℤ))]
    have hdvd : (N : ℤ) ∣ -(m.val : ℤ) ↔ m.val = 0 := by
      rw [dvd_neg, Int.natCast_dvd_natCast]
      exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt m), fun h ↦ by simp [h]⟩
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceIte]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h),
        inv_mul_cancel₀ hN]
    · simp only [hm0, ↓reduceIte]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (mt hdvd.mp hm0)),
        mul_zero]
  rw [hrel, circDFT_apply, map_sub, Pi.sub_apply, mul_sub]
  change circDFT N (fun _ : ZMod N ↦ (1 : ℂ)) m -
      circDFT N (fun p ↦ (extTradSysFirstRow N raux rcyl ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m = _
  rw [hdft_one, circDFT_extTradSysFirstRow_eq hrcyl.le hlt m]
  have h1u : 1 - (rcyl / raux) ^ N ≠ 0 := (sub_pos.mpr (pow_lt_one₀ (div_nonneg hrcyl.le hraux.le)
    ((div_lt_one hraux).mpr hlt) (NeZero.ne N))).ne'
  by_cases hm0 : m.val = 0
  · simp only [hm0, ↓reduceIte]
    exact_mod_cast (show (1 : ℝ) - 1 / (1 - (rcyl / raux) ^ N) =
      -(rcyl / raux) ^ N / (1 - (rcyl / raux) ^ N) by field_simp [h1u]; ring)
  · simp only [hm0, ↓reduceIte]; exact_mod_cast (by ring)

/-- Exact closed-form DFT of `intSysRhs` for `0 < rfil < rcyl`. -/
theorem circDFT_intSysRhs_eq {N : ℕ} [NeZero N] (I : ℝ) {rfil rcyl : ℝ}
    (hrfil : 0 < rfil) (hlt : rfil < rcyl) (m : ZMod N) :
    circDFT N (fun p ↦ (intSysRhs N I rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m =
      if m.val = 0 then ((-I * ((rfil / rcyl) ^ N / (1 - (rfil / rcyl) ^ N)) : ℝ) : ℂ)
      else ((-I * (1 / 2 : ℝ) * (((rfil / rcyl) ^ (N - m.val) + (rfil / rcyl) ^ m.val) /
        (1 - (rfil / rcyl) ^ N)) : ℝ) : ℂ) := by
  have hfun : (fun p : ZMod N ↦ (intSysRhs N I rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) =
      (I : ℂ) • fun p : ZMod N ↦ (intSysFirstRow N rfil rcyl ⟨p.val, ZMod.val_lt p⟩ : ℂ) := by
    ext p; rw [Pi.smul_apply, smul_eq_mul, intSysRhs_apply, intSysFirstRow_apply,
      Complex.ofReal_mul]; congr 2; ring
  rw [hfun, circDFT_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    show ((N : ℂ)⁻¹) * ((I : ℂ) * ZMod.dft (fun p ↦
      (intSysFirstRow N rfil rcyl ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m) =
    (I : ℂ) * circDFT N (fun p ↦ (intSysFirstRow N rfil rcyl ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m by
      rw [circDFT_apply]; ring, circDFT_intSysFirstRow_eq hrfil hlt m]
  by_cases hm0 : m.val = 0 <;> (simp only [hm0, ↓reduceIte]; exact_mod_cast (by ring))

/-- Exact DFT coefficients `I^{(0)}` (`\eqref{I0_internal_exact}`) and `I^{(m)}`
(`\eqref{Im_internal_exact}`) of the interior MAS currents. -/
noncomputable def intCurrentDFT (N : ℕ) (I raux rcyl rfil : ℝ) (m : ZMod N) : ℝ :=
  if m.val = 0 then (I / (N : ℝ)) * ((rfil / rcyl) ^ N * (1 - (rcyl / raux) ^ N)) /
      ((rcyl / raux) ^ N * (1 - (rfil / rcyl) ^ N))
  else (I / (N : ℝ)) * (((rfil / rcyl) ^ (N - m.val) + (rfil / rcyl) ^ m.val) *
      (1 - (rcyl / raux) ^ N)) /
    (((rcyl / raux) ^ (N - m.val) + (rcyl / raux) ^ m.val) * (1 - (rfil / rcyl) ^ N))

/-- Definitional expansion of `Papers.arxiv_2404_07914.intCurrentDFT`. -/
theorem intCurrentDFT_def (N : ℕ) (I raux rcyl rfil : ℝ) (m : ZMod N) :
    intCurrentDFT N I raux rcyl rfil m =
      if m.val = 0 then (I / (N : ℝ)) * ((rfil / rcyl) ^ N * (1 - (rcyl / raux) ^ N)) /
          ((rcyl / raux) ^ N * (1 - (rfil / rcyl) ^ N))
      else (I / (N : ℝ)) * (((rfil / rcyl) ^ (N - m.val) + (rfil / rcyl) ^ m.val) *
          (1 - (rcyl / raux) ^ N)) /
        (((rcyl / raux) ^ (N - m.val) + (rcyl / raux) ^ m.val) * (1 - (rfil / rcyl) ^ N)) := rfl

/-- Evaluation of `intCurrentDFT` at `m = 0` (`\eqref{I0_internal_exact}`). -/
@[simp, grind =]
theorem intCurrentDFT_zero (N : ℕ) (I raux rcyl rfil : ℝ) :
    intCurrentDFT N I raux rcyl rfil 0 =
      (I / (N : ℝ)) * ((rfil / rcyl) ^ N * (1 - (rcyl / raux) ^ N)) /
        ((rcyl / raux) ^ N * (1 - (rfil / rcyl) ^ N)) := by simp [intCurrentDFT_def]

/-- Evaluation of `intCurrentDFT` at `m.val ≠ 0` (`\eqref{Im_internal_exact}`). -/
theorem intCurrentDFT_of_val_ne_zero (N : ℕ) (I raux rcyl rfil : ℝ)
    {m : ZMod N} (hm : m.val ≠ 0) :
    intCurrentDFT N I raux rcyl rfil m =
      (I / (N : ℝ)) * (((rfil / rcyl) ^ (N - m.val) + (rfil / rcyl) ^ m.val) *
          (1 - (rcyl / raux) ^ N)) /
        (((rcyl / raux) ^ (N - m.val) + (rcyl / raux) ^ m.val) * (1 - (rfil / rcyl) ^ N)) := by
  simp only [intCurrentDFT_def, hm, ↓reduceIte]

/-- Evenness `I^{(-m)} = I^{(m)}` of `intCurrentDFT`. -/
theorem intCurrentDFT_neg {N : ℕ} [NeZero N] (I raux rcyl rfil : ℝ) (m : ZMod N) :
    intCurrentDFT N I raux rcyl rfil (-m) = intCurrentDFT N I raux rcyl rfil m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm_val : m.val ≠ 0 := fun h ↦ hm0 ((ZMod.val_eq_zero m).mp h)
    have hneg_val : (-m).val ≠ 0 := fun h ↦ neg_ne_zero.mpr hm0 ((ZMod.val_eq_zero (-m)).mp h)
    rw [intCurrentDFT_of_val_ne_zero N I raux rcyl rfil hneg_val,
      intCurrentDFT_of_val_ne_zero N I raux rcyl rfil hm_val,
      @ZMod.val_neg_of_ne_zero N _ m ⟨hm0⟩, Nat.sub_sub_self (ZMod.val_lt m).le,
      add_comm ((rfil / rcyl) ^ m.val), add_comm ((rcyl / raux) ^ m.val)]

/-- Exact interior MAS currents `I_ℓ` (`\eqref{Iell}`). -/
noncomputable def intCurrent (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (ℓ : Fin N) : ℝ :=
  (circIDFT N (fun m ↦ (intCurrentDFT N I raux rcyl rfil m : ℂ)) (finToZMod N ℓ)).re

/-- Definitional expansion of `Papers.arxiv_2404_07914.intCurrent`. -/
theorem intCurrent_def (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    intCurrent N I raux rcyl rfil ℓ =
      (circIDFT N (fun m ↦ (intCurrentDFT N I raux rcyl rfil m : ℂ)) (finToZMod N ℓ)).re := rfl

/-- Complex inverse-DFT representation of `intCurrent`. -/
theorem intCurrent_eq_circIDFT (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    (intCurrent N I raux rcyl rfil ℓ : ℂ) =
      circIDFT N (fun m ↦ (intCurrentDFT N I raux rcyl rfil m : ℂ)) (finToZMod N ℓ) :=
  Complex.ext rfl (circIDFT_im_eq_zero_of_conj_neg (fun m ↦ by
    rw [Complex.star_def, Complex.conj_ofReal, intCurrentDFT_neg]) (finToZMod N ℓ)).symm

/-- DFT inversion identity: `circDFT` of `intCurrent` equals `intCurrentDFT`. -/
theorem circDFT_intCurrent (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (m : ZMod N) :
    circDFT N (fun p ↦ (intCurrent N I raux rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m =
      (intCurrentDFT N I raux rcyl rfil m : ℂ) := by
  have hfun : (fun p : ZMod N ↦ (intCurrent N I raux rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) =
      circIDFT N (fun k ↦ (intCurrentDFT N I raux rcyl rfil k : ℂ)) := by
    ext p; rw [intCurrent_eq_circIDFT, finToZMod_mk_val]
  rw [hfun, circDFT_circIDFT]

/-- Real cosine-sum formula `\eqref{Iell-cosines}` for `intCurrent` when `N` is odd. -/
theorem intCurrent_eq_cosine_sum_of_odd {N : ℕ} [NeZero N] (hN : Odd N)
    (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    intCurrent N I raux rcyl rfil ℓ = intCurrentDFT N I raux rcyl rfil 0 +
      2 * ∑ m ∈ Finset.Icc 1 ((N - 1) / 2), intCurrentDFT N I raux rcyl rfil (m : ZMod N) *
        Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) := by
  rw [intCurrent_def,
    circIDFT_ofReal_re_eq_cosine_sum_of_odd hN (intCurrentDFT_neg I raux rcyl rfil),
    val_finToZMod]

/-- Unique solvability of the interior MAS circulant system for `0 < rfil < rcyl < raux`. -/
theorem intSys_eq_iff {N : ℕ} [NeZero N] {I rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux) (Ivec : Fin N → ℝ) :
    Matrix.mulVec (Matrix.rowCirculant (intSysFirstRow N rcyl raux)) Ivec =
        intSysRhs N I rcyl rfil ↔ Ivec = intCurrent N I raux rcyl rfil := by
  have hrcyl : 0 < rcyl := lt_trans hrfil h1; have hraux : 0 < raux := lt_trans hrcyl h2
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hu_pos : 0 < rcyl / raux := div_pos hrcyl hraux
  have h1v : 1 - (rfil / rcyl) ^ N ≠ 0 := (sub_pos.mpr (pow_lt_one₀ (div_nonneg hrfil.le hrcyl.le)
    ((div_lt_one hrcyl).mpr h1) (NeZero.ne N))).ne'
  have h1u : 1 - (rcyl / raux) ^ N ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hu_pos.le
    ((div_lt_one hraux).mpr h2) (NeZero.ne N))).ne'
  have hB_ne : ∀ m : ZMod N,
      circDFT N (fun p ↦ (intSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m ≠ 0 := by
    intro m h0; have hre := congrArg Complex.re h0
    rw [circDFT_intSysFirstRow_eq hrcyl h2 m, Complex.zero_re] at hre
    have hden : 0 < 1 - (rcyl / raux) ^ N :=
      sub_pos.mpr (pow_lt_one₀ hu_pos.le ((div_lt_one hraux).mpr h2) (NeZero.ne N))
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceIte, Complex.ofReal_re] at hre
      have hneg := div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hu_pos N)) hden; linarith
    · simp only [hm0, ↓reduceIte, Complex.ofReal_re] at hre
      have hpos : 0 < (1 / 2 : ℝ) * (((rcyl / raux) ^ (N - m.val) + (rcyl / raux) ^ m.val) /
          (1 - (rcyl / raux) ^ N)) := by positivity
      linarith
  rw [rowCirculant_mulVec_eq_iff_circDFT_real (intSysFirstRow_neg rcyl raux) hB_ne]
  have hsol : (fun ℓ : Fin N ↦ (circIDFT N (fun m ↦
      circDFT N (fun p ↦ (intSysRhs N I rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m /
        ((N : ℂ) * circDFT N
          (fun p ↦ (intSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m))
      (finToZMod N ℓ)).re) = intCurrent N I raux rcyl rfil := by
    ext ℓ; rw [intCurrent_def]; congr 2; funext m
    rw [circDFT_intSysRhs_eq I hrfil h1 m, circDFT_intSysFirstRow_eq hrcyl h2 m]
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceIte, intCurrentDFT_def]
      exact_mod_cast (by field_simp [hN_ne, h1v, h1u, (pow_pos hu_pos N).ne'])
    · simp only [hm0, ↓reduceIte, intCurrentDFT_of_val_ne_zero N I raux rcyl rfil hm0]
      have hsum_u : (rcyl / raux) ^ (N - m.val) + (rcyl / raux) ^ m.val ≠ 0 := by positivity
      exact_mod_cast (by field_simp [hN_ne, h1v, h1u, hsum_u])
  rw [hsol]

/-- Exact Kelvin-inversion duality for `intCurrentDFT` vs `extBoundedCurrentDFT`. -/
theorem intCurrentDFT_eq_extBoundedCurrentDFT_inv (N : ℕ) (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : raux ≠ 0) (hrcyl : rcyl ≠ 0) (hrfil : rfil ≠ 0) (m : ZMod N) :
    intCurrentDFT N I raux rcyl rfil m =
      extBoundedCurrentDFT N I (rcyl ^ 2 / raux) rcyl (rcyl ^ 2 / rfil) m := by
  have hu : (rcyl ^ 2 / raux) / rcyl = rcyl / raux := by field_simp [hrcyl, hraux]
  have hv : rcyl / (rcyl ^ 2 / rfil) = rfil / rcyl := by field_simp [hrcyl, hrfil]
  by_cases hm0 : m.val = 0
  · have hm : m = 0 := (ZMod.val_eq_zero m).mp hm0; subst hm
    rw [intCurrentDFT_zero, extBoundedCurrentDFT_zero, hu, hv]
  · rw [intCurrentDFT_of_val_ne_zero N I raux rcyl rfil hm0,
      extBoundedCurrentDFT_of_val_ne_zero I (rcyl ^ 2 / raux) rcyl (rcyl ^ 2 / rfil) hm0, hu, hv]

/-- Exact Kelvin-inversion duality for `intCurrent` vs `extBoundedCurrent`. -/
theorem intCurrent_eq_extBoundedCurrent_inv (N : ℕ) [NeZero N] (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : raux ≠ 0) (hrcyl : rcyl ≠ 0) (hrfil : rfil ≠ 0) (ℓ : Fin N) :
    intCurrent N I raux rcyl rfil ℓ =
      extBoundedCurrent N I (rcyl ^ 2 / raux) rcyl (rcyl ^ 2 / rfil) ℓ := by
  rw [intCurrent_def, extBoundedCurrent_def]
  simp_rw [intCurrentDFT_eq_extBoundedCurrentDFT_inv N I hraux hrcyl hrfil]

private lemma sum_intCurrent_mul_exp_intCast (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (m : ℤ) :
    ∑ ℓ : Fin N, (intCurrent N I raux rcyl rfil ℓ : ℂ) *
        Complex.exp (-((m : ℂ) * (masAngle N ℓ : ℂ) * Complex.I)) =
      (N : ℂ) * (intCurrentDFT N I raux rcyl rfil (m : ZMod N) : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc := circDFT_intCurrent (N := N) I raux rcyl rfil (m : ZMod N)
  rw [circDFT_intCast_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hc
  have hmul := congrArg (fun z : ℂ ↦ (N : ℂ) * z) hc
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at hmul; rw [← hmul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [show (⟨((ℓ : ℕ) : ZMod N).val, ZMod.val_lt ((ℓ : ℕ) : ZMod N)⟩ : Fin N) = ℓ from
    Fin.ext (ZMod.val_natCast_of_lt ℓ.isLt), masAngle_def]
  congr 2; push_cast; ring

/-- Exact bilateral Fourier-Laurent series `\eqref{AscN1inexact}` (line 609). -/
theorem hasSum_intMASPotential_bilateral {N : ℕ} [NeZero N]
    {μ₀ I rcyl raux dref ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ rcyl) (h2 : rcyl < raux)
    (hdref : 0 < dref) (rfil φ : ℝ) :
    HasSum (fun m : {m : ℤ // m ≠ 0} ↦ ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        (((N : ℂ) * (intCurrentDFT N I raux rcyl rfil (m.1 : ZMod N) : ℂ)) /
          (m.1.natAbs : ℂ) * (((ρ / raux : ℝ) : ℂ) ^ m.1.natAbs) *
          Complex.exp ((m.1 : ℂ) * φ * Complex.I)))
      ((intTradMASPotential N μ₀ raux dref (intCurrent N I raux rcyl rfil) (polarToComplex ρ φ) +
        (μ₀ / (2 * Real.pi)) * ((N : ℝ) * intCurrentDFT N I raux rcyl rfil 0) *
          Real.log (raux / dref) : ℝ) : ℂ) := by
  have hraux : 0 < raux := lt_of_le_of_lt (le_trans hρ0 hρ) h2
  have hρ_raux : ρ < raux := lt_of_le_of_lt hρ h2
  have hne : ∀ ℓ : Fin N, polarToComplex ρ φ ≠ polarToComplex raux (masAngle N ℓ) := fun ℓ ↦
    ne_polarToComplex_of_norm_lt hraux.le
      (by rw [norm_polarToComplex_of_nonneg hρ0]; exact hρ_raux) (masAngle N ℓ)
  have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Fin N)),
      HasSum (fun m : {m : ℤ // m ≠ 0} ↦ ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
          (((intCurrent N I raux rcyl rfil ℓ : ℂ) *
              Complex.exp (-((m.1 : ℂ) * (masAngle N ℓ : ℂ) * Complex.I))) /
            (m.1.natAbs : ℂ) * (((ρ / raux : ℝ) : ℂ) ^ m.1.natAbs) *
            Complex.exp ((m.1 : ℂ) * φ * Complex.I)))
        ((((μ₀ / (2 * Real.pi)) * intCurrent N I raux rcyl rfil ℓ *
            (Real.log (raux / dref) - Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 -
              2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) / dref)) : ℝ) : ℂ)) := fun ℓ _ ↦ by
    have hmul := (hasSum_radialLog_complex hρ0 hρ_raux hdref (φ - masAngle N ℓ)).mul_left
      (((μ₀ / (2 * Real.pi) * intCurrent N I raux rcyl rfil ℓ : ℝ) : ℂ))
    rw [← Complex.ofReal_mul] at hmul; refine hmul.congr_fun fun m ↦ ?_
    have hexp : Complex.exp ((m.1 : ℂ) * ((φ : ℂ) - (masAngle N ℓ : ℂ)) * Complex.I) =
        Complex.exp (-((m.1 : ℂ) * (masAngle N ℓ : ℂ) * Complex.I)) *
          Complex.exp ((m.1 : ℂ) * φ * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
    push_cast; rw [hexp]; ring
  have hsum := hasSum_sum hterm
  have hsum_I : ∑ ℓ : Fin N, intCurrent N I raux rcyl rfil ℓ =
      (N : ℝ) * intCurrentDFT N I raux rcyl rfil 0 := by
    apply Complex.ofReal_injective
    have hc := sum_intCurrent_mul_exp_intCast N I raux rcyl rfil 0
    simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at hc ⊢; exact hc
  have hpot : (∑ ℓ : Fin N, (((μ₀ / (2 * Real.pi)) * intCurrent N I raux rcyl rfil ℓ *
        (Real.log (raux / dref) - Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 -
          2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) / dref)) : ℝ) : ℂ)) =
      ((intTradMASPotential N μ₀ raux dref (intCurrent N I raux rcyl rfil) (polarToComplex ρ φ) +
        (μ₀ / (2 * Real.pi)) * ((N : ℝ) * intCurrentDFT N I raux rcyl rfil 0) *
          Real.log (raux / dref) : ℝ) : ℂ) := by
    rw [intTradMASPotential_polar hdref hne, ← hsum_I, ← Complex.ofReal_sum]
    refine congrArg ((↑) : ℝ → ℂ) ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hpot] at hsum; refine hsum.congr_fun fun m ↦ ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  rw [sum_intCurrent_mul_exp_intCast]

end InteriorMASSetup

/-! ### Section 3: Large-`N` Asymptotics, Surface Current Density `K_z(φ)` & Cases 1–2 -/

section InteriorAsymptoticsAndCases

private lemma kelvinInvParams {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux) :
    0 < rcyl ∧ 0 < raux ∧ 0 < rcyl ^ 2 / raux ∧ rcyl ^ 2 / raux < rcyl ∧
      rcyl < rcyl ^ 2 / rfil ∧
      criticalRadius rcyl (rcyl ^ 2 / rfil) / (rcyl ^ 2 / raux) =
        raux / criticalRadius rcyl rfil := by
  have hrcyl : 0 < rcyl := lt_trans hrfil h1; have hraux : 0 < raux := lt_trans hrcyl h2
  refine ⟨hrcyl, hraux, div_pos (sq_pos_of_pos hrcyl) hraux,
    (div_lt_iff₀ hraux).mpr (by nlinarith), (lt_div_iff₀ hrfil).mpr (by nlinarith), ?_⟩
  rw [criticalRadius_def, criticalRadius_def]; field_simp [hrcyl.ne', hraux.ne', hrfil.ne']

/-- Large-`N` asymptotic `\eqref{asyI0_internal}` (line 613) for `I^{(0)}`. -/
theorem tendsto_intCurrentDFT_zero (I : ℝ) {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * intCurrentDFT (N + 1) I raux rcyl rfil 0 /
        (raux / criticalRadius rcyl rfil) ^ (N + 1)) atTop (𝓝 I) := by
  obtain ⟨hrcyl, hraux, hinv_pos, hinv1, hinv2, hinv_ratio⟩ := kelvinInvParams hrfil h1 h2
  refine (tendsto_extBoundedCurrentDFT_zero I hinv_pos hinv1 hinv2).congr'
    (Eventually.of_forall fun N ↦ ?_)
  rw [← intCurrentDFT_eq_extBoundedCurrentDFT_inv (N + 1) I hraux.ne' hrcyl.ne' hrfil.ne',
    hinv_ratio]

/-- Large-`N` asymptotic `\eqref{asyIm_internal}` (line 614) for fixed nonzero mode `m ≥ 1`. -/
theorem tendsto_intCurrentDFT_pos (I : ℝ) {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) *
        intCurrentDFT (N + 1) I raux rcyl rfil (m : ZMod (N + 1)) /
          (raux / criticalRadius rcyl rfil) ^ m) atTop (𝓝 I) := by
  obtain ⟨hrcyl, hraux, hinv_pos, hinv1, hinv2, hinv_ratio⟩ := kelvinInvParams hrfil h1 h2
  refine (tendsto_extBoundedCurrentDFT_pos I hinv_pos hinv1 hinv2 hm).congr'
    (Eventually.of_forall fun N ↦ ?_)
  rw [← intCurrentDFT_eq_extBoundedCurrentDFT_inv (N + 1) I hraux.ne' hrcyl.ne' hrfil.ne',
    hinv_ratio]

private lemma tendsto_intCurrentDFT_nat_mul_pow (I : ℝ) {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) *
        intCurrentDFT (N + 1) I raux rcyl rfil (k : ZMod (N + 1)) * (x / raux) ^ k)
      atTop (𝓝 (I * (x / criticalRadius rcyl rfil) ^ k)) := by
  have hrcyl : 0 < rcyl := lt_trans hrfil h1; have hraux : 0 < raux := lt_trans hrcyl h2
  have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
  set t : ℝ := raux / criticalRadius rcyl rfil; have ht0 : 0 < t := div_pos hraux hcri_pos
  have hcri_pow : t ^ k * (x / raux) ^ k = (x / criticalRadius rcyl rfil) ^ k := by
    rw [← mul_pow]; congr 1; dsimp only [t]; field_simp [hraux.ne', hcri_pos.ne']
  refine ((tendsto_intCurrentDFT_pos I hrfil h1 h2 hk).mul_const
    ((x / criticalRadius rcyl rfil) ^ k)).congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only [t] at hcri_pow; rw [← hcri_pow]; field_simp [(pow_pos ht0 k).ne']

private lemma intCurrentDFT_nat_mul_pow_le {I rfil rcyl raux ρ : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux) (hρ0 : 0 ≤ ρ)
    (N k : ℕ) (hk : 1 ≤ k) :
    |((N + 1 : ℕ) : ℝ) * intCurrentDFT (N + 1) I raux rcyl rfil (k : ZMod (N + 1))| *
        (ρ / raux) ^ k ≤
      (2 * |I| / (1 - rfil / rcyl)) *
        (max (ρ / raux) (ρ / criticalRadius rcyl rfil)) ^ k := by
  have hrcyl : 0 < rcyl := lt_trans hrfil h1; have hraux : 0 < raux := lt_trans hrcyl h2
  have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
  set a : ℝ := rfil / rcyl; set b : ℝ := rcyl / raux; set t : ℝ := raux / criticalRadius rcyl rfil
  set R : ℝ := max (ρ / raux) (ρ / criticalRadius rcyl rfil)
  have ha0 : 0 < a := div_pos hrfil hrcyl; have ha1 : a < 1 := (div_lt_one hrcyl).mpr h1
  have hb0 : 0 < b := div_pos hrcyl hraux; have hb1 : b < 1 := (div_lt_one hraux).mpr h2
  have ht0 : 0 < t := div_pos hraux hcri_pos
  have ht_eq : t = a / b := by
    dsimp only [t, a, b]; rw [criticalRadius_def]; field_simp [hrcyl.ne', hraux.ne', hrfil.ne']
  have ht_pow : ∀ u : ℕ, t ^ u = a ^ u / b ^ u := fun u ↦ by rw [ht_eq, div_pow]
  have hR_nn : 0 ≤ R := le_trans (div_nonneg hρ0 hraux.le) (le_max_left _ _)
  have term_bound : ∀ u : ℕ, u ≤ k → t ^ u * (ρ / raux) ^ k ≤ R ^ k := fun u hu ↦ by
    have hut : t ^ u * (ρ / raux) ^ k =
        (ρ / criticalRadius rcyl rfil) ^ u * (ρ / raux) ^ (k - u) := by
      have hk_split : (ρ / raux) ^ k = (ρ / raux) ^ u * (ρ / raux) ^ (k - u) := by
        rw [← pow_add, show u + (k - u) = k by omega]
      rw [hk_split, ← mul_assoc, ← mul_pow]; congr 2; dsimp only [t]
      field_simp [hraux.ne', hcri_pos.ne']
    calc t ^ u * (ρ / raux) ^ k = (ρ / criticalRadius rcyl rfil) ^ u * (ρ / raux) ^ (k - u) := hut
      _ ≤ R ^ u * R ^ (k - u) := mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) (by positivity) (by positivity)
      _ = R ^ k := by rw [← pow_add, show u + (k - u) = k by omega]
  have h1a_pos : 0 < 1 - a ^ (N + 1) := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (Nat.succ_ne_zero N))
  have h1a_ge : 1 - a ≤ 1 - a ^ (N + 1) := by
    have hp : a ^ (N + 1) ≤ a := by
      simpa only [pow_one] using pow_le_pow_of_le_one ha0.le ha1.le (Nat.succ_pos N)
    linarith
  have h1b_nn : 0 ≤ 1 - b ^ (N + 1) := sub_nonneg.mpr (pow_le_one₀ hb0.le hb1.le)
  have hfac_le : (1 - b ^ (N + 1)) / (1 - a ^ (N + 1)) ≤ 1 / (1 - a) :=
    div_le_div₀ zero_le_one (by linarith [pow_nonneg hb0.le (N + 1)]) (sub_pos.mpr ha1) h1a_ge
  have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  let r : ℕ := (k : ZMod (N + 1)).val
  have hr_le : r ≤ k := by dsimp only [r]; rw [ZMod.val_natCast]; exact Nat.mod_le k (N + 1)
  by_cases hr0 : r = 0
  · have hdvd : N + 1 ∣ k := (ZMod.natCast_eq_zero_iff k (N + 1)).mp ((ZMod.val_eq_zero _).mp hr0)
    have heq0 : ((N + 1 : ℕ) : ℝ) *
        intCurrentDFT (N + 1) I raux rcyl rfil (k : ZMod (N + 1)) =
        I * t ^ (N + 1) * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) := by
      rw [show (k : ZMod (N + 1)) = 0 from (ZMod.val_eq_zero _).mp hr0, intCurrentDFT_zero]
      dsimp only [a, b]; rw [ht_pow (N + 1)]; dsimp only [a, b]
      field_simp [hN1_ne, h1a_pos.ne', (pow_pos hb0 (N + 1)).ne']
    rw [heq0, abs_mul, abs_mul, abs_of_pos (pow_pos ht0 (N + 1)),
      abs_of_nonneg (div_nonneg h1b_nn h1a_pos.le)]
    have hhalf : |I| * (1 / (1 - a)) ≤ 2 * |I| / (1 - a) := by
      rw [mul_one_div, div_le_div_iff_of_pos_right (sub_pos.mpr ha1)]; linarith [abs_nonneg I]
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left
        (term_bound (N + 1) (Nat.le_of_dvd hk hdvd)) (abs_nonneg I)) hfac_le
      (div_nonneg h1b_nn h1a_pos.le) (mul_nonneg (abs_nonneg I) (pow_nonneg hR_nn k))
    have hrew : |I| * t ^ (N + 1) * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) * (ρ / raux) ^ k =
        |I| * (t ^ (N + 1) * (ρ / raux) ^ k) * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) := by ring
    rw [hrew]; nlinarith [pow_nonneg hR_nn k]
  · rw [intCurrentDFT_of_val_ne_zero (N + 1) I raux rcyl rfil hr0]
    have hbm : b ^ (N + 1 - r) + b ^ r ≠ 0 := by positivity
    have heqr : ((N + 1 : ℕ) : ℝ) * ((I / ((N + 1 : ℕ) : ℝ)) *
        ((a ^ (N + 1 - r) + a ^ r) * (1 - b ^ (N + 1))) /
        ((b ^ (N + 1 - r) + b ^ r) * (1 - a ^ (N + 1)))) =
        I * ((a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r)) *
          ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) := by field_simp [hN1_ne, h1a_pos.ne', hbm]
    have hq_nn : 0 ≤ (a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r) := by positivity
    change |((N + 1 : ℕ) : ℝ) * ((I / ((N + 1 : ℕ) : ℝ)) *
        ((a ^ (N + 1 - r) + a ^ r) * (1 - b ^ (N + 1))) /
        ((b ^ (N + 1 - r) + b ^ r) * (1 - a ^ (N + 1))))| * (ρ / raux) ^ k ≤ _
    rw [heqr, abs_mul, abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg (div_nonneg h1b_nn h1a_pos.le)]
    have h1_le : a ^ r / (b ^ (N + 1 - r) + b ^ r) * (ρ / raux) ^ k ≤ R ^ k :=
      le_trans (mul_le_mul_of_nonneg_right (by
        rw [ht_pow r]; gcongr; exact le_add_of_nonneg_left (pow_nonneg hb0.le _))
        (by positivity)) (term_bound r hr_le)
    have h2_le : a ^ (N + 1 - r) / (b ^ (N + 1 - r) + b ^ r) * (ρ / raux) ^ k ≤ R ^ k := by
      by_cases hle : N + 1 - r ≤ r
      · exact le_trans (mul_le_mul_of_nonneg_right (by
          rw [ht_pow (N + 1 - r)]; gcongr; exact le_add_of_nonneg_right (pow_nonneg hb0.le _))
          (by positivity)) (term_bound (N + 1 - r) (hle.trans hr_le))
      · exact le_trans (mul_le_mul_of_nonneg_right (by
          rw [ht_pow r]; exact div_le_div₀ (pow_nonneg ha0.le _)
            (pow_le_pow_of_le_one ha0.le ha1.le (by omega)) (pow_pos hb0 r)
            (le_add_of_nonneg_left (pow_nonneg hb0.le _)))
          (pow_nonneg (div_nonneg hρ0 hraux.le) k)) (term_bound r hr_le)
    have hsum_R : (a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r) * (ρ / raux) ^ k ≤
        2 * R ^ k := by rw [add_div, add_mul]; linarith
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hsum_R (abs_nonneg I)) hfac_le
      (div_nonneg h1b_nn h1a_pos.le) (by positivity)
    linarith [show |I| * ((a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r)) *
        ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) * (ρ / raux) ^ k =
      |I| * (((a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r)) * (ρ / raux) ^ k) *
        ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) by ring,
      show |I| * (2 * R ^ k) * (1 / (1 - a)) = (2 * |I| / (1 - a)) * R ^ k by ring]

private lemma intCurrentDFT_intCast_eq_natAbs (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (m : ℤ) :
    intCurrentDFT N I raux rcyl rfil (m : ZMod N) =
      intCurrentDFT N I raux rcyl rfil (m.natAbs : ZMod N) := by
  rcases Int.natAbs_eq m with h | h
  · conv_lhs => rw [h, Int.cast_natCast]
  · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]; exact intCurrentDFT_neg I raux rcyl rfil _

private lemma summable_bilateral_pow_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : {m : ℤ // m ≠ 0} ↦ q ^ m.1.natAbs) := by
  have hpos : Summable (fun k : ℕ ↦ q ^ (k + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).comp_injective (fun _ _ h ↦ by omega)
  let e : ℕ ⊕ ℕ ≃ {m : ℤ // m ≠ 0} :=
    { toFun := Sum.elim (fun k ↦ ⟨(k : ℤ) + 1, by omega⟩) (fun k ↦ ⟨-((k : ℤ) + 1), by omega⟩)
      invFun := fun m ↦ if 0 < m.1 then Sum.inl (m.1.natAbs - 1) else Sum.inr (m.1.natAbs - 1)
      left_inv := fun x ↦ by
        cases x with
        | inl k => dsimp; split_ifs <;> [congr 1; omega]
        | inr k => dsimp; split_ifs <;> [omega; congr 1]
      right_inv := fun m ↦ by ext; rcases m with ⟨m, hm⟩; dsimp; split_ifs <;> simp <;> omega }
  refine e.summable_iff.mp (Summable.sum (f := fun x : ℕ ⊕ ℕ ↦ q ^ (e x).1.natAbs)
    (hpos.congr fun k ↦ by dsimp [e]; congr 1) (hpos.congr fun k ↦ by dsimp [e]; congr 1))

/-- Convergence of the non-zero bilateral Fourier series `\eqref{AscN1insecondterm}` (line 621)
for ALL `0 < rfil < rcyl < raux` and `0 ≤ ρ ≤ rcyl`. -/
theorem tendsto_intMASPotential_nonZeroSeries (μ₀ I : ℝ) {rfil rcyl raux ρ : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ rcyl) (φ : ℝ) :
    Tendsto (fun N : ℕ ↦
        (∑' m : {m : ℤ // m ≠ 0},
          ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
            ((((N + 1 : ℕ) : ℂ) *
                (intCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ)) /
              (m.1.natAbs : ℂ) * (((ρ / raux : ℝ) : ℂ) ^ m.1.natAbs) *
              Complex.exp ((m.1 : ℂ) * φ * Complex.I))).re)
      atTop (𝓝 (intExactScatteredPotential μ₀ I rcyl rfil 0 (polarToComplex ρ φ))) := by
  have hrcyl : 0 < rcyl := lt_trans hrfil h1; have hraux : 0 < raux := lt_trans hrcyl h2
  have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
  have hcri_gt : rcyl < criticalRadius rcyl rfil := criticalRadius_gt_of_lt hrfil h1
  set R : ℝ := max (ρ / raux) (ρ / criticalRadius rcyl rfil)
  have hR0 : 0 ≤ R := le_trans (div_nonneg hρ0 hraux.le) (le_max_left _ _)
  have hR1 : R < 1 := max_lt ((div_lt_one hraux).mpr (lt_of_le_of_lt hρ h2))
    ((div_lt_one hcri_pos).mpr (lt_of_le_of_lt hρ hcri_gt))
  let f : ℕ → {m : ℤ // m ≠ 0} → ℂ := fun N m ↦ ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
    ((((N + 1 : ℕ) : ℂ) * (intCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ)) /
      (m.1.natAbs : ℂ) * (((ρ / raux : ℝ) : ℂ) ^ m.1.natAbs) *
      Complex.exp ((m.1 : ℂ) * φ * Complex.I))
  let g : {m : ℤ // m ≠ 0} → ℂ := fun m ↦ ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
    ((I : ℂ) / (m.1.natAbs : ℂ) * (((ρ / criticalRadius rcyl rfil : ℝ) : ℂ) ^ m.1.natAbs) *
      Complex.exp ((m.1 : ℂ) * φ * Complex.I))
  have hg_sum : ∑' m : {m : ℤ // m ≠ 0}, g m =
      (intExactScatteredPotential μ₀ I rcyl rfil 0 (polarToComplex ρ φ) : ℂ) := by
    have h := (hasSum_radialLog_complex hρ0 (lt_of_le_of_lt hρ hcri_gt) hcri_pos φ).mul_left
      ((μ₀ * I / (2 * Real.pi) : ℝ) : ℂ)
    have hval : ((μ₀ * I / (2 * Real.pi) : ℝ) : ℂ) *
        ((Real.log (criticalRadius rcyl rfil / criticalRadius rcyl rfil) -
          Real.log (Real.sqrt (ρ ^ 2 + criticalRadius rcyl rfil ^ 2 -
            2 * ρ * criticalRadius rcyl rfil * Real.cos φ) / criticalRadius rcyl rfil) : ℝ) : ℂ) =
        (intExactScatteredPotential μ₀ I rcyl rfil 0 (polarToComplex ρ φ) : ℂ) := by
      rw [intExactScatteredPotential_polar hrfil h1 hρ0 hρ, div_self hcri_pos.ne', Real.log_one]
      push_cast; ring
    rw [hval] at h; exact (h.congr_fun fun m ↦ by dsimp only [g]; push_cast; ring).tsum_eq
  have hnorm_le : ∀ (N : ℕ) (m : {m : ℤ // m ≠ 0}),
      ‖f N m‖ ≤ |μ₀ / (4 * Real.pi)| * (2 * |I| / (1 - rfil / rcyl)) * R ^ m.1.natAbs := by
    intro N m; dsimp only [f]; have hk_pos : 1 ≤ m.1.natAbs := Int.natAbs_pos.mpr m.2
    have hnorm_exp : ‖Complex.exp ((m.1 : ℂ) * φ * Complex.I)‖ = 1 := by
      rw [show (m.1 : ℂ) * φ * Complex.I = (((m.1 : ℝ) * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, intCurrentDFT_intCast_eq_natAbs,
      div_eq_mul_inv _ (m.1.natAbs : ℂ), norm_mul, norm_mul, norm_mul, norm_mul, norm_inv,
      hnorm_exp, mul_one]
    simp only [Complex.norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hρ0 hraux.le)]
    have hinv_k : ((m.1.natAbs : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk_pos)
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hinv_k (abs_nonneg (μ₀ / (4 * Real.pi))))
      (intCurrentDFT_nat_mul_pow_le (I := I) hrfil h1 h2 hρ0 N m.1.natAbs hk_pos)
      (by positivity) (by positivity)
    linarith [show |μ₀ / (4 * Real.pi)| * 1 *
        ((2 * |I| / (1 - rfil / rcyl)) * R ^ m.1.natAbs) =
      |μ₀ / (4 * Real.pi)| * (2 * |I| / (1 - rfil / rcyl)) * R ^ m.1.natAbs by ring]
  have hpt : ∀ m : {m : ℤ // m ≠ 0}, Tendsto (fun N : ℕ ↦ f N m) atTop (𝓝 (g m)) := fun m ↦ by
    dsimp only [f, g]; have hk_pos : 1 ≤ m.1.natAbs := Int.natAbs_pos.mpr m.2
    have hlim := ((((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_intCurrentDFT_nat_mul_pow I hrfil h1 h2 ρ hk_pos)).div_const
      (m.1.natAbs : ℂ)).mul_const (Complex.exp ((m.1 : ℂ) * φ * Complex.I))).const_mul
        ((μ₀ / (4 * Real.pi) : ℝ) : ℂ)
    simp only [Function.comp_apply] at hlim
    refine (hlim.congr' (Eventually.of_forall fun N ↦ ?_)).trans (le_of_eq (by
      congr 1; push_cast; simp only [div_eq_mul_inv]; ring))
    rw [intCurrentDFT_intCast_eq_natAbs]; push_cast; simp only [div_eq_mul_inv]; ring
  have htsum := tendsto_tsum_of_dominated_convergence
    ((summable_bilateral_pow_natAbs hR0 hR1).mul_left
      (|μ₀ / (4 * Real.pi)| * (2 * |I| / (1 - rfil / rcyl)))) hpt (Eventually.of_forall hnorm_le)
  rw [hg_sum] at htsum; exact (Complex.continuous_re.tendsto _).comp htsum

private lemma intMASPotential_eq_bilateral_sub {N : ℕ} [NeZero N]
    {μ₀ I rfil rcyl raux dref : ℝ} (h2 : rcyl < raux) (hdref : 0 < dref)
    {z : ℂ} (hz : ‖z‖ ≤ rcyl) :
    intTradMASPotential N μ₀ raux dref (intCurrent N I raux rcyl rfil) z =
      (∑' m : {m : ℤ // m ≠ 0},
        ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
          (((N : ℂ) * (intCurrentDFT N I raux rcyl rfil (m.1 : ZMod N) : ℂ)) /
            (m.1.natAbs : ℂ) * (((‖z‖ / raux : ℝ) : ℂ) ^ m.1.natAbs) *
            Complex.exp ((m.1 : ℂ) * (Complex.arg z : ℂ) * Complex.I))).re -
      (μ₀ / (2 * Real.pi)) * ((N : ℝ) * intCurrentDFT N I raux rcyl rfil 0) *
        Real.log (raux / dref) := by
  have hre := congrArg Complex.re ((hasSum_intMASPotential_bilateral (N := N) (μ₀ := μ₀) (I := I)
    (norm_nonneg z) hz h2 hdref rfil (Complex.arg z)).tsum_eq)
  rw [polarToComplex_norm_arg, Complex.ofReal_re] at hre; linarith

/-- Continuous surface current density `K_z(φ)` on `ρ = raux` (lines 348, 465, 638). -/
noncomputable def surfaceCurrentDensity (I raux t φ : ℝ) : ℝ :=
  (I / (Real.pi * raux)) * (-t ^ 2 + t * Real.cos φ) / (t ^ 2 - 2 * t * Real.cos φ + 1)

/-- Definitional expansion of `Papers.arxiv_2404_07914.surfaceCurrentDensity`. -/
theorem surfaceCurrentDensity_def (I raux t φ : ℝ) :
    surfaceCurrentDensity I raux t φ =
      (I / (Real.pi * raux)) * (-t ^ 2 + t * Real.cos φ) / (t ^ 2 - 2 * t * Real.cos φ + 1) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.surfaceCurrentDensity`. -/
@[simp, grind =]
theorem surfaceCurrentDensity_apply (I raux t φ : ℝ) :
    surfaceCurrentDensity I raux t φ =
      (I / (Real.pi * raux)) * (-t ^ 2 + t * Real.cos φ) / (t ^ 2 - 2 * t * Real.cos φ + 1) := rfl

/-- Case 1 surface current density convergence for exterior bounded-FS MAS (Section 4.2). -/
theorem tendsto_extBoundedSurfaceCurrentDensity_physical (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil)
    (hphys : criticalRadius rcyl rfil < raux) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ ℓ : Fin (2 * K + 1),
      |extBoundedCurrent (2 * K + 1) I raux rcyl rfil ℓ /
          (2 * Real.pi * raux / ((2 * K + 1 : ℕ) : ℝ)) -
        surfaceCurrentDensity I raux (criticalRadius rcyl rfil / raux)
          (masAngle (2 * K + 1) ℓ)| < ε := by
  have hlen : 0 < 2 * Real.pi * raux := by positivity
  intro ε hε; obtain ⟨K₀, hK₀⟩ := tendsto_extBoundedCurrent_physical I hraux h1 h2 hphys
    (ε * (2 * Real.pi * raux)) (mul_pos hε hlen)
  refine ⟨K₀, fun K hK ℓ ↦ ?_⟩
  have hN : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : extBoundedCurrent (2 * K + 1) I raux rcyl rfil ℓ /
        (2 * Real.pi * raux / ((2 * K + 1 : ℕ) : ℝ)) -
      surfaceCurrentDensity I raux (criticalRadius rcyl rfil / raux) (masAngle (2 * K + 1) ℓ) =
      (((2 * K + 1 : ℕ) : ℝ) * extBoundedCurrent (2 * K + 1) I raux rcyl rfil ℓ -
        2 * I * (-(criticalRadius rcyl rfil / raux) ^ 2 +
            (criticalRadius rcyl rfil / raux) * Real.cos (masAngle (2 * K + 1) ℓ)) /
          ((criticalRadius rcyl rfil / raux) ^ 2 -
            2 * (criticalRadius rcyl rfil / raux) * Real.cos (masAngle (2 * K + 1) ℓ) + 1)) /
        (2 * Real.pi * raux) := by rw [surfaceCurrentDensity_apply]; field_simp [hN, hlen.ne']
  rw [hdiv, abs_div, abs_of_pos hlen, div_lt_iff₀ hlen]; exact hK₀ K hK ℓ

private lemma tendsto_odd_pow_nhds_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun K : ℕ ↦ r ^ (2 * K + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_nonneg hr0]; exact hr1)).comp
    (tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun K hK ↦ by omega⟩)

/-- Case 1 surface current density convergence for exterior traditional-FS MAS (Section 5). -/
theorem tendsto_extTradSurfaceCurrentDensity_physical (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil)
    (hphys : criticalRadius rcyl rfil < raux) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ ℓ : Fin (2 * K + 1),
      |extTradCurrent (2 * K + 1) I raux rcyl rfil ℓ /
          (2 * Real.pi * raux / ((2 * K + 1 : ℕ) : ℝ)) -
        surfaceCurrentDensity I raux (criticalRadius rcyl rfil / raux)
          (masAngle (2 * K + 1) ℓ)| < ε := by
  have hrcyl : 0 < rcyl := lt_trans hraux h1; have hrfil : 0 < rfil := lt_trans hrcyl h2
  have hlen : 0 < 2 * Real.pi * raux := by positivity
  have ha0 : 0 < rcyl / rfil := div_pos hrcyl hrfil
  have ha1 : rcyl / rfil < 1 := (div_lt_one hrfil).mpr h2
  have hb0 : 0 < raux / rcyl := div_pos hraux hrcyl
  have hb1 : raux / rcyl < 1 := (div_lt_one hrcyl).mpr h1
  have ht0 : 0 < criticalRadius rcyl rfil / raux :=
    div_pos (criticalRadius_pos hrcyl hrfil) hraux
  have ht1 : criticalRadius rcyl rfil / raux < 1 := (div_lt_one hraux).mpr hphys
  have hshift_lim : Tendsto (fun K : ℕ ↦
      |((2 * K + 1 : ℕ) : ℝ) * (extTradCurrentDFT (2 * K + 1) I raux rcyl rfil 0 -
        extBoundedCurrentDFT (2 * K + 1) I raux rcyl rfil 0)| / (2 * Real.pi * raux))
      atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦ |((2 * K + 1 : ℕ) : ℝ) *
          (extTradCurrentDFT (2 * K + 1) I raux rcyl rfil 0 -
            extBoundedCurrentDFT (2 * K + 1) I raux rcyl rfil 0)| / (2 * Real.pi * raux)) =
        fun K : ℕ ↦ |I| * (criticalRadius rcyl rfil / raux) ^ (2 * K + 1) *
          ((1 - (raux / rcyl) ^ (2 * K + 1)) ^ 2 / (1 - (rcyl / rfil) ^ (2 * K + 1))) /
          (2 * Real.pi * raux) := by
      funext K; have hN : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1a : 0 < 1 - (rcyl / rfil) ^ (2 * K + 1) :=
        sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
      have hbN : (raux / rcyl) ^ (2 * K + 1) ≠ 0 := (pow_pos hb0 _).ne'
      rw [extTradCurrentDFT_zero, extBoundedCurrentDFT_zero]
      have ht_pow : (criticalRadius rcyl rfil / raux) ^ (2 * K + 1) =
          (rcyl / rfil) ^ (2 * K + 1) / (raux / rcyl) ^ (2 * K + 1) := by
        rw [← div_pow, criticalRadius_def]; congr 1; field_simp [hrcyl.ne', hraux.ne', hrfil.ne']
      have halg : ((2 * K + 1 : ℕ) : ℝ) *
          ((I / ((2 * K + 1 : ℕ) : ℝ)) * ((rcyl / rfil) ^ (2 * K + 1) *
              (1 - (raux / rcyl) ^ (2 * K + 1))) / (1 - (rcyl / rfil) ^ (2 * K + 1)) -
            (I / ((2 * K + 1 : ℕ) : ℝ)) * ((rcyl / rfil) ^ (2 * K + 1) *
              (1 - (raux / rcyl) ^ (2 * K + 1))) /
              ((raux / rcyl) ^ (2 * K + 1) * (1 - (rcyl / rfil) ^ (2 * K + 1)))) =
          -I * ((criticalRadius rcyl rfil / raux) ^ (2 * K + 1) *
            ((1 - (raux / rcyl) ^ (2 * K + 1)) ^ 2 / (1 - (rcyl / rfil) ^ (2 * K + 1)))) := by
        rw [ht_pow]; field_simp [hN, h1a.ne', hbN]; ring
      rw [halg, abs_mul, abs_neg,
        abs_of_nonneg (mul_nonneg (pow_nonneg ht0.le _) (div_nonneg (sq_nonneg _) h1a.le))]; ring
    rw [heq]
    have ht_lim : Tendsto (fun K : ℕ ↦ (criticalRadius rcyl rfil / raux) ^ (2 * K + 1))
        atTop (𝓝 0) := tendsto_odd_pow_nhds_zero ht0.le ht1
    have hb_lim : Tendsto (fun K : ℕ ↦ 1 - (raux / rcyl) ^ (2 * K + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_odd_pow_nhds_zero hb0.le hb1)
    have ha_lim : Tendsto (fun K : ℕ ↦ 1 - (rcyl / rfil) ^ (2 * K + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_odd_pow_nhds_zero ha0.le ha1)
    simpa using (((ht_lim.const_mul |I|).mul ((hb_lim.pow 2).div ha_lim (by norm_num))).div_const
      (2 * Real.pi * raux))
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := tendsto_extBoundedSurfaceCurrentDensity_physical I hraux h1 h2 hphys
    (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hshift_lim.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max K₁ K₂, fun K hK ℓ ↦ ?_⟩
  have h1' := hK₁ K ((le_max_left K₁ K₂).trans hK) ℓ
  have h2' := hK₂ K ((le_max_right K₁ K₂).trans hK)
  have hsplit : extTradCurrent (2 * K + 1) I raux rcyl rfil ℓ /
        (2 * Real.pi * raux / ((2 * K + 1 : ℕ) : ℝ)) -
      surfaceCurrentDensity I raux (criticalRadius rcyl rfil / raux) (masAngle (2 * K + 1) ℓ) =
      (extBoundedCurrent (2 * K + 1) I raux rcyl rfil ℓ /
          (2 * Real.pi * raux / ((2 * K + 1 : ℕ) : ℝ)) -
        surfaceCurrentDensity I raux (criticalRadius rcyl rfil / raux) (masAngle (2 * K + 1) ℓ)) +
        (((2 * K + 1 : ℕ) : ℝ) * (extTradCurrentDFT (2 * K + 1) I raux rcyl rfil 0 -
          extBoundedCurrentDFT (2 * K + 1) I raux rcyl rfil 0)) / (2 * Real.pi * raux) := by
    rw [extTradCurrent_eq_extBoundedCurrent_add]
    have hN : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN, hlen.ne']; ring
  rw [hsplit]
  have htri := abs_add_le
    (extBoundedCurrent (2 * K + 1) I raux rcyl rfil ℓ /
        (2 * Real.pi * raux / ((2 * K + 1 : ℕ) : ℝ)) -
      surfaceCurrentDensity I raux (criticalRadius rcyl rfil / raux) (masAngle (2 * K + 1) ℓ))
    ((((2 * K + 1 : ℕ) : ℝ) * (extTradCurrentDFT (2 * K + 1) I raux rcyl rfil 0 -
      extBoundedCurrentDFT (2 * K + 1) I raux rcyl rfil 0)) / (2 * Real.pi * raux))
  rw [abs_div, abs_of_pos hlen] at htri; linarith

/-- Case 1 surface current density convergence for the interior cavity (Section 7.3, line 638). -/
theorem tendsto_intSurfaceCurrentDensity_physical (I : ℝ) {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux)
    (hphys : raux < criticalRadius rcyl rfil) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ ℓ : Fin (2 * K + 1),
      |intCurrent (2 * K + 1) I raux rcyl rfil ℓ /
          (2 * Real.pi * raux / ((2 * K + 1 : ℕ) : ℝ)) -
        surfaceCurrentDensity I raux (raux / criticalRadius rcyl rfil)
          (masAngle (2 * K + 1) ℓ)| < ε := by
  obtain ⟨hrcyl, hraux, hinv_pos, hinv1, hinv2, hinv_ratio⟩ := kelvinInvParams hrfil h1 h2
  have hphys_inv : criticalRadius rcyl (rcyl ^ 2 / rfil) < rcyl ^ 2 / raux := by
    rw [← div_lt_one hinv_pos, hinv_ratio]
    exact (div_lt_one (criticalRadius_pos hrcyl hrfil)).mpr hphys
  have hsq_pos : 0 < (rcyl / raux) ^ 2 := sq_pos_of_pos (div_pos hrcyl hraux)
  intro ε hε; obtain ⟨K₀, hK₀⟩ := tendsto_extBoundedSurfaceCurrentDensity_physical I hinv_pos
    hinv1 hinv2 hphys_inv (ε / (rcyl / raux) ^ 2) (div_pos hε hsq_pos)
  refine ⟨K₀, fun K hK ℓ ↦ ?_⟩; have hstep := hK₀ K hK ℓ
  rw [← intCurrent_eq_extBoundedCurrent_inv (2 * K + 1) I hraux.ne' hrcyl.ne' hrfil.ne' ℓ,
    hinv_ratio] at hstep
  have hscale : intCurrent (2 * K + 1) I raux rcyl rfil ℓ /
        (2 * Real.pi * raux / ((2 * K + 1 : ℕ) : ℝ)) -
      surfaceCurrentDensity I raux (raux / criticalRadius rcyl rfil) (masAngle (2 * K + 1) ℓ) =
      (rcyl / raux) ^ 2 * (intCurrent (2 * K + 1) I raux rcyl rfil ℓ /
          (2 * Real.pi * (rcyl ^ 2 / raux) / ((2 * K + 1 : ℕ) : ℝ)) -
        surfaceCurrentDensity I (rcyl ^ 2 / raux) (raux / criticalRadius rcyl rfil)
          (masAngle (2 * K + 1) ℓ)) := by
    rw [surfaceCurrentDensity_apply, surfaceCurrentDensity_apply]
    have hN : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN, hrcyl.ne', hraux.ne', Real.pi_ne_zero]
  rw [hscale, abs_mul, abs_of_pos hsq_pos, ← lt_div_iff₀' hsq_pos]; exact hstep

/-- Case 1 potential convergence (`raux < rcri`, Section 7.3 line 638) for `‖z‖ ≤ rcyl`. -/
theorem tendsto_intMASPotential_physical (μ₀ I : ℝ) {rfil rcyl raux dref : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux)
    (hphys : raux < criticalRadius rcyl rfil) (hdref : 0 < dref) {z : ℂ} (hz : ‖z‖ ≤ rcyl) :
    Tendsto (fun N : ℕ ↦
        intTradMASPotential (N + 1) μ₀ raux dref (intCurrent (N + 1) I raux rcyl rfil) z)
      atTop (𝓝 (intExactScatteredPotential μ₀ I rcyl rfil 0 z)) := by
  have hrcyl : 0 < rcyl := lt_trans hrfil h1; have hraux : 0 < raux := lt_trans hrcyl h2
  have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
  have ht0 : 0 < raux / criticalRadius rcyl rfil := div_pos hraux hcri_pos
  have ht1 : raux / criticalRadius rcyl rfil < 1 := (div_lt_one hcri_pos).mpr hphys
  have hzero_lim : Tendsto (fun N : ℕ ↦ (μ₀ / (2 * Real.pi)) * (((N + 1 : ℕ) : ℝ) *
      intCurrentDFT (N + 1) I raux rcyl rfil 0) * Real.log (raux / dref)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by rw [abs_of_pos ht0]; exact ht1)).comp (tendsto_add_atTop_nat 1)
    have hprod : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) *
        intCurrentDFT (N + 1) I raux rcyl rfil 0) atTop (𝓝 0) := by
      have hm := (tendsto_intCurrentDFT_zero I hrfil h1 h2).mul hpow
      refine (by simpa using hm : Tendsto (fun N ↦ (((N + 1 : ℕ) : ℝ) *
          intCurrentDFT (N + 1) I raux rcyl rfil 0 / (raux / criticalRadius rcyl rfil) ^ (N + 1)) *
          (raux / criticalRadius rcyl rfil) ^ (N + 1)) atTop (𝓝 0)).congr'
        (Eventually.of_forall fun N ↦ div_mul_cancel₀ _ (pow_ne_zero _ ht0.ne'))
    simpa using (hprod.const_mul (μ₀ / (2 * Real.pi))).mul_const (Real.log (raux / dref))
  have hser_lim := tendsto_intMASPotential_nonZeroSeries μ₀ I hrfil h1 h2 (norm_nonneg z) hz
    (Complex.arg z)
  rw [polarToComplex_norm_arg] at hser_lim; simp_rw [intMASPotential_eq_bilateral_sub h2 hdref hz]
  simpa using hser_lim.sub hzero_lim

private lemma kelvinInvUnphys {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux)
    (hunphys : criticalRadius rcyl rfil < raux) :
    0 < rcyl ∧ 0 < raux ∧ 0 < rcyl ^ 2 / raux ∧ rcyl ^ 2 / raux < rcyl ∧
      rcyl < rcyl ^ 2 / rfil ∧ rcyl ^ 2 / raux < criticalRadius rcyl (rcyl ^ 2 / rfil) ∧
      criticalRadius rcyl (rcyl ^ 2 / rfil) / (rcyl ^ 2 / raux) =
        raux / criticalRadius rcyl rfil := by
  obtain ⟨hrcyl, hraux, hinv_pos, hinv1, hinv2, hinv_ratio⟩ := kelvinInvParams hrfil h1 h2
  refine ⟨hrcyl, hraux, hinv_pos, hinv1, hinv2, ?_, hinv_ratio⟩
  rw [← one_lt_div hinv_pos, hinv_ratio]
  exact (one_lt_div (criticalRadius_pos hrcyl hrfil)).mpr hunphys

/-- Case 2 dominant mean (`rcri < raux`, Section 7.3 line 642). -/
theorem tendsto_intCurrent_unphysical_mean (I : ℝ) {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux)
    (hunphys : criticalRadius rcyl rfil < raux) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ ℓ : Fin (2 * K + 1),
      |((2 * K + 1 : ℕ) : ℝ) * intCurrent (2 * K + 1) I raux rcyl rfil ℓ /
          (raux / criticalRadius rcyl rfil) ^ (2 * K + 1) - I| < ε := by
  obtain ⟨hrcyl, hraux, hinv_pos, hinv1, hinv2, hunphys_inv, hinv_ratio⟩ :=
    kelvinInvUnphys hrfil h1 h2 hunphys
  intro ε hε; obtain ⟨K₀, hK₀⟩ := tendsto_extBoundedCurrent_unphysical_mean I hinv_pos hinv1
    hinv2 hunphys_inv ε hε
  refine ⟨K₀, fun K hK ℓ ↦ ?_⟩; have h := hK₀ K hK ℓ
  rwa [← intCurrent_eq_extBoundedCurrent_inv (2 * K + 1) I hraux.ne' hrcyl.ne' hrfil.ne' ℓ,
    hinv_ratio] at h

/-- Case 2 exponential oscillatory lower bound (`rcri < raux`, Section 7.3 line 642). -/
theorem intCurrent_unphysical_oscillation_lower (I : ℝ) {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux)
    (hunphys : criticalRadius rcyl rfil < raux) {K : ℕ} (hK : 1 ≤ K) :
    |I| * (raux / criticalRadius rcyl rfil) ^ K ≤
      ((2 * K + 1 : ℕ) : ℝ) * |intCurrent (2 * K + 1) I raux rcyl rfil 0 -
        intCurrentDFT (2 * K + 1) I raux rcyl rfil 0| := by
  obtain ⟨hrcyl, hraux, hinv_pos, hinv1, hinv2, hunphys_inv, hinv_ratio⟩ :=
    kelvinInvUnphys hrfil h1 h2 hunphys
  have h := extBoundedCurrent_unphysical_oscillation_lower I hinv_pos hinv1 hinv2 hunphys_inv hK
  rwa [← intCurrent_eq_extBoundedCurrent_inv (2 * K + 1) I hraux.ne' hrcyl.ne' hrfil.ne' 0,
    ← intCurrentDFT_eq_extBoundedCurrentDFT_inv (2 * K + 1) I hraux.ne' hrcyl.ne' hrfil.ne' 0,
    hinv_ratio] at h

/-- Case 2 potential divergence (`rcri < raux` and `raux ≠ dref`, Section 7.3 lines 642–646). -/
theorem tendsto_abs_intMASPotential_unphysical_atTop {μ₀ I rfil rcyl raux dref : ℝ}
    (hμ : μ₀ ≠ 0) (hI : I ≠ 0) (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux)
    (hunphys : criticalRadius rcyl rfil < raux) (hdref : 0 < dref) (hdref_ne : raux ≠ dref)
    {z : ℂ} (hz : ‖z‖ ≤ rcyl) :
    Tendsto (fun N : ℕ ↦ |intTradMASPotential (N + 1) μ₀ raux dref
        (intCurrent (N + 1) I raux rcyl rfil) z|) atTop atTop := by
  have hrcyl : 0 < rcyl := lt_trans hrfil h1; have hraux : 0 < raux := lt_trans hrcyl h2
  set t : ℝ := raux / criticalRadius rcyl rfil
  have ht_gt : 1 < t := (one_lt_div (criticalRadius_pos hrcyl hrfil)).mpr hunphys
  have ht0 : 0 < t := zero_lt_one.trans ht_gt
  have hlog_ne : Real.log (raux / dref) ≠ 0 := fun h0 ↦
    hdref_ne ((div_eq_one_iff_eq hdref.ne').mp ((Real.log_eq_zero.mp h0).resolve_left
      (div_pos hraux hdref).ne' |>.resolve_right (by linarith [div_pos hraux hdref])))
  have hc_ne : (μ₀ / (2 * Real.pi)) * I * Real.log (raux / dref) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hμ (mul_ne_zero two_ne_zero Real.pi_ne_zero)) hI) hlog_ne
  let Z : ℕ → ℝ := fun N ↦ (μ₀ / (2 * Real.pi)) * (((N + 1 : ℕ) : ℝ) *
    intCurrentDFT (N + 1) I raux rcyl rfil 0) * Real.log (raux / dref)
  let S : ℕ → ℝ := fun N ↦ (∑' m : {m : ℤ // m ≠ 0}, ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
    ((((N + 1 : ℕ) : ℂ) * (intCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ)) /
      (m.1.natAbs : ℂ) * (((‖z‖ / raux : ℝ) : ℂ) ^ m.1.natAbs) *
      Complex.exp ((m.1 : ℂ) * (Complex.arg z : ℂ) * Complex.I))).re
  have hfirst_top : Tendsto (fun N : ℕ ↦ |Z N|) atTop atTop := by
    have hmul_top := ((((tendsto_intCurrentDFT_zero I hrfil h1 h2).const_mul
      (μ₀ / (2 * Real.pi))).mul_const (Real.log (raux / dref))).abs).pos_mul_atTop
      (abs_pos.mpr hc_ne)
      ((tendsto_pow_atTop_atTop_of_one_lt ht_gt).comp (tendsto_add_atTop_nat 1))
    refine hmul_top.congr' (Eventually.of_forall fun N ↦ ?_); dsimp only [Z, Function.comp_apply]
    have habs_t : t ^ (N + 1) = |t ^ (N + 1)| := (abs_of_pos (pow_pos ht0 (N + 1))).symm
    conv_lhs => rhs; rw [habs_t]
    rw [← abs_mul]; congr 1; dsimp only [t]; field_simp [(pow_pos ht0 (N + 1)).ne']
  have hser_lim := tendsto_intMASPotential_nonZeroSeries μ₀ I hrfil h1 h2 (norm_nonneg z) hz
    (Complex.arg z)
  rw [polarToComplex_norm_arg] at hser_lim
  let L : ℝ := intExactScatteredPotential μ₀ I rcyl rfil 0 z
  have hM : ∀ᶠ N : ℕ in atTop, |S N| ≤ |L| + 1 :=
    (hser_lim.eventually (Metric.ball_mem_nhds L zero_lt_one)).mono fun N hN ↦ by
      rw [Real.dist_eq, abs_sub_lt_iff] at hN
      exact abs_le.mpr ⟨by linarith [neg_abs_le L], by linarith [le_abs_self L]⟩
  rw [tendsto_atTop] at hfirst_top ⊢; intro B
  filter_upwards [hfirst_top (B + (|L| + 1)), hM] with N hN1 hNM
  rw [intMASPotential_eq_bilateral_sub h2 hdref hz]
  have htri := abs_sub_abs_le_abs_sub (Z N) (S N); rw [abs_sub_comm] at htri; linarith

/-- Case 2 exceptional choice `raux = dref` (Section 7.3, line 647). -/
theorem tendsto_intMASPotential_unphysical_exceptional_dref (μ₀ I : ℝ) {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux) {z : ℂ} (hz : ‖z‖ ≤ rcyl) :
    Tendsto (fun N : ℕ ↦ intTradMASPotential (N + 1) μ₀ raux raux
        (intCurrent (N + 1) I raux rcyl rfil) z)
      atTop (𝓝 (intExactScatteredPotential μ₀ I rcyl rfil 0 z)) := by
  have hraux : 0 < raux := lt_trans (lt_trans hrfil h1) h2
  have hser := tendsto_intMASPotential_nonZeroSeries μ₀ I hrfil h1 h2 (norm_nonneg z) hz
    (Complex.arg z)
  rw [polarToComplex_norm_arg] at hser
  simp_rw [intMASPotential_eq_bilateral_sub h2 hraux hz, div_self hraux.ne', Real.log_one,
    mul_zero, sub_zero]
  exact hser

private lemma fderiv_planarNewtonianKernel_sub_eq_reCLM {a z : ℂ} (hza : z ≠ a) :
    fderiv ℝ (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - a)) z =
      Complex.reCLM.comp ((((2 * Real.pi : ℝ) : ℂ)⁻¹ * (a - z)⁻¹) •
        ContinuousLinearMap.id ℝ ℂ) := by
  rw [(TauCeti.hasFDerivAt_planarNewtonianKernel_sub hza).fderiv]; ext v
  have hnsq : Complex.normSq (a - z) = ‖z - a‖ ^ 2 := by
    rw [norm_sub_rev, Complex.normSq_eq_norm_sq]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, ContinuousLinearMap.id_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im, Complex.sub_re,
    Complex.sub_im, Complex.inner, Complex.conj_re, Complex.conj_im, hnsq, Complex.normSq_apply,
    ← sq]
  field_simp [Real.pi_ne_zero]; ring

private lemma hasSum_mul_inv_sub_of_norm_lt {c w a z : ℂ} (ha : a ≠ 0) (hz : ‖z‖ < ‖a‖) :
    HasSum (fun k : ℕ ↦ c * (w / a) * (z / a) ^ k) (c * (w * (a - z)⁻¹)) := by
  have hzn : ‖z / a‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr ha)]; exact hz
  have hgeo := (hasSum_geometric_of_norm_lt_one hzn).mul_left (c * (w / a))
  have hlim : c * (w / a) * (1 - z / a)⁻¹ = c * (w * (a - z)⁻¹) := by
    have hs1 : 1 - z / a ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero] at h0; rw [← h0, norm_one] at hzn; exact lt_irrefl 1 hzn
    have hs2 : a - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by subst h0; exact lt_irrefl _ hz
    field_simp [ha, hs1, hs2]
  rw [hlim] at hgeo; exact hgeo.congr_fun fun k ↦ by rw [mul_assoc]

private lemma fderiv_intTradMASPotential_eq_reCLM {N : ℕ} {μ₀ raux dref : ℝ}
    (hraux : 0 < raux) (Ivec : Fin N → ℝ) {z : ℂ} (hz : ‖z‖ < raux) :
    fderiv ℝ (intTradMASPotential N μ₀ raux dref Ivec) z =
      Complex.reCLM.comp ((((μ₀ / (2 * Real.pi) : ℝ) : ℂ) * ∑ ℓ : Fin N,
        (Ivec ℓ : ℂ) * (polarToComplex raux (masAngle N ℓ) - z)⁻¹) •
        ContinuousLinearMap.id ℝ ℂ) := by
  have hzne := fun ℓ ↦ ne_polarToComplex_of_norm_lt hraux.le hz (masAngle N ℓ)
  have hhas : HasFDerivAt (intTradMASPotential N μ₀ raux dref Ivec)
      (μ₀ • ∑ ℓ : Fin N, Ivec ℓ • fderiv ℝ (fun w : ℂ ↦
        TauCeti.planarNewtonianKernel (w - polarToComplex raux (masAngle N ℓ))) z) z :=
    HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun ℓ _ ↦ HasFDerivAt.const_mul
      ((TauCeti.hasFDerivAt_planarNewtonianKernel_sub
        (hzne ℓ)).differentiableAt.hasFDerivAt.add_const _) _) _
  rw [hhas.fderiv]; ext v
  simp only [fderiv_planarNewtonianKernel_sub_eq_reCLM (hzne _), smul_apply, sum_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, ContinuousLinearMap.id_apply]
  have hre : μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (polarToComplex raux (masAngle N ℓ) - z)⁻¹ * v).re =
      (∑ ℓ : Fin N, (μ₀ : ℂ) * (Ivec ℓ : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (polarToComplex raux (masAngle N ℓ) - z)⁻¹ * v)).re := by
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]
  rw [hre]; congr 1; rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [Complex.ofReal_div, div_eq_mul_inv]; ring

/-- Convergence of the Fréchet derivative / magnetic field (Section 7.3, line 649) for ALL
`0 < rfil < rcyl < raux` and `‖z‖ ≤ rcyl`. -/
theorem tendsto_fderiv_intMASPotential (μ₀ I : ℝ) {rfil rcyl raux : ℝ}
    (hrfil : 0 < rfil) (h1 : rfil < rcyl) (h2 : rcyl < raux) (dref : ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ rcyl) :
    Tendsto (fun N : ℕ ↦ fderiv ℝ (intTradMASPotential (N + 1) μ₀ raux dref
        (intCurrent (N + 1) I raux rcyl rfil)) z)
      atTop (𝓝 (fderiv ℝ (intExactScatteredPotential μ₀ I rcyl rfil 0) z)) := by
  have hrcyl : 0 < rcyl := lt_trans hrfil h1; have hraux : 0 < raux := lt_trans hrcyl h2
  have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
  have hcri_gt : rcyl < criticalRadius rcyl rfil := criticalRadius_gt_of_lt hrfil h1
  let D_N : ℕ → ℂ := fun N ↦ ((μ₀ / (2 * Real.pi) : ℝ) : ℂ) * ∑ ℓ : Fin (N + 1),
    (intCurrent (N + 1) I raux rcyl rfil ℓ : ℂ) * (polarToComplex raux (masAngle (N + 1) ℓ) - z)⁻¹
  let D : ℂ := ((μ₀ / (2 * Real.pi) : ℝ) : ℂ) * (I : ℂ) * ((criticalRadius rcyl rfil : ℂ) - z)⁻¹
  have hfderiv_ex : fderiv ℝ (intExactScatteredPotential μ₀ I rcyl rfil 0) z =
      Complex.reCLM.comp (D • ContinuousLinearMap.id ℝ ℂ) := by
    have hzcri : z ≠ (criticalRadius rcyl rfil : ℂ) := fun heq ↦ by
      have hn := congrArg norm heq
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcri_pos] at hn; linarith
    rw [(hasFDerivAt_intExactScatteredPotential (μ₀ := μ₀) (I := I) (A₀ := 0) hzcri).fderiv]; ext v
    have hnsq : Complex.normSq ((criticalRadius rcyl rfil : ℂ) - z) =
        ‖z - (criticalRadius rcyl rfil : ℂ)‖ ^ 2 := by rw [norm_sub_rev, Complex.normSq_eq_norm_sq]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, ContinuousLinearMap.id_apply, D, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im, Complex.sub_re,
      Complex.sub_im, Complex.inner, Complex.conj_re, Complex.conj_im, hnsq, ← sq]
    field_simp [Real.pi_ne_zero]; ring
  let term_N : ℕ → ℕ → ℂ := fun N k ↦ ((μ₀ / (2 * Real.pi) : ℝ) : ℂ) *
    ((((N + 1 : ℕ) : ℂ) *
      (intCurrentDFT (N + 1) I raux rcyl rfil ((k + 1 : ℕ) : ZMod (N + 1)) : ℂ)) /
      (raux : ℂ)) * (z / (raux : ℂ)) ^ k
  let term_ex : ℕ → ℂ := fun k ↦ ((μ₀ / (2 * Real.pi) : ℝ) : ℂ) *
    ((I : ℂ) / (criticalRadius rcyl rfil : ℂ)) * (z / (criticalRadius rcyl rfil : ℂ)) ^ k
  have hDN_sum : ∀ N : ℕ, ∑' k : ℕ, term_N N k = D_N N := fun N ↦ by
    have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Fin (N + 1))),
        HasSum (fun k : ℕ ↦ ((μ₀ / (2 * Real.pi) : ℝ) : ℂ) *
            (((intCurrent (N + 1) I raux rcyl rfil ℓ : ℂ) *
                Complex.exp (-(((k + 1 : ℕ) : ℂ) * (masAngle (N + 1) ℓ : ℂ) * Complex.I))) /
              (raux : ℂ)) * (z / (raux : ℂ)) ^ k)
          (((μ₀ / (2 * Real.pi) : ℝ) : ℂ) * ((intCurrent (N + 1) I raux rcyl rfil ℓ : ℂ) *
            (polarToComplex raux (masAngle (N + 1) ℓ) - z)⁻¹)) := fun ℓ _ ↦ by
      have hg := hasSum_mul_inv_sub_of_norm_lt (c := ((μ₀ / (2 * Real.pi) : ℝ) : ℂ))
        (w := (intCurrent (N + 1) I raux rcyl rfil ℓ : ℂ)) (z := z)
        (polarToComplex_ne_zero hraux.ne' (masAngle (N + 1) ℓ))
        (by rw [norm_polarToComplex_of_nonneg hraux.le]; exact lt_of_le_of_lt hz h2)
      refine hg.congr_fun fun k ↦ ?_
      rw [polarToComplex_def, div_pow, div_pow, mul_pow]
      simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
      have hexp : Complex.exp (-(((k + 1 : ℕ) : ℂ) * (masAngle (N + 1) ℓ : ℂ) * Complex.I)) =
          Complex.exp (-(↑(masAngle (N + 1) ℓ) * Complex.I)) *
            Complex.exp (-(↑k * (↑(masAngle (N + 1) ℓ) * Complex.I))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have hsum := hasSum_sum hterm
    have hlim_sum : ∑ ℓ : Fin (N + 1), ((μ₀ / (2 * Real.pi) : ℝ) : ℂ) *
        ((intCurrent (N + 1) I raux rcyl rfil ℓ : ℂ) *
          (polarToComplex raux (masAngle (N + 1) ℓ) - z)⁻¹) = D_N N := by
      dsimp only [D_N]; rw [Finset.mul_sum]
    rw [hlim_sum] at hsum; refine (hsum.congr_fun fun k ↦ ?_).tsum_eq; dsimp only [term_N]
    have hdft := sum_intCurrent_mul_exp_intCast (N + 1) I raux rcyl rfil (k + 1 : ℕ)
    push_cast at hdft ⊢; rw [← hdft]; simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  have hD_sum : ∑' k : ℕ, term_ex k = D := by
    have hg := hasSum_mul_inv_sub_of_norm_lt (c := ((μ₀ / (2 * Real.pi) : ℝ) : ℂ))
      (w := (I : ℂ)) (z := z) (Complex.ofReal_ne_zero.mpr hcri_pos.ne')
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcri_pos]
          exact lt_of_le_of_lt hz hcri_gt)
    have hD_eq : ((μ₀ / (2 * Real.pi) : ℝ) : ℂ) *
        ((I : ℂ) * ((criticalRadius rcyl rfil : ℂ) - z)⁻¹) = D := by dsimp only [D]; ring
    rw [hD_eq] at hg; exact hg.tsum_eq
  set R_c : ℝ := max (rcyl / raux) (rcyl / criticalRadius rcyl rfil)
  have hRc0 : 0 ≤ R_c := le_trans (div_nonneg hrcyl.le hraux.le) (le_max_left _ _)
  have hRc1 : R_c < 1 := max_lt ((div_lt_one hraux).mpr h2) ((div_lt_one hcri_pos).mpr hcri_gt)
  have hnorm_le : ∀ (N k : ℕ), ‖term_N N k‖ ≤
      |μ₀ / (2 * Real.pi)| * ((2 * |I| / (1 - rfil / rcyl)) / rcyl) * R_c ^ k := fun N k ↦ by
    dsimp only [term_N]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, norm_mul, norm_mul, norm_div,
      norm_pow, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hraux]
    have hcoeff := intCurrentDFT_nat_mul_pow_le (I := I) hrfil h1 h2 hrcyl.le N (k + 1) (by omega)
    have hpow_z : (‖z‖ / raux) ^ k ≤ (rcyl / raux) ^ k :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hraux.le)
        (div_le_div_of_nonneg_right hz hraux.le) k
    have hRc_pow : R_c ^ (k + 1) ≤ R_c ^ k := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hRc0 k) hRc1.le
    have h1' := mul_le_mul_of_nonneg_left hpow_z (mul_nonneg (abs_nonneg (μ₀ / (2 * Real.pi)))
      (div_nonneg (abs_nonneg (((N + 1 : ℕ) : ℝ) *
        intCurrentDFT (N + 1) I raux rcyl rfil ((k + 1 : ℕ) : ZMod (N + 1)))) hraux.le))
    have hrew1 : |μ₀ / (2 * Real.pi)| * (|((N + 1 : ℕ) : ℝ) *
          intCurrentDFT (N + 1) I raux rcyl rfil ((k + 1 : ℕ) : ZMod (N + 1))| / raux) *
        (rcyl / raux) ^ k = |μ₀ / (2 * Real.pi)| * ((|((N + 1 : ℕ) : ℝ) *
          intCurrentDFT (N + 1) I raux rcyl rfil ((k + 1 : ℕ) : ZMod (N + 1))| *
        (rcyl / raux) ^ (k + 1)) / rcyl) := by
      rw [pow_succ]; field_simp [hraux.ne', hrcyl.ne']
    have hstep2 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hcoeff hrcyl.le) (abs_nonneg (μ₀ / (2 * Real.pi)))
    have hstep3 := mul_le_mul_of_nonneg_left hRc_pow (mul_nonneg (abs_nonneg (μ₀ / (2 * Real.pi)))
      (div_nonneg (div_nonneg (mul_nonneg zero_le_two (abs_nonneg I))
        (sub_nonneg.mpr ((div_le_one hrcyl).mpr h1.le))) hrcyl.le))
    linarith [show |μ₀ / (2 * Real.pi)| * (((2 * |I| / (1 - rfil / rcyl)) * R_c ^ (k + 1)) / rcyl) =
      |μ₀ / (2 * Real.pi)| * ((2 * |I| / (1 - rfil / rcyl)) / rcyl) * R_c ^ (k + 1) by ring]
  have hpt : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ term_N N k) atTop (𝓝 (term_ex k)) := fun k ↦ by
    dsimp only [term_N, term_ex]
    have hlim := (((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_intCurrentDFT_nat_mul_pow I hrfil h1 h2 1 (by omega : 1 ≤ k + 1))).mul_const
        (z ^ k)).const_mul ((μ₀ / (2 * Real.pi) : ℝ) : ℂ)
    simp only [Function.comp_apply] at hlim
    refine (hlim.congr' (Eventually.of_forall fun N ↦ ?_)).trans (le_of_eq (by
      congr 1; push_cast; simp only [div_eq_mul_inv, one_mul, mul_pow, pow_succ]; ring))
    push_cast; simp only [div_eq_mul_inv, one_mul, mul_pow, pow_succ]; ring
  have hDN_lim : Tendsto D_N atTop (𝓝 D) := by
    have htsum := tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one hRc0 hRc1).mul_left _) hpt (Eventually.of_forall hnorm_le)
    simpa only [hDN_sum, hD_sum] using htsum
  simp_rw [fderiv_intTradMASPotential_eq_reCLM hraux _ (lt_of_le_of_lt hz h2), hfderiv_ex]
  exact ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).continuous.tendsto _).comp
    (hDN_lim.smul_const (ContinuousLinearMap.id ℝ ℂ))

/-- Non-vacuous Figure 2 witness (`rcyl / dref = 5`, `rfil / dref = 4`, `raux / dref = 6.5`,
`rcri = 6.25 < 6.5`, `φ = π / 3`). -/
theorem intInteriorProblem_witness :
    (0 : ℝ) < 4 ∧ (4 : ℝ) < 5 ∧ (5 : ℝ) < 13 / 2 ∧ (0 : ℝ) < 1 ∧
    criticalRadius 5 4 = 25 / 4 ∧ criticalRadius 5 4 < 13 / 2 ∧
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (-fderiv ℝ (extIncidentPotential 1 1 4 1) (polarToComplex 5 φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) - 1 * 1 / (2 * Real.pi * 5)) * 5 = 0) ∧
    (∀ φ : ℝ, fderiv ℝ (intExactScatteredPotential 1 1 5 4 0) (polarToComplex 5 φ)
        (Complex.exp ((φ : ℂ) * Complex.I)) =
      -fderiv ℝ (extIncidentPotential 1 1 4 1) (polarToComplex 5 φ)
          (Complex.exp ((φ : ℂ) * Complex.I)) - 1 * 1 / (2 * Real.pi * 5)) ∧
    Tendsto (fun N : ℕ ↦ |intTradMASPotential (N + 1) 1 (13 / 2) 1
        (intCurrent (N + 1) 1 (13 / 2) 5 4) (polarToComplex 2 (Real.pi / 3))|) atTop atTop ∧
    Tendsto (fun N : ℕ ↦ fderiv ℝ (intTradMASPotential (N + 1) 1 (13 / 2) 1
        (intCurrent (N + 1) 1 (13 / 2) 5 4)) (polarToComplex 2 (Real.pi / 3)))
      atTop (𝓝 (fderiv ℝ (intExactScatteredPotential 1 1 5 4 0)
        (polarToComplex 2 (Real.pi / 3)))) := by
  have hrfil : (0 : ℝ) < 4 := by norm_num
  have h1 : (4 : ℝ) < 5 := by norm_num
  have h2 : (5 : ℝ) < 13 / 2 := by norm_num
  have hdref : (0 : ℝ) < 1 := by norm_num
  have hcri : criticalRadius 5 4 = 25 / 4 := by rw [criticalRadius_def]; norm_num
  have hunphys : criticalRadius 5 4 < 13 / 2 := by rw [hcri]; norm_num
  have hz : ‖polarToComplex 2 (Real.pi / 3)‖ ≤ 5 := by
    rw [norm_polarToComplex_of_nonneg (by norm_num)]; norm_num
  exact ⟨hrfil, h1, h2, hdref, hcri, hunphys, intSelfConsistency_eq_zero hrfil h1,
    fun φ ↦ intExactScatteredPotential_neumannBC hrfil h1 φ,
    tendsto_abs_intMASPotential_unphysical_atTop one_ne_zero one_ne_zero hrfil h1 h2 hunphys
      hdref (by norm_num) hz,
    tendsto_fderiv_intMASPotential 1 1 hrfil h1 h2 1 hz⟩

end InteriorAsymptoticsAndCases

end Papers.arxiv_2404_07914
