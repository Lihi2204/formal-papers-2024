module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Kemal Raik, Otmar
   Scherzer, Christina Strohmenger, Jikai Yan, "Using the Transport of Intensity and the
   Transport of Phase Equation for Phase Retrieval", arXiv:2406.14143,
   https://arxiv.org/abs/2406.14143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2406_14143.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Analytic Gaussian Beam Solution of Paraxial Helmholtz, TIE, and TPE

Formalization of Section 3.2 and the
normalized intensity variant of `arXiv:2406.14143`:

1. **Gaussian beam parameters**: complex beam parameter `gaussianBeamQ` ($q(z) = z + \mathrm{i}
   z_R$), waist radius `gaussianBeamWaistZero` ($w_0 = \sqrt{2 z_R / k}$), beam waist
   `gaussianBeamWaist` ($w(z) = w_0 \sqrt{1 + (z/z_R)^2}$), and wavefront radius of curvature
   `gaussianBeamRadius` ($R(z) = z(1 + (z_R/z)^2)$).
2. **Complex field, intensity, and smooth global phase**: `gaussianBeamField`,
   `gaussianBeamIntensity` ($I(\vx, z) = |A(\vx, z)|^2$ for $I_0 = 1$),
   `gaussianBeamIntensityNorm` ($I_{\mathrm{norm}}(\vx, z) = z_R^2 I(\vx, z)$), and
   `gaussianBeamPhase`.
3. **Paraxial Helmholtz, separated form, and polar decomposition**: proves
   `gaussianBeamField_solvesParaxialHelmholtz` for all $I_0 \in \mathbb{C}$, $k \in \mathbb{R}$,
   $z_R \neq 0$, proves `one_div_gaussianBeamQ_eq`, `gaussianBeamField_separated_eq`,
   `gaussianBeamField_eq_polar`, and evaluates at $z = 0$ (`gaussianBeam_at_zero_eq`).
4. **Normalized amplitude Laplacian, TIE, and TPE**: closed forms `intensityHat_gaussianBeam`
   and `intensityHat_gaussianBeamNorm`, plus global verification of both PDEs
   (`gaussianBeam_solvesTIE`, `gaussianBeam_solvesTPE`, `gaussianBeamNorm_solvesTIE`,
   `gaussianBeamNorm_solvesTPE`).

## Main declarations

* `Papers.arxiv_2406_14143.gaussianBeamQ`, `Papers.arxiv_2406_14143.gaussianBeamWaistZero`,
  `Papers.arxiv_2406_14143.gaussianBeamWaist`, `Papers.arxiv_2406_14143.gaussianBeamRadius`
* `Papers.arxiv_2406_14143.gaussianBeamField`, `Papers.arxiv_2406_14143.gaussianBeamIntensity`,
  `Papers.arxiv_2406_14143.gaussianBeamIntensityNorm`,
  `Papers.arxiv_2406_14143.gaussianBeamPhase`
* `Papers.arxiv_2406_14143.gaussianBeamField_solvesParaxialHelmholtz`,
  `Papers.arxiv_2406_14143.one_div_gaussianBeamQ_eq`,
  `Papers.arxiv_2406_14143.gaussianBeamField_separated_eq`,
  `Papers.arxiv_2406_14143.gaussianBeamField_eq_polar`,
  `Papers.arxiv_2406_14143.gaussianBeamIntensity_eq_norm_sq`,
  `Papers.arxiv_2406_14143.gaussianBeam_at_zero_eq`
* `Papers.arxiv_2406_14143.intensityHat_gaussianBeam`,
  `Papers.arxiv_2406_14143.intensityHat_gaussianBeamNorm`,
  `Papers.arxiv_2406_14143.gaussianBeam_solvesTIE`,
  `Papers.arxiv_2406_14143.gaussianBeam_solvesTPE`,
  `Papers.arxiv_2406_14143.gaussianBeamNorm_solvesTIE`,
  `Papers.arxiv_2406_14143.gaussianBeamNorm_solvesTPE`

## Source correspondence

- `\label{subsec:ex2}`, `\label{eq:gbeam}`: `gaussianBeamQ`, `gaussianBeamWaistZero`,
  `gaussianBeamWaist`, `gaussianBeamRadius`, `gaussianBeamField`,
  `gaussianBeamField_solvesParaxialHelmholtz`, `one_div_gaussianBeamQ_eq`
- `\label{eq:gaussianbeam_seperated}`: `gaussianBeamField_separated_eq`, `gaussianBeamIntensity`,
  `gaussianBeamPhase`, `gaussianBeamField_eq_polar`
- `\label{eq:i_intvarphicost}`, `\label{eq:gbphi}`: `gaussianBeam_at_zero_eq`,
  `gaussianBeam_solvesTIE`, `gaussianBeam_solvesTPE`
- Section 4.1.2 / `\label{ex:viscosity_gauss}` normalized intensity: `gaussianBeamIntensityNorm`,
  `intensityHat_gaussianBeam`, `intensityHat_gaussianBeamNorm`, `gaussianBeamNorm_solvesTIE`,
  `gaussianBeamNorm_solvesTPE`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_14143

open Complex InnerProductSpace Laplacian
open scoped Gradient RealInnerProductSpace

/-! ### 1. Radial Laplacian Helpers on `EuclideanSpace ℝ (Fin 2)` -/

section Helpers

private lemma finrank_euclideanSpace_fin_two :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  simp

private lemma hasDerivAt_ofReal (z : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 z :=
  Complex.ofRealCLM.hasFDerivAt.hasDerivAt

private lemma divXY_gradient_eq_laplacian_uncond (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    divXY (∇ f) x = Δ f x := by
  by_cases hfd : DifferentiableAt ℝ (fderiv ℝ f) x
  · have hgd : DifferentiableAt ℝ (∇ f) x :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
        |>.differentiableAt.comp x hfd)
    set b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [divXY_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : HasFDerivAt (fun y ↦ ⟪b i, ∇ f y⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (∇ f) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x hgd.hasFDerivAt
    have hfun : (fun y ↦ fderiv ℝ f y (b i)) = fun y ↦ ⟪b i, ∇ f y⟫_ℝ := by
      ext y
      rw [real_inner_comm, inner_gradient_left]
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply, hfun, hinner.fderiv]
    simp
  · have hgd : ¬ DifferentiableAt ℝ (∇ f) x := by
      intro hg
      apply hfd
      have h : fderiv ℝ f =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap ∘ ∇ f := by
        ext y v
        simp
      rw [h]
      exact (InnerProductSpace.toDual ℝ _).toContinuousLinearMap.differentiableAt.comp x hg
    rw [divXY_def, fderiv_zero_of_not_differentiableAt hgd, ContinuousLinearMap.toLinearMap_zero,
      map_zero]
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_two_apply, fderiv_zero_of_not_differentiableAt hfd]

private lemma laplacian_comp_norm_sq_complex {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (‖y‖ ^ 2)) x =
      4 * ((‖x‖ ^ 2 : ℝ) : ℂ) * deriv (deriv ρ) (‖x‖ ^ 2) +
        4 * deriv ρ (‖x‖ ^ 2) := by
  have hcomp : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (‖y‖ ^ 2)) :=
    hρ.comp (contDiff_id.norm_sq ℝ)
  have hρre : ContDiff ℝ 2 (fun t ↦ Complex.reCLM (ρ t)) := Complex.reCLM.contDiff.comp hρ
  have hρim : ContDiff ℝ 2 (fun t ↦ Complex.imCLM (ρ t)) := Complex.imCLM.contDiff.comp hρ
  have hre1 : ∀ t, deriv (fun s ↦ Complex.reCLM (ρ s)) t = Complex.reCLM (deriv ρ t) := fun t ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hρ.differentiable (by norm_num) t).hasDerivAt)).deriv
  have him1 : ∀ t, deriv (fun s ↦ Complex.imCLM (ρ s)) t = Complex.imCLM (deriv ρ t) := fun t ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      ((hρ.differentiable (by norm_num) t).hasDerivAt)).deriv
  have hρ' : Differentiable ℝ (deriv ρ) :=
    (hρ.deriv' (n := 1)).differentiable one_ne_zero
  have hre2 : ∀ t, deriv (deriv (fun s ↦ Complex.reCLM (ρ s))) t =
      Complex.reCLM (deriv (deriv ρ) t) := by
    intro t
    have hfun : deriv (fun s ↦ Complex.reCLM (ρ s)) = fun s ↦ Complex.reCLM (deriv ρ s) :=
      funext hre1
    rw [hfun]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hρ' t).hasDerivAt).deriv
  have him2 : ∀ t, deriv (deriv (fun s ↦ Complex.imCLM (ρ s))) t =
      Complex.imCLM (deriv (deriv ρ) t) := by
    intro t
    have hfun : deriv (fun s ↦ Complex.imCLM (ρ s)) = fun s ↦ Complex.imCLM (deriv ρ s) :=
      funext him1
    rw [hfun]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hρ' t).hasDerivAt).deriv
  have hLre : (Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (‖y‖ ^ 2)) x).re =
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.reCLM (ρ (‖y‖ ^ 2))) x :=
    ((hcomp.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.reCLM)).symm
  have hLim : (Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (‖y‖ ^ 2)) x).im =
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.imCLM (ρ (‖y‖ ^ 2))) x :=
    ((hcomp.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.imCLM)).symm
  apply Complex.ext
  · rw [hLre, hρre.laplacian_comp_norm_sq x, finrank_euclideanSpace_fin_two,
      hre1 (‖x‖ ^ 2), hre2 (‖x‖ ^ 2)]
    norm_cast
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  · rw [hLim, hρim.laplacian_comp_norm_sq x, finrank_euclideanSpace_fin_two,
      him1 (‖x‖ ^ 2), him2 (‖x‖ ^ 2)]
    norm_cast
    simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring

private lemma laplacian_cexp_mul_norm_sq (a : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (a * ((‖y‖ ^ 2 : ℝ) : ℂ))) x =
      (4 * a + 4 * a ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (a * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  let ρ : ℝ → ℂ := fun t ↦ Complex.exp (a * (t : ℂ))
  have hρ : ContDiff ℝ 2 ρ := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hderiv1 : ∀ t, deriv ρ t = a * ρ t := fun t ↦ by
    have h := ((hasDerivAt_ofReal t).const_mul a).cexp
    simpa [ρ, mul_comm] using h.deriv
  have hderiv2 : ∀ t, deriv (deriv ρ) t = a ^ 2 * ρ t := fun t ↦ by
    have hfun : deriv ρ = fun s ↦ a * ρ s := funext hderiv1
    rw [hfun]
    have h := (((hasDerivAt_ofReal t).const_mul a).cexp).const_mul a
    simpa [ρ, pow_two, mul_assoc, mul_comm, mul_left_comm] using h.deriv
  rw [laplacian_comp_norm_sq_complex hρ x, hderiv1 (‖x‖ ^ 2), hderiv2 (‖x‖ ^ 2)]
  dsimp [ρ]
  ring

private lemma laplacian_real_const_mul_exp_norm_sq (C α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ C * Real.exp (α * ‖y‖ ^ 2)) x =
      (4 * α ^ 2 * ‖x‖ ^ 2 + 4 * α) * (C * Real.exp (α * ‖x‖ ^ 2)) := by
  let ρ : ℝ → ℝ := fun t ↦ C * Real.exp (α * t)
  have hρ : ContDiff ℝ 2 ρ := contDiff_const.mul (contDiff_const.mul contDiff_id).exp
  have hderiv1 : ∀ t, deriv ρ t = α * ρ t := fun t ↦ by
    have h := (((hasDerivAt_id t).const_mul α).exp).const_mul C
    simpa [ρ, mul_assoc, mul_comm, mul_left_comm] using h.deriv
  have hderiv2 : ∀ t, deriv (deriv ρ) t = α ^ 2 * ρ t := fun t ↦ by
    have hfun : deriv ρ = fun s ↦ α * ρ s := funext hderiv1
    rw [hfun]
    have h := ((((hasDerivAt_id t).const_mul α).exp).const_mul C).const_mul α
    simpa [ρ, pow_two, mul_assoc, mul_comm, mul_left_comm] using h.deriv
  rw [hρ.laplacian_comp_norm_sq x, finrank_euclideanSpace_fin_two,
    hderiv1 (‖x‖ ^ 2), hderiv2 (‖x‖ ^ 2)]
  dsimp [ρ]
  ring

private lemma intensityHat_gauss_profile {C w : ℝ} (hC : 0 < C) (hw : 0 < w)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt (C * Real.exp (-2 * ‖y‖ ^ 2 / w ^ 2))) x /
        Real.sqrt (C * Real.exp (-2 * ‖x‖ ^ 2 / w ^ 2)) =
      4 * ‖x‖ ^ 2 / w ^ 4 - 4 / w ^ 2 := by
  have hsqrt_fun : ∀ y : EuclideanSpace ℝ (Fin 2),
      Real.sqrt (C * Real.exp (-2 * ‖y‖ ^ 2 / w ^ 2)) =
        Real.sqrt C * Real.exp ((-1 / w ^ 2) * ‖y‖ ^ 2) := fun y ↦ by
    have hexp : -2 * ‖y‖ ^ 2 / w ^ 2 =
        ((-1 / w ^ 2) * ‖y‖ ^ 2) + ((-1 / w ^ 2) * ‖y‖ ^ 2) := by ring
    rw [Real.sqrt_mul hC.le, hexp, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt (C * Real.exp (-2 * ‖y‖ ^ 2 / w ^ 2))) =
      fun y ↦ Real.sqrt C * Real.exp ((-1 / w ^ 2) * ‖y‖ ^ 2) := funext hsqrt_fun
  rw [hfun, laplacian_real_const_mul_exp_norm_sq (Real.sqrt C) (-1 / w ^ 2) x, hsqrt_fun x]
  have hdenom : Real.sqrt C * Real.exp ((-1 / w ^ 2) * ‖x‖ ^ 2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hC).ne' (Real.exp_pos _).ne'
  have hw0 : w ≠ 0 := hw.ne'
  field_simp [hdenom, hw0]
  ring

end Helpers

/-! ### 2. Gaussian Beam Parameters, Field, Intensity, and Phase (`subsec:ex2`) -/

section GaussianBeam

/-- Complex beam parameter $q(z) = z + \mathrm{i} z_R$. -/
def gaussianBeamQ (zR z : ℝ) : ℂ :=
  (z : ℂ) + Complex.I * (zR : ℂ)

/-- Definitional unfolding of `gaussianBeamQ`. -/
theorem gaussianBeamQ_def (zR z : ℝ) :
    gaussianBeamQ zR z = (z : ℂ) + Complex.I * (zR : ℂ) := rfl

@[simp]
theorem gaussianBeamQ_zero (zR : ℝ) :
    gaussianBeamQ zR 0 = Complex.I * (zR : ℂ) := by
  simp [gaussianBeamQ_def]

@[simp]
theorem gaussianBeamQ_re (zR z : ℝ) : (gaussianBeamQ zR z).re = z := by
  simp [gaussianBeamQ_def]

@[simp]
theorem gaussianBeamQ_im (zR z : ℝ) : (gaussianBeamQ zR z).im = zR := by
  simp [gaussianBeamQ_def]

theorem gaussianBeamQ_ne_zero {zR : ℝ} (hzR : zR ≠ 0) (z : ℝ) :
    gaussianBeamQ zR z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [gaussianBeamQ_im, Complex.zero_im] at him
  exact hzR him

private lemma gaussianBeamQ_mul_conj (zR z : ℝ) :
    gaussianBeamQ zR z * ((z : ℂ) - Complex.I * (zR : ℂ)) = ((z ^ 2 + zR ^ 2 : ℝ) : ℂ) := by
  rw [gaussianBeamQ_def]
  calc ((z : ℂ) + Complex.I * (zR : ℂ)) * ((z : ℂ) - Complex.I * (zR : ℂ))
      = (z : ℂ) ^ 2 - (Complex.I * Complex.I) * (zR : ℂ) ^ 2 := by ring
    _ = ((z ^ 2 + zR ^ 2 : ℝ) : ℂ) := by
        rw [Complex.I_mul_I]
        push_cast
        ring

private lemma one_div_gaussianBeamQ_rect {zR : ℝ} (hzR : zR ≠ 0) (z : ℝ) :
    1 / gaussianBeamQ zR z =
      ((z / (z ^ 2 + zR ^ 2) : ℝ) : ℂ) - Complex.I * ((zR / (z ^ 2 + zR ^ 2) : ℝ) : ℂ) := by
  have hq : gaussianBeamQ zR z ≠ 0 := gaussianBeamQ_ne_zero hzR z
  have hD : z ^ 2 + zR ^ 2 ≠ 0 := by positivity
  have hDc : ((z ^ 2 + zR ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  rw [div_eq_iff hq, eq_comm]
  calc (((z / (z ^ 2 + zR ^ 2) : ℝ) : ℂ) - Complex.I * ((zR / (z ^ 2 + zR ^ 2) : ℝ) : ℂ)) *
        gaussianBeamQ zR z
      = (1 / ((z ^ 2 + zR ^ 2 : ℝ) : ℂ)) *
          (gaussianBeamQ zR z * ((z : ℂ) - Complex.I * (zR : ℂ))) := by
        push_cast
        ring
    _ = (1 / ((z ^ 2 + zR ^ 2 : ℝ) : ℂ)) * ((z ^ 2 + zR ^ 2 : ℝ) : ℂ) := by
        rw [gaussianBeamQ_mul_conj]
    _ = 1 := one_div_mul_cancel hDc

private lemma norm_gaussianBeamQ_sq (zR z : ℝ) :
    ‖gaussianBeamQ zR z‖ ^ 2 = z ^ 2 + zR ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, gaussianBeamQ_re, gaussianBeamQ_im]
  ring

/-- Beam waist radius $w_0 = \sqrt{\frac{2 z_R}{k}} = \sqrt{\frac{\lambda z_R}{\pi}}$ at $z = 0$
(with $\lambda = 2\pi / k$). -/
def gaussianBeamWaistZero (k zR : ℝ) : ℝ :=
  Real.sqrt (2 * zR / k)

/-- Definitional unfolding of `gaussianBeamWaistZero`. -/
theorem gaussianBeamWaistZero_def (k zR : ℝ) :
    gaussianBeamWaistZero k zR = Real.sqrt (2 * zR / k) := rfl

@[simp]
theorem gaussianBeamWaistZero_one_one : gaussianBeamWaistZero 1 1 = Real.sqrt 2 := by
  simp [gaussianBeamWaistZero_def]

theorem gaussianBeamWaistZero_pos {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR) :
    0 < gaussianBeamWaistZero k zR :=
  Real.sqrt_pos.mpr (by positivity)

theorem gaussianBeamWaistZero_sq {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR) :
    gaussianBeamWaistZero k zR ^ 2 = 2 * zR / k :=
  Real.sq_sqrt (by positivity)

/-- Beam waist $w(z) = w_0 \sqrt{1 + (z / z_R)^2}$ at propagation distance $z$. -/
def gaussianBeamWaist (k zR z : ℝ) : ℝ :=
  gaussianBeamWaistZero k zR * Real.sqrt (1 + (z / zR) ^ 2)

/-- Definitional unfolding of `gaussianBeamWaist`. -/
theorem gaussianBeamWaist_def (k zR z : ℝ) :
    gaussianBeamWaist k zR z = gaussianBeamWaistZero k zR * Real.sqrt (1 + (z / zR) ^ 2) := rfl

@[simp]
theorem gaussianBeamWaist_at_zero (k zR : ℝ) :
    gaussianBeamWaist k zR 0 = gaussianBeamWaistZero k zR := by
  simp [gaussianBeamWaist_def]

theorem gaussianBeamWaist_pos {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR) (z : ℝ) :
    0 < gaussianBeamWaist k zR z := by
  rw [gaussianBeamWaist_def]
  exact mul_pos (gaussianBeamWaistZero_pos hk hzR) (Real.sqrt_pos.mpr (by positivity))

theorem gaussianBeamWaist_sq {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR) (z : ℝ) :
    gaussianBeamWaist k zR z ^ 2 = 2 * (z ^ 2 + zR ^ 2) / (k * zR) := by
  rw [gaussianBeamWaist_def, mul_pow, gaussianBeamWaistZero_sq hk hzR,
    Real.sq_sqrt (by positivity)]
  have hk0 : k ≠ 0 := hk.ne'
  have hzR0 : zR ≠ 0 := hzR.ne'
  field_simp [hk0, hzR0]
  ring

/-- Radius of curvature $R(z) = z \bigl(1 + (z_R / z)^2\bigr)$ of the Gaussian beam wavefront
(for $z \neq 0$). -/
def gaussianBeamRadius (zR z : ℝ) : ℝ :=
  z * (1 + (zR / z) ^ 2)

/-- Definitional unfolding of `gaussianBeamRadius`. -/
theorem gaussianBeamRadius_def (zR z : ℝ) :
    gaussianBeamRadius zR z = z * (1 + (zR / z) ^ 2) := rfl

theorem gaussianBeamRadius_ne_zero {zR z : ℝ} (hz : z ≠ 0) :
    gaussianBeamRadius zR z ≠ 0 := by
  rw [gaussianBeamRadius_def]
  exact mul_ne_zero hz (by positivity)

theorem one_div_gaussianBeamRadius (zR : ℝ) {z : ℝ} (hz : z ≠ 0) :
    1 / gaussianBeamRadius zR z = z / (z ^ 2 + zR ^ 2) := by
  rw [gaussianBeamRadius_def]
  have hD : z ^ 2 + zR ^ 2 ≠ 0 := by positivity
  field_simp [hz, hD]

/-- Complex Gaussian beam field
$A(\vx, z) = I_0 \frac{1}{q(z)} \exp\bigl(-\mathrm{i} k \frac{\|\vx\|^2}{2 q(z)}\bigr)$. -/
def gaussianBeamField (I₀ : ℂ) (k zR : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℂ :=
  I₀ * (1 / gaussianBeamQ zR z) *
    Complex.exp (-Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * gaussianBeamQ zR z))

/-- Definitional unfolding of `gaussianBeamField`. -/
theorem gaussianBeamField_def (I₀ : ℂ) (k zR : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    gaussianBeamField I₀ k zR x z =
      I₀ * (1 / gaussianBeamQ zR z) *
        Complex.exp (-Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * gaussianBeamQ zR z)) :=
  rfl

/-- Intensity $I(\vx, z) = |A(\vx, z)|^2$ of the Gaussian beam with $I_0 = 1$:
$I(\vx, z) = \frac{w_0^2}{z_R^2 w(z)^2} \exp\bigl(-\frac{2 \|\vx\|^2}{w(z)^2}\bigr)$. -/
def gaussianBeamIntensity (k zR : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  (gaussianBeamWaistZero k zR) ^ 2 / (zR ^ 2 * (gaussianBeamWaist k zR z) ^ 2) *
    Real.exp (-2 * ‖x‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 2)

/-- Definitional unfolding of `gaussianBeamIntensity`. -/
theorem gaussianBeamIntensity_def (k zR : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    gaussianBeamIntensity k zR x z =
      (gaussianBeamWaistZero k zR) ^ 2 / (zR ^ 2 * (gaussianBeamWaist k zR z) ^ 2) *
        Real.exp (-2 * ‖x‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 2) :=
  rfl

/-- Normalized Gaussian beam intensity without the $z_R^{-2}$ prefactor:
$I_{\mathrm{norm}}(\vx, z) = \frac{w_0^2}{w(z)^2} \exp\bigl(-\frac{2 \|\vx\|^2}{w(z)^2}\bigr)
= z_R^2 I(\vx, z)$. -/
def gaussianBeamIntensityNorm (k zR : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  (gaussianBeamWaistZero k zR) ^ 2 / (gaussianBeamWaist k zR z) ^ 2 *
    Real.exp (-2 * ‖x‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 2)

/-- Definitional unfolding of `gaussianBeamIntensityNorm`. -/
theorem gaussianBeamIntensityNorm_def (k zR : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    gaussianBeamIntensityNorm k zR x z =
      (gaussianBeamWaistZero k zR) ^ 2 / (gaussianBeamWaist k zR z) ^ 2 *
        Real.exp (-2 * ‖x‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 2) :=
  rfl

/-- Relation between `gaussianBeamIntensityNorm` and `gaussianBeamIntensity`. -/
theorem gaussianBeamIntensityNorm_eq_mul_gaussianBeamIntensity (k zR : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    gaussianBeamIntensityNorm k zR x z = zR ^ 2 * gaussianBeamIntensity k zR x z := by
  by_cases hzR : zR = 0
  · subst hzR
    simp [gaussianBeamIntensityNorm_def, gaussianBeamIntensity_def, gaussianBeamWaistZero_def]
  · rw [gaussianBeamIntensityNorm_def, gaussianBeamIntensity_def]
    field_simp [hzR]

/-- Smooth global phase branch of the Gaussian beam:
$\phi(\vx, z) = -\frac{k \|\vx\|^2 z}{2 (z^2 + z_R^2)} + \arctan\bigl(\frac{z}{z_R}\bigr)
+ \frac{3\pi}{2}$. -/
def gaussianBeamPhase (k zR : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  -k * ‖x‖ ^ 2 * z / (2 * (z ^ 2 + zR ^ 2)) + Real.arctan (z / zR) + 3 * Real.pi / 2

/-- Definitional unfolding of `gaussianBeamPhase`. -/
theorem gaussianBeamPhase_def (k zR : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    gaussianBeamPhase k zR x z =
      -k * ‖x‖ ^ 2 * z / (2 * (z ^ 2 + zR ^ 2)) + Real.arctan (z / zR) + 3 * Real.pi / 2 :=
  rfl

@[simp]
theorem gaussianBeamPhase_at_zero (k zR : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianBeamPhase k zR x 0 = 3 * Real.pi / 2 := by
  simp [gaussianBeamPhase_def]

@[simp]
theorem gaussianBeamIntensity_one_one_at_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianBeamIntensity 1 1 x 0 = Real.exp (-‖x‖ ^ 2) := by
  simp [gaussianBeamIntensity_def]
  ring_nf

private lemma gaussianBeamIntensity_eq_explicit {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    gaussianBeamIntensity k zR x z =
      1 / (z ^ 2 + zR ^ 2) * Real.exp (-k * zR * ‖x‖ ^ 2 / (z ^ 2 + zR ^ 2)) := by
  rw [gaussianBeamIntensity_def, gaussianBeamWaistZero_sq hk hzR, gaussianBeamWaist_sq hk hzR]
  have hk0 : k ≠ 0 := hk.ne'
  have hzR0 : zR ≠ 0 := hzR.ne'
  have hD : z ^ 2 + zR ^ 2 ≠ 0 := by positivity
  have hpref : (2 * zR / k) / (zR ^ 2 * (2 * (z ^ 2 + zR ^ 2) / (k * zR))) =
      1 / (z ^ 2 + zR ^ 2) := by
    field_simp [hk0, hzR0, hD]
  have hexp : -2 * ‖x‖ ^ 2 / (2 * (z ^ 2 + zR ^ 2) / (k * zR)) =
      -k * zR * ‖x‖ ^ 2 / (z ^ 2 + zR ^ 2) := by
    field_simp [hk0, hzR0, hD]
  rw [hpref, hexp]

theorem gaussianBeamIntensity_pos {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    0 < gaussianBeamIntensity k zR x z := by
  rw [gaussianBeamIntensity_eq_explicit hk hzR]
  exact mul_pos (by positivity) (Real.exp_pos _)

/-- The Gaussian beam `gaussianBeamField I₀ k zR` solves the paraxial Helmholtz equation
for any amplitude $I_0 \in \mathbb{C}$, wavenumber $k \in \mathbb{R}$, and $z_R \neq 0$. -/
theorem gaussianBeamField_solvesParaxialHelmholtz (I₀ : ℂ) {k zR : ℝ} (hzR : zR ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesParaxialHelmholtzAt k (gaussianBeamField I₀ k zR) x z := by
  have hq : ∀ s, gaussianBeamQ zR s ≠ 0 := gaussianBeamQ_ne_zero hzR
  let a : ℂ := -Complex.I * (k : ℂ) / (2 * gaussianBeamQ zR z)
  have hA_eq : (fun y ↦ gaussianBeamField I₀ k zR y z) =
      (I₀ * (1 / gaussianBeamQ zR z)) •
        fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (a * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    ext y
    simp only [gaussianBeamField_def, Pi.smul_apply, smul_eq_mul, a]
    congr 2
    ring
  have hcont : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (a * ((‖y‖ ^ 2 : ℝ) : ℂ))) x :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ))).cexp).contDiffAt
  have hlap : Δ (fun y ↦ gaussianBeamField I₀ k zR y z) x =
      I₀ * (-2 * Complex.I * (k : ℂ) / gaussianBeamQ zR z ^ 2 -
        (k : ℂ) ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ) / gaussianBeamQ zR z ^ 3) *
        Complex.exp (a * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hA_eq, laplacian_smul _ hcont, laplacian_cexp_mul_norm_sq a x, smul_eq_mul]
    have hq0 : gaussianBeamQ zR z ≠ 0 := hq z
    dsimp [a]
    field_simp [hq0]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (I₀ * (k : ℂ) ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ) * 4) * hI2
  have hdz : derivZ (gaussianBeamField I₀ k zR) x z =
      I₀ * (-1 / gaussianBeamQ zR z ^ 2 +
        Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * gaussianBeamQ zR z ^ 3)) *
        Complex.exp (a * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
    rw [derivZ_apply]
    have hq0 : gaussianBeamQ zR z ≠ 0 := hq z
    have hq_deriv : HasDerivAt (gaussianBeamQ zR) 1 z := by
      have h : gaussianBeamQ zR = fun s : ℝ ↦ (s : ℂ) + Complex.I * (zR : ℂ) := rfl
      rw [h]
      simpa using (hasDerivAt_ofReal z).add_const (Complex.I * (zR : ℂ))
    have hinv : HasDerivAt (fun s ↦ 1 / gaussianBeamQ zR s)
        (-1 / gaussianBeamQ zR z ^ 2) z := by
      have hinv' : HasDerivAt (fun s ↦ (gaussianBeamQ zR s)⁻¹)
          (-(1 : ℂ) / gaussianBeamQ zR z ^ 2) z := hq_deriv.inv hq0
      simpa only [one_div] using hinv'
    let c : ℂ := -Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / 2
    have harg : HasDerivAt (fun s ↦ c * (1 / gaussianBeamQ zR s))
        (c * (-1 / gaussianBeamQ zR z ^ 2)) z :=
      hinv.const_mul c
    have hexp : HasDerivAt (fun s ↦ Complex.exp (c * (1 / gaussianBeamQ zR s)))
        (Complex.exp (c * (1 / gaussianBeamQ zR z)) * (c * (-1 / gaussianBeamQ zR z ^ 2))) z :=
      harg.cexp
    have hmul := (hinv.const_mul I₀).fun_mul hexp
    have hfun : gaussianBeamField I₀ k zR x =
        fun s ↦ (I₀ * (1 / gaussianBeamQ zR s)) *
          Complex.exp (c * (1 / gaussianBeamQ zR s)) := by
      ext s
      simp only [gaussianBeamField_def, c]
      congr 2
      ring
    rw [hfun, hmul.deriv]
    have hexp_eq : Complex.exp (c * (1 / gaussianBeamQ zR z)) =
        Complex.exp (a * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      congr 1
      dsimp [c, a]
      ring
    rw [hexp_eq]
    dsimp [c]
    field_simp [hq0]
  rw [solvesParaxialHelmholtzAt_iff, hlap, hdz]
  have hq0 : gaussianBeamQ zR z ≠ 0 := hq z
  calc I₀ * (-2 * Complex.I * (k : ℂ) / gaussianBeamQ zR z ^ 2 -
          (k : ℂ) ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ) / gaussianBeamQ zR z ^ 3) *
        Complex.exp (a * ((‖x‖ ^ 2 : ℝ) : ℂ)) -
      2 * Complex.I * (k : ℂ) *
        (I₀ * (-1 / gaussianBeamQ zR z ^ 2 +
          Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * gaussianBeamQ zR z ^ 3)) *
          Complex.exp (a * ((‖x‖ ^ 2 : ℝ) : ℂ)))
      = I₀ * Complex.exp (a * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          ((-2 * Complex.I * (k : ℂ) / gaussianBeamQ zR z ^ 2 -
              (k : ℂ) ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ) / gaussianBeamQ zR z ^ 3) -
            2 * Complex.I * (k : ℂ) * (-1 / gaussianBeamQ zR z ^ 2 +
              Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * gaussianBeamQ zR z ^ 3))) := by
        ring
    _ = 0 := by
        have hid : (-2 * Complex.I * (k : ℂ) / gaussianBeamQ zR z ^ 2 -
              (k : ℂ) ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ) / gaussianBeamQ zR z ^ 3) -
            2 * Complex.I * (k : ℂ) * (-1 / gaussianBeamQ zR z ^ 2 +
              Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * gaussianBeamQ zR z ^ 3)) = 0 := by
          field_simp [hq0]
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [hid, mul_zero]

/-- Decomposition of $1 / q(z)$ into wavefront curvature $1 / R(z)$ and beam waist
$-\mathrm{i} \frac{\lambda}{\pi w(z)^2}$, where $\lambda = 2\pi / k$. -/
theorem one_div_gaussianBeamQ_eq {k zR z : ℝ} (hk : 0 < k) (hzR : 0 < zR) (hz : z ≠ 0) :
    1 / gaussianBeamQ zR z =
      ((1 / gaussianBeamRadius zR z : ℝ) : ℂ) -
        Complex.I * (((2 * Real.pi / k) / (Real.pi * (gaussianBeamWaist k zR z) ^ 2) : ℝ) : ℂ) := by
  rw [one_div_gaussianBeamQ_rect hzR.ne' z, one_div_gaussianBeamRadius zR hz,
    gaussianBeamWaist_sq hk hzR z]
  have hk0 : k ≠ 0 := hk.ne'
  have hzR0 : zR ≠ 0 := hzR.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hD : z ^ 2 + zR ^ 2 ≠ 0 := by positivity
  congr 2
  field_simp [hk0, hzR0, hpi, hD]

/-- Separated amplitude-curvature-Gouy-phase representation of the Gaussian beam with $I_0 = 1$:
$A(\vx, z) = \frac{w_0}{z_R w(z)} \exp\bigl(-\frac{\|\vx\|^2}{w(z)^2}\bigr)
\exp\bigl(-\frac{\mathrm{i} k \|\vx\|^2}{2 R(z)}\bigr) \exp\bigl(\mathrm{i} \arg(1/q(z))\bigr)$. -/
theorem gaussianBeamField_separated_eq {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) {z : ℝ} (hz : z ≠ 0) :
    gaussianBeamField 1 k zR x z =
      ((gaussianBeamWaistZero k zR / (zR * gaussianBeamWaist k zR z) : ℝ) : ℂ) *
        ((Real.exp (-‖x‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) /
          (2 * (gaussianBeamRadius zR z : ℂ))) *
        Complex.exp (Complex.I * (Complex.arg (1 / gaussianBeamQ zR z) : ℂ)) := by
  have hq_norm : ‖1 / gaussianBeamQ zR z‖ =
      gaussianBeamWaistZero k zR / (zR * gaussianBeamWaist k zR z) := by
    have h0 : 0 < gaussianBeamWaistZero k zR / (zR * gaussianBeamWaist k zR z) :=
      div_pos (gaussianBeamWaistZero_pos hk hzR) (mul_pos hzR (gaussianBeamWaist_pos hk hzR z))
    rw [← sq_eq_sq₀ (norm_nonneg _) h0.le, norm_div, norm_one, one_div, inv_pow,
      norm_gaussianBeamQ_sq, div_pow, mul_pow, gaussianBeamWaistZero_sq hk hzR,
      gaussianBeamWaist_sq hk hzR z]
    have hk0 : k ≠ 0 := hk.ne'
    have hzR0 : zR ≠ 0 := hzR.ne'
    have hD : z ^ 2 + zR ^ 2 ≠ 0 := by positivity
    field_simp [hk0, hzR0, hD]
  have hq_polar : 1 / gaussianBeamQ zR z =
      ((gaussianBeamWaistZero k zR / (zR * gaussianBeamWaist k zR z) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Complex.arg (1 / gaussianBeamQ zR z) : ℂ)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (1 / gaussianBeamQ zR z)]
    rw [hq_norm, mul_comm Complex.I]
  have hexp_split :
      Complex.exp (-Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * gaussianBeamQ zR z)) =
        ((Real.exp (-‖x‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) /
            (2 * (gaussianBeamRadius zR z : ℂ))) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hq_eq : 1 / gaussianBeamQ zR z =
        ((1 / gaussianBeamRadius zR z : ℝ) : ℂ) -
          Complex.I * (((2 * Real.pi / k) /
            (Real.pi * (gaussianBeamWaist k zR z) ^ 2) : ℝ) : ℂ) :=
      one_div_gaussianBeamQ_eq hk hzR hz
    have hLHS : -Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * gaussianBeamQ zR z) =
        (-Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / 2) * (1 / gaussianBeamQ zR z) := by
      ring
    rw [hLHS, hq_eq]
    have hw0 : gaussianBeamWaist k zR z ≠ 0 := (gaussianBeamWaist_pos hk hzR z).ne'
    have hR0 : gaussianBeamRadius zR z ≠ 0 := gaussianBeamRadius_ne_zero hz
    have hk0 : k ≠ 0 := hk.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    calc (-Complex.I * (k : ℂ) * (‖x‖ : ℂ) ^ 2 / 2) *
          (1 / (gaussianBeamRadius zR z : ℂ) -
            Complex.I * (2 * (Real.pi : ℂ) / (k : ℂ) /
              ((Real.pi : ℂ) * (gaussianBeamWaist k zR z : ℂ) ^ 2)))
        = (Complex.I * Complex.I) * ((‖x‖ : ℂ) ^ 2 / (gaussianBeamWaist k zR z : ℂ) ^ 2) -
            Complex.I * (k : ℂ) * (‖x‖ : ℂ) ^ 2 / (2 * (gaussianBeamRadius zR z : ℂ)) := by
          field_simp [hw0, hR0, hk0, hpi]
          ring
      _ = (-((‖x‖ : ℂ) ^ 2) / (gaussianBeamWaist k zR z : ℂ) ^ 2) +
            (-Complex.I * (k : ℂ) * (‖x‖ : ℂ) ^ 2 / (2 * (gaussianBeamRadius zR z : ℂ))) := by
          rw [Complex.I_mul_I]
          ring
  conv_lhs => rw [gaussianBeamField_def, one_mul, hq_polar, hexp_split]
  ring

private lemma exp_I_arctan_add_three_pi_div_two {zR : ℝ} (hzR : 0 < zR) (z : ℝ) :
    Complex.exp (Complex.I * ((Real.arctan (z / zR) + 3 * Real.pi / 2 : ℝ) : ℂ)) =
      ((z : ℂ) - Complex.I * (zR : ℂ)) / ((Real.sqrt (z ^ 2 + zR ^ 2) : ℝ) : ℂ) := by
  have hD_pos : 0 < z ^ 2 + zR ^ 2 := by positivity
  have hsqrt_1 : Real.sqrt (1 + (z / zR) ^ 2) = Real.sqrt (z ^ 2 + zR ^ 2) / zR := by
    have h1 : 1 + (z / zR) ^ 2 = (z ^ 2 + zR ^ 2) / zR ^ 2 := by
      field_simp [hzR.ne']
      ring
    rw [h1, Real.sqrt_div hD_pos.le, Real.sqrt_sq hzR.le]
  have hcos : Real.cos (Real.arctan (z / zR)) = zR / Real.sqrt (z ^ 2 + zR ^ 2) := by
    rw [Real.cos_arctan, hsqrt_1]
    field_simp [hzR.ne', (Real.sqrt_pos.mpr hD_pos).ne']
  have hsin : Real.sin (Real.arctan (z / zR)) = z / Real.sqrt (z ^ 2 + zR ^ 2) := by
    rw [Real.sin_arctan, hsqrt_1]
    field_simp [hzR.ne', (Real.sqrt_pos.mpr hD_pos).ne']
  have h3pi : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have h : Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I + (-(Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_neg_pi_div_two_mul_I]
  have hexp_add : Complex.I * ((Real.arctan (z / zR) + 3 * Real.pi / 2 : ℝ) : ℂ) =
      ((Real.arctan (z / zR) : ℝ) : ℂ) * Complex.I +
        Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp_add, Complex.exp_add, h3pi, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, hcos, hsin]
  have hsq : Real.sqrt (z ^ 2 + zR ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  push_cast
  field_simp [hsq]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-(z : ℂ)) * hI2

/-- Polar decomposition of the Gaussian beam `gaussianBeamField 1 k zR` into intensity
`gaussianBeamIntensity k zR` and smooth global phase `gaussianBeamPhase k zR` for all
$(x, z) \in \mathbb{R}^2 \times \mathbb{R}$. -/
theorem gaussianBeamField_eq_polar {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    gaussianBeamField 1 k zR x z =
      polarWave (gaussianBeamIntensity k zR) (gaussianBeamPhase k zR) x z := by
  have hD_pos : 0 < z ^ 2 + zR ^ 2 := by positivity
  have hD0 : z ^ 2 + zR ^ 2 ≠ 0 := hD_pos.ne'
  have hsqrt_I :
      (Real.sqrt (gaussianBeamIntensity k zR x z) : ℂ) =
        ((1 / Real.sqrt (z ^ 2 + zR ^ 2) : ℝ) : ℂ) *
          ((Real.exp (-k * zR * ‖x‖ ^ 2 / (2 * (z ^ 2 + zR ^ 2))) : ℝ) : ℂ) := by
    have hexp2 : -k * zR * ‖x‖ ^ 2 / (z ^ 2 + zR ^ 2) =
        (-k * zR * ‖x‖ ^ 2 / (2 * (z ^ 2 + zR ^ 2))) +
          (-k * zR * ‖x‖ ^ 2 / (2 * (z ^ 2 + zR ^ 2))) := by
      field_simp [hD0]
      ring
    rw [gaussianBeamIntensity_eq_explicit hk hzR x z, Real.sqrt_mul (by positivity),
      Real.sqrt_div zero_le_one, Real.sqrt_one, hexp2, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
    push_cast
    rfl
  have hexp_phase :
      Complex.exp (Complex.I * (gaussianBeamPhase k zR x z : ℂ)) =
        Complex.exp (Complex.I * ((-k * ‖x‖ ^ 2 * z / (2 * (z ^ 2 + zR ^ 2)) : ℝ) : ℂ)) *
          (((z : ℂ) - Complex.I * (zR : ℂ)) / ((Real.sqrt (z ^ 2 + zR ^ 2) : ℝ) : ℂ)) := by
    have hsplit : Complex.I * (gaussianBeamPhase k zR x z : ℂ) =
        Complex.I * ((-k * ‖x‖ ^ 2 * z / (2 * (z ^ 2 + zR ^ 2)) : ℝ) : ℂ) +
          Complex.I * ((Real.arctan (z / zR) + 3 * Real.pi / 2 : ℝ) : ℂ) := by
      rw [gaussianBeamPhase_def]
      push_cast
      ring
    rw [hsplit, Complex.exp_add, exp_I_arctan_add_three_pi_div_two hzR z]
  have hpref : ((1 / Real.sqrt (z ^ 2 + zR ^ 2) : ℝ) : ℂ) *
      (((z : ℂ) - Complex.I * (zR : ℂ)) / ((Real.sqrt (z ^ 2 + zR ^ 2) : ℝ) : ℂ)) =
      1 / gaussianBeamQ zR z := by
    rw [one_div_gaussianBeamQ_rect hzR.ne' z]
    have hsq : (Real.sqrt (z ^ 2 + zR ^ 2) : ℂ) * (Real.sqrt (z ^ 2 + zR ^ 2) : ℂ) =
        ((z ^ 2 + zR ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD_pos.le]
    have hsqrt0 : (Real.sqrt (z ^ 2 + zR ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hD_pos).ne'
    calc ((1 / Real.sqrt (z ^ 2 + zR ^ 2) : ℝ) : ℂ) *
          (((z : ℂ) - Complex.I * (zR : ℂ)) / ((Real.sqrt (z ^ 2 + zR ^ 2) : ℝ) : ℂ))
        = ((z : ℂ) - Complex.I * (zR : ℂ)) /
            ((Real.sqrt (z ^ 2 + zR ^ 2) : ℂ) * (Real.sqrt (z ^ 2 + zR ^ 2) : ℂ)) := by
          push_cast
          ring
      _ = ((z : ℂ) - Complex.I * (zR : ℂ)) / ((z ^ 2 + zR ^ 2 : ℝ) : ℂ) := by rw [hsq]
      _ = ((z / (z ^ 2 + zR ^ 2) : ℝ) : ℂ) -
            Complex.I * ((zR / (z ^ 2 + zR ^ 2) : ℝ) : ℂ) := by
          push_cast
          field_simp [hD0]
  have hexp_comb :
      ((Real.exp (-k * zR * ‖x‖ ^ 2 / (2 * (z ^ 2 + zR ^ 2))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-k * ‖x‖ ^ 2 * z / (2 * (z ^ 2 + zR ^ 2)) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) /
          (2 * gaussianBeamQ zR z)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hq_rect : 1 / gaussianBeamQ zR z =
        ((z / (z ^ 2 + zR ^ 2) : ℝ) : ℂ) - Complex.I * ((zR / (z ^ 2 + zR ^ 2) : ℝ) : ℂ) :=
      one_div_gaussianBeamQ_rect hzR.ne' z
    calc ((-k * zR * ‖x‖ ^ 2 / (2 * (z ^ 2 + zR ^ 2)) : ℝ) : ℂ) +
          Complex.I * ((-k * ‖x‖ ^ 2 * z / (2 * (z ^ 2 + zR ^ 2)) : ℝ) : ℂ)
        = (-Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / 2) *
            (((z / (z ^ 2 + zR ^ 2) : ℝ) : ℂ) -
              Complex.I * ((zR / (z ^ 2 + zR ^ 2) : ℝ) : ℂ)) := by
          push_cast
          have hDc : ((z : ℂ) ^ 2 + (zR : ℂ) ^ 2) ≠ 0 := by
            exact_mod_cast hD0
          field_simp [hDc]
          ring_nf
          rw [Complex.I_sq]
          ring
      _ = (-Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / 2) * (1 / gaussianBeamQ zR z) := by
          rw [hq_rect]
      _ = -Complex.I * (k : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * gaussianBeamQ zR z) := by
          ring
  rw [gaussianBeamField_def, polarWave_def, hsqrt_I, hexp_phase, one_mul, ← hpref, ← hexp_comb]
  ring

/-- `gaussianBeamIntensity` equals the squared modulus `‖gaussianBeamField 1 k zR x z‖ ^ 2`. -/
theorem gaussianBeamIntensity_eq_norm_sq {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    gaussianBeamIntensity k zR x z = ‖gaussianBeamField 1 k zR x z‖ ^ 2 := by
  rw [gaussianBeamField_eq_polar hk hzR x z, polarWave_def, norm_mul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (gaussianBeamIntensity_pos hk hzR x z).le]

theorem gaussianBeamIntensity_at_zero {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianBeamIntensity k zR x 0 =
      1 / zR ^ 2 * Real.exp (-2 * ‖x‖ ^ 2 / (gaussianBeamWaistZero k zR) ^ 2) := by
  rw [gaussianBeamIntensity_def, gaussianBeamWaist_at_zero]
  have hw0 : gaussianBeamWaistZero k zR ≠ 0 := (gaussianBeamWaistZero_pos hk hzR).ne'
  field_simp [hw0]

/-- Evaluation of the Gaussian beam intensity and phase at the focal plane $z = 0$ (both in
general for $k > 0, z_R > 0$ and for the experimental parameter choice $k = 1, z_R = 1$). -/
theorem gaussianBeam_at_zero_eq {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (gaussianBeamIntensity k zR x 0 =
      1 / zR ^ 2 * Real.exp (-2 * ‖x‖ ^ 2 / (gaussianBeamWaistZero k zR) ^ 2) ∧
      gaussianBeamPhase k zR x 0 = 3 * Real.pi / 2) ∧
    (gaussianBeamWaistZero 1 1 = Real.sqrt 2 ∧
      gaussianBeamIntensity 1 1 x 0 = Real.exp (-‖x‖ ^ 2) ∧
      gaussianBeamPhase 1 1 x 0 = 3 * Real.pi / 2) := by
  exact ⟨⟨gaussianBeamIntensity_at_zero hk hzR x, gaussianBeamPhase_at_zero k zR x⟩,
    ⟨gaussianBeamWaistZero_one_one, gaussianBeamIntensity_one_one_at_zero x,
      gaussianBeamPhase_at_zero 1 1 x⟩⟩

/-- Exact closed form for $\hat{I}(\vx, z) = \frac{\Delta_{\vx} \sqrt{I}(\vx, z)}{\sqrt{I}(\vx, z)}$
of the Gaussian beam intensity:
$\hat{I}(\vx, z) = \frac{4 \|\vx\|^2}{w(z)^4} - \frac{4}{w(z)^2}$. -/
theorem intensityHat_gaussianBeam {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    intensityHat (gaussianBeamIntensity k zR) x z =
      4 * ‖x‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 4 - 4 / (gaussianBeamWaist k zR z) ^ 2 := by
  have hC : 0 < (gaussianBeamWaistZero k zR) ^ 2 / (zR ^ 2 * (gaussianBeamWaist k zR z) ^ 2) :=
    div_pos (pow_pos (gaussianBeamWaistZero_pos hk hzR) 2)
      (mul_pos (pow_pos hzR 2) (pow_pos (gaussianBeamWaist_pos hk hzR z) 2))
  have hw : 0 < gaussianBeamWaist k zR z := gaussianBeamWaist_pos hk hzR z
  have hfun : (fun y ↦ Real.sqrt (gaussianBeamIntensity k zR y z)) =
      fun y ↦ Real.sqrt ((gaussianBeamWaistZero k zR) ^ 2 /
        (zR ^ 2 * (gaussianBeamWaist k zR z) ^ 2) *
          Real.exp (-2 * ‖y‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 2)) :=
    rfl
  rw [intensityHat_def, hfun, gaussianBeamIntensity_def]
  exact intensityHat_gauss_profile hC hw x

/-- Exact closed form for $\hat{I}$ of the normalized Gaussian beam intensity
`gaussianBeamIntensityNorm`, agreeing with `intensityHat_gaussianBeam`. -/
theorem intensityHat_gaussianBeamNorm {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    intensityHat (gaussianBeamIntensityNorm k zR) x z =
      4 * ‖x‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 4 - 4 / (gaussianBeamWaist k zR z) ^ 2 := by
  have hC : 0 < (gaussianBeamWaistZero k zR) ^ 2 / (gaussianBeamWaist k zR z) ^ 2 :=
    div_pos (pow_pos (gaussianBeamWaistZero_pos hk hzR) 2)
      (pow_pos (gaussianBeamWaist_pos hk hzR z) 2)
  have hw : 0 < gaussianBeamWaist k zR z := gaussianBeamWaist_pos hk hzR z
  have hfun : (fun y ↦ Real.sqrt (gaussianBeamIntensityNorm k zR y z)) =
      fun y ↦ Real.sqrt ((gaussianBeamWaistZero k zR) ^ 2 /
        (gaussianBeamWaist k zR z) ^ 2 *
          Real.exp (-2 * ‖y‖ ^ 2 / (gaussianBeamWaist k zR z) ^ 2)) :=
    rfl
  rw [intensityHat_def, hfun, gaussianBeamIntensityNorm_def]
  exact intensityHat_gauss_profile hC hw x

private lemma gaussianBeamPhase_gradient {k zR : ℝ} (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    ∇ (fun y ↦ gaussianBeamPhase k zR y z) x = (-k * z / (z ^ 2 + zR ^ 2)) • x := by
  have hfun : (fun y ↦ gaussianBeamPhase k zR y z) =
      fun y ↦ (-k * z / (z ^ 2 + zR ^ 2)) / 2 * ‖y‖ ^ 2 +
        (Real.arctan (z / zR) + 3 * Real.pi / 2) := by
    ext y
    simp only [gaussianBeamPhase_def]
    by_cases hD : z ^ 2 + zR ^ 2 = 0
    · simp [hD]
    · field_simp [hD]
      ring
  rw [hfun, TauCeti.gradient_mul_norm_sq_add]

private lemma gaussianBeamPhase_derivZ {k zR : ℝ} (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    derivZ (gaussianBeamPhase k zR) x z =
      k * ‖x‖ ^ 2 * (z ^ 2 - zR ^ 2) / (2 * (z ^ 2 + zR ^ 2) ^ 2) + zR / (z ^ 2 + zR ^ 2) := by
  rw [derivZ_apply]
  have hD : z ^ 2 + zR ^ 2 ≠ 0 := by positivity
  have hD_deriv : HasDerivAt (fun s : ℝ ↦ s ^ 2 + zR ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_pow 2 z).add_const (zR ^ 2))
  have hquot : HasDerivAt (fun s : ℝ ↦ s / (s ^ 2 + zR ^ 2))
      ((1 * (z ^ 2 + zR ^ 2) - z * (2 * z)) / (z ^ 2 + zR ^ 2) ^ 2) z :=
    (hasDerivAt_id z).div hD_deriv hD
  have harc : HasDerivAt (fun s : ℝ ↦ Real.arctan (s / zR))
      (1 / (1 + (z / zR) ^ 2) * (1 / zR)) z := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s / zR) (1 / zR) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const zR⁻¹
    exact (Real.hasDerivAt_arctan (z / zR)).comp z hlin
  have htot :=
    ((hquot.const_mul (-k * ‖x‖ ^ 2 / 2)).add harc).add_const (3 * Real.pi / 2)
  have hfun : gaussianBeamPhase k zR x =
      fun s ↦ (-k * ‖x‖ ^ 2 / 2) * (s / (s ^ 2 + zR ^ 2)) +
        Real.arctan (s / zR) + 3 * Real.pi / 2 := by
    ext s
    simp only [gaussianBeamPhase_def]
    have hDs : s ^ 2 + zR ^ 2 ≠ 0 := by positivity
    field_simp [hDs]
  rw [hfun]
  have hder : deriv (fun s ↦ (-k * ‖x‖ ^ 2 / 2) * (s / (s ^ 2 + zR ^ 2)) +
      Real.arctan (s / zR) + 3 * Real.pi / 2) z =
      -k * ‖x‖ ^ 2 / 2 * ((1 * (z ^ 2 + zR ^ 2) - z * (2 * z)) / (z ^ 2 + zR ^ 2) ^ 2) +
        1 / (1 + (z / zR) ^ 2) * (1 / zR) := by
    simpa using htot.deriv
  rw [hder]
  field_simp [hzR.ne', hD]
  ring

/-- The Gaussian beam polar pair `(gaussianBeamIntensity k zR, gaussianBeamPhase k zR)` solves the
Transport of Phase Equation (TPE) everywhere on $\mathbb{R}^2 \times \mathbb{R}$ for $k > 0$,
$z_R > 0$. -/
theorem gaussianBeam_solvesTPE {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTPEAt k (gaussianBeamIntensity k zR) (gaussianBeamPhase k zR) x z := by
  have hw4 : (gaussianBeamWaist k zR z) ^ 4 = ((gaussianBeamWaist k zR z) ^ 2) ^ 2 := by ring
  rw [solvesTPEAt_iff, gaussianBeamPhase_derivZ hzR x z, gaussianBeamPhase_gradient x z,
    intensityHat_gaussianBeam hk hzR x z, hw4, gaussianBeamWaist_sq hk hzR z]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hk0 : k ≠ 0 := hk.ne'
  have hzR0 : zR ≠ 0 := hzR.ne'
  have hD : z ^ 2 + zR ^ 2 ≠ 0 := by positivity
  field_simp [hk0, hzR0, hD]
  ring

/-- The normalized Gaussian beam pair `(gaussianBeamIntensityNorm k zR, gaussianBeamPhase k zR)`
solves the TPE everywhere on $\mathbb{R}^2 \times \mathbb{R}$ for $k > 0$, $z_R > 0$. -/
theorem gaussianBeamNorm_solvesTPE {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTPEAt k (gaussianBeamIntensityNorm k zR) (gaussianBeamPhase k zR) x z := by
  rw [solvesTPEAt_iff, intensityHat_gaussianBeamNorm hk hzR x z,
    ← intensityHat_gaussianBeam hk hzR x z, ← solvesTPEAt_iff]
  exact gaussianBeam_solvesTPE hk hzR x z

/-- The Gaussian beam polar pair `(gaussianBeamIntensity k zR, gaussianBeamPhase k zR)` solves the
Transport of Intensity Equation (TIE) everywhere on $\mathbb{R}^2 \times \mathbb{R}$ for $k > 0$,
$z_R > 0$. -/
theorem gaussianBeam_solvesTIE {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTIEAt k (gaussianBeamIntensity k zR) (gaussianBeamPhase k zR) x z := by
  have hD : z ^ 2 + zR ^ 2 ≠ 0 := by positivity
  have hI_fun : (fun y ↦ gaussianBeamIntensity k zR y z) =
      fun y ↦ (1 / (z ^ 2 + zR ^ 2)) * Real.exp (-k * zR / (z ^ 2 + zR ^ 2) * ‖y‖ ^ 2) := by
    ext y
    rw [gaussianBeamIntensity_eq_explicit hk hzR y z]
    congr 2
    ring
  have hI_diff : DifferentiableAt ℝ (fun y ↦ gaussianBeamIntensity k zR y z) x := by
    rw [hI_fun]
    have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x :=
      (hasStrictFDerivAt_norm_sq x).differentiableAt
    exact ((hnorm.const_mul _).exp).const_mul _
  have hgrad_phi_fun : (fun y ↦ ∇ (fun w ↦ gaussianBeamPhase k zR w z) y) =
      fun y ↦ (-k * z / (z ^ 2 + zR ^ 2)) • y :=
    funext fun y ↦ gaussianBeamPhase_gradient y z
  have hgrad_phi_diff :
      DifferentiableAt ℝ (fun y ↦ ∇ (fun w ↦ gaussianBeamPhase k zR w z) y) x := by
    rw [hgrad_phi_fun]
    have hid : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) x := differentiableAt_id
    exact hid.const_smul (-k * z / (z ^ 2 + zR ^ 2))
  have hdiv_grad_phi : divXY (fun y ↦ ∇ (fun w ↦ gaussianBeamPhase k zR w z) y) x =
      -2 * k * z / (z ^ 2 + zR ^ 2) := by
    rw [divXY_gradient_eq_laplacian_uncond]
    have hphi_fun : (fun w ↦ gaussianBeamPhase k zR w z) =
        fun w ↦ ((-k * z / (z ^ 2 + zR ^ 2)) / 2) * ‖w‖ ^ 2 +
          (Real.arctan (z / zR) + 3 * Real.pi / 2) := by
      ext w
      simp only [gaussianBeamPhase_def]
      field_simp [hD]
      ring
    let ρ : ℝ → ℝ := fun t ↦ ((-k * z / (z ^ 2 + zR ^ 2)) / 2) * t +
      (Real.arctan (z / zR) + 3 * Real.pi / 2)
    have hρ : ContDiff ℝ 2 ρ := (contDiff_const.mul contDiff_id).add contDiff_const
    have hd1 : deriv ρ (‖x‖ ^ 2) = (-k * z / (z ^ 2 + zR ^ 2)) / 2 := by
      have h := (((hasDerivAt_id (‖x‖ ^ 2)).const_mul
        ((-k * z / (z ^ 2 + zR ^ 2)) / 2)).add_const
        (Real.arctan (z / zR) + 3 * Real.pi / 2))
      simp [ρ]
    have hd2 : deriv (deriv ρ) (‖x‖ ^ 2) = 0 := by
      have hfun : deriv ρ = fun _ ↦ (-k * z / (z ^ 2 + zR ^ 2)) / 2 := by
        ext t
        have h := (((hasDerivAt_id t).const_mul
          ((-k * z / (z ^ 2 + zR ^ 2)) / 2)).add_const
          (Real.arctan (z / zR) + 3 * Real.pi / 2))
        simp [ρ]
      rw [hfun, deriv_const]
    rw [hphi_fun, hρ.laplacian_comp_norm_sq x, finrank_euclideanSpace_fin_two, hd1, hd2]
    ring
  have hgrad_I : ∇ (fun y ↦ gaussianBeamIntensity k zR y z) x =
      (-2 * k * zR / (z ^ 2 + zR ^ 2) * gaussianBeamIntensity k zR x z) • x := by
    let f : ℝ → ℝ := fun t ↦ (1 / (z ^ 2 + zR ^ 2)) * Real.exp (-k * zR / (z ^ 2 + zR ^ 2) * t)
    have hf : HasDerivAt f ((-k * zR / (z ^ 2 + zR ^ 2)) * f (‖x‖ ^ 2)) (‖x‖ ^ 2) := by
      have h := (((hasDerivAt_id (‖x‖ ^ 2)).const_mul
        (-k * zR / (z ^ 2 + zR ^ 2))).exp).const_mul (1 / (z ^ 2 + zR ^ 2))
      simpa [f, mul_assoc, mul_comm, mul_left_comm] using h
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add 2 0 x
    have hcomp :=
      (hf.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) hg).gradient
    have hfg : ∀ y, f (‖y‖ ^ 2) = gaussianBeamIntensity k zR y z :=
      fun y ↦ (congr_fun hI_fun y).symm
    have hfun2 : (fun y ↦ f (‖y‖ ^ 2)) = fun y ↦ gaussianBeamIntensity k zR y z := funext hfg
    rw [Function.comp_def, hfun2, hfg x] at hcomp
    rw [hcomp, smul_smul]
    congr 1
    ring
  have hI_derivZ : derivZ (gaussianBeamIntensity k zR) x z =
      gaussianBeamIntensity k zR x z *
        (-2 * z / (z ^ 2 + zR ^ 2) + 2 * k * z * zR * ‖x‖ ^ 2 / (z ^ 2 + zR ^ 2) ^ 2) := by
    rw [derivZ_apply]
    have hfun : gaussianBeamIntensity k zR x =
        fun s ↦ (s ^ 2 + zR ^ 2)⁻¹ * Real.exp (-k * zR * ‖x‖ ^ 2 * (s ^ 2 + zR ^ 2)⁻¹) := by
      ext s
      rw [gaussianBeamIntensity_eq_explicit hk hzR x s, one_div]
      congr 2
    have hD_deriv : HasDerivAt (fun s : ℝ ↦ s ^ 2 + zR ^ 2) (2 * z) z := by
      simpa using ((hasDerivAt_pow 2 z).add_const (zR ^ 2))
    have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + zR ^ 2)⁻¹) (-(2 * z) / (z ^ 2 + zR ^ 2) ^ 2) z :=
      hD_deriv.inv hD
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-k * zR * ‖x‖ ^ 2 * (s ^ 2 + zR ^ 2)⁻¹))
        (Real.exp (-k * zR * ‖x‖ ^ 2 * (z ^ 2 + zR ^ 2)⁻¹) *
          ((-k * zR * ‖x‖ ^ 2) * (-(2 * z) / (z ^ 2 + zR ^ 2) ^ 2))) z :=
      (hinv.const_mul (-k * zR * ‖x‖ ^ 2)).exp
    have hmul := hinv.fun_mul hexp
    rw [hfun]
    have hder : deriv (fun s ↦ (s ^ 2 + zR ^ 2)⁻¹ *
        Real.exp (-k * zR * ‖x‖ ^ 2 * (s ^ 2 + zR ^ 2)⁻¹)) z =
        -(2 * z) / (z ^ 2 + zR ^ 2) ^ 2 * Real.exp (-k * zR * ‖x‖ ^ 2 * (z ^ 2 + zR ^ 2)⁻¹) +
          (z ^ 2 + zR ^ 2)⁻¹ *
            (Real.exp (-k * zR * ‖x‖ ^ 2 * (z ^ 2 + zR ^ 2)⁻¹) *
              (-k * zR * ‖x‖ ^ 2 * (-(2 * z) / (z ^ 2 + zR ^ 2) ^ 2))) := hmul.deriv
    rw [hder]
    dsimp only
    field_simp [hD]
  rw [solvesTIEAt_iff, divXY_smul hI_diff hgrad_phi_diff, hdiv_grad_phi, hgrad_I,
    gaussianBeamPhase_gradient x z, hI_derivZ, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply, star_trivial]
  field_simp [hD]

/-- The normalized Gaussian beam pair `(gaussianBeamIntensityNorm k zR, gaussianBeamPhase k zR)`
solves the TIE everywhere on $\mathbb{R}^2 \times \mathbb{R}$ for $k > 0$, $z_R > 0$. -/
theorem gaussianBeamNorm_solvesTIE {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTIEAt k (gaussianBeamIntensityNorm k zR) (gaussianBeamPhase k zR) x z := by
  have hLHS_fun : (fun y ↦ gaussianBeamIntensityNorm k zR y z •
        ∇ (fun w ↦ gaussianBeamPhase k zR w z) y) =
      zR ^ 2 • fun y ↦ gaussianBeamIntensity k zR y z •
        ∇ (fun w ↦ gaussianBeamPhase k zR w z) y := by
    ext y
    rw [Pi.smul_apply, gaussianBeamIntensityNorm_eq_mul_gaussianBeamIntensity, mul_smul]
  have hdz : deriv (zR ^ 2 • gaussianBeamIntensity k zR x) z =
      zR ^ 2 * deriv (gaussianBeamIntensity k zR x) z := by
    change deriv (fun s ↦ zR ^ 2 * gaussianBeamIntensity k zR x s) z = _
    exact deriv_const_mul_field (zR ^ 2) (v := gaussianBeamIntensity k zR x)
  have hRHS_fun : gaussianBeamIntensityNorm k zR x =
      zR ^ 2 • gaussianBeamIntensity k zR x := by
    ext s
    exact gaussianBeamIntensityNorm_eq_mul_gaussianBeamIntensity k zR x s
  have htie := gaussianBeam_solvesTIE hk hzR x z
  rw [solvesTIEAt_iff] at htie ⊢
  rw [divXY_def, hLHS_fun, fderiv_const_smul_field (zR ^ 2), Pi.smul_apply, derivZ_apply,
    hRHS_fun, hdz]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (zR ^ 2 • (fderiv ℝ (fun y ↦ gaussianBeamIntensity k zR y z •
        ∇ (fun w ↦ gaussianBeamPhase k zR w z) y) x : _ →ₗ[ℝ] _)) = _
  rw [map_smul, smul_eq_mul, ← divXY_def, ← derivZ_apply, htie]
  ring

end GaussianBeam

end Papers.arxiv_2406_14143
