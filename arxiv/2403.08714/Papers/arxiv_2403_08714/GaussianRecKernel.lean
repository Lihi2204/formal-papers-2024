module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gesa Sarnighausen, Anne Wald, Alexander
   Meaney, "Dynamic computerized tomography using inexact models and motion estimation",
   arXiv:2403.08714 (v1), https://arxiv.org/abs/2403.08714v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08714.ApproximateInverse

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dynamic Fourier Slice Identity, Dawson's Integral, and Closed-Form Gaussian Kernel

This module formalizes under standard Lean axioms the deformed ray-normal geometry, angular
Wronskian, paper 1D/2D Fourier conventions, dynamic Radon Fourier slice theorem, analytical
reconstruction kernel, Dawson's integral, and closed-form 2D Gaussian reconstruction kernel for
affine deformations in dynamic computerized tomography from `arXiv:2403.08714v1`.

## Main declarations

- `Papers.arxiv_2403_08714.invTransposeTheta`,
  `Papers.arxiv_2403_08714.invTransposeThetaNormSq`,
  `Papers.arxiv_2403_08714.angularWronskian`: deformed ray normal $C_\theta^{-*} \theta$,
  explicit Cramer formula, strict norm positivity when $\det C_\theta \neq 0$, dot-product bridge
  to `linearInvProj`, and angular Wronskian $h(\theta)$.
- `Papers.arxiv_2403_08714.paperFourier2D`, `Papers.arxiv_2403_08714.paperFourier1D`,
  `Papers.arxiv_2403_08714.paperFourierInv1D`, `Papers.arxiv_2403_08714.rieszFilterInv1D`,
  `Papers.arxiv_2403_08714.paperFourier1D_dynamicPlanarRadon`,
  `Papers.arxiv_2403_08714.analyticRecKernel`: paper 2D/1D Fourier transforms, Riesz filter
  $\ell^{-1}$, dynamic Fourier slice identity, and analytical reconstruction kernel
  $\Psi_x(\theta, s)$ with shift equivariance `analyticRecKernel_planarTranslate`.
- `Papers.arxiv_2403_08714.dawsonIntegral`, `Papers.arxiv_2403_08714.gaussianRecKernel`,
  `Papers.arxiv_2403_08714.paperFourier2D_gaussianMollifierOrigin`,
  `Papers.arxiv_2403_08714.integral_Ioi_mul_cos_mul_exp_neg_sq`,
  `Papers.arxiv_2403_08714.analyticRecKernel_gaussianMollifierOrigin`,
  `Papers.arxiv_2403_08714.analyticRecKernel_gaussianMollifier2D`: Dawson's integral $D(s)$,
  odd parity and differential equation $D'(s) = 1 - 2 s D(s)$, 2D Gaussian Fourier transform,
  half-line oscillatory Gaussian integral, and exact closed-form Gaussian reconstruction kernel.

## Source correspondence

From `SWM_arxiv.tex` (`arXiv:2403.08714v1`):
- Section 2.3 (lines 1922--1958): `invTransposeTheta`,
  `invTransposeTheta_eq_cramer`, `invTransposeThetaNormSq`, `invTransposeThetaNormSq_pos`,
  `linearInvProj_eq_dot_invTransposeTheta`, `angularWronskian`, `angularWronskian_const_one`,
  `paperFourier2D`, `paperFourier1D`, `paperFourierInv1D`, `rieszFilterInv1D`,
  `paperFourier1D_dynamicPlanarRadon`, `analyticRecKernel`, `analyticRecKernel_planarTranslate`.
- Section 2.3 (lines 2241--2258): `dawsonIntegral`, `dawsonIntegral_zero`, `dawsonIntegral_neg`,
  `hasDerivAt_dawsonIntegral`, `gaussianRecKernel`, `paperFourier2D_gaussianMollifierOrigin`,
  `integral_Ioi_mul_cos_mul_exp_neg_sq`, `analyticRecKernel_gaussianMollifierOrigin`,
  `analyticRecKernel_gaussianMollifier2D`.

## Formalization Notes

None in this module (the single-covering hypothesis analysis and winding-number-two counterexample
for the backprojection identity $(R^\Gamma)^* \Psi_x = \delta_x$ are formalized in
`Papers/arxiv_2403_08714/DynamicRadonInversion.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2403_08714

open MeasureTheory Filter Set
open scoped ENNReal Matrix Topology FourierTransform RealInnerProductSpace

/-! ### Deformed Ray Normal, Angular Wronskian, Paper Fourier Conventions, and Slice Identity -/

section DeformedNormalAndFourierSlice

/-- Deformed ray-normal vector $C^{-*} \theta(\varphi) = (C^{-1})^\top (\cos\varphi, \sin\varphi)$
for $C \in \mathbb{R}^{2 \times 2}$ and scan angle $\varphi \in \mathbb{R}$. -/
noncomputable def invTransposeTheta (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) : ℝ × ℝ :=
  ((C⁻¹)ᵀ 0 0 * Real.cos φ + (C⁻¹)ᵀ 0 1 * Real.sin φ,
    (C⁻¹)ᵀ 1 0 * Real.cos φ + (C⁻¹)ᵀ 1 1 * Real.sin φ)

lemma invTransposeTheta_def (C : Matrix (Fin 2) (Fin 2) ℝ) :
    invTransposeTheta C = fun φ : ℝ ↦
      ((C⁻¹)ᵀ 0 0 * Real.cos φ + (C⁻¹)ᵀ 0 1 * Real.sin φ,
        (C⁻¹)ᵀ 1 0 * Real.cos φ + (C⁻¹)ᵀ 1 1 * Real.sin φ) := rfl

@[simp, grind =]
theorem invTransposeTheta_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    invTransposeTheta C φ =
      ((C⁻¹)ᵀ 0 0 * Real.cos φ + (C⁻¹)ᵀ 0 1 * Real.sin φ,
        (C⁻¹)ᵀ 1 0 * Real.cos φ + (C⁻¹)ᵀ 1 1 * Real.sin φ) := rfl

theorem invTransposeTheta_fst (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    (invTransposeTheta C φ).1 = (C⁻¹)ᵀ 0 0 * Real.cos φ + (C⁻¹)ᵀ 0 1 * Real.sin φ := rfl

theorem invTransposeTheta_snd (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    (invTransposeTheta C φ).2 = (C⁻¹)ᵀ 1 0 * Real.cos φ + (C⁻¹)ᵀ 1 1 * Real.sin φ := rfl

/-- Matrix-vector representation of `invTransposeTheta` via `(C⁻¹)ᵀ *ᵥ ![cos φ, sin φ]`. -/
theorem invTransposeTheta_eq_mulVec (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    invTransposeTheta C φ =
      (((C⁻¹)ᵀ *ᵥ ![Real.cos φ, Real.sin φ]) 0, ((C⁻¹)ᵀ *ᵥ ![Real.cos φ, Real.sin φ]) 1) := by
  ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit $2 \times 2$ Cramer formula for `invTransposeTheta`. -/
theorem invTransposeTheta_eq_cramer (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    invTransposeTheta C φ =
      ((C 1 1 * Real.cos φ - C 1 0 * Real.sin φ) / C.det,
        (-C 0 1 * Real.cos φ + C 0 0 * Real.sin φ) / C.det) := by
  ext <;>
    simp [Matrix.inv_def, Matrix.adjugate_fin_two, div_eq_inv_mul] <;>
    ring

/-- With the identity matrix $C = 1$, `invTransposeTheta` is the unit vector $\theta(\varphi)$. -/
@[grind =]
theorem invTransposeTheta_one (φ : ℝ) :
    invTransposeTheta 1 φ = (Real.cos φ, Real.sin φ) := by
  ext <;> simp

/-- Squared Euclidean norm $\|C^{-*} \theta(\varphi)\|^2$ of `invTransposeTheta`. -/
noncomputable def invTransposeThetaNormSq (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) : ℝ :=
  (invTransposeTheta C φ).1 ^ 2 + (invTransposeTheta C φ).2 ^ 2

lemma invTransposeThetaNormSq_def (C : Matrix (Fin 2) (Fin 2) ℝ) :
    invTransposeThetaNormSq C =
      fun φ : ℝ ↦ (invTransposeTheta C φ).1 ^ 2 + (invTransposeTheta C φ).2 ^ 2 := rfl

@[simp, grind =]
theorem invTransposeThetaNormSq_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    invTransposeThetaNormSq C φ =
      (invTransposeTheta C φ).1 ^ 2 + (invTransposeTheta C φ).2 ^ 2 := rfl

/-- Bridge identifying `invTransposeThetaNormSq` with the $\ell^2$-norm squared on `WithLp 2`. -/
theorem invTransposeThetaNormSq_eq_norm_sq_toLp (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    invTransposeThetaNormSq C φ = ‖WithLp.toLp 2 (invTransposeTheta C φ)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [invTransposeThetaNormSq_apply, Real.norm_eq_abs, sq_abs]

/-- With the identity matrix $C = 1$, `invTransposeThetaNormSq` equals $1$. -/
@[grind =]
theorem invTransposeThetaNormSq_one (φ : ℝ) : invTransposeThetaNormSq 1 φ = 1 := by
  simp [invTransposeThetaNormSq_apply, Real.cos_sq_add_sin_sq]

theorem invTransposeThetaNormSq_nonneg (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    0 ≤ invTransposeThetaNormSq C φ := by
  rw [invTransposeThetaNormSq_apply]; positivity

/-- Strict positivity $0 < \|C^{-*} \theta(\varphi)\|^2$ whenever $\det C \neq 0$. -/
theorem invTransposeThetaNormSq_pos {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.det ≠ 0) (φ : ℝ) :
    0 < invTransposeThetaNormSq C φ := by
  by_contra hle
  push Not at hle
  rw [invTransposeThetaNormSq_apply] at hle
  have hu1 : (invTransposeTheta C φ).1 = 0 := by
    nlinarith [sq_nonneg (invTransposeTheta C φ).1, sq_nonneg (invTransposeTheta C φ).2]
  have hu2 : (invTransposeTheta C φ).2 = 0 := by
    nlinarith [sq_nonneg (invTransposeTheta C φ).1, sq_nonneg (invTransposeTheta C φ).2]
  have hc1 : C 1 1 * Real.cos φ - C 1 0 * Real.sin φ = 0 :=
    (div_eq_zero_iff.mp ((congr_arg Prod.fst (invTransposeTheta_eq_cramer C φ)).symm.trans
      hu1)).resolve_right hC
  have hc2 : -C 0 1 * Real.cos φ + C 0 0 * Real.sin φ = 0 :=
    (div_eq_zero_iff.mp ((congr_arg Prod.snd (invTransposeTheta_eq_cramer C φ)).symm.trans
      hu2)).resolve_right hC
  have hdet_cos : C.det * Real.cos φ = 0 := by
    rw [Matrix.det_fin_two]; linear_combination C 0 0 * hc1 + C 1 0 * hc2
  have hdet_sin : C.det * Real.sin φ = 0 := by
    rw [Matrix.det_fin_two]; linear_combination C 0 1 * hc1 + C 1 1 * hc2
  have hdet_sq : C.det ^ 2 = 0 := by
    linear_combination -C.det ^ 2 * Real.cos_sq_add_sin_sq φ +
      (C.det * Real.cos φ) * hdet_cos + (C.det * Real.sin φ) * hdet_sin
  exact hC (sq_eq_zero_iff.mp hdet_sq)

/-- Dot-product bridge $(C^{-1} x)^\top \theta(\varphi) = x^\top (C^{-*} \theta(\varphi))$
connecting `linearInvProj` and `invTransposeTheta`. -/
theorem linearInvProj_eq_dot_invTransposeTheta (C : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ)
    (φ : ℝ) :
    linearInvProj C x φ = x.1 * (invTransposeTheta C φ).1 + x.2 * (invTransposeTheta C φ).2 := by
  simp only [linearInvProj_apply, planarAffineInv_fst, planarAffineInv_snd, invTransposeTheta_fst,
    invTransposeTheta_snd, Matrix.transpose_apply]
  ring

/-- Decomposition $(\Gamma_\varphi^{-1} y)^\top \theta(\varphi) =
y^\top (C^{-*} \theta(\varphi)) - (C^{-1} b)^\top \theta(\varphi)$ of `affineInvProj`. -/
theorem affineInvProj_eq_dot_sub_linearInvProj (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ)
    (φ : ℝ) :
    affineInvProj C b y φ =
      (y.1 * (invTransposeTheta C φ).1 + y.2 * (invTransposeTheta C φ).2) -
        linearInvProj C b φ := by
  calc
    affineInvProj C b y φ = affineInvProj C (0, 0) (y.1 - b.1, y.2 - b.2) φ := by
      simp [affineInvProj_apply, planarAffineInv_fst, planarAffineInv_snd]
    _ = affineInvProj C (0, 0) y φ - linearInvProj C b φ := affineInvProj_sub C (0, 0) y b φ
    _ = (y.1 * (invTransposeTheta C φ).1 + y.2 * (invTransposeTheta C φ).2) -
          linearInvProj C b φ := by
      rw [← linearInvProj_eq_affineInvProj_zero, linearInvProj_eq_dot_invTransposeTheta]

/-- Angular Wronskian
$h(\varphi) = (C_\varphi^{-*} \theta)_1 \partial_\varphi (C_\varphi^{-*} \theta)_2 -
(C_\varphi^{-*} \theta)_2 \partial_\varphi (C_\varphi^{-*} \theta)_1$ governing the angular rate of
the deformed ray normal. -/
noncomputable def angularWronskian (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) : ℝ :=
  (invTransposeTheta (C φ) φ).1 * deriv (fun ψ ↦ (invTransposeTheta (C ψ) ψ).2) φ -
    (invTransposeTheta (C φ) φ).2 * deriv (fun ψ ↦ (invTransposeTheta (C ψ) ψ).1) φ

lemma angularWronskian_def (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    angularWronskian C = fun φ : ℝ ↦
      (invTransposeTheta (C φ) φ).1 * deriv (fun ψ ↦ (invTransposeTheta (C ψ) ψ).2) φ -
        (invTransposeTheta (C φ) φ).2 * deriv (fun ψ ↦ (invTransposeTheta (C ψ) ψ).1) φ := rfl

@[simp low, grind =]
theorem angularWronskian_apply (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    angularWronskian C φ =
      (invTransposeTheta (C φ) φ).1 * deriv (fun ψ ↦ (invTransposeTheta (C ψ) ψ).2) φ -
        (invTransposeTheta (C φ) φ).2 * deriv (fun ψ ↦ (invTransposeTheta (C ψ) ψ).1) φ := rfl

theorem angularWronskian_eq_of_hasDerivAt {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {φ d₁ d₂ : ℝ}
    (hd₁ : HasDerivAt (fun ψ ↦ (invTransposeTheta (C ψ) ψ).1) d₁ φ)
    (hd₂ : HasDerivAt (fun ψ ↦ (invTransposeTheta (C ψ) ψ).2) d₂ φ) :
    angularWronskian C φ =
      (invTransposeTheta (C φ) φ).1 * d₂ - (invTransposeTheta (C φ) φ).2 * d₁ := by
  rw [angularWronskian_apply, hd₁.deriv, hd₂.deriv]

@[simp, grind =]
theorem angularWronskian_const_one (φ : ℝ) : angularWronskian (fun _ ↦ 1) φ = 1 := by
  have hd₁ : HasDerivAt (fun ψ ↦ (invTransposeTheta 1 ψ).1) (-Real.sin φ) φ := by
    simpa [invTransposeTheta_one] using Real.hasDerivAt_cos φ
  have hd₂ : HasDerivAt (fun ψ ↦ (invTransposeTheta 1 ψ).2) (Real.cos φ) φ := by
    simpa [invTransposeTheta_one] using Real.hasDerivAt_sin φ
  rw [angularWronskian_eq_of_hasDerivAt hd₁ hd₂, invTransposeTheta_one]
  linear_combination Real.cos_sq_add_sin_sq φ

/-- Two-dimensional Fourier transform $\mathcal{F} f(\xi) = \frac{1}{2\pi}
\int_{\mathbb{R} \times \mathbb{R}} f(x)\,e^{-i x^\top \xi}\,dx$ in the normalization of the source
paper. -/
noncomputable def paperFourier2D (f : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ x : ℝ × ℝ, (f x : ℂ) * Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ))

lemma paperFourier2D_def (f : ℝ × ℝ → ℝ) :
    paperFourier2D f = fun ξ : ℝ × ℝ ↦
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ x : ℝ × ℝ, (f x : ℂ) *
          Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) := rfl

@[simp low, grind =]
theorem paperFourier2D_apply (f : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ) :
    paperFourier2D f ξ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ x : ℝ × ℝ, (f x : ℂ) *
          Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) := rfl

/-- One-dimensional Fourier transform $\mathcal{F} g(\sigma) = \frac{1}{\sqrt{2\pi}}
\int_{\mathbb{R}} g(s)\,e^{-i s \sigma}\,ds$ in the normalization of the source paper. -/
noncomputable def paperFourier1D (g : ℝ → ℝ) (σ : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∫ s : ℝ, (g s : ℂ) * Complex.exp (-Complex.I * ((s * σ : ℝ) : ℂ))

lemma paperFourier1D_def (g : ℝ → ℝ) :
    paperFourier1D g = fun σ : ℝ ↦
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ s : ℝ, (g s : ℂ) * Complex.exp (-Complex.I * ((s * σ : ℝ) : ℂ)) := rfl

@[simp low, grind =]
theorem paperFourier1D_apply (g : ℝ → ℝ) (σ : ℝ) :
    paperFourier1D g σ =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ s : ℝ, (g s : ℂ) * Complex.exp (-Complex.I * ((s * σ : ℝ) : ℂ)) := rfl

/-- One-dimensional inverse Fourier transform $\mathcal{F}^{-1} G(s) = \frac{1}{\sqrt{2\pi}}
\int_{\mathbb{R}} G(\sigma)\,e^{i s \sigma}\,d\sigma$. -/
noncomputable def paperFourierInv1D (G : ℝ → ℂ) (s : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∫ σ : ℝ, G σ * Complex.exp (Complex.I * ((s * σ : ℝ) : ℂ))

lemma paperFourierInv1D_def (G : ℝ → ℂ) :
    paperFourierInv1D G = fun s : ℝ ↦
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ σ : ℝ, G σ * Complex.exp (Complex.I * ((s * σ : ℝ) : ℂ)) := rfl

@[simp low, grind =]
theorem paperFourierInv1D_apply (G : ℝ → ℂ) (s : ℝ) :
    paperFourierInv1D G s =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ σ : ℝ, G σ * Complex.exp (Complex.I * ((s * σ : ℝ) : ℂ)) := rfl

/-- One-dimensional inverse Riesz filter $\ell^{-1} g(s) = \mathrm{Re}\,\mathcal{F}^{-1}(\sigma
\mapsto |\sigma| \mathcal{F} g(\sigma))(s)$ characterized by $\mathcal{F}(\ell^{-1} g)(\sigma) =
|\sigma| \mathcal{F} g(\sigma)$. -/
noncomputable def rieszFilterInv1D (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (paperFourierInv1D (fun σ ↦ ((|σ| : ℝ) : ℂ) * paperFourier1D g σ) s).re

lemma rieszFilterInv1D_def (g : ℝ → ℝ) :
    rieszFilterInv1D g = fun s : ℝ ↦
      (paperFourierInv1D (fun σ ↦ ((|σ| : ℝ) : ℂ) * paperFourier1D g σ) s).re := rfl

@[simp low, grind =]
theorem rieszFilterInv1D_apply (g : ℝ → ℝ) (s : ℝ) :
    rieszFilterInv1D g s =
      (paperFourierInv1D (fun σ ↦ ((|σ| : ℝ) : ℂ) * paperFourier1D g σ) s).re := rfl

private lemma norm_cexp_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Conjugate symmetry $\mathcal{F} f(-\xi) = \overline{\mathcal{F} f(\xi)}$ of `paperFourier2D`
for real-valued densities $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
theorem paperFourier2D_neg (f : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ) :
    paperFourier2D f (-ξ) = star (paperFourier2D f ξ) := by
  rw [paperFourier2D_apply, paperFourier2D_apply]
  change _ = (starRingEnd ℂ) _
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj]
  congr 1 with x
  change (f x : ℂ) * Complex.exp (-Complex.I * ((x.1 * (-ξ).1 + x.2 * (-ξ).2 : ℝ) : ℂ)) =
    (starRingEnd ℂ) ((f x : ℂ) * Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)))
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal]
  congr 2
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

lemma integral_comp_planarAffineMap_complex {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : C.det ≠ 0) (b : ℝ × ℝ) {H : ℝ × ℝ → ℂ} (hH : Integrable H volume) :
    (∫ x : ℝ × ℝ, H (planarAffineMap C b x)) =
      ((|C.det|⁻¹ : ℝ) : ℂ) * ∫ y : ℝ × ℝ, H y := by
  have hre_comp : Integrable (fun x : ℝ × ℝ ↦ (H (planarAffineMap C b x)).re) volume :=
    (integrable_comp_planarAffineMap_iff hC b (fun y ↦ (H y).re)).mpr
      (Complex.reCLM.integrable_comp hH)
  have him_comp : Integrable (fun x : ℝ × ℝ ↦ (H (planarAffineMap C b x)).im) volume :=
    (integrable_comp_planarAffineMap_iff hC b (fun y ↦ (H y).im)).mpr
      (Complex.imCLM.integrable_comp hH)
  have hH_comp : Integrable (fun x : ℝ × ℝ ↦ H (planarAffineMap C b x)) volume := by
    refine ((Complex.ofRealCLM.integrable_comp hre_comp).add
      ((Complex.ofRealCLM.integrable_comp him_comp).smul Complex.I)).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      mul_comm Complex.I, Complex.re_add_im]
  apply Complex.ext
  · have hl := (Complex.reCLM.integral_comp_comm hH_comp).symm
    have hr := (Complex.reCLM.integral_comp_comm hH).symm
    change (∫ x : ℝ × ℝ, H (planarAffineMap C b x)).re = _ at hl
    change (∫ y : ℝ × ℝ, H y).re = _ at hr
    rw [hl, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hr]
    simpa only [Complex.reCLM_apply] using integral_comp_planarAffineMap hC b (fun y ↦ (H y).re)
  · have hl := (Complex.imCLM.integral_comp_comm hH_comp).symm
    have hr := (Complex.imCLM.integral_comp_comm hH).symm
    change (∫ x : ℝ × ℝ, H (planarAffineMap C b x)).im = _ at hl
    change (∫ y : ℝ × ℝ, H y).im = _ at hr
    rw [hl, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hr]
    simpa only [Complex.imCLM_apply] using integral_comp_planarAffineMap hC b (fun y ↦ (H y).im)

/-- Dynamic Fourier projection-slice identity: for $f \in L^1(\mathbb{R} \times \mathbb{R})$ and
$\det C(\varphi) \neq 0$,
$\mathcal{F}(R^\Gamma f(\varphi, \cdot))(\sigma) = \frac{\sqrt{2\pi}}{|\det C(\varphi)|}
e^{i \sigma (C(\varphi)^{-1} b(\varphi))^\top \theta(\varphi)}
\mathcal{F} f(\sigma C(\varphi)^{-*} \theta(\varphi))$. -/
theorem paperFourier1D_dynamicPlanarRadon (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f volume) (φ : ℝ) (hCφ : (C φ).det ≠ 0) (σ : ℝ) :
    paperFourier1D (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ) σ =
      ((Real.sqrt (2 * Real.pi) / |(C φ).det| : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
        paperFourier2D f
          (σ * (invTransposeTheta (C φ) φ).1, σ * (invTransposeTheta (C φ) φ).2) := by
  let h : ℝ × ℝ → ℝ := f ∘ planarAffineMap (C φ) (b φ)
  have hh : Integrable h volume := (integrable_comp_planarAffineMap_iff hCφ (b φ) f).mpr hf
  have hrad_int : Integrable (MeasureTheory.planarRadonTransform h φ) volume :=
    MeasureTheory.integrable_planarRadonTransform hh φ
  have hang : (∫ s : ℝ, (MeasureTheory.planarRadonTransform h φ s : ℂ) *
      Complex.exp (-Complex.I * ((s * σ : ℝ) : ℂ))) =
      MeasureTheory.angularFourier1D
        (fun s : ℝ ↦ (MeasureTheory.planarRadonTransform h φ s : ℂ)) σ := by
    rw [MeasureTheory.angularFourier1D_apply]; congr 1 with s; congr 2; push_cast; ring
  let H : ℝ × ℝ → ℂ := fun y ↦
    (f y : ℂ) * Complex.exp (-Complex.I * ((σ * affineInvProj (C φ) (b φ) y φ : ℝ) : ℂ))
  have haff_cont : Continuous (fun y : ℝ × ℝ ↦ affineInvProj (C φ) (b φ) y φ) := by
    simp_rw [affineInvProj_def, planarAffineInv_fst, planarAffineInv_snd]; fun_prop
  have hH_int : Integrable H volume :=
    (Complex.ofRealCLM.integrable_comp hf).mul_bdd
      (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ ↦ (norm_cexp_neg_I_mul_ofReal _).le)
  have hpull_int : Integrable (fun x : ℝ × ℝ ↦ H (planarAffineMap (C φ) (b φ) x)) volume := by
    have hre := (integrable_comp_planarAffineMap_iff hCφ (b φ) (fun y ↦ (H y).re)).mpr
      (Complex.reCLM.integrable_comp hH_int)
    have him := (integrable_comp_planarAffineMap_iff hCφ (b φ) (fun y ↦ (H y).im)).mpr
      (Complex.imCLM.integrable_comp hH_int)
    refine ((Complex.ofRealCLM.integrable_comp hre).add
      ((Complex.ofRealCLM.integrable_comp him).smul Complex.I)).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      mul_comm Complex.I, Complex.re_add_im]
  have hang_eq : MeasureTheory.angularFourier1D
      (fun s : ℝ ↦ (MeasureTheory.planarRadonTransform h φ s : ℂ)) σ =
      ∫ x : ℝ × ℝ, H (planarAffineMap (C φ) (b φ) x) := by
    rw [MeasureTheory.angularFourier1D_ofReal_eq hrad_int σ,
      MeasureTheory.cosineFourierTransform1D_planarRadonTransform hh φ σ,
      MeasureTheory.sineFourierTransform1D_planarRadonTransform hh φ σ]
    apply Complex.ext
    · have hr := (Complex.reCLM.integral_comp_comm hpull_int).symm
      change (∫ x : ℝ × ℝ, H (planarAffineMap (C φ) (b φ) x)).re = _ at hr
      rw [hr]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_im, sub_zero]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [H, h, Function.comp_apply, Complex.reCLM_apply]
      rw [affineInvProj_planarAffineMap hCφ (b φ) x φ]
      have hexp : -Complex.I * ((σ * (x.1 * Real.cos φ + x.2 * Real.sin φ) : ℝ) : ℂ) =
          ((-(σ * (x.1 * Real.cos φ + x.2 * Real.sin φ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      simp [Real.cos_neg]
    · have hi := (Complex.imCLM.integral_comp_comm hpull_int).symm
      change (∫ x : ℝ × ℝ, H (planarAffineMap (C φ) (b φ) x)).im = _ at hi
      rw [hi]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_re, zero_add, zero_sub]
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [H, h, Function.comp_apply, Complex.imCLM_apply]
      rw [affineInvProj_planarAffineMap hCφ (b φ) x φ]
      have hexp : -Complex.I * ((σ * (x.1 * Real.cos φ + x.2 * Real.sin φ) : ℝ) : ℂ) =
          ((-(σ * (x.1 * Real.cos φ + x.2 * Real.sin φ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      simp [Real.sin_neg]
  rw [funext (dynamicPlanarRadon_def (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ),
    paperFourier1D_apply, hang, hang_eq, integral_comp_planarAffineMap_complex hCφ (b φ) hH_int]
  let ξ_φ : ℝ × ℝ := (σ * (invTransposeTheta (C φ) φ).1, σ * (invTransposeTheta (C φ) φ).2)
  have hH_split : ∀ y : ℝ × ℝ, H y =
      Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
        ((f y : ℂ) * Complex.exp (-Complex.I * ((y.1 * ξ_φ.1 + y.2 * ξ_φ.2 : ℝ) : ℂ))) := fun y ↦ by
    dsimp only [H, ξ_φ]
    rw [mul_left_comm, ← Complex.exp_add, affineInvProj_eq_dot_sub_linearInvProj]
    congr 3; push_cast; ring
  simp_rw [hH_split]
  rw [integral_const_mul, paperFourier2D_apply]
  let Iy := ∫ y : ℝ × ℝ,
    (f y : ℂ) * Complex.exp (-Complex.I * ((y.1 * ξ_φ.1 + y.2 * ξ_φ.2 : ℝ) : ℂ))
  change ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (((|(C φ).det|⁻¹ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) * Iy)) =
    ((Real.sqrt (2 * Real.pi) / |(C φ).det| : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * Iy)
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
  have hdet_ne : |(C φ).det| ≠ 0 := abs_ne_zero.mpr hCφ
  have hpref : (1 / Real.sqrt (2 * Real.pi)) * |(C φ).det|⁻¹ =
      (Real.sqrt (2 * Real.pi) / |(C φ).det|) * (1 / (2 * Real.pi)) := by
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt h2pi_pos.le
    calc
      (1 / Real.sqrt (2 * Real.pi)) * |(C φ).det|⁻¹ =
          (Real.sqrt (2 * Real.pi) / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
            |(C φ).det|⁻¹ := by field_simp [hsqrt_ne]
      _ = (Real.sqrt (2 * Real.pi) / |(C φ).det|) * (1 / (2 * Real.pi)) := by
          rw [hsq]; ring
  have hprefC : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((|(C φ).det|⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) / |(C φ).det| : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    exact_mod_cast hpref
  linear_combination Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
    Iy * hprefC

/-- Analytical dynamic reconstruction kernel
$\Psi_x(\varphi, s) = \frac{1}{4\pi} |\det C(\varphi)|^2 |h(\varphi)|\,
\ell^{-1}(R^\Gamma \delta_x(\varphi, \cdot))(s)$ associated with an affine motion $(C, b)$ and a
target profile $\delta_x : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def analyticRecKernel (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (δ_x : ℝ × ℝ → ℝ) (φ s : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * |(C φ).det| ^ 2 * |angularWronskian C φ| *
    rieszFilterInv1D (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) δ_x φ) s

lemma analyticRecKernel_def (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (δ_x : ℝ × ℝ → ℝ) :
    analyticRecKernel C b δ_x = fun φ s : ℝ ↦
      (1 / (4 * Real.pi)) * |(C φ).det| ^ 2 * |angularWronskian C φ| *
        rieszFilterInv1D (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) δ_x φ) s := rfl

@[simp low, grind =]
theorem analyticRecKernel_apply (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (δ_x : ℝ × ℝ → ℝ) (φ s : ℝ) :
    analyticRecKernel C b δ_x φ s =
      (1 / (4 * Real.pi)) * |(C φ).det| ^ 2 * |angularWronskian C φ| *
        rieszFilterInv1D (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) δ_x φ) s := rfl

/-- Translation equivariance of `rieszFilterInv1D`: shifting $g$ by $s_0$ shifts $\ell^{-1} g$ by
$s_0$. -/
theorem rieszFilterInv1D_sub_right (g : ℝ → ℝ) (s₀ s : ℝ) :
    rieszFilterInv1D (fun t ↦ g (t - s₀)) s = rieszFilterInv1D g (s - s₀) := by
  have hF : ∀ σ : ℝ, paperFourier1D (fun t ↦ g (t - s₀)) σ =
      Complex.exp (-Complex.I * ((s₀ * σ : ℝ) : ℂ)) * paperFourier1D g σ := fun σ ↦ by
    rw [paperFourier1D_apply, paperFourier1D_apply, ← integral_add_right_eq_self
      (fun t : ℝ ↦ (g (t - s₀) : ℂ) * Complex.exp (-Complex.I * ((t * σ : ℝ) : ℂ))) s₀]
    have hpt : ∀ t : ℝ, (g (t + s₀ - s₀) : ℂ) *
          Complex.exp (-Complex.I * (((t + s₀) * σ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((s₀ * σ : ℝ) : ℂ)) *
          ((g t : ℂ) * Complex.exp (-Complex.I * ((t * σ : ℝ) : ℂ))) := fun t ↦ by
      rw [add_sub_cancel_right, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hpt, integral_const_mul]; ring
  rw [rieszFilterInv1D_apply, rieszFilterInv1D_apply, paperFourierInv1D_apply,
    paperFourierInv1D_apply]
  congr 2
  refine integral_congr_ae (.of_forall fun σ ↦ ?_)
  dsimp only
  rw [hF σ, mul_assoc, mul_assoc, mul_comm (paperFourier1D g σ), ← mul_assoc (Complex.exp _),
    ← Complex.exp_add]
  have hexp : -Complex.I * ((s₀ * σ : ℝ) : ℂ) + Complex.I * ((s * σ : ℝ) : ℂ) =
      Complex.I * (((s - s₀) * σ : ℝ) : ℂ) := by push_cast; ring
  rw [hexp]; ring

/-- Shift equivariance of `dynamicPlanarRadon` under `planarTranslate x` when $\det C(\varphi)
\neq 0$. -/
theorem dynamicPlanarRadon_planarTranslate (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (x : ℝ × ℝ) (f : ℝ × ℝ → ℝ) {φ : ℝ} (hCφ : (C φ).det ≠ 0) (s : ℝ) :
    dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) (planarTranslate x f) φ s =
      dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ
        (s - linearInvProj (C φ) x φ) := by
  let v := planarAffineInv (C φ) (0, 0) x
  have hcomp : ((planarTranslate x f) ∘ planarAffineMap (C φ) (b φ)) =
      fun z : ℝ × ℝ ↦ (f ∘ planarAffineMap (C φ) (b φ)) (z.1 - v.1, z.2 - v.2) := by
    ext z; dsimp only [Function.comp_apply, planarTranslate_apply]; congr 1
    have hv := planarAffineMap_planarAffineInv hCφ (0, 0) x
    have hv1 := congr_arg Prod.fst hv
    have hv2 := congr_arg Prod.snd hv
    ext <;> simp only [planarAffineMap_fst, planarAffineMap_snd] at hv1 hv2 ⊢ <;> linarith
  have hsub : s - v.1 * Real.cos φ - v.2 * Real.sin φ = s - linearInvProj (C φ) x φ := by
    rw [linearInvProj_apply]; dsimp [v]; ring
  rw [dynamicPlanarRadon_def, dynamicPlanarRadon_def, hcomp,
    MeasureTheory.planarRadonTransform_translate, hsub]

/-- Shift intertwining of `analyticRecKernel`: for $\det C(\varphi) \neq 0$,
$\Psi_{T^x \delta_0}(\varphi, s) = (T^{(0, (C_\varphi^{-1} x)^\top \theta)} \Psi_{\delta_0})
(\varphi, s)$. -/
theorem analyticRecKernel_planarTranslate (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (x : ℝ × ℝ) (δ₀ : ℝ × ℝ → ℝ) {φ : ℝ} (hCφ : (C φ).det ≠ 0) (s : ℝ) :
    analyticRecKernel C b (planarTranslate x δ₀) φ s =
      sinogramShift C x (analyticRecKernel C b δ₀) φ s := by
  rw [analyticRecKernel_apply, sinogramShift_apply, analyticRecKernel_apply,
    funext (dynamicPlanarRadon_planarTranslate C b x δ₀ hCφ), rieszFilterInv1D_sub_right]

end DeformedNormalAndFourierSlice

/-! ### Dawson's Integral and Closed-Form Gaussian Reconstruction Kernel -/

section DawsonAndGaussianKernel

/-- Dawson's integral $D(s) = e^{-s^2} \int_0^s e^{t^2}\,dt$ on $\mathbb{R}$. -/
noncomputable def dawsonIntegral (s : ℝ) : ℝ :=
  Real.exp (-(s ^ 2)) * ∫ t in (0 : ℝ)..s, Real.exp (t ^ 2)

lemma dawsonIntegral_def :
    dawsonIntegral = fun s : ℝ ↦ Real.exp (-(s ^ 2)) * ∫ t in (0 : ℝ)..s, Real.exp (t ^ 2) := rfl

@[simp low, grind =]
theorem dawsonIntegral_apply (s : ℝ) :
    dawsonIntegral s = Real.exp (-(s ^ 2)) * ∫ t in (0 : ℝ)..s, Real.exp (t ^ 2) := rfl

@[simp, grind =]
theorem dawsonIntegral_zero : dawsonIntegral 0 = 0 := by simp [dawsonIntegral_apply]

/-- Odd parity $D(-s) = -D(s)$ of `dawsonIntegral`. -/
theorem dawsonIntegral_neg (s : ℝ) : dawsonIntegral (-s) = -dawsonIntegral s := by
  rw [dawsonIntegral_apply, dawsonIntegral_apply, neg_sq]
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun u : ℝ ↦ Real.exp (u ^ 2)) (a := (0 : ℝ)) (b := s)
  simp only [neg_sq, neg_zero] at hcomp
  rw [hcomp, intervalIntegral.integral_symm 0 (-s), mul_neg, neg_neg]

/-- Exact linear differential equation $D'(s) = 1 - 2 s D(s)$ of `dawsonIntegral`. -/
theorem hasDerivAt_dawsonIntegral (s : ℝ) :
    HasDerivAt dawsonIntegral (1 - 2 * s * dawsonIntegral s) s := by
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (t ^ 2)) := by fun_prop
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2))) (Real.exp (-(s ^ 2)) * (-(2 * s))) s := by
    have hpow := ((hasDerivAt_pow 2 s).neg).exp
    refine hpow.congr_deriv ?_
    simp only [Pi.neg_apply]; norm_num
  have hd2 : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)) (Real.exp (s ^ 2)) s :=
    (hexp_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  refine (hd1.mul hd2).congr_deriv ?_
  have hcancel : Real.exp (-(s ^ 2)) * Real.exp (s ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [dawsonIntegral_apply]; linear_combination hcancel

theorem deriv_dawsonIntegral (s : ℝ) :
    deriv dawsonIntegral s = 1 - 2 * s * dawsonIntegral s :=
  (hasDerivAt_dawsonIntegral s).deriv

theorem continuous_dawsonIntegral : Continuous dawsonIntegral :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_dawsonIntegral s).continuousAt

/-- Closed-form Gaussian dynamic reconstruction kernel
$\psi^\gamma(\varphi, s) = \frac{|\det C(\varphi)|\,|h(\varphi)|}{4 \pi^2 \gamma^2
\|C(\varphi)^{-*} \theta\|^2} \left(1 - \frac{\sqrt{2}\,[s + (C(\varphi)^{-1} b(\varphi))^\top
\theta]}{\gamma \|C(\varphi)^{-*} \theta\|} D\!\left(\frac{s + (C(\varphi)^{-1} b(\varphi))^\top
\theta}{\sqrt{2} \gamma \|C(\varphi)^{-*} \theta\|}\right)\right)$. -/
noncomputable def gaussianRecKernel (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ) (γ : ℝ)
    (φ s : ℝ) : ℝ :=
  let normTheta := Real.sqrt (invTransposeThetaNormSq (C φ) φ)
  let sShift := s + linearInvProj (C φ) (b φ) φ
  (|(C φ).det| * |angularWronskian C φ|) /
      (4 * Real.pi ^ 2 * γ ^ 2 * invTransposeThetaNormSq (C φ) φ) *
    (1 - (Real.sqrt 2 * sShift) / (γ * normTheta) *
      dawsonIntegral (sShift / (Real.sqrt 2 * γ * normTheta)))

lemma gaussianRecKernel_def (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ) (γ : ℝ) :
    gaussianRecKernel C b γ = fun φ s : ℝ ↦
      let normTheta := Real.sqrt (invTransposeThetaNormSq (C φ) φ)
      let sShift := s + linearInvProj (C φ) (b φ) φ
      (|(C φ).det| * |angularWronskian C φ|) /
          (4 * Real.pi ^ 2 * γ ^ 2 * invTransposeThetaNormSq (C φ) φ) *
        (1 - (Real.sqrt 2 * sShift) / (γ * normTheta) *
          dawsonIntegral (sShift / (Real.sqrt 2 * γ * normTheta))) := rfl

@[simp low, grind =]
theorem gaussianRecKernel_apply (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ) (γ : ℝ)
    (φ s : ℝ) :
    gaussianRecKernel C b γ φ s =
      let normTheta := Real.sqrt (invTransposeThetaNormSq (C φ) φ)
      let sShift := s + linearInvProj (C φ) (b φ) φ
      (|(C φ).det| * |angularWronskian C φ|) /
          (4 * Real.pi ^ 2 * γ ^ 2 * invTransposeThetaNormSq (C φ) φ) *
        (1 - (Real.sqrt 2 * sShift) / (γ * normTheta) *
          dawsonIntegral (sShift / (Real.sqrt 2 * γ * normTheta))) := rfl

/-- Closed-form two-dimensional Fourier transform
$\mathcal{F} \delta_0^\gamma(\xi) = \frac{1}{2\pi} \exp\!\left(-\frac{\gamma^2 (\xi_1^2 +
\xi_2^2)}{2}\right)$ of `gaussianMollifierOrigin` for $\gamma > 0$. -/
theorem paperFourier2D_gaussianMollifierOrigin {γ : ℝ} (hγ : 0 < γ) (ξ : ℝ × ℝ) :
    paperFourier2D (gaussianMollifierOrigin γ) ξ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-(((γ ^ 2 * (ξ.1 ^ 2 + ξ.2 ^ 2)) / 2 : ℝ) : ℂ)) := by
  let a : ℝ := 1 / (2 * γ ^ 2)
  have ha : 0 < a := by positivity
  have ha_re : 0 < (a : ℂ).re := by simpa using ha
  let F : ℝ → ℝ → ℂ := fun ω t ↦
    Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ)) * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)
  have h1D : ∀ ω : ℝ, ∫ t : ℝ, F ω t =
      (Real.pi / (a : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((-ω : ℝ) : ℂ) ^ 2 / (4 * (a : ℂ))) :=
    fun ω ↦ fourierIntegral_gaussian ha_re ((-ω : ℝ) : ℂ)
  have hpt : ∀ x : ℝ × ℝ,
      (gaussianMollifierOrigin γ x : ℂ) *
          Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) =
        ((1 / (2 * Real.pi * γ ^ 2) : ℝ) : ℂ) * (F ξ.1 x.1 * F ξ.2 x.2) := fun x ↦ by
    change (gaussianMollifier2D γ x (0, 0) : ℂ) * _ = _
    rw [gaussianMollifier2D_eq_mul_exp]
    simp only [sub_zero, F, Complex.ofReal_mul]
    have hexp1 : ((Real.exp (-(1 / (2 * γ ^ 2)) * x.1 ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(a : ℂ) * (x.1 : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]; congr 1; dsimp [a]; push_cast; ring
    have hexp2 : ((Real.exp (-(1 / (2 * γ ^ 2)) * x.2 ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(a : ℂ) * (x.2 : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]; congr 1; dsimp [a]; push_cast; ring
    have hphase : Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-ξ.1 : ℝ) : ℂ) * (x.1 : ℂ)) *
          Complex.exp (Complex.I * ((-ξ.2 : ℝ) : ℂ) * (x.2 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp1, hexp2, hphase]; ring
  rw [paperFourier2D_apply]
  simp_rw [hpt, integral_const_mul]
  rw [Measure.volume_eq_prod, integral_prod_mul (F ξ.1) (F ξ.2), h1D ξ.1, h1D ξ.2]
  have hpi_a : (Real.pi : ℂ) / (a : ℂ) = ((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) := by
    dsimp [a]; push_cast; field_simp [hγ.ne']
  have h2piγ_ne : ((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hcpow_sq : ((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      ((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ h2piγ_ne, show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by ring,
      Complex.cpow_one]
  have hcancel : ((1 / (2 * Real.pi * γ ^ 2) : ℝ) : ℂ) * ((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) = 1 := by
    have hreal : (1 / (2 * Real.pi * γ ^ 2)) * (2 * Real.pi * γ ^ 2) = 1 :=
      one_div_mul_cancel (by positivity)
    exact_mod_cast hreal
  rw [hpi_a]
  calc
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (((1 / (2 * Real.pi * γ ^ 2) : ℝ) : ℂ) *
        ((((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * _) *
          (((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * _))) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (((1 / (2 * Real.pi * γ ^ 2) : ℝ) : ℂ) *
          (((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            ((2 * Real.pi * γ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ))) *
        (Complex.exp (-((-ξ.1 : ℝ) : ℂ) ^ 2 / (4 * (a : ℂ))) *
          Complex.exp (-((-ξ.2 : ℝ) : ℂ) ^ 2 / (4 * (a : ℂ)))) := by ring
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (-(((γ ^ 2 * (ξ.1 ^ 2 + ξ.2 ^ 2)) / 2 : ℝ) : ℂ)) := by
      rw [hcpow_sq, hcancel, mul_one, ← Complex.exp_add]
      congr 2; dsimp [a]; push_cast; field_simp [hγ.ne']; ring

private lemma tendsto_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun σ : ℝ ↦ Real.exp (-(a * σ ^ 2))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_const_mul_atTop_of_pos ha).mpr ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_id)))

private lemma integrableOn_Ioi_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun σ : ℝ ↦ σ * Real.exp (-(a * σ ^ 2))) (Ioi 0) volume := by
  let g : ℝ → ℝ := fun σ ↦ -(1 / (2 * a)) * Real.exp (-(a * σ ^ 2))
  have hderiv : ∀ σ : ℝ, HasDerivAt g (σ * Real.exp (-(a * σ ^ 2))) σ := fun σ ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ -(a * x ^ 2)) (-(a * (2 * σ))) σ :=
      (((hasDerivAt_pow 2 σ).const_mul a).neg).congr_deriv (by ring)
    refine (hp.exp.const_mul (-(1 / (2 * a)))).congr_deriv ?_
    field_simp [ha.ne']
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (tendsto_exp_neg_mul_sq_atTop ha).const_mul (-(1 / (2 * a)))
  exact integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
    (fun σ _ ↦ hderiv σ) (fun σ hσ ↦ mul_nonneg (mem_Ioi.mp hσ).le (Real.exp_pos _).le) hg_lim

/-- Oscillatory half-line Gaussian integral identity: for $a > 0$ and $u \in \mathbb{R}$,
$\int_0^\infty \sigma \cos(\sigma u)\,e^{-a \sigma^2}\,d\sigma =
\frac{1}{2a}\left(1 - \frac{u}{\sqrt{a}}\,D\!\left(\frac{u}{2\sqrt{a}}\right)\right)$. -/
theorem integral_Ioi_mul_cos_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ σ in Ioi (0 : ℝ), σ * Real.cos (σ * u) * Real.exp (-(a * σ ^ 2))) =
      (1 / (2 * a)) * (1 - (u / Real.sqrt a) * dawsonIntegral (u / (2 * Real.sqrt a))) := by
  let μI : Measure ℝ := volume.restrict (Ioi 0)
  let J : ℝ → ℝ := fun x ↦ ∫ σ in Ioi (0 : ℝ), Real.sin (σ * x) * Real.exp (-(a * σ ^ 2))
  let C_int : ℝ → ℝ :=
    fun x ↦ ∫ σ in Ioi (0 : ℝ), σ * Real.cos (σ * x) * Real.exp (-(a * σ ^ 2))
  have hexp_int : Integrable (fun σ : ℝ ↦ Real.exp (-(a * σ ^ 2))) μI :=
    ((integrable_exp_neg_mul_sq ha).integrableOn).congr (.of_forall fun σ ↦ by simp [neg_mul])
  have hbound_int : Integrable (fun σ : ℝ ↦ σ * Real.exp (-(a * σ ^ 2))) μI :=
    integrableOn_Ioi_mul_exp_neg_sq ha
  have hsin_int : ∀ x : ℝ, Integrable (fun σ : ℝ ↦ Real.sin (σ * x) * Real.exp (-(a * σ ^ 2)))
      μI := fun x ↦ by
    have hbd : ∀ σ : ℝ, ‖Real.sin (σ * x)‖ ≤ (1 : ℝ) := fun σ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    exact hexp_int.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall hbd)
  have hcos_int : ∀ x : ℝ,
      Integrable (fun σ : ℝ ↦ σ * Real.cos (σ * x) * Real.exp (-(a * σ ^ 2))) μI := fun x ↦ by
    have hbd : ∀ σ : ℝ, ‖Real.cos (σ * x)‖ ≤ (1 : ℝ) := fun σ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    exact (hbound_int.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall hbd)).congr (.of_forall fun σ ↦ by ring)
  have hJ_deriv : ∀ x : ℝ, HasDerivAt J (C_int x) x := fun x ↦ by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y σ ↦ Real.sin (σ * y) * Real.exp (-(a * σ ^ 2)))
      (F' := fun y σ ↦ σ * Real.cos (σ * y) * Real.exp (-(a * σ ^ 2)))
      (bound := fun σ ↦ σ * Real.exp (-(a * σ ^ 2)))
      (s := univ) univ_mem
      (Eventually.of_forall fun y ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (hsin_int x) (Continuous.aestronglyMeasurable (by fun_prop))
      ?h_bd hbound_int ?h_df).2
    case h_bd =>
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ y _
      have hσp : 0 < σ := mem_Ioi.mp hσ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hσp, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hσp.le (Real.abs_cos_le_one _)) (Real.exp_pos _).le
    case h_df =>
      refine Eventually.of_forall fun σ y _ ↦ ?_
      have hs : HasDerivAt (fun z : ℝ ↦ Real.sin (σ * z)) (Real.cos (σ * y) * (σ * 1)) y :=
        (Real.hasDerivAt_sin (σ * y)).comp y ((hasDerivAt_id' y).const_mul σ)
      exact (hs.mul_const (Real.exp (-(a * σ ^ 2)))).congr_deriv (by ring)
  have hIBP : ∀ x : ℝ, C_int x = (1 / (2 * a)) * (1 - x * J x) := fun x ↦ by
    let H : ℝ → ℝ := fun σ ↦ -(1 / (2 * a)) * Real.cos (σ * x) * Real.exp (-(a * σ ^ 2))
    let H' : ℝ → ℝ := fun σ ↦
      (x / (2 * a)) * (Real.sin (σ * x) * Real.exp (-(a * σ ^ 2))) +
        σ * Real.cos (σ * x) * Real.exp (-(a * σ ^ 2))
    have hH_deriv : ∀ σ ∈ Ici (0 : ℝ), HasDerivAt H (H' σ) σ := fun σ _ ↦ by
      have hc : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * a)) * Real.cos (t * x))
          (-(1 / (2 * a)) * (-Real.sin (σ * x) * (1 * x))) σ :=
        ((Real.hasDerivAt_cos (σ * x)).comp σ ((hasDerivAt_id' σ).mul_const x)).const_mul
          (-(1 / (2 * a)))
      have hp : HasDerivAt (fun t : ℝ ↦ -(a * t ^ 2)) (-(a * (2 * σ))) σ :=
        (((hasDerivAt_pow 2 σ).const_mul a).neg).congr_deriv (by ring)
      refine (hc.mul hp.exp).congr_deriv ?_
      dsimp [H']; field_simp [ha.ne']
    have hH'_int : IntegrableOn H' (Ioi 0) volume :=
      ((hsin_int x).const_mul (x / (2 * a))).add (hcos_int x)
    have hH_lim : Tendsto H atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun σ ↦ ?_)
        (by simpa only [mul_zero] using (tendsto_exp_neg_mul_sq_atTop ha).const_mul (1 / (2 * a)))
      change |H σ| ≤ (1 / (2 * a)) * Real.exp (-(a * σ ^ 2))
      dsimp [H]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)),
        abs_of_pos (Real.exp_pos _)]
      have h1 : (1 / (2 * a)) * |Real.cos (σ * x)| ≤ 1 / (2 * a) :=
        mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one (σ * x))
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hH'_int hH_lim
    have hH0 : H 0 = -(1 / (2 * a)) := by simp [H]
    rw [hH0, sub_neg_eq_add, zero_add] at hftc
    have hsplit : (∫ σ in Ioi (0 : ℝ), H' σ) = (x / (2 * a)) * J x + C_int x := by
      dsimp [H', J, C_int]
      rw [integral_add ((hsin_int x).const_mul (x / (2 * a))) (hcos_int x), integral_const_mul]
    rw [hsplit] at hftc
    field_simp [ha.ne'] at hftc ⊢; linarith
  let G : ℝ → ℝ := fun x ↦
    Real.exp (x ^ 2 / (4 * a)) * J x - (1 / (2 * a)) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2 / (4 * a))
  have hG_deriv : ∀ x : ℝ, HasDerivAt G 0 x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (4 * a)) (x / (2 * a)) x :=
      ((hasDerivAt_pow 2 x).div_const (4 * a)).congr_deriv (by field_simp [ha.ne']; ring)
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (t ^ 2 / (4 * a))) := by fun_prop
    have hi : HasDerivAt (fun y : ℝ ↦ (1 / (2 * a)) *
        ∫ t in (0 : ℝ)..y, Real.exp (t ^ 2 / (4 * a)))
        ((1 / (2 * a)) * Real.exp (x ^ 2 / (4 * a))) x :=
      ((hcont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (1 / (2 * a))
    refine ((hp.exp.mul (hJ_deriv x)).sub hi).congr_deriv ?_
    rw [hIBP x]; field_simp [ha.ne']; ring
  have hG_eq : G u = G 0 :=
    is_const_of_deriv_eq_zero (fun x ↦ (hG_deriv x).differentiableAt)
      (fun x ↦ (hG_deriv x).deriv) u 0
  have hJu_eq : Real.exp (u ^ 2 / (4 * a)) * J u =
      (1 / (2 * a)) * ∫ t in (0 : ℝ)..u, Real.exp (t ^ 2 / (4 * a)) := by
    have hG0 : G 0 = 0 := by simp [G, J]
    exact sub_eq_zero.mp (hG_eq.trans hG0)
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let c : ℝ := (2 * Real.sqrt a)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by positivity)
  have hchg : (∫ t in (0 : ℝ)..u, Real.exp (t ^ 2 / (4 * a))) =
      (2 * Real.sqrt a) * ∫ τ in (0 : ℝ)..(u / (2 * Real.sqrt a)), Real.exp (τ ^ 2) := by
    have hpt : ∀ t : ℝ, Real.exp (t ^ 2 / (4 * a)) = Real.exp ((c * t) ^ 2) := fun t ↦ by
      congr 1; dsimp [c]; rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt ha.le]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_comp_mul_left (fun τ : ℝ ↦ Real.exp (τ ^ 2)) hc]
    simp [c, smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hJu : J u = (1 / Real.sqrt a) * dawsonIntegral (u / (2 * Real.sqrt a)) := by
    have hexp_inv : (Real.exp (u ^ 2 / (4 * a)))⁻¹ =
        Real.exp (-((u / (2 * Real.sqrt a)) ^ 2)) := by
      rw [← Real.exp_neg]; congr 1; rw [div_pow, mul_pow, Real.sq_sqrt ha.le]; ring
    have hcoef : (1 / (2 * a)) * (2 * Real.sqrt a) = 1 / Real.sqrt a := by
      have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
      calc
        (1 / (2 * a)) * (2 * Real.sqrt a) =
            (1 / (2 * (Real.sqrt a * Real.sqrt a))) * (2 * Real.sqrt a) := by rw [hsq]
        _ = 1 / Real.sqrt a := by field_simp [hsqrt_pos.ne']
    calc
      J u = (Real.exp (u ^ 2 / (4 * a)))⁻¹ * (Real.exp (u ^ 2 / (4 * a)) * J u) := by
        rw [inv_mul_cancel_left₀ (Real.exp_pos _).ne']
      _ = ((1 / (2 * a)) * (2 * Real.sqrt a)) *
            (Real.exp (-((u / (2 * Real.sqrt a)) ^ 2)) *
              ∫ τ in (0 : ℝ)..(u / (2 * Real.sqrt a)), Real.exp (τ ^ 2)) := by
        rw [hexp_inv, hJu_eq, hchg]; ring
      _ = (1 / Real.sqrt a) * dawsonIntegral (u / (2 * Real.sqrt a)) := by
        rw [hcoef, dawsonIntegral_apply]
  change C_int u = _
  rw [hIBP u, hJu]; ring

lemma integral_even_eq_two_mul_integral_Ioi {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (heven : ∀ σ : ℝ, g (-σ) = g σ) :
    (∫ σ : ℝ, g σ) = 2 * ∫ σ in Ioi (0 : ℝ), g σ := by
  rw [← setIntegral_univ, (Iic_union_Ioi (a := (0 : ℝ))).symm,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg_int.integrableOn
      hg_int.integrableOn]
  have hIic : (∫ σ in Iic (0 : ℝ), g σ) = ∫ σ in Ioi (0 : ℝ), g σ := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    have hneg := integral_neg_eq_self (fun σ : ℝ ↦ (Ioi (0 : ℝ)).indicator g σ) volume
    rw [integral_indicator measurableSet_Ioi] at hneg
    have hind : (fun σ : ℝ ↦ (Ioi (0 : ℝ)).indicator g (-σ)) = (Iio (0 : ℝ)).indicator g := by
      ext σ
      by_cases hσ : σ < 0
      · have hm1 : -σ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (neg_pos.mpr hσ)
        have hm2 : σ ∈ Iio (0 : ℝ) := mem_Iio.mpr hσ
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, heven]
      · have hm1 : -σ ∉ Ioi (0 : ℝ) := fun h ↦ hσ (neg_pos.mp (mem_Ioi.mp h))
        have hm2 : σ ∉ Iio (0 : ℝ) := hσ
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [hind, integral_indicator measurableSet_Iio] at hneg
    exact hneg
  rw [hIic, two_mul]

/-- Closed-form evaluation of `analyticRecKernel` for the origin Gaussian mollifier
`gaussianMollifierOrigin γ` ($\gamma > 0$, $\det C(\varphi) \neq 0$):
`analyticRecKernel C b (gaussianMollifierOrigin γ) φ s = gaussianRecKernel C b γ φ s`. -/
theorem analyticRecKernel_gaussianMollifierOrigin (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (b : ℝ → ℝ × ℝ) {γ : ℝ} (hγ : 0 < γ) (φ : ℝ) (hCφ : (C φ).det ≠ 0) (s : ℝ) :
    analyticRecKernel C b (gaussianMollifierOrigin γ) φ s = gaussianRecKernel C b γ φ s := by
  let Nsq : ℝ := invTransposeThetaNormSq (C φ) φ
  have hNsq_pos : 0 < Nsq := invTransposeThetaNormSq_pos hCφ φ
  let normTheta : ℝ := Real.sqrt Nsq
  have hnorm_pos : 0 < normTheta := Real.sqrt_pos.mpr hNsq_pos
  let sShift : ℝ := s + linearInvProj (C φ) (b φ) φ
  let a : ℝ := γ ^ 2 * Nsq / 2
  have ha : 0 < a := by positivity
  have hslice : ∀ σ : ℝ,
      paperFourier1D (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ))
        (gaussianMollifierOrigin γ) φ) σ =
      ((1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
        Complex.exp (-((a * σ ^ 2 : ℝ) : ℂ)) := fun σ ↦ by
    have hint_orig : Integrable (gaussianMollifierOrigin γ) volume :=
      integrable_gaussianMollifier2D hγ (0, 0)
    rw [paperFourier1D_dynamicPlanarRadon C b hint_orig φ hCφ σ,
      paperFourier2D_gaussianMollifierOrigin hγ]
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
    have hdet_ne : |(C φ).det| ≠ 0 := abs_ne_zero.mpr hCφ
    have hpref : (Real.sqrt (2 * Real.pi) / |(C φ).det|) * (1 / (2 * Real.pi)) =
        1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|) := by
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt h2pi_pos.le
      calc
        (Real.sqrt (2 * Real.pi) / |(C φ).det|) * (1 / (2 * Real.pi)) =
            (Real.sqrt (2 * Real.pi) / |(C φ).det|) *
              (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) := by rw [hsq]
        _ = 1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|) := by field_simp [hsqrt_ne, hdet_ne]
    have hprefC : ((Real.sqrt (2 * Real.pi) / |(C φ).det| : ℝ) : ℂ) *
        ((1 / (2 * Real.pi) : ℝ) : ℂ) =
        ((1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|) : ℝ) : ℂ) := by exact_mod_cast hpref
    have hquad : (γ ^ 2 * ((σ * (invTransposeTheta (C φ) φ).1) ^ 2 +
        (σ * (invTransposeTheta (C φ) φ).2) ^ 2)) / 2 = a * σ ^ 2 := by
      dsimp [a, Nsq, invTransposeThetaNormSq]; ring
    rw [hquad]
    linear_combination Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
      Complex.exp (-((a * σ ^ 2 : ℝ) : ℂ)) * hprefC
  have habs_int : Integrable (fun σ : ℝ ↦ |σ| * Real.exp (-(a * σ ^ 2))) volume := by
    let g0 : ℝ → ℝ := fun σ ↦ |σ| * Real.exp (-(a * σ ^ 2))
    have hpos_on : IntegrableOn g0 (Ioi 0) volume :=
      (integrableOn_Ioi_mul_exp_neg_sq ha).congr_fun
        (fun σ hσ ↦ by dsimp [g0]; rw [abs_of_pos (mem_Ioi.mp hσ)]) measurableSet_Ioi
    have h1 : Integrable ((Ioi (0 : ℝ)).indicator g0) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hpos_on
    refine (h1.add h1.comp_neg).congr (.of_forall fun σ ↦ ?_)
    rcases lt_trichotomy 0 σ with hpos | rfl | hneg
    · have hm1 : σ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hpos
      have hm2 : -σ ∉ Ioi (0 : ℝ) := fun h ↦ by linarith [mem_Ioi.mp h]
      simp [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, g0]
    · simp [g0]
    · have hm1 : σ ∉ Ioi (0 : ℝ) := not_lt.mpr hneg.le
      have hm2 : -σ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (neg_pos.mpr hneg)
      simp [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, g0]
  have hriesz : rieszFilterInv1D
      (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ))
        (gaussianMollifierOrigin γ) φ) s =
      (1 / (2 * Real.pi * |(C φ).det|)) *
        ∫ σ : ℝ, |σ| * Real.cos (σ * sShift) * Real.exp (-(a * σ ^ 2)) := by
    let G0 : ℝ → ℂ := fun σ ↦
      ((|σ| * Real.exp (-(a * σ ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((σ * sShift : ℝ) : ℂ) * Complex.I)
    have hG_eq : ∀ σ : ℝ,
        ((|σ| : ℝ) : ℂ) *
          paperFourier1D (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ))
            (gaussianMollifierOrigin γ) φ) σ *
          Complex.exp (Complex.I * ((s * σ : ℝ) : ℂ)) =
        ((1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|) : ℝ) : ℂ) * G0 σ := fun σ ↦ by
      rw [hslice σ]
      have hexp_real : Complex.exp (-((a * σ ^ 2 : ℝ) : ℂ)) =
          ((Real.exp (-(a * σ ^ 2)) : ℝ) : ℂ) := by rw [Complex.ofReal_exp]; push_cast; rfl
      have hphase : Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((s * σ : ℝ) : ℂ)) =
          Complex.exp (((σ * sShift : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; dsimp [sShift]; push_cast; ring
      have hG0_mul : G0 σ = ((|σ| : ℝ) : ℂ) * ((Real.exp (-(a * σ ^ 2)) : ℝ) : ℂ) *
          Complex.exp (((σ * sShift : ℝ) : ℂ) * Complex.I) := by
        dsimp only [G0]; rw [Complex.ofReal_mul]
      rw [hG0_mul]
      calc
        ((|σ| : ℝ) : ℂ) * (((1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
            Complex.exp (-((a * σ ^ 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((s * σ : ℝ) : ℂ)) =
          ((1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|) : ℝ) : ℂ) *
            (((|σ| : ℝ) : ℂ) * Complex.exp (-((a * σ ^ 2 : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((s * σ : ℝ) : ℂ)))) := by ring
        _ = _ := by rw [hexp_real, hphase]
    have hG0_int : Integrable G0 volume :=
      (Complex.ofRealCLM.integrable_comp habs_int).mul_bdd
        (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    rw [rieszFilterInv1D_apply, paperFourierInv1D_apply]
    simp_rw [hG_eq, integral_const_mul, ← mul_assoc]
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
    have hdet_ne : |(C φ).det| ≠ 0 := abs_ne_zero.mpr hCφ
    have hcoef : (1 / Real.sqrt (2 * Real.pi)) * (1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|)) =
        1 / (2 * Real.pi * |(C φ).det|) := by
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt h2pi_pos.le
      calc
        (1 / Real.sqrt (2 * Real.pi)) * (1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|)) =
            1 / ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * |(C φ).det|) := by ring
        _ = 1 / (2 * Real.pi * |(C φ).det|) := by rw [hsq]
    have hcoefC : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ((1 / (Real.sqrt (2 * Real.pi) * |(C φ).det|) : ℝ) : ℂ) =
        ((1 / (2 * Real.pi * |(C φ).det|) : ℝ) : ℂ) := by exact_mod_cast hcoef
    rw [hcoefC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hre := (Complex.reCLM.integral_comp_comm hG0_int).symm
    change (∫ σ : ℝ, G0 σ).re = _ at hre
    rw [hre]
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    dsimp only [G0, Complex.reCLM_apply]
    rw [Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simp; ring
  have hcos_full_int : Integrable
      (fun σ : ℝ ↦ |σ| * Real.cos (σ * sShift) * Real.exp (-(a * σ ^ 2))) volume := by
    have hbd : ∀ σ : ℝ, ‖Real.cos (σ * sShift)‖ ≤ (1 : ℝ) := fun σ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    exact (habs_int.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall hbd)).congr (.of_forall fun σ ↦ by ring)
  have heven : ∀ σ : ℝ,
      |-σ| * Real.cos (-σ * sShift) * Real.exp (-(a * (-σ) ^ 2)) =
        |σ| * Real.cos (σ * sShift) * Real.exp (-(a * σ ^ 2)) := fun σ ↦ by
    rw [abs_neg, neg_mul, Real.cos_neg, neg_sq]
  have hIoi_eq : (∫ σ in Ioi (0 : ℝ), |σ| * Real.cos (σ * sShift) * Real.exp (-(a * σ ^ 2))) =
      ∫ σ in Ioi (0 : ℝ), σ * Real.cos (σ * sShift) * Real.exp (-(a * σ ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ by
      rw [abs_of_pos (mem_Ioi.mp hσ)]
  rw [analyticRecKernel_apply, hriesz, integral_even_eq_two_mul_integral_Ioi hcos_full_int heven,
    hIoi_eq, integral_Ioi_mul_cos_mul_exp_neg_sq ha sShift, gaussianRecKernel_apply]
  have hsqrt_a : Real.sqrt a = γ * normTheta / Real.sqrt 2 := by
    dsimp [a, normTheta]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]
  have harg1 : sShift / Real.sqrt a = (Real.sqrt 2 * sShift) / (γ * normTheta) := by
    rw [hsqrt_a]; field_simp [hγ.ne', hnorm_pos.ne']
  have harg2 : sShift / (2 * Real.sqrt a) = sShift / (Real.sqrt 2 * γ * normTheta) := by
    rw [hsqrt_a]
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    calc
      sShift / (2 * (γ * normTheta / Real.sqrt 2)) =
          sShift / ((Real.sqrt 2 * Real.sqrt 2) * (γ * normTheta / Real.sqrt 2)) := by rw [← h2]
      _ = sShift / (Real.sqrt 2 * γ * normTheta) := by
        field_simp [hγ.ne', hnorm_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  have hdet_ne : |(C φ).det| ≠ 0 := abs_ne_zero.mpr hCφ
  rw [harg1, harg2]
  dsimp [a, Nsq, normTheta, sShift]
  field_simp [Real.pi_ne_zero, hγ.ne', hNsq_pos.ne', hdet_ne]

end DawsonAndGaussianKernel

end Papers.arxiv_2403_08714
