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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2403_08714.GaussianRecKernel

import PaperLib.Analysis.RadonTransform.GaussianInversion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Dynamic Radon Inversion: Winding-Number-Two Counterexample and Sharp Repaired Theorem

This module formalizes under standard Lean axioms the smooth $2\pi$-periodic $SO(2)$ rigid-body
counterexample showing that the local hypotheses of the affine dynamic CT lemma in
`arXiv:2403.08714v1` allow multi-covering deformed ray-normal trajectories, together with the
deformed polar frequency map, its Jacobian determinant $\sigma\,h(\varphi)$, and the sharp
single-covering dynamic Radon inversion and mollified filtered backprojection reconstruction
theorems.

## Main declarations

- `Papers.arxiv_2403_08714.doubleSpeedRotation`,
  `Papers.arxiv_2403_08714.affineDynamicBackproj_doubleSpeedRotation_origin`: smooth
  $2\pi$-periodic $SO(2)$ rotation $C(\varphi) = R(\varphi)$ factoring smoothly through $S^1$
  with $\det C(\varphi) = 1$, $C(\varphi)^{-*} \theta(\varphi) = (\cos 2\varphi,
  \sin 2\varphi)$, $h(\varphi) = 2 \neq 0$, and $(R^\Gamma)^* \Psi_0^\gamma(0, 0) =
  2\,\delta_0^\gamma(0, 0) \neq \delta_0^\gamma(0, 0)$.
- `Papers.arxiv_2403_08714.deformedPolarMap`,
  `Papers.arxiv_2403_08714.deformedPolarDerivCLM`,
  `Papers.arxiv_2403_08714.hasFDerivAt_deformedPolarMap`,
  `Papers.arxiv_2403_08714.det_fderiv_deformedPolarMap`: deformed polar frequency map
  $(\sigma, \varphi) \mapsto \sigma\,C(\varphi)^{-*} \theta(\varphi)$, Fréchet derivative,
  and exact Jacobian determinant $\sigma\,h(\varphi)$.
- `Papers.arxiv_2403_08714.paperFourier2D_inversion`,
  `Papers.arxiv_2403_08714.affineDynamicBackproj_analyticRecKernel_eq`,
  `Papers.arxiv_2403_08714.affineDynamicBackproj_gaussianRecKernel_eq`,
  `Papers.arxiv_2403_08714.dynamicFBPRec_gaussianRecKernel_eq_integral`: 2D Fourier inversion in
  paper conventions, sharp single-covering dynamic Radon inversion $(R^\Gamma)^* \Psi_f = f$,
  repaired Gaussian kernel inversion, and full mollified dynamic FBP reconstruction.

## Source correspondence

From `SWM_arxiv.tex` (`arXiv:2403.08714v1`):
- Section 2.3 (lines 1922--1958): `doubleSpeedRotation`,
  `affineDynamicBackproj_doubleSpeedRotation_origin`, `deformedPolarMap`,
  `det_fderiv_deformedPolarMap`, `paperFourier2D_inversion`,
  `affineDynamicBackproj_analyticRecKernel_eq`,
  `affineDynamicBackproj_analyticRecKernel_gaussianMollifier2D`,
  `affineDynamicBackproj_gaussianRecKernel_eq`, `dynamicFBPRec_gaussianRecKernel_eq_integral`.

## Formalization Notes

In `arXiv:2403.08714v1`, Section 2.3, Lemma "Application to Affine Deformations in Dynamic CT"
(lines 1922--1952), the stated hypotheses ($C_\theta \in \mathbb{R}^{2
\times 2}$ continuously differentiable, $\det C_\theta \neq 0$, and $h(\theta) \neq 0$) omit
the global single-covering condition on the deformed unit-normal map $\theta \mapsto
C_\theta^{-*} \theta / \|C_\theta^{-*} \theta\|$ over $S^1$ from Section 4 of Hahn (2014).
Under `doubleSpeedRotation`, the deformed normal winds twice around $S^1$ and
$(R^\Gamma)^* \Psi_0^\gamma(0, 0) = (\pi \gamma^2)^{-1} = 2\,\delta_0^\gamma(0, 0) \neq
\delta_0^\gamma(0, 0)$ for every $\gamma > 0$
(`affineDynamicBackproj_doubleSpeedRotation_origin`). Imposing injectivity and full-measure image of
`deformedPolarMap C` on $(0, \infty) \times (0, 2\pi)$ restores exact inversion
(`affineDynamicBackproj_analyticRecKernel_eq`, `affineDynamicBackproj_gaussianRecKernel_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2403_08714

open MeasureTheory Filter Set
open scoped ENNReal Matrix Topology FourierTransform RealInnerProductSpace

/-! ### Winding-Number-Two Rigid-Body Counterexample and Sharp Repaired Dynamic Inversion -/

section CounterexampleAndRepairedInversion

private lemma norm_cexp_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Smooth $2\pi$-periodic $SO(2)$ rigid-body rotation $C(\varphi) = R(\varphi)$ whose deformed
ray normal $C(\varphi)^{-*} \theta(\varphi) = (\cos 2\varphi, \sin 2\varphi)$ winds twice around
$S^1$ as $\varphi$ traverses $[0, 2\pi]$. -/
noncomputable def doubleSpeedRotation (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos φ else -Real.sin φ)
    else (if j = 0 then Real.sin φ else Real.cos φ)

lemma doubleSpeedRotation_def (φ : ℝ) :
    doubleSpeedRotation φ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos φ else -Real.sin φ)
      else (if j = 0 then Real.sin φ else Real.cos φ) := rfl

@[simp, grind =] theorem doubleSpeedRotation_zero_zero (φ : ℝ) :
    doubleSpeedRotation φ 0 0 = Real.cos φ := rfl
@[simp, grind =] theorem doubleSpeedRotation_zero_one (φ : ℝ) :
    doubleSpeedRotation φ 0 1 = -Real.sin φ := rfl
@[simp, grind =] theorem doubleSpeedRotation_one_zero (φ : ℝ) :
    doubleSpeedRotation φ 1 0 = Real.sin φ := rfl
@[simp, grind =] theorem doubleSpeedRotation_one_one (φ : ℝ) :
    doubleSpeedRotation φ 1 1 = Real.cos φ := rfl

/-- `doubleSpeedRotation φ` factors smoothly through $\theta(\varphi) = (\cos\varphi, \sin\varphi)
\in S^1$, hence defines a single-valued smooth $SO(2)$ matrix field on $S^1$. -/
theorem doubleSpeedRotation_eq_unitNormal (φ : ℝ) :
    doubleSpeedRotation φ =
      (fun θ : ℝ × ℝ ↦ Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then θ.1 else -θ.2) else (if j = 0 then θ.2 else θ.1))
        (MeasureTheory.planarUnitNormal φ) := rfl

theorem contDiff_doubleSpeedRotation_entry (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun φ : ℝ ↦ doubleSpeedRotation φ i j) := by
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ ⊤ Real.cos; fun_prop
  · change ContDiff ℝ ⊤ (fun φ : ℝ ↦ -Real.sin φ); fun_prop
  · change ContDiff ℝ ⊤ Real.sin; fun_prop
  · change ContDiff ℝ ⊤ Real.cos; fun_prop

theorem periodic_doubleSpeedRotation : Function.Periodic doubleSpeedRotation (2 * Real.pi) := by
  intro φ; ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

@[simp, grind =]
theorem det_doubleSpeedRotation (φ : ℝ) : (doubleSpeedRotation φ).det = 1 := by
  rw [Matrix.det_fin_two]; simp; linear_combination Real.cos_sq_add_sin_sq φ

theorem transpose_mul_doubleSpeedRotation (φ : ℝ) :
    (doubleSpeedRotation φ)ᵀ * doubleSpeedRotation φ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq φ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq φ

/-- Deformed ray normal $C_{\theta(\varphi)}^{-*} \theta(\varphi) = (\cos 2\varphi, \sin 2\varphi)$
for `doubleSpeedRotation`. -/
@[grind =]
theorem invTransposeTheta_doubleSpeedRotation (φ : ℝ) :
    invTransposeTheta (doubleSpeedRotation φ) φ = (Real.cos (2 * φ), Real.sin (2 * φ)) := by
  rw [invTransposeTheta_eq_cramer, det_doubleSpeedRotation]
  have h2 : 2 * φ = φ + φ := by ring
  ext
  · simp [h2, Real.cos_add]
  · simp [h2, Real.sin_add]

/-- Unit norm squared $\|C_{\theta(\varphi)}^{-*} \theta(\varphi)\|^2 = 1$ for
`doubleSpeedRotation`. -/
@[grind =]
theorem invTransposeThetaNormSq_doubleSpeedRotation (φ : ℝ) :
    invTransposeThetaNormSq (doubleSpeedRotation φ) φ = 1 := by
  simp only [invTransposeThetaNormSq_apply, invTransposeTheta_doubleSpeedRotation]
  exact Real.cos_sq_add_sin_sq (2 * φ)

@[simp, grind =]
theorem angularWronskian_doubleSpeedRotation (φ : ℝ) :
    angularWronskian doubleSpeedRotation φ = 2 := by
  have h1 : (fun ψ : ℝ ↦ (invTransposeTheta (doubleSpeedRotation ψ) ψ).1) =
      fun ψ : ℝ ↦ Real.cos (2 * ψ) := by
    ext ψ; exact congr_arg Prod.fst (invTransposeTheta_doubleSpeedRotation ψ)
  have h2 : (fun ψ : ℝ ↦ (invTransposeTheta (doubleSpeedRotation ψ) ψ).2) =
      fun ψ : ℝ ↦ Real.sin (2 * ψ) := by
    ext ψ; exact congr_arg Prod.snd (invTransposeTheta_doubleSpeedRotation ψ)
  have hd₁ : HasDerivAt (fun ψ : ℝ ↦ (invTransposeTheta (doubleSpeedRotation ψ) ψ).1)
      (-2 * Real.sin (2 * φ)) φ := by
    rw [h1]
    exact ((Real.hasDerivAt_cos (2 * φ)).comp φ ((hasDerivAt_id' φ).const_mul 2)).congr_deriv
      (by ring)
  have hd₂ : HasDerivAt (fun ψ : ℝ ↦ (invTransposeTheta (doubleSpeedRotation ψ) ψ).2)
      (2 * Real.cos (2 * φ)) φ := by
    rw [h2]
    exact ((Real.hasDerivAt_sin (2 * φ)).comp φ ((hasDerivAt_id' φ).const_mul 2)).congr_deriv
      (by ring)
  rw [angularWronskian_eq_of_hasDerivAt hd₁ hd₂, invTransposeTheta_doubleSpeedRotation]
  linear_combination 2 * Real.cos_sq_add_sin_sq (2 * φ)

/-- Smooth $2\pi$-periodic $SO(2)$ rigid-body counterexample showing that without a global
single-covering condition on $C_\theta^{-*} \theta / \|C_\theta^{-*} \theta\|$, all hypotheses
($C^\infty$ entries, $\det C_\theta = 1 \neq 0$, $h(\theta) = 2 \neq 0$) hold while
$(R^\Gamma)^* \Psi_0^\gamma(0, 0) = (\pi \gamma^2)^{-1} = 2\,\delta_0^\gamma(0, 0) \neq
\delta_0^\gamma(0, 0)$ for every $\gamma > 0$. -/
theorem affineDynamicBackproj_doubleSpeedRotation_origin {γ : ℝ} (hγ : 0 < γ) :
    (∀ i j : Fin 2, ContDiff ℝ ⊤ (fun φ : ℝ ↦ doubleSpeedRotation φ i j)) ∧
      Function.Periodic doubleSpeedRotation (2 * Real.pi) ∧
      (∀ φ : ℝ, (doubleSpeedRotation φ).det = 1) ∧
      (∀ φ : ℝ, angularWronskian doubleSpeedRotation φ = 2) ∧
      affineDynamicBackproj doubleSpeedRotation (fun _ ↦ (0, 0))
          (analyticRecKernel doubleSpeedRotation (fun _ ↦ (0, 0)) (gaussianMollifierOrigin γ))
          (0, 0) = 1 / (Real.pi * γ ^ 2) ∧
      1 / (Real.pi * γ ^ 2) = 2 * gaussianMollifierOrigin γ (0, 0) ∧
      affineDynamicBackproj doubleSpeedRotation (fun _ ↦ (0, 0))
          (analyticRecKernel doubleSpeedRotation (fun _ ↦ (0, 0)) (gaussianMollifierOrigin γ))
          (0, 0) ≠ gaussianMollifierOrigin γ (0, 0) := by
  have hbp : affineDynamicBackproj doubleSpeedRotation (fun _ ↦ (0, 0))
      (analyticRecKernel doubleSpeedRotation (fun _ ↦ (0, 0)) (gaussianMollifierOrigin γ)) (0, 0) =
      1 / (Real.pi * γ ^ 2) := by
    rw [affineDynamicBackproj_apply]
    have hpt : ∀ φ : ℝ,
        |(doubleSpeedRotation φ).det|⁻¹ *
          analyticRecKernel doubleSpeedRotation (fun _ ↦ (0, 0)) (gaussianMollifierOrigin γ) φ
            (affineInvProj (doubleSpeedRotation φ) (0, 0) (0, 0) φ) =
          1 / (2 * Real.pi ^ 2 * γ ^ 2) := fun φ ↦ by
      have hdet : (doubleSpeedRotation φ).det ≠ 0 := by
        rw [det_doubleSpeedRotation]; exact one_ne_zero
      rw [analyticRecKernel_gaussianMollifierOrigin _ _ hγ φ hdet, gaussianRecKernel_apply,
        det_doubleSpeedRotation, angularWronskian_doubleSpeedRotation,
        invTransposeThetaNormSq_doubleSpeedRotation, ← linearInvProj_eq_affineInvProj_zero,
        linearInvProj_zero_point]
      simp only [abs_one, inv_one, one_mul, Real.sqrt_one, add_zero, zero_div, mul_zero,
        dawsonIntegral_zero, sub_zero, mul_one]
      rw [abs_of_pos zero_lt_two]
      field_simp [Real.pi_ne_zero, hγ.ne']; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero, hγ.ne']
  have h2moll : 1 / (Real.pi * γ ^ 2) = 2 * gaussianMollifierOrigin γ (0, 0) := by
    rw [gaussianMollifierOrigin_apply]; simp; field_simp [Real.pi_ne_zero, hγ.ne']
  refine ⟨contDiff_doubleSpeedRotation_entry, periodic_doubleSpeedRotation,
    det_doubleSpeedRotation, angularWronskian_doubleSpeedRotation, hbp, h2moll, ?_⟩
  rw [hbp, h2moll]
  have hpos : 0 < gaussianMollifierOrigin γ (0, 0) := gaussianMollifierOrigin_pos hγ (0, 0)
  linarith

/-- Deformed polar frequency map $(\sigma, \varphi) \mapsto \sigma\,C(\varphi)^{-*} \theta(\varphi)$
on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def deformedPolarMap (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (invTransposeTheta (C p.2) p.2).1, p.1 * (invTransposeTheta (C p.2) p.2).2)

lemma deformedPolarMap_def (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    deformedPolarMap C = fun p : ℝ × ℝ ↦
      (p.1 * (invTransposeTheta (C p.2) p.2).1, p.1 * (invTransposeTheta (C p.2) p.2).2) := rfl

@[simp, grind =]
theorem deformedPolarMap_apply (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    deformedPolarMap C p =
      (p.1 * (invTransposeTheta (C p.2) p.2).1, p.1 * (invTransposeTheta (C p.2) p.2).2) := rfl

/-- Explicit continuous linear Fréchet derivative of `deformedPolarMap C` at $(\sigma, \varphi)$. -/
noncomputable def deformedPolarDerivCLM (u₁ u₂ σ d₁ d₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (u₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + (σ * d₁) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (u₂ • ContinuousLinearMap.fst ℝ ℝ ℝ + (σ * d₂) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma det_deformedPolarDerivCLM (u₁ u₂ σ d₁ d₂ : ℝ) :
    (deformedPolarDerivCLM u₁ u₂ σ d₁ d₂).det = σ * (u₁ * d₂ - u₂ * d₁) := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (v 0, v 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then u₁ else σ * d₁) else (if j = 0 then u₂ else σ * d₂)
  have hconj : e.symm.conj (deformedPolarDerivCLM u₁ u₂ σ d₁ d₂).toLinearMap =
      Matrix.toLin' M := by
    ext j i
    fin_cases j <;> fin_cases i <;>
      simp [LinearEquiv.conj_apply, e, M, deformedPolarDerivCLM, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    all_goals rfl
  change LinearMap.det (deformedPolarDerivCLM u₁ u₂ σ d₁ d₂).toLinearMap = _
  rw [← LinearMap.det_conj (deformedPolarDerivCLM u₁ u₂ σ d₁ d₂).toLinearMap e.symm]
  change LinearMap.det (e.symm.conj (deformedPolarDerivCLM u₁ u₂ σ d₁ d₂).toLinearMap) = _
  rw [hconj, LinearMap.det_toLin', Matrix.det_fin_two]
  simp [M]; ring

/-- Fréchet derivative of `deformedPolarMap C` at $p = (\sigma, \varphi)$ given coordinate
derivatives of `invTransposeTheta`. -/
theorem hasFDerivAt_deformedPolarMap {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {p : ℝ × ℝ} {d₁ d₂ : ℝ}
    (hd₁ : HasDerivAt (fun ψ ↦ (invTransposeTheta (C ψ) ψ).1) d₁ p.2)
    (hd₂ : HasDerivAt (fun ψ ↦ (invTransposeTheta (C ψ) ψ).2) d₂ p.2) :
    HasFDerivAt (deformedPolarMap C)
      (deformedPolarDerivCLM (invTransposeTheta (C p.2) p.2).1
        (invTransposeTheta (C p.2) p.2).2 p.1 d₁ d₂) p := by
  have hf₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ (invTransposeTheta (C q.2) q.2).1)
      (d₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (hd₁.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [smul_eq_mul, mul_comm]
  have hf₂ : HasFDerivAt (fun q : ℝ × ℝ ↦ (invTransposeTheta (C q.2) q.2).2)
      (d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (hd₂.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [smul_eq_mul, mul_comm]
  have hm₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hf₁
  have hm₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hf₂
  refine (hm₁.prodMk hm₂).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext <;> simp [deformedPolarDerivCLM] <;> ring

private lemma differentiableAt_invTransposeTheta_of_contDiff
    {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hC_diff : ∀ i j, ContDiff ℝ 1 (fun ψ ↦ C ψ i j))
    {φ : ℝ} (hdet : (C φ).det ≠ 0) :
    DifferentiableAt ℝ (fun ψ ↦ (invTransposeTheta (C ψ) ψ).1) φ ∧
      DifferentiableAt ℝ (fun ψ ↦ (invTransposeTheta (C ψ) ψ).2) φ := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun ψ ↦ C ψ i j) φ :=
    fun i j ↦ (hC_diff i j).differentiable one_ne_zero φ
  have hdet_d : DifferentiableAt ℝ (fun ψ ↦ (C ψ).det) φ := by
    have hfn : (fun ψ ↦ (C ψ).det) = fun ψ ↦ C ψ 0 0 * C ψ 1 1 - C ψ 0 1 * C ψ 1 0 := by
      ext ψ; exact Matrix.det_fin_two (C ψ)
    rw [hfn]; exact ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))
  have hf1 : (fun ψ ↦ (invTransposeTheta (C ψ) ψ).1) =
      fun ψ ↦ (C ψ 1 1 * Real.cos ψ - C ψ 1 0 * Real.sin ψ) / (C ψ).det := by
    ext ψ; exact congr_arg Prod.fst (invTransposeTheta_eq_cramer (C ψ) ψ)
  have hf2 : (fun ψ ↦ (invTransposeTheta (C ψ) ψ).2) =
      fun ψ ↦ (-C ψ 0 1 * Real.cos ψ + C ψ 0 0 * Real.sin ψ) / (C ψ).det := by
    ext ψ; exact congr_arg Prod.snd (invTransposeTheta_eq_cramer (C ψ) ψ)
  rw [hf1, hf2]
  exact ⟨(((hd 1 1).mul (Real.differentiableAt_cos)).sub
      ((hd 1 0).mul (Real.differentiableAt_sin))).div hdet_d hdet,
    (((hd 0 1).neg.mul (Real.differentiableAt_cos)).add
      ((hd 0 0).mul (Real.differentiableAt_sin))).div hdet_d hdet⟩

/-- Exact Jacobian determinant $\det D(\mathrm{deformedPolarMap}\,C)(\sigma, \varphi) =
\sigma\,h(\varphi)$ and absolute Jacobian $\sigma\,|h(\varphi)|$ ($\sigma > 0$) for $C^1$ matrices
with $\det C(\varphi) \neq 0$. -/
theorem det_fderiv_deformedPolarMap {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hC_diff : ∀ i j, ContDiff ℝ 1 (fun ψ ↦ C ψ i j)) {p : ℝ × ℝ} (hp : 0 < p.1)
    (hdet : (C p.2).det ≠ 0) :
    (fderiv ℝ (deformedPolarMap C) p).det = p.1 * angularWronskian C p.2 ∧
      |(fderiv ℝ (deformedPolarMap C) p).det| = p.1 * |angularWronskian C p.2| := by
  obtain ⟨hd₁, hd₂⟩ := differentiableAt_invTransposeTheta_of_contDiff hC_diff hdet
  have hfd := hasFDerivAt_deformedPolarMap hd₁.hasDerivAt hd₂.hasDerivAt
  rw [hfd.fderiv, det_deformedPolarDerivCLM, ← angularWronskian_apply]
  exact ⟨rfl, by rw [abs_mul, abs_of_pos hp]⟩

/-- Two-dimensional Fourier inversion in the paper's normalization: for continuous
$f \in L^1(\mathbb{R} \times \mathbb{R})$ with $\mathcal{F} f \in L^1(\mathbb{R} \times
\mathbb{R})$, $f(y) = \mathrm{Re}\!\left(\frac{1}{2\pi} \int_{\mathbb{R} \times \mathbb{R}}
\mathcal{F} f(\xi)\,e^{i y^\top \xi}\,d\xi\right)$. -/
theorem paperFourier2D_inversion {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hFf_int : Integrable (paperFourier2D f) volume) (y : ℝ × ℝ) :
    (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ ξ : ℝ × ℝ, paperFourier2D f ξ *
        Complex.exp (Complex.I * ((y.1 * ξ.1 + y.2 * ξ.2 : ℝ) : ℂ))).re = f y := by
  let J := MeasureTheory.planarEuclideanEquiv
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (f (J.symm v) : ℂ)
  have hF_cont : Continuous F := Complex.continuous_ofReal.comp (hf_cont.comp J.symm.continuous)
  have hF_int : Integrable F volume := by
    have h1 : Integrable (f ∘ J.symm) volume :=
      (MeasureTheory.measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
        J.symm.toHomeomorph.measurableEmbedding).mpr hf_int
    exact Complex.ofRealCLM.integrable_comp h1
  let M2pi : Matrix (Fin 2) (Fin 2) ℝ := (2 * Real.pi) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hM_det : M2pi.det = (2 * Real.pi) ^ 2 := by
    dsimp [M2pi]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hM_ne : M2pi.det ≠ 0 := by rw [hM_det]; positivity
  have hFF_eq : ∀ w : EuclideanSpace ℝ (Fin 2),
      𝓕 F w = ((2 * Real.pi : ℝ) : ℂ) * paperFourier2D f (planarAffineMap M2pi (0, 0) (J.symm w)) :=
    fun w ↦ by
      rw [Real.fourier_eq',
        ← MeasureTheory.measurePreserving_planarEuclideanEquiv.integral_comp
          J.toHomeomorph.measurableEmbedding]
      have hpt : ∀ x : ℝ × ℝ,
          Complex.exp (((-2 * Real.pi * ⟪J x, w⟫ : ℝ) : ℂ) * Complex.I) • F (J x) =
            (f x : ℂ) * Complex.exp (-Complex.I *
              ((x.1 * (planarAffineMap M2pi (0, 0) (J.symm w)).1 +
                x.2 * (planarAffineMap M2pi (0, 0) (J.symm w)).2 : ℝ) : ℂ)) := fun x ↦ by
        dsimp only [F]
        have hinner : ⟪J x, w⟫ = x.1 * (J.symm w).1 + x.2 * (J.symm w).2 := by
          conv_lhs => rw [← J.apply_symm_apply w]
          exact MeasureTheory.inner_planarEuclideanEquiv_pair x (J.symm w)
        rw [J.symm_apply_apply, hinner, smul_eq_mul, mul_comm]
        congr 2
        simp only [M2pi, planarAffineMap_fst, planarAffineMap_snd, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        push_cast; ring
      rw [integral_congr_ae (.of_forall hpt), paperFourier2D_apply, ← mul_assoc]
      have hc : ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
        have hr : (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 :=
          mul_one_div_cancel Real.two_pi_pos.ne'
        exact_mod_cast hr
      rw [hc, one_mul]
  have hFF_int : Integrable (𝓕 F) volume := by
    have hre : Integrable (fun z : ℝ × ℝ ↦ (paperFourier2D f (planarAffineMap M2pi (0, 0) z)).re)
        volume := (integrable_comp_planarAffineMap_iff hM_ne (0, 0) _).mpr
          (Complex.reCLM.integrable_comp hFf_int)
    have him : Integrable (fun z : ℝ × ℝ ↦ (paperFourier2D f (planarAffineMap M2pi (0, 0) z)).im)
        volume := (integrable_comp_planarAffineMap_iff hM_ne (0, 0) _).mpr
          (Complex.imCLM.integrable_comp hFf_int)
    have hz : Integrable (fun z : ℝ × ℝ ↦ paperFourier2D f (planarAffineMap M2pi (0, 0) z))
        volume := by
      refine ((Complex.ofRealCLM.integrable_comp hre).add
        ((Complex.ofRealCLM.integrable_comp him).smul Complex.I)).congr (.of_forall fun z ↦ ?_)
      simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        mul_comm Complex.I, Complex.re_add_im]
    have hw : Integrable
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          paperFourier2D f (planarAffineMap M2pi (0, 0) (J.symm w))) volume :=
      (MeasureTheory.measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
        J.symm.toHomeomorph.measurableEmbedding).mpr hz
    exact (hw.const_mul ((2 * Real.pi : ℝ) : ℂ)).congr (.of_forall fun w ↦ (hFF_eq w).symm)
  have hinv := congr_fun (hF_cont.fourierInv_fourier_eq hF_int hFF_int) (J y)
  have hFy : F (J y) = (f y : ℂ) := by dsimp [F]; rw [J.symm_apply_apply]
  rw [hFy, Real.fourierInv_eq',
    ← MeasureTheory.measurePreserving_planarEuclideanEquiv.integral_comp
      J.toHomeomorph.measurableEmbedding] at hinv
  let Hz : ℝ × ℝ → ℂ := fun ξ ↦
    paperFourier2D f ξ * Complex.exp (Complex.I * ((y.1 * ξ.1 + y.2 * ξ.2 : ℝ) : ℂ))
  have hHz_int : Integrable Hz volume :=
    hFf_int.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ ↦ (norm_cexp_I_mul_ofReal _).le)
  have hpt2 : ∀ z : ℝ × ℝ,
      Complex.exp (((2 * Real.pi * ⟪J z, J y⟫ : ℝ) : ℂ) * Complex.I) • 𝓕 F (J z) =
        ((2 * Real.pi : ℝ) : ℂ) * Hz (planarAffineMap M2pi (0, 0) z) := fun z ↦ by
    rw [hFF_eq (J z), J.symm_apply_apply, MeasureTheory.inner_planarEuclideanEquiv_pair,
      smul_eq_mul]
    dsimp only [Hz]
    have hexp : Complex.exp (((2 * Real.pi * (z.1 * y.1 + z.2 * y.2) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I *
          ((y.1 * (planarAffineMap M2pi (0, 0) z).1 +
            y.2 * (planarAffineMap M2pi (0, 0) z).2 : ℝ) : ℂ)) := by
      congr 1
      simp only [M2pi, planarAffineMap_fst, planarAffineMap_snd, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      push_cast; ring
    rw [hexp]; ring
  rw [integral_congr_ae (.of_forall hpt2)] at hinv
  rw [integral_const_mul, integral_comp_planarAffineMap_complex hM_ne (0, 0) hHz_int,
    ← mul_assoc] at hinv
  have hcoef : (2 * Real.pi) * |M2pi.det|⁻¹ = 1 / (2 * Real.pi) := by
    rw [hM_det, abs_of_pos (by positivity)]; field_simp [Real.two_pi_pos.ne']
  have hcoefC : ((2 * Real.pi : ℝ) : ℂ) * ((|M2pi.det|⁻¹ : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by exact_mod_cast hcoef
  rw [hcoefC] at hinv
  exact (congr_arg Complex.re hinv).trans (Complex.ofReal_re (f y))

/-- Sharp single-covering dynamic Radon inversion theorem: if $C$ has $C^1$ entries,
$\det C(\varphi) \neq 0$ on $[0, 2\pi]$, $h(\varphi) \neq 0$ on $(0, 2\pi)$, and
`deformedPolarMap C` is injective on $(0, \infty) \times (0, 2\pi)$ with full-measure image in
$\mathbb{R} \times \mathbb{R}$, then for every continuous $f \in L^1(\mathbb{R} \times \mathbb{R})$
with $\mathcal{F} f \in L^1(\mathbb{R} \times \mathbb{R})$ and every $y \in \mathbb{R} \times
\mathbb{R}$, $(R^\Gamma)^*(\Psi_f)(y) = f(y)$. -/
theorem affineDynamicBackproj_analyticRecKernel_eq {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (b : ℝ → ℝ × ℝ) (hC_diff : ∀ i j, ContDiff ℝ 1 (fun ψ ↦ C ψ i j))
    (hC_det : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), (C φ).det ≠ 0)
    (h_wronsk : ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi), angularWronskian C φ ≠ 0)
    (h_inj : InjOn (deformedPolarMap C) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))
    (h_full : volume ((deformedPolarMap C '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))ᶜ) = 0)
    {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hFf_int : Integrable (paperFourier2D f) volume) (y : ℝ × ℝ) :
    affineDynamicBackproj C b (analyticRecKernel C b f) y = f y := by
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)
  have hS_open : IsOpen S := isOpen_Ioi.prod isOpen_Ioo
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hfderiv : ∀ p ∈ S,
      HasFDerivWithinAt (deformedPolarMap C) (fderiv ℝ (deformedPolarMap C) p) S p := fun p hp ↦ by
    have hdet : (C p.2).det ≠ 0 := hC_det p.2 ⟨hp.2.1.le, hp.2.2.le⟩
    obtain ⟨hd₁, hd₂⟩ := differentiableAt_invTransposeTheta_of_contDiff hC_diff hdet
    exact (hasFDerivAt_deformedPolarMap hd₁.hasDerivAt
      hd₂.hasDerivAt).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  let H : ℝ × ℝ → ℝ := fun ξ ↦
    (paperFourier2D f ξ * Complex.exp (Complex.I * ((y.1 * ξ.1 + y.2 * ξ.2 : ℝ) : ℂ))).re
  have hH_even : ∀ ξ : ℝ × ℝ, H (-ξ) = H ξ := fun ξ ↦ by
    dsimp only [H]
    rw [paperFourier2D_neg]
    have hexp : Complex.exp (Complex.I * ((y.1 * (-ξ).1 + y.2 * (-ξ).2 : ℝ) : ℂ)) =
        star (Complex.exp (Complex.I * ((y.1 * ξ.1 + y.2 * ξ.2 : ℝ) : ℂ))) := by
      change _ = (starRingEnd ℂ) _
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring
    rw [hexp, ← star_mul, Complex.star_def, Complex.conj_re]
    congr 1; ring
  have hFz_int : Integrable (fun ξ : ℝ × ℝ ↦
      paperFourier2D f ξ * Complex.exp (Complex.I * ((y.1 * ξ.1 + y.2 * ξ.2 : ℝ) : ℂ))) volume :=
    hFf_int.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ ↦ (norm_cexp_I_mul_ofReal _).le)
  have hH_int : Integrable H volume := Complex.reCLM.integrable_comp hFz_int
  let eF : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let eL : (Fin 2 → ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have heL_apply : ∀ v : Fin 2 → ℝ, eL v = eF v := fun _ ↦ rfl
  have heL_symm_apply : ∀ p : ℝ × ℝ, eL.symm p = eF.symm p := fun _ ↦ rfl
  have hmpF : MeasurePreserving eF volume volume := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hmpF_symm : MeasurePreserving eF.symm volume volume := hmpF.symm
  let Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q ↦ eL.symm (deformedPolarMap C (eL q))
  let S0 : Set (Fin 2 → ℝ) := eL ⁻¹' S
  have hS0_open : IsOpen S0 := hS_open.preimage eL.continuous
  have hS0_meas : MeasurableSet S0 := hS0_open.measurableSet
  have hΦ_inj : InjOn Φ S0 :=
    fun _ hq₁ _ hq₂ hq ↦ eL.injective (h_inj hq₁ hq₂ (eL.symm.injective hq))
  have hfderiv0 : ∀ q ∈ S0, HasFDerivWithinAt Φ (fderiv ℝ Φ q) S0 q := fun q hq ↦ by
    have hdet : (C (eL q).2).det ≠ 0 := hC_det (eL q).2 ⟨hq.2.1.le, hq.2.2.le⟩
    obtain ⟨hd₁, hd₂⟩ := differentiableAt_invTransposeTheta_of_contDiff hC_diff hdet
    have hfd_dp : HasFDerivAt (deformedPolarMap C) _ (eL q) :=
      hasFDerivAt_deformedPolarMap hd₁.hasDerivAt hd₂.hasDerivAt
    have hfd_Φ : HasFDerivAt Φ _ q :=
      eL.symm.hasFDerivAt.comp q (hfd_dp.comp q eL.hasFDerivAt)
    exact hfd_Φ.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hdet_Φ : ∀ q ∈ S0,
      |(fderiv ℝ Φ q).det| = |(fderiv ℝ (deformedPolarMap C) (eL q)).det| := fun q hq ↦ by
    have hdet : (C (eL q).2).det ≠ 0 := hC_det (eL q).2 ⟨hq.2.1.le, hq.2.2.le⟩
    obtain ⟨hd₁, hd₂⟩ := differentiableAt_invTransposeTheta_of_contDiff hC_diff hdet
    have hfd_dp := hasFDerivAt_deformedPolarMap hd₁.hasDerivAt hd₂.hasDerivAt
    have hfd_Φ : HasFDerivAt Φ
        (eL.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (deformedPolarMap C) (eL q)).comp eL.toContinuousLinearMap)) q := by
      have h1 := eL.symm.hasFDerivAt.comp q (hfd_dp.comp q eL.hasFDerivAt)
      rwa [← hfd_dp.fderiv] at h1
    rw [hfd_Φ.fderiv]
    have hconj_eq : (eL.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (deformedPolarMap C) (eL q)).comp eL.toContinuousLinearMap)).toLinearMap =
        eL.toLinearEquiv.symm.conj (fderiv ℝ (deformedPolarMap C) (eL q)).toLinearMap := by
      ext v; simp [LinearEquiv.conj_apply]
    change |LinearMap.det ((eL.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (deformedPolarMap C) (eL q)).comp eL.toContinuousLinearMap)).toLinearMap)| =
      |LinearMap.det (fderiv ℝ (deformedPolarMap C) (eL q)).toLinearMap|
    rw [hconj_eq,
      ← LinearMap.det_conj (fderiv ℝ (deformedPolarMap C) (eL q)).toLinearMap
        eL.toLinearEquiv.symm]
    rfl
  have himg_S0 : Φ '' S0 = eL ⁻¹' (deformedPolarMap C '' S) := by
    ext w; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨eL q, hq, by simp [Φ]⟩
    · rintro ⟨ξ, hξ, hw⟩; refine ⟨eL.symm ξ, ?_, ?_⟩
      · simpa [S0] using hξ
      · dsimp only [Φ]
        rw [ContinuousLinearEquiv.apply_symm_apply, hw, ContinuousLinearEquiv.symm_apply_apply]
  have hFf_int0 : Integrable (fun w : Fin 2 → ℝ ↦ paperFourier2D f (eL w)) volume :=
    (hmpF.integrable_comp_emb eF.measurableEmbedding).mpr hFf_int
  have hH_int0 : Integrable (fun w : Fin 2 → ℝ ↦ H (eL w)) volume :=
    (hmpF.integrable_comp_emb eF.measurableEmbedding).mpr hH_int
  have hpolar_Fz0 : IntegrableOn
      (fun q : Fin 2 → ℝ ↦ |(fderiv ℝ Φ q).det| • paperFourier2D f (eL (Φ q))) S0 volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS0_meas hfderiv0 hΦ_inj
      (fun w ↦ paperFourier2D f (eL w))).mp hFf_int0.integrableOn
  have hpolar_H0 : IntegrableOn
      (fun q : Fin 2 → ℝ ↦ |(fderiv ℝ Φ q).det| • H (eL (Φ q))) S0 volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS0_meas hfderiv0 hΦ_inj
      (fun w ↦ H (eL w))).mp hH_int0.integrableOn
  have hpolar_Fz_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ |(fderiv ℝ (deformedPolarMap C) p).det| •
        paperFourier2D f (deformedPolarMap C p)) S volume := by
    have hmpS : MeasurePreserving eF (volume.restrict S0) (volume.restrict S) :=
      MeasurePreserving.restrict_preimage hmpF hS_meas
    rw [IntegrableOn]
    refine (hmpS.integrable_comp_emb eF.measurableEmbedding).mp ?_
    refine hpolar_Fz0.congr_fun (fun q hq ↦ ?_) hS0_meas
    simp only [Φ, ContinuousLinearEquiv.apply_symm_apply, hdet_Φ q hq]; rfl
  have hpolar_H_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ |(fderiv ℝ (deformedPolarMap C) p).det| • H (deformedPolarMap C p)) S
      volume := by
    have hmpS : MeasurePreserving eF (volume.restrict S0) (volume.restrict S) :=
      MeasurePreserving.restrict_preimage hmpF hS_meas
    rw [IntegrableOn]
    refine (hmpS.integrable_comp_emb eF.measurableEmbedding).mp ?_
    refine hpolar_H0.congr_fun (fun q hq ↦ ?_) hS0_meas
    simp only [Φ, ContinuousLinearEquiv.apply_symm_apply, hdet_Φ q hq]; rfl
  let μ_σ : Measure ℝ := volume.restrict (Ioi 0)
  let μ_φ : Measure ℝ := volume.restrict (Ioo 0 (2 * Real.pi))
  have hS_prod : (volume : Measure (ℝ × ℝ)).restrict S = μ_σ.prod μ_φ := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [IntegrableOn, hS_prod] at hpolar_Fz_int hpolar_H_int
  have hslice_ae : ∀ᵐ φ : ℝ ∂μ_φ,
      |(C φ).det|⁻¹ * analyticRecKernel C b f φ (affineInvProj (C φ) (b φ) y φ) =
        (1 / (2 * Real.pi)) *
          ∫ σ in Ioi (0 : ℝ), (σ * |angularWronskian C φ|) * H (deformedPolarMap C (σ, φ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hpolar_Fz_int.prod_left_ae] with φ hφ hσ_int
    have hdet : (C φ).det ≠ 0 := hC_det φ ⟨hφ.1.le, hφ.2.le⟩
    have hdet_abs_ne : |(C φ).det| ≠ 0 := abs_ne_zero.mpr hdet
    have hw_ne : |angularWronskian C φ| ≠ 0 := abs_ne_zero.mpr (h_wronsk φ hφ)
    have hpos_int : IntegrableOn
        (fun σ : ℝ ↦ ((σ : ℝ) : ℂ) * paperFourier2D f (deformedPolarMap C (σ, φ)))
        (Ioi 0) volume := by
      have hscaled : Integrable
          (fun σ : ℝ ↦ |angularWronskian C φ|⁻¹ •
            (|(fderiv ℝ (deformedPolarMap C) (σ, φ)).det| •
              paperFourier2D f (deformedPolarMap C (σ, φ)))) μ_σ :=
        hσ_int.smul (|angularWronskian C φ|⁻¹ : ℝ)
      refine hscaled.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
      have hjac := (det_fderiv_deformedPolarMap hC_diff (p := (σ, φ)) (mem_Ioi.mp hσ) hdet).2
      have hinv_rid : |angularWronskian C φ|⁻¹ * (σ * |angularWronskian C φ|) = σ := by
        field_simp [hw_ne]
      exact (by dsimp only at hjac ⊢; rw [hjac, smul_smul, hinv_rid, Complex.real_smul] :
        |angularWronskian C φ|⁻¹ •
          (|(fderiv ℝ (deformedPolarMap C) (σ, φ)).det| •
            paperFourier2D f (deformedPolarMap C (σ, φ))) =
          ((σ : ℝ) : ℂ) * paperFourier2D f (deformedPolarMap C (σ, φ)))
    let K0 : ℝ → ℂ := fun σ ↦
      ((|σ| : ℝ) : ℂ) * paperFourier2D f
        (σ * (invTransposeTheta (C φ) φ).1, σ * (invTransposeTheta (C φ) φ).2)
    have hK0_on : IntegrableOn K0 (Ioi 0) volume :=
      hpos_int.congr_fun (fun σ hσ ↦ by
        dsimp [K0, deformedPolarMap]; rw [abs_of_pos (mem_Ioi.mp hσ)]) measurableSet_Ioi
    have hK0_ind : Integrable ((Ioi (0 : ℝ)).indicator K0) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hK0_on
    have hK0_neg : Integrable (fun σ : ℝ ↦ star ((Ioi (0 : ℝ)).indicator K0 (-σ))) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hK0_ind.comp_neg
    have hK0_int : Integrable K0 volume := by
      refine (hK0_ind.add hK0_neg).congr (.of_forall fun σ ↦ ?_)
      rcases lt_trichotomy 0 σ with hp | rfl | hn
      · have hm1 : σ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hp
        have hm2 : -σ ∉ Ioi (0 : ℝ) := fun h ↦ by linarith [mem_Ioi.mp h]
        simp [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2]
      · simp [K0]
      · have hm1 : σ ∉ Ioi (0 : ℝ) := not_lt.mpr hn.le
        have hm2 : -σ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (neg_pos.mpr hn)
        simp only [Pi.add_apply, Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_add]
        dsimp only [K0]
        have hneg_pair : (-σ * (invTransposeTheta (C φ) φ).1,
            -σ * (invTransposeTheta (C φ) φ).2) =
            -(σ * (invTransposeTheta (C φ) φ).1, σ * (invTransposeTheta (C φ) φ).2) := by
          ext <;> simp
        rw [abs_neg, hneg_pair, paperFourier2D_neg, star_mul', star_star,
          Complex.star_def, Complex.conj_ofReal]
    let sy : ℝ := affineInvProj (C φ) (b φ) y φ
    let K_osc : ℝ → ℂ := fun σ ↦
      K0 σ * Complex.exp (Complex.I *
        ((y.1 * (σ * (invTransposeTheta (C φ) φ).1) +
          y.2 * (σ * (invTransposeTheta (C φ) φ).2) : ℝ) : ℂ))
    have hK_osc_int : Integrable K_osc volume :=
      hK0_int.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun _ ↦ (norm_cexp_I_mul_ofReal _).le)
    have hriesz_eq : rieszFilterInv1D
        (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ) sy =
        (1 / |(C φ).det|) * ∫ σ : ℝ, |σ| * H (deformedPolarMap C (σ, φ)) := by
      rw [rieszFilterInv1D_apply, paperFourierInv1D_apply]
      have hpt : ∀ σ : ℝ,
          ((|σ| : ℝ) : ℂ) * paperFourier1D
              (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ) σ *
            Complex.exp (Complex.I * ((sy * σ : ℝ) : ℂ)) =
          ((Real.sqrt (2 * Real.pi) / |(C φ).det| : ℝ) : ℂ) * K_osc σ := fun σ ↦ by
        rw [paperFourier1D_dynamicPlanarRadon C b hf_int φ hdet σ]
        dsimp only [K_osc, K0, sy]
        have hphase : Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((affineInvProj (C φ) (b φ) y φ * σ : ℝ) : ℂ)) =
            Complex.exp (Complex.I *
              ((y.1 * (σ * (invTransposeTheta (C φ) φ).1) +
                y.2 * (σ * (invTransposeTheta (C φ) φ).2) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, affineInvProj_eq_dot_sub_linearInvProj]
          congr 1; push_cast; ring
        calc
          ((|σ| : ℝ) : ℂ) * (((Real.sqrt (2 * Real.pi) / |(C φ).det| : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
              paperFourier2D f _) *
            Complex.exp (Complex.I * ((affineInvProj (C φ) (b φ) y φ * σ : ℝ) : ℂ)) =
            ((Real.sqrt (2 * Real.pi) / |(C φ).det| : ℝ) : ℂ) *
              (((|σ| : ℝ) : ℂ) * paperFourier2D f _ *
                (Complex.exp (Complex.I * ((σ * linearInvProj (C φ) (b φ) φ : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((affineInvProj (C φ) (b φ) y φ * σ : ℝ) : ℂ)))) := by
            ring
          _ = _ := by rw [hphase]
      simp_rw [hpt, integral_const_mul, ← mul_assoc]
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
      have hcoef : (1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) / |(C φ).det|) =
          1 / |(C φ).det| := by field_simp [hsqrt_ne, hdet_abs_ne]
      have hcoefC : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi) / |(C φ).det| : ℝ) : ℂ) =
          ((1 / |(C φ).det| : ℝ) : ℂ) := by exact_mod_cast hcoef
      rw [hcoefC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hre := (Complex.reCLM.integral_comp_comm hK_osc_int).symm
      change (∫ σ : ℝ, K_osc σ).re = _ at hre
      rw [hre]
      refine integral_congr_ae (.of_forall fun σ ↦ ?_)
      dsimp only [K_osc, K0, H, deformedPolarMap, Complex.reCLM_apply]
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hK_re_int : Integrable (fun σ : ℝ ↦ |σ| * H (deformedPolarMap C (σ, φ))) volume := by
      refine (Complex.reCLM.integrable_comp hK_osc_int).congr (.of_forall fun σ ↦ ?_)
      dsimp only [Function.comp_apply, Complex.reCLM_apply, K_osc, K0, H, deformedPolarMap]
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have heven_σ : ∀ σ : ℝ,
        |-σ| * H (deformedPolarMap C (-σ, φ)) = |σ| * H (deformedPolarMap C (σ, φ)) := fun σ ↦ by
      have hdp : deformedPolarMap C (-σ, φ) = -deformedPolarMap C (σ, φ) := by
        ext <;> simp [deformedPolarMap]
      rw [abs_neg, hdp, hH_even]
    have hIoi_re : (∫ σ in Ioi (0 : ℝ), |σ| * H (deformedPolarMap C (σ, φ))) =
        ∫ σ in Ioi (0 : ℝ), σ * H (deformedPolarMap C (σ, φ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ by
        rw [abs_of_pos (mem_Ioi.mp hσ)]
    rw [analyticRecKernel_apply, hriesz_eq, integral_even_eq_two_mul_integral_Ioi hK_re_int heven_σ,
      hIoi_re]
    have hpull_w : |angularWronskian C φ| *
        ∫ σ in Ioi (0 : ℝ), σ * H (deformedPolarMap C (σ, φ)) =
        ∫ σ in Ioi (0 : ℝ), (σ * |angularWronskian C φ|) * H (deformedPolarMap C (σ, φ)) := by
      rw [← integral_const_mul]; congr 1 with σ; ring
    calc
      |(C φ).det|⁻¹ * (1 / (4 * Real.pi) * |(C φ).det| ^ 2 * |angularWronskian C φ| *
          (1 / |(C φ).det| * (2 * ∫ σ in Ioi (0 : ℝ), σ * H (deformedPolarMap C (σ, φ))))) =
        (1 / (2 * Real.pi)) *
          (|angularWronskian C φ| * ∫ σ in Ioi (0 : ℝ), σ * H (deformedPolarMap C (σ, φ))) := by
        field_simp [Real.pi_ne_zero, hdet_abs_ne]; ring
      _ = _ := by rw [hpull_w]
  rw [affineDynamicBackproj_apply, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  change (∫ φ, |(C φ).det|⁻¹ * analyticRecKernel C b f φ (affineInvProj (C φ) (b φ) y φ) ∂μ_φ) = _
  rw [integral_congr_ae hslice_ae, integral_const_mul]
  have hswap : (∫ φ, (∫ σ, (σ * |angularWronskian C φ|) * H (deformedPolarMap C (σ, φ)) ∂μ_σ)
      ∂μ_φ) = ∫ p in S, |(fderiv ℝ (deformedPolarMap C) p).det| • H (deformedPolarMap C p) := by
    have hae_jac : ∀ᵐ p : ℝ × ℝ ∂(μ_σ.prod μ_φ),
        (p.1 * |angularWronskian C p.2|) * H (deformedPolarMap C p) =
          |(fderiv ℝ (deformedPolarMap C) p).det| • H (deformedPolarMap C p) := by
      rw [← hS_prod]
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      rw [(det_fderiv_deformedPolarMap hC_diff hp.1 (hC_det p.2 ⟨hp.2.1.le, hp.2.2.le⟩)).2,
        smul_eq_mul]
    rw [← integral_prod_symm _ (hpolar_H_int.congr (EventuallyEq.symm hae_jac)),
      integral_congr_ae hae_jac, ← hS_prod]
  have h_full0 : volume ((eL ⁻¹' (deformedPolarMap C '' S))ᶜ) = 0 := by
    have himg_meas0 : MeasurableSet (Φ '' S0) :=
      measurable_image_of_fderivWithin hS0_meas hfderiv0 hΦ_inj
    have himg_eq : eF '' (Φ '' S0) = deformedPolarMap C '' S := by
      rw [himg_S0]; exact eF.image_preimage _
    have himg_meas : MeasurableSet (deformedPolarMap C '' S) := by
      rw [← himg_eq]; exact eF.measurableEmbedding.measurableSet_image.mpr himg_meas0
    have hpre_eq : (eL ⁻¹' (deformedPolarMap C '' S))ᶜ = eF ⁻¹' (deformedPolarMap C '' S)ᶜ := rfl
    rw [hpre_eq]
    exact (hmpF.measure_preimage himg_meas.compl.nullMeasurableSet).trans h_full
  have himg_full0 : (volume : Measure (Fin 2 → ℝ)).restrict (Φ '' S0) = volume := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [himg_S0]
    exact mem_ae_iff.mpr h_full0
  have hchg : (∫ p in S, |(fderiv ℝ (deformedPolarMap C) p).det| • H (deformedPolarMap C p)) =
      ∫ ξ : ℝ × ℝ, H ξ := by
    have h1 : (∫ p in S, |(fderiv ℝ (deformedPolarMap C) p).det| • H (deformedPolarMap C p)) =
        ∫ q in S0, |(fderiv ℝ Φ q).det| • H (eL (Φ q)) := by
      have hmpS : MeasurePreserving eF (volume.restrict S0) (volume.restrict S) :=
        MeasurePreserving.restrict_preimage hmpF hS_meas
      rw [← hmpS.integral_comp']
      refine setIntegral_congr_fun hS0_meas fun q hq ↦ ?_
      simp only [Φ, ContinuousLinearEquiv.apply_symm_apply, hdet_Φ q hq]; rfl
    rw [h1, ← integral_image_eq_integral_abs_det_fderiv_smul volume hS0_meas hfderiv0 hΦ_inj
      (fun w ↦ H (eL w)), himg_full0, ← hmpF.integral_comp']
    rfl
  rw [hswap, hchg]
  have hre_inv := (Complex.reCLM.integral_comp_comm hFz_int).symm
  change (∫ ξ : ℝ × ℝ, paperFourier2D f ξ *
    Complex.exp (Complex.I * ((y.1 * ξ.1 + y.2 * ξ.2 : ℝ) : ℂ))).re = ∫ ξ : ℝ × ℝ, H ξ at hre_inv
  rw [← hre_inv, ← Complex.ofReal_re (1 / (2 * Real.pi))]
  have hmul_re : (1 / (2 * Real.pi) : ℝ) *
      (∫ ξ : ℝ × ℝ, paperFourier2D f ξ *
        Complex.exp (Complex.I * ((y.1 * ξ.1 + y.2 * ξ.2 : ℝ) : ℂ))).re =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ × ℝ, paperFourier2D f ξ *
          Complex.exp (Complex.I * ((y.1 * ξ.1 + y.2 * ξ.2 : ℝ) : ℂ))).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.ofReal_re, hmul_re]
  exact paperFourier2D_inversion hf_cont hf_int hFf_int y

private lemma integrable_paperFourier2D_gaussianMollifier2D {γ : ℝ} (hγ : 0 < γ) (x : ℝ × ℝ) :
    Integrable (paperFourier2D (fun z ↦ gaussianMollifier2D γ z x)) volume := by
  have hshift : ∀ ξ : ℝ × ℝ,
      paperFourier2D (fun z ↦ gaussianMollifier2D γ z x) ξ =
        Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
          paperFourier2D (gaussianMollifierOrigin γ) ξ := fun ξ ↦ by
    have hshift_vol : (∫ z : ℝ × ℝ, (gaussianMollifierOrigin γ (z.1 - x.1, z.2 - x.2) : ℂ) *
        Complex.exp (-Complex.I * ((z.1 * ξ.1 + z.2 * ξ.2 : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
          ∫ u : ℝ × ℝ, (gaussianMollifierOrigin γ u : ℂ) *
            Complex.exp (-Complex.I * ((u.1 * ξ.1 + u.2 * ξ.2 : ℝ) : ℂ)) := by
      have h1 : (∫ u : ℝ × ℝ, Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
          ((gaussianMollifierOrigin γ u : ℂ) *
            Complex.exp (-Complex.I * ((u.1 * ξ.1 + u.2 * ξ.2 : ℝ) : ℂ)))) =
          Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
            ∫ u : ℝ × ℝ, (gaussianMollifierOrigin γ u : ℂ) *
              Complex.exp (-Complex.I * ((u.1 * ξ.1 + u.2 * ξ.2 : ℝ) : ℂ)) :=
        integral_const_mul _ _
      rw [← h1]
      have hpt : ∀ z : ℝ × ℝ,
          (gaussianMollifierOrigin γ (z.1 - x.1, z.2 - x.2) : ℂ) *
              Complex.exp (-Complex.I * ((z.1 * ξ.1 + z.2 * ξ.2 : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
              ((gaussianMollifierOrigin γ (z.1 - x.1, z.2 - x.2) : ℂ) *
                Complex.exp (-Complex.I * (((z.1 - x.1) * ξ.1 + (z.2 - x.2) * ξ.2 : ℝ) : ℂ))) :=
        fun z ↦ by rw [mul_left_comm, ← Complex.exp_add]; congr 3; push_cast; ring
      simp_rw [hpt]
      have htr : ∀ z : ℝ × ℝ,
          planarAffineMap (1 : Matrix (Fin 2) (Fin 2) ℝ) (-x) z = (z.1 - x.1, z.2 - x.2) :=
        fun z ↦ by simp [planarAffineMap_one, sub_eq_add_neg]
      have hint_H : Integrable (fun u : ℝ × ℝ ↦
          Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
            ((gaussianMollifierOrigin γ u : ℂ) *
              Complex.exp (-Complex.I * ((u.1 * ξ.1 + u.2 * ξ.2 : ℝ) : ℂ)))) volume :=
        ((Complex.ofRealCLM.integrable_comp (integrable_gaussianMollifier2D hγ (0, 0))).mul_bdd
          (Continuous.aestronglyMeasurable (by fun_prop))
          (.of_forall fun _ ↦ (norm_cexp_neg_I_mul_ofReal _).le)).const_mul _
      have heq2 := integral_comp_planarAffineMap_complex (C := (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (by simp) (-x) hint_H
      simp only [Matrix.det_one, abs_one, inv_one, Complex.ofReal_one, one_mul, htr] at heq2
      exact heq2
    rw [paperFourier2D_apply, paperFourier2D_apply]
    have hpt0 : ∀ z : ℝ × ℝ,
        (gaussianMollifier2D γ z x : ℂ) *
            Complex.exp (-Complex.I * ((z.1 * ξ.1 + z.2 * ξ.2 : ℝ) : ℂ)) =
          (gaussianMollifierOrigin γ (z.1 - x.1, z.2 - x.2) : ℂ) *
            Complex.exp (-Complex.I * ((z.1 * ξ.1 + z.2 * ξ.2 : ℝ) : ℂ)) := fun z ↦ by
      rw [gaussianMollifier2D_eq_origin_sub]
    simp_rw [hpt0]
    rw [hshift_vol]
    ring
  let a : ℝ := γ ^ 2 / 2
  have ha : 0 < a := by positivity
  have hnorm : Integrable (fun ξ : ℝ × ℝ ↦
      (1 / (2 * Real.pi)) * (Real.exp (-(a * ξ.1 ^ 2)) * Real.exp (-(a * ξ.2 ^ 2)))) volume := by
    rw [Measure.volume_eq_prod]
    have h1 := ((integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)).const_mul
      (1 / (2 * Real.pi))
    exact h1.congr (.of_forall fun ξ ↦ by simp only [neg_mul])
  refine hnorm.mono (Continuous.aestronglyMeasurable ?_) (.of_forall fun ξ ↦ ?_)
  · have hf_cont : Continuous (fun ξ : ℝ × ℝ ↦ paperFourier2D (gaussianMollifierOrigin γ) ξ) := by
      simp_rw [paperFourier2D_gaussianMollifierOrigin hγ]; fun_prop
    refine (Continuous.congr ?_ fun ξ ↦ (hshift ξ).symm)
    exact (by fun_prop : Continuous fun ξ : ℝ × ℝ ↦
      Complex.exp (-Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ))).mul hf_cont
  · rw [hshift ξ, norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul,
      paperFourier2D_gaussianMollifierOrigin hγ, norm_mul, Real.norm_of_nonneg (by positivity),
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp_split : ‖Complex.exp (-(((γ ^ 2 * (ξ.1 ^ 2 + ξ.2 ^ 2)) / 2 : ℝ) : ℂ))‖ =
        Real.exp (-(a * ξ.1 ^ 2)) * Real.exp (-(a * ξ.2 ^ 2)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1; simp only [Complex.neg_re, Complex.ofReal_re, a]; ring
    rw [hexp_split]

/-- Repaired exact Gaussian kernel recovery at any shift point $x \in \mathbb{R} \times
\mathbb{R}$: under the single-covering hypotheses on $(C, b)$,
$(R^\Gamma)^*(\Psi_{\delta^\gamma(\cdot, x)})(y) = \delta^\gamma(y, x)$. -/
theorem affineDynamicBackproj_analyticRecKernel_gaussianMollifier2D
    {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (b : ℝ → ℝ × ℝ)
    (hC_diff : ∀ i j, ContDiff ℝ 1 (fun ψ ↦ C ψ i j))
    (hC_det : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), (C φ).det ≠ 0)
    (h_wronsk : ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi), angularWronskian C φ ≠ 0)
    (h_inj : InjOn (deformedPolarMap C) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))
    (h_full : volume ((deformedPolarMap C '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))ᶜ) = 0)
    {γ : ℝ} (hγ : 0 < γ) (x y : ℝ × ℝ) :
    affineDynamicBackproj C b
      (analyticRecKernel C b (fun z ↦ gaussianMollifier2D γ z x)) y =
      gaussianMollifier2D γ y x :=
  affineDynamicBackproj_analyticRecKernel_eq b hC_diff hC_det h_wronsk h_inj h_full
    (continuous_gaussianMollifier2D_left γ x) (integrable_gaussianMollifier2D hγ x)
    (integrable_paperFourier2D_gaussianMollifier2D hγ x) y

/-- Closed-form Gaussian kernel inversion under the single-covering hypotheses on $(C, b)$:
$(R^\Gamma)^*(T^{(0, (C_\varphi^{-1} x)^\top \theta)} \psi^\gamma)(y) = \delta^\gamma(y, x)$,
where $\psi^\gamma = \mathrm{gaussianRecKernel}\,C\,b\,\gamma$. -/
theorem affineDynamicBackproj_gaussianRecKernel_eq {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (b : ℝ → ℝ × ℝ) (hC_diff : ∀ i j, ContDiff ℝ 1 (fun ψ ↦ C ψ i j))
    (hC_det : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), (C φ).det ≠ 0)
    (h_wronsk : ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi), angularWronskian C φ ≠ 0)
    (h_inj : InjOn (deformedPolarMap C) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))
    (h_full : volume ((deformedPolarMap C '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))ᶜ) = 0)
    {γ : ℝ} (hγ : 0 < γ) (x y : ℝ × ℝ) :
    affineDynamicBackproj C b (sinogramShift C x (gaussianRecKernel C b γ)) y =
      gaussianMollifier2D γ y x := by
  have heq : affineDynamicBackproj C b (sinogramShift C x (gaussianRecKernel C b γ)) y =
      affineDynamicBackproj C b
        (analyticRecKernel C b (fun z ↦ gaussianMollifier2D γ z x)) y := by
    rw [affineDynamicBackproj_apply, affineDynamicBackproj_apply]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hφ
    have hdet : (C φ).det ≠ 0 := hC_det φ hφ
    rw [gaussianMollifier2D_eq_planarTranslate_origin,
      analyticRecKernel_planarTranslate C b x (gaussianMollifierOrigin γ) hdet,
      sinogramShift_apply, sinogramShift_apply,
      analyticRecKernel_gaussianMollifierOrigin C b hγ φ hdet]
  rw [heq]
  exact affineDynamicBackproj_analyticRecKernel_gaussianMollifier2D b hC_diff hC_det h_wronsk
    h_inj h_full hγ x y

private lemma continuousOn_angularWronskian_of_cramer {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hC_diff : ∀ i j, ContDiff ℝ 1 (fun ψ ↦ C ψ i j))
    (hC_det : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), (C φ).det ≠ 0) :
    ContinuousOn (angularWronskian C) (Icc 0 (2 * Real.pi)) := by
  have hc : ∀ i j, Continuous (fun ψ ↦ C ψ i j) :=
    fun i j ↦ (hC_diff i j).continuous
  have hdc : ∀ i j, Continuous (fun ψ ↦ deriv (fun τ ↦ C τ i j) ψ) :=
    fun i j ↦ (hC_diff i j).continuous_deriv le_rfl
  have hdet_c : Continuous (fun ψ ↦ (C ψ).det) := by
    have hfn : (fun ψ ↦ (C ψ).det) = fun ψ ↦ C ψ 0 0 * C ψ 1 1 - C ψ 0 1 * C ψ 1 0 := by
      ext ψ; exact Matrix.det_fin_two (C ψ)
    rw [hfn]; fun_prop
  have hdet_d : ∀ φ : ℝ, HasDerivAt (fun ψ ↦ (C ψ).det)
      (deriv (fun τ ↦ C τ 0 0) φ * C φ 1 1 + C φ 0 0 * deriv (fun τ ↦ C τ 1 1) φ -
        (deriv (fun τ ↦ C τ 0 1) φ * C φ 1 0 + C φ 0 1 * deriv (fun τ ↦ C τ 1 0) φ)) φ := by
    intro φ
    have h00 := ((hC_diff 0 0).differentiable one_ne_zero φ).hasDerivAt
    have h01 := ((hC_diff 0 1).differentiable one_ne_zero φ).hasDerivAt
    have h10 := ((hC_diff 1 0).differentiable one_ne_zero φ).hasDerivAt
    have h11 := ((hC_diff 1 1).differentiable one_ne_zero φ).hasDerivAt
    have hfn : (fun ψ ↦ (C ψ).det) = fun ψ ↦ C ψ 0 0 * C ψ 1 1 - C ψ 0 1 * C ψ 1 0 := by
      ext ψ; exact Matrix.det_fin_two (C ψ)
    rw [hfn]; exact (h00.mul h11).sub (h01.mul h10)
  have hdet'_c : Continuous (fun ψ ↦ deriv (fun τ ↦ (C τ).det) ψ) := by
    have hfn : (fun ψ ↦ deriv (fun τ ↦ (C τ).det) ψ) = fun ψ ↦
        deriv (fun τ ↦ C τ 0 0) ψ * C ψ 1 1 + C ψ 0 0 * deriv (fun τ ↦ C τ 1 1) ψ -
          (deriv (fun τ ↦ C τ 0 1) ψ * C ψ 1 0 + C ψ 0 1 * deriv (fun τ ↦ C τ 1 0) ψ) := by
      ext ψ; exact (hdet_d ψ).deriv
    rw [hfn]; fun_prop
  let u₁ : ℝ → ℝ := fun ψ ↦ (invTransposeTheta (C ψ) ψ).1
  let u₂ : ℝ → ℝ := fun ψ ↦ (invTransposeTheta (C ψ) ψ).2
  have hu₁_eq : u₁ = fun ψ ↦ (C ψ 1 1 * Real.cos ψ - C ψ 1 0 * Real.sin ψ) / (C ψ).det := by
    ext ψ; exact congr_arg Prod.fst (invTransposeTheta_eq_cramer (C ψ) ψ)
  have hu₂_eq : u₂ = fun ψ ↦ (-C ψ 0 1 * Real.cos ψ + C ψ 0 0 * Real.sin ψ) / (C ψ).det := by
    ext ψ; exact congr_arg Prod.snd (invTransposeTheta_eq_cramer (C ψ) ψ)
  have hu₁_c : ContinuousOn u₁ (Icc 0 (2 * Real.pi)) := by
    rw [hu₁_eq]; exact ContinuousOn.div (by fun_prop) hdet_c.continuousOn hC_det
  have hu₂_c : ContinuousOn u₂ (Icc 0 (2 * Real.pi)) := by
    rw [hu₂_eq]; exact ContinuousOn.div (by fun_prop) hdet_c.continuousOn hC_det
  have hdu₁_c : ContinuousOn (deriv u₁) (Icc 0 (2 * Real.pi)) := by
    let g₁ : ℝ → ℝ := fun φ ↦
        (((deriv (fun τ ↦ C τ 1 1) φ * Real.cos φ + C φ 1 1 * (-Real.sin φ)) -
            (deriv (fun τ ↦ C τ 1 0) φ * Real.sin φ + C φ 1 0 * Real.cos φ)) * (C φ).det -
          (C φ 1 1 * Real.cos φ - C φ 1 0 * Real.sin φ) * deriv (fun τ ↦ (C τ).det) φ) /
          (C φ).det ^ 2
    have hg₁_c : ContinuousOn g₁ (Icc 0 (2 * Real.pi)) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ ↦ pow_ne_zero 2 (hC_det φ hφ)
    refine hg₁_c.congr fun φ hφ ↦ ?_
    have h11 := ((hC_diff 1 1).differentiable one_ne_zero φ).hasDerivAt
    have h10 := ((hC_diff 1 0).differentiable one_ne_zero φ).hasDerivAt
    have hn := (h11.mul (Real.hasDerivAt_cos φ)).sub (h10.mul (Real.hasDerivAt_sin φ))
    have hd := (hdet_d φ).deriv ▸ (hdet_d φ)
    have hdiv := hn.div hd (hC_det φ hφ)
    change deriv u₁ φ = g₁ φ
    rw [hu₁_eq]; exact hdiv.deriv
  have hdu₂_c : ContinuousOn (deriv u₂) (Icc 0 (2 * Real.pi)) := by
    let g₂ : ℝ → ℝ := fun φ ↦
        ((((-(deriv (fun τ ↦ C τ 0 1) φ)) * Real.cos φ + (-C φ 0 1) * (-Real.sin φ)) +
            (deriv (fun τ ↦ C τ 0 0) φ * Real.sin φ + C φ 0 0 * Real.cos φ)) * (C φ).det -
          (-C φ 0 1 * Real.cos φ + C φ 0 0 * Real.sin φ) * deriv (fun τ ↦ (C τ).det) φ) /
          (C φ).det ^ 2
    have hg₂_c : ContinuousOn g₂ (Icc 0 (2 * Real.pi)) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ ↦ pow_ne_zero 2 (hC_det φ hφ)
    refine hg₂_c.congr fun φ hφ ↦ ?_
    have h01 := ((hC_diff 0 1).differentiable one_ne_zero φ).hasDerivAt
    have h00 := ((hC_diff 0 0).differentiable one_ne_zero φ).hasDerivAt
    have hn := (h01.neg.mul (Real.hasDerivAt_cos φ)).add (h00.mul (Real.hasDerivAt_sin φ))
    have hd := (hdet_d φ).deriv ▸ (hdet_d φ)
    have hdiv := hn.div hd (hC_det φ hφ)
    change deriv u₂ φ = g₂ φ
    rw [hu₂_eq]; exact hdiv.deriv
  have hwr : angularWronskian C = fun φ ↦ u₁ φ * deriv u₂ φ - u₂ φ * deriv u₁ φ := rfl
  rw [hwr]; exact (hu₁_c.mul hdu₂_c).sub (hu₂_c.mul hdu₁_c)

private lemma continuousOn_gaussianRecKernel {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ → ℝ × ℝ}
    (hC_diff : ∀ i j, ContDiff ℝ 1 (fun ψ ↦ C ψ i j)) (hb_cont : Continuous b)
    (hC_det : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), (C φ).det ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (Function.uncurry (gaussianRecKernel C b γ))
      (Icc 0 (2 * Real.pi) ×ˢ (univ : Set ℝ)) := by
  have hC_cont : Continuous C :=
    continuous_iff_continuousAt.mpr fun φ ↦
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        (hC_diff i j).continuous.continuousAt
  have hdet_c : Continuous (fun φ : ℝ ↦ (C φ).det) := hC_cont.matrix_det
  have hwr_c : ContinuousOn (angularWronskian C) (Icc 0 (2 * Real.pi)) :=
    continuousOn_angularWronskian_of_cramer hC_diff hC_det
  have hu₁_c : ContinuousOn (fun φ : ℝ ↦ (invTransposeTheta (C φ) φ).1) (Icc 0 (2 * Real.pi)) := by
    have hfn : (fun φ : ℝ ↦ (invTransposeTheta (C φ) φ).1) =
        fun φ ↦ (C φ 1 1 * Real.cos φ - C φ 1 0 * Real.sin φ) / (C φ).det := by
      ext φ; exact congr_arg Prod.fst (invTransposeTheta_eq_cramer (C φ) φ)
    rw [hfn]
    have h11 : Continuous (fun φ ↦ C φ 1 1) := (hC_diff 1 1).continuous
    have h10 : Continuous (fun φ ↦ C φ 1 0) := (hC_diff 1 0).continuous
    exact ContinuousOn.div (by fun_prop) hdet_c.continuousOn hC_det
  have hu₂_c : ContinuousOn (fun φ : ℝ ↦ (invTransposeTheta (C φ) φ).2) (Icc 0 (2 * Real.pi)) := by
    have hfn : (fun φ : ℝ ↦ (invTransposeTheta (C φ) φ).2) =
        fun φ ↦ (-C φ 0 1 * Real.cos φ + C φ 0 0 * Real.sin φ) / (C φ).det := by
      ext φ; exact congr_arg Prod.snd (invTransposeTheta_eq_cramer (C φ) φ)
    rw [hfn]
    have h01 : Continuous (fun φ ↦ C φ 0 1) := (hC_diff 0 1).continuous
    have h00 : Continuous (fun φ ↦ C φ 0 0) := (hC_diff 0 0).continuous
    exact ContinuousOn.div (by fun_prop) hdet_c.continuousOn hC_det
  have hNsq_c : ContinuousOn (fun φ : ℝ ↦ invTransposeThetaNormSq (C φ) φ)
      (Icc 0 (2 * Real.pi)) := by
    simp_rw [invTransposeThetaNormSq_apply]
    exact (hu₁_c.pow 2).add (hu₂_c.pow 2)
  have hnorm_c : ContinuousOn (fun φ : ℝ ↦ Real.sqrt (invTransposeThetaNormSq (C φ) φ))
      (Icc 0 (2 * Real.pi)) := hNsq_c.sqrt
  have hlin_c : ContinuousOn (fun φ : ℝ ↦ linearInvProj (C φ) (b φ) φ)
      (Icc 0 (2 * Real.pi)) := by
    have hfn : (fun φ : ℝ ↦ linearInvProj (C φ) (b φ) φ) =
        fun φ ↦ (b φ).1 * (invTransposeTheta (C φ) φ).1 +
          (b φ).2 * (invTransposeTheta (C φ) φ).2 := by
      ext φ; exact linearInvProj_eq_dot_invTransposeTheta (C φ) (b φ) φ
    rw [hfn]
    have hb1 : Continuous (fun φ ↦ (b φ).1) := continuous_fst.comp hb_cont
    have hb2 : Continuous (fun φ ↦ (b φ).2) := continuous_snd.comp hb_cont
    exact (hb1.continuousOn.mul hu₁_c).add (hb2.continuousOn.mul hu₂_c)
  let T : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ (univ : Set ℝ)
  have hNsq_ne : ∀ p ∈ T, 4 * Real.pi ^ 2 * γ ^ 2 * invTransposeThetaNormSq (C p.1) p.1 ≠ 0 :=
    fun p hp ↦ mul_ne_zero (by positivity) (invTransposeThetaNormSq_pos (hC_det p.1 hp.1) p.1).ne'
  have hnorm_ne : ∀ p ∈ T, γ * Real.sqrt (invTransposeThetaNormSq (C p.1) p.1) ≠ 0 :=
    fun p hp ↦ mul_ne_zero hγ.ne'
      (Real.sqrt_pos.mpr (invTransposeThetaNormSq_pos (hC_det p.1 hp.1) p.1)).ne'
  have hnorm2_ne : ∀ p ∈ T,
      Real.sqrt 2 * γ * Real.sqrt (invTransposeThetaNormSq (C p.1) p.1) ≠ 0 := fun p hp ↦
    mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne' hγ.ne')
      (Real.sqrt_pos.mpr (invTransposeThetaNormSq_pos (hC_det p.1 hp.1) p.1)).ne'
  have hfst : MapsTo Prod.fst T (Icc 0 (2 * Real.pi)) := fun _ hp ↦ hp.1
  have hdet_T : ContinuousOn (fun p : ℝ × ℝ ↦ (C p.1).det) T :=
    hdet_c.continuousOn.comp continuous_fst.continuousOn hfst
  have hwr_T : ContinuousOn (fun p : ℝ × ℝ ↦ angularWronskian C p.1) T :=
    hwr_c.comp continuous_fst.continuousOn hfst
  have hNsq_T : ContinuousOn (fun p : ℝ × ℝ ↦ invTransposeThetaNormSq (C p.1) p.1) T :=
    hNsq_c.comp continuous_fst.continuousOn hfst
  have hnorm_T : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (invTransposeThetaNormSq (C p.1) p.1)) T :=
    hnorm_c.comp continuous_fst.continuousOn hfst
  have hlin_T : ContinuousOn (fun p : ℝ × ℝ ↦ linearInvProj (C p.1) (b p.1) p.1) T :=
    hlin_c.comp continuous_fst.continuousOn hfst
  have hpref_c : ContinuousOn (fun p : ℝ × ℝ ↦
      (|(C p.1).det| * |angularWronskian C p.1|) /
        (4 * Real.pi ^ 2 * γ ^ 2 * invTransposeThetaNormSq (C p.1) p.1)) T :=
    ContinuousOn.div (hdet_T.abs.mul hwr_T.abs) (continuousOn_const.mul hNsq_T) hNsq_ne
  have hsShift_c : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 + linearInvProj (C p.1) (b p.1) p.1) T :=
    continuous_snd.continuousOn.add hlin_T
  have hfac_c : ContinuousOn (fun p : ℝ × ℝ ↦
      (Real.sqrt 2 * (p.2 + linearInvProj (C p.1) (b p.1) p.1)) /
        (γ * Real.sqrt (invTransposeThetaNormSq (C p.1) p.1))) T :=
    ContinuousOn.div (continuousOn_const.mul hsShift_c) (continuousOn_const.mul hnorm_T) hnorm_ne
  have hdaw_arg_c : ContinuousOn (fun p : ℝ × ℝ ↦
      (p.2 + linearInvProj (C p.1) (b p.1) p.1) /
        (Real.sqrt 2 * γ * Real.sqrt (invTransposeThetaNormSq (C p.1) p.1))) T :=
    ContinuousOn.div hsShift_c (continuousOn_const.mul hnorm_T) hnorm2_ne
  have hdaw_c : ContinuousOn (fun p : ℝ × ℝ ↦
      dawsonIntegral ((p.2 + linearInvProj (C p.1) (b p.1) p.1) /
        (Real.sqrt 2 * γ * Real.sqrt (invTransposeThetaNormSq (C p.1) p.1)))) T :=
    continuous_dawsonIntegral.continuousOn.comp hdaw_arg_c (mapsTo_univ _ _)
  exact hpref_c.mul (continuousOn_const.sub (hfac_c.mul hdaw_c))

/-- Full single-covering Gaussian dynamic filtered backprojection reconstruction theorem: under
$C^1$ matrices $C$, continuous shifts $b$, $\det C(\varphi) \neq 0$ on $[0, 2\pi]$,
$h(\varphi) \neq 0$ on $(0, 2\pi)$, and injectivity + full-measure image of `deformedPolarMap C`,
applying `dynamicFBPRec C (gaussianRecKernel C b γ)` to $R^\Gamma f$ recovers the
Gaussian-mollified density $\int_{\mathbb{R} \times \mathbb{R}} f(y)\,\delta^\gamma(y, x)\,dy$
for any compactly supported continuous $f$. -/
theorem dynamicFBPRec_gaussianRecKernel_eq_integral {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {b : ℝ → ℝ × ℝ} (hC_diff : ∀ i j, ContDiff ℝ 1 (fun ψ ↦ C ψ i j))
    (hb_cont : Continuous b) (hC_det : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), (C φ).det ≠ 0)
    (h_wronsk : ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi), angularWronskian C φ ≠ 0)
    (h_inj : InjOn (deformedPolarMap C) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))
    (h_full : volume ((deformedPolarMap C '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))ᶜ) = 0)
    {γ : ℝ} (hγ : 0 < γ) {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (x : ℝ × ℝ) :
    dynamicFBPRec C (gaussianRecKernel C b γ)
        (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f) x =
      ∫ y : ℝ × ℝ, f y * gaussianMollifier2D γ y x := by
  have hC_cont : Continuous C :=
    continuous_iff_continuousAt.mpr fun φ ↦
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        (hC_diff i j).continuous.continuousAt
  let Ψ₀ : ℝ → ℝ → ℝ := gaussianRecKernel C b γ
  have hΨ_contOn : ContinuousOn (Function.uncurry Ψ₀) (Icc 0 (2 * Real.pi) ×ˢ (univ : Set ℝ)) :=
    continuousOn_gaussianRecKernel hC_diff hb_cont hC_det hγ
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let F : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    f p.2 * (|(C p.1).det|⁻¹ *
      sinogramShift C x Ψ₀ p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1))
  let T_prod : Set (ℝ × (ℝ × ℝ)) := Icc 0 (2 * Real.pi) ×ˢ (univ : Set (ℝ × ℝ))
  have hc_entry : ∀ i j, Continuous (fun φ : ℝ ↦ C φ i j) :=
    fun i j ↦ (hC_diff i j).continuous
  have hdet_c : Continuous (fun φ : ℝ ↦ (C φ).det) := hC_cont.matrix_det
  have hdet_on : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ |(C p.1).det|⁻¹) T_prod :=
    ((continuous_abs.comp hdet_c).continuousOn.comp continuous_fst.continuousOn
      (mapsTo_univ _ _)).inv₀ fun p hp ↦ abs_ne_zero.mpr (hC_det p.1 hp.1)
  have hdy1 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 - (b p.1).1) :=
    (continuous_fst.comp continuous_snd).sub (continuous_fst.comp (hb_cont.comp continuous_fst))
  have hdy2 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2 - (b p.1).2) :=
    (continuous_snd.comp continuous_snd).sub (continuous_snd.comp (hb_cont.comp continuous_fst))
  have haff_on : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ affineInvProj (C p.1) (b p.1) p.2 p.1)
      T_prod := by
    have hfn : (fun p : ℝ × (ℝ × ℝ) ↦ affineInvProj (C p.1) (b p.1) p.2 p.1) =
        fun p ↦ (((C p.1) 1 1 * (p.2.1 - (b p.1).1) -
            (C p.1) 0 1 * (p.2.2 - (b p.1).2)) / (C p.1).det) * Real.cos p.1 +
          ((-(C p.1) 1 0 * (p.2.1 - (b p.1).1) +
            (C p.1) 0 0 * (p.2.2 - (b p.1).2)) / (C p.1).det) * Real.sin p.1 := by
      ext p; rw [affineInvProj_apply, planarAffineInv_eq_cramer]
    rw [hfn]
    have h1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
        ((C p.1) 1 1 * (p.2.1 - (b p.1).1) - (C p.1) 0 1 * (p.2.2 - (b p.1).2)) /
          (C p.1).det) T_prod :=
      ContinuousOn.div (by fun_prop) (hdet_c.continuousOn.comp continuous_fst.continuousOn
        (mapsTo_univ _ _)) fun p hp ↦ hC_det p.1 hp.1
    have h2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
        (-(C p.1) 1 0 * (p.2.1 - (b p.1).1) + (C p.1) 0 0 * (p.2.2 - (b p.1).2)) /
          (C p.1).det) T_prod :=
      ContinuousOn.div (by fun_prop) (hdet_c.continuousOn.comp continuous_fst.continuousOn
        (mapsTo_univ _ _)) fun p hp ↦ hC_det p.1 hp.1
    exact (h1.mul (Real.continuous_cos.continuousOn.comp continuous_fst.continuousOn
        (mapsTo_univ _ _))).add
      (h2.mul (Real.continuous_sin.continuousOn.comp continuous_fst.continuousOn
        (mapsTo_univ _ _)))
  have hlin_on : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ linearInvProj (C p.1) x p.1) T_prod := by
    have hfn : (fun p : ℝ × (ℝ × ℝ) ↦ linearInvProj (C p.1) x p.1) =
        fun p ↦ x.1 * ((C p.1 1 1 * Real.cos p.1 - C p.1 1 0 * Real.sin p.1) / (C p.1).det) +
          x.2 * ((-C p.1 0 1 * Real.cos p.1 + C p.1 0 0 * Real.sin p.1) / (C p.1).det) := by
      ext p; rw [linearInvProj_eq_dot_invTransposeTheta, invTransposeTheta_eq_cramer]
    rw [hfn]
    have h1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
        (C p.1 1 1 * Real.cos p.1 - C p.1 1 0 * Real.sin p.1) / (C p.1).det) T_prod :=
      ContinuousOn.div (by fun_prop) (hdet_c.continuousOn.comp continuous_fst.continuousOn
        (mapsTo_univ _ _)) fun p hp ↦ hC_det p.1 hp.1
    have h2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
        (-C p.1 0 1 * Real.cos p.1 + C p.1 0 0 * Real.sin p.1) / (C p.1).det) T_prod :=
      ContinuousOn.div (by fun_prop) (hdet_c.continuousOn.comp continuous_fst.continuousOn
        (mapsTo_univ _ _)) fun p hp ↦ hC_det p.1 hp.1
    exact (continuousOn_const.mul h1).add (continuousOn_const.mul h2)
  have harg_on : MapsTo (fun p : ℝ × (ℝ × ℝ) ↦
      (p.1, affineInvProj (C p.1) (b p.1) p.2 p.1 - linearInvProj (C p.1) x p.1))
      T_prod (Icc 0 (2 * Real.pi) ×ˢ (univ : Set ℝ)) := fun p hp ↦ ⟨hp.1, trivial⟩
  have hΨ_shift_on : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
      sinogramShift C x Ψ₀ p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1)) T_prod := by
    change ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
      Function.uncurry Ψ₀ (p.1, affineInvProj (C p.1) (b p.1) p.2 p.1 -
        linearInvProj (C p.1) x p.1)) T_prod
    exact hΨ_contOn.comp ((continuous_fst.continuousOn).prodMk (haff_on.sub hlin_on)) harg_on
  have hF_on : ContinuousOn F T_prod :=
    (hf_cont.continuousOn.comp continuous_snd.continuousOn (mapsTo_univ _ _)).mul
      (hdet_on.mul hΨ_shift_on)
  let K : Set (ℝ × (ℝ × ℝ)) := Icc 0 (2 * Real.pi) ×ˢ tsupport f
  have hK_comp : IsCompact K := isCompact_Icc.prod hf_supp.isCompact
  have hK_sub : K ⊆ T_prod := prod_mono Subset.rfl (subset_univ _)
  let μP : Measure (ℝ × (ℝ × ℝ)) := (volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))
  have hF_int_K : Integrable (K.indicator F) μP :=
    (integrable_indicator_iff hK_comp.isClosed.measurableSet).mpr
      ((hF_on.mono hK_sub).integrableOn_compact hK_comp)
  have hle : ν.prod volume ≤ μP := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hF_prod : Integrable F (ν.prod volume) := by
    refine (hF_int_K.mono_measure hle).congr ?_
    have h_ae : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(ν.prod volume), p.1 ∈ Ioc 0 (2 * Real.pi) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h_ae] with p hp
    by_cases hy : p.2 ∈ tsupport f
    · exact Set.indicator_of_mem (⟨⟨hp.1.le, hp.2⟩, hy⟩ : p ∈ K) F
    · have hfy : f p.2 = 0 := image_eq_zero_of_notMem_tsupport hy
      have hpK : p ∉ K := fun hmem ↦ hy hmem.2
      simp [F, Set.indicator_of_notMem hpK, hfy]
  have hslice_ae : ∀ᵐ φ : ℝ ∂ν,
      (∫ s : ℝ, dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ s *
          sinogramShift C x Ψ₀ φ s) =
        ∫ y : ℝ × ℝ, F (φ, y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hF_prod.prod_right_ae] with φ hφ hφ_int
    have hdet : (C φ).det ≠ 0 := hC_det φ ⟨hφ.1.le, hφ.2⟩
    have hdet_pos : |(C φ).det| ≠ 0 := abs_ne_zero.mpr hdet
    have hφ_unscaled : Integrable
        (fun y : ℝ × ℝ ↦ f y * sinogramShift C x Ψ₀ φ (affineInvProj (C φ) (b φ) y φ)) volume := by
      refine (hφ_int.const_mul |(C φ).det|).congr (.of_forall fun y ↦ ?_)
      dsimp [F]
      calc
        |(C φ).det| * (f y * (|(C φ).det|⁻¹ *
            sinogramShift C x Ψ₀ φ (affineInvProj (C φ) (b φ) y φ))) =
          (|(C φ).det| * |(C φ).det|⁻¹) *
            (f y * sinogramShift C x Ψ₀ φ (affineInvProj (C φ) (b φ) y φ)) := by ring
        _ = f y * sinogramShift C x Ψ₀ φ (affineInvProj (C φ) (b φ) y φ) := by
          rw [mul_inv_cancel₀ hdet_pos, one_mul]
    exact dynamicPlanarRadon_slice_duality C b φ hdet hφ_unscaled
  rw [dynamicFBPRec_eq_sinogramShift, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (∫ φ, (∫ s : ℝ, dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ s *
      sinogramShift C x Ψ₀ φ s) ∂ν) = _
  rw [integral_congr_ae hslice_ae, ← integral_prod F hF_prod, integral_prod_symm F hF_prod]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [F, ν]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_const_mul (f y)]
  congr 1
  rw [← affineDynamicBackproj_apply]
  exact affineDynamicBackproj_gaussianRecKernel_eq b hC_diff hC_det h_wronsk h_inj h_full hγ x y

end CounterexampleAndRepairedInversion

end Papers.arxiv_2403_08714
