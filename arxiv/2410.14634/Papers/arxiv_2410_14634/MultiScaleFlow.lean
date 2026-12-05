module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Nagar, Girish Varma, "Parallel
   Backpropagation for Inverse of a Convolution with Application to Normalizing Flows",
   arXiv:2410.14634 (v1), https://arxiv.org/abs/2410.14634. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14634.InverseFlow

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Multi-Scale Inverse-Flow Step, Model Composition, and Exact Likelihood

Formalizes the composite `Inv_Flow` step (`InvFlowStep`), the multi-scale `Inverse-Flow`
architecture (`InverseFlowModel`), exact pushforward Gaussian density and log-likelihood theorems,
and a concrete 2-scale witness with non-zero cross-channel causal weights from Section 4
(Sections 4.1–4.3, Fig. `\ref{fig:ms_if_arch}`) of Nagar and Varma (`arXiv:2410.14634v1`).

## Main declarations

* `Papers.arxiv_2410_14634.InvFlowStep`,
  `Papers.arxiv_2410_14634.InvFlowStep.symm_apply_eq_conv2DMC`,
  `Papers.arxiv_2410_14634.map_stdGaussianPiMeasure_invFlowStep`,
  `Papers.arxiv_2410_14634.invFlowStep_logLikelihood`: single `Inv_Flow` step composing full
  `(C, C, k, k)` multi-channel `Inv_Conv` (`invConvMCHomeomorph`), `SplineActivation`, `ActNorm`,
  `1 × 1` convolution, and `Coupling`, with sampling via `conv2DMC` and exact log-likelihood.
* `Papers.arxiv_2410_14634.gridSize`, `Papers.arxiv_2410_14634.totalDim`,
  `Papers.arxiv_2410_14634.InverseFlowModel`,
  `Papers.arxiv_2410_14634.map_stdGaussianPiMeasure_invFlowModel`,
  `Papers.arxiv_2410_14634.invFlowModel_logLikelihood`: multi-scale `Squeeze` + `InvFlowStep` +
  `Split` normalizing flow architecture, Fréchet differentiability, and exact log-likelihood.
* `Papers.arxiv_2410_14634.exampleInvFlowStep`,
  `Papers.arxiv_2410_14634.exampleInverseFlowModel`,
  `Papers.arxiv_2410_14634.exampleInverseFlowModel_logLikelihood`: concrete 2-scale witness on
  `4` squeezed channels with non-zero cross-channel causal weights and nonlinear coupling.

## Source correspondence

* `sections/4_inverse_flow.tex` (Section 4, Eqs. (5)–(6), Sections 4.1–4.3,
  Fig. `\ref{fig:ms_if_arch}`), in `arXiv:2410.14634v1`.

## Formalization Notes

None in Section 4.
-/

public section

open MeasureTheory Set PaperLib
open scoped BigOperators ENNReal

namespace Papers.arxiv_2410_14634

/-! ### 1. Reindexing Equivalence Helpers -/

private noncomputable def reindexCLE {M N : ℕ} (e : Fin M ≃ Fin N) :
    (Fin M → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x j ↦ x (e.symm j)
      invFun := fun y i ↦ y (e i)
      left_inv := fun x ↦ funext fun i ↦ by simp
      right_inv := fun y ↦ funext fun j ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma abs_det_reindex_comp {M N : ℕ} (e₁ : Fin M ≃ Fin N) (e₂ : Fin N ≃ Fin M)
    (D : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) :
    |((reindexCLE e₂ : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp
      (D.comp (reindexCLE e₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)))).det| = |D.det| := by
  let L₁ := reindexCLE e₁
  let L₂ := reindexCLE e₂
  have hP : (L₂ : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp (L₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)) =
      Analysis.permLayerCLM (e₂.symm.trans e₁.symm) := by
    ext x i; rfl
  have hfac : (L₂ : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp
      (D.comp (L₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ))) =
      ((L₂ : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp (L₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ))).comp
        ((L₁.symm : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp
          (D.comp (L₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)))) := by
    ext x i; simp [L₁, L₂, reindexCLE]
  rw [hfac, Analysis.abs_det_comp, hP, Analysis.abs_det_permLayerCLM, one_mul]
  change |LinearMap.det ((L₁.symm.toLinearEquiv : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) ∘ₗ
    (D : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) ∘ₗ
    ((L₁.symm.toLinearEquiv).symm : (Fin M → ℝ) →ₗ[ℝ] (Fin N → ℝ)))| = _
  rw [LinearMap.det_conj]

/-! ### 2. InvFlowStep Composition and Exact Likelihood -/

/-- Single `Inv_Flow` step on `C` channels of `m × m` images composing multi-channel `Inv_Conv`
(`invConvMCHomeomorph`), `SplineActivation`, `ActNorm`, `Conv1x1`, and `Coupling`
(`Analysis.affineCouplingHomeomorph`). -/
structure InvFlowStep (C m : ℕ) where
  /-- Causal convolution kernel side length `k > 0`. -/
  kernelSize : ℕ
  /-- Positivity of the causal convolution kernel side length `k`. -/
  kernelSize_pos : 0 < kernelSize
  /-- Full `(C, C, k, k)` multi-channel causal convolution kernel. -/
  convKernel : Fin C → Fin C → Matrix (Fin kernelSize) (Fin kernelSize) ℝ
  /-- Number of smoothed-ReLU spline knots `B`. -/
  splineKnotsCount : ℕ
  /-- Positive base linear slope `α > 0` of the spline activation. -/
  splineAlpha : ℝ
  /-- Positivity of the base spline slope `α`. -/
  splineAlpha_pos : 0 < splineAlpha
  /-- Nonnegative knot weights for the spline activation. -/
  splineWeights : Fin splineKnotsCount → ℝ
  /-- Nonnegativity of all spline knot weights. -/
  splineWeights_nonneg : ∀ j, 0 ≤ splineWeights j
  /-- Knot locations for the spline activation. -/
  splineKnots : Fin splineKnotsCount → ℝ
  /-- Positive smoothing scale `ε > 0` for the spline activation. -/
  splineEps : ℝ
  /-- Positivity of the spline smoothing parameter `ε`. -/
  splineEps_pos : 0 < splineEps
  /-- Per-channel nonzero `ActNorm` scale parameters. -/
  actScale : Fin C → ℝ
  /-- Per-channel `ActNorm` shift parameters. -/
  actBias : Fin C → ℝ
  /-- Non-vanishing condition on `ActNorm` per-channel scales. -/
  actScale_ne_zero : ∀ c, actScale c ≠ 0
  /-- Invertible `C × C` channel-mixing matrix for the `1 × 1` convolution layer. -/
  conv1x1 : Matrix.GeneralLinearGroup (Fin C) ℝ
  /-- Prefix split index for the affine coupling layer. -/
  coupSplit : ℕ
  /-- Log-scale network of the affine coupling layer. -/
  coupScale : (Fin (C * (m * m)) → ℝ) → Fin (C * (m * m)) → ℝ
  /-- Translation network of the affine coupling layer. -/
  coupShift : (Fin (C * (m * m)) → ℝ) → Fin (C * (m * m)) → ℝ
  /-- Fréchet derivative field of `coupScale`. -/
  coupScaleDeriv : (Fin (C * (m * m)) → ℝ) →
    (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)
  /-- Fréchet derivative field of `coupShift`. -/
  coupShiftDeriv : (Fin (C * (m * m)) → ℝ) →
    (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)
  /-- Prefix-dependence hypothesis on `coupScale`. -/
  coupScale_prefix : Analysis.DependsOnlyOnPrefix coupSplit coupScale
  /-- Prefix-dependence hypothesis on `coupShift`. -/
  coupShift_prefix : Analysis.DependsOnlyOnPrefix coupSplit coupShift
  /-- Fréchet differentiability of `coupScale`. -/
  coupScale_hasFDerivAt : ∀ x, HasFDerivAt coupScale (coupScaleDeriv x) x
  /-- Fréchet differentiability of `coupShift`. -/
  coupShift_hasFDerivAt : ∀ x, HasFDerivAt coupShift (coupShiftDeriv x) x

namespace InvFlowStep

/-- Underlying `Analysis.FlowLayer` for the coupling stage of an `InvFlowStep`. -/
noncomputable def couplingFlowLayer {C m : ℕ} (step : InvFlowStep C m) :
    Analysis.FlowLayer (C * (m * m)) :=
  Analysis.FlowLayer.coupling step.coupSplit step.coupScale step.coupShift
    step.coupScaleDeriv step.coupShiftDeriv step.coupScale_prefix step.coupShift_prefix
    step.coupScale_hasFDerivAt step.coupShift_hasFDerivAt

/-- Multi-channel inverse-convolution stage homeomorphism of an `InvFlowStep`. -/
noncomputable def convLayer {C m : ℕ} (s : InvFlowStep C m) :
    (Fin (C * (m * m)) → ℝ) ≃ₜ (Fin (C * (m * m)) → ℝ) :=
  @invConvMCHomeomorph C m s.kernelSize ⟨s.kernelSize_pos.ne'⟩ s.convKernel

/-- Spline-activation stage homeomorphism of an `InvFlowStep`. -/
noncomputable def splineLayer {C m : ℕ} (s : InvFlowStep C m) :
    (Fin (C * (m * m)) → ℝ) ≃ₜ (Fin (C * (m * m)) → ℝ) :=
  splineHomeomorph (C * (m * m)) s.splineAlpha_pos s.splineWeights_nonneg s.splineKnots
    s.splineEps_pos

/-- `ActNorm` stage homeomorphism of an `InvFlowStep`. -/
noncomputable def actNormLayer {C m : ℕ} (s : InvFlowStep C m) :
    (Fin (C * (m * m)) → ℝ) ≃ₜ (Fin (C * (m * m)) → ℝ) :=
  actNormHomeomorph C m m s.actScale s.actBias s.actScale_ne_zero

/-- `1 × 1` convolution stage homeomorphism of an `InvFlowStep`. -/
noncomputable def conv1x1Layer {C m : ℕ} (s : InvFlowStep C m) :
    (Fin (C * (m * m)) → ℝ) ≃ₜ (Fin (C * (m * m)) → ℝ) :=
  conv1x1Homeomorph C m m s.conv1x1

/-- Affine coupling stage homeomorphism of an `InvFlowStep`. -/
noncomputable def couplingLayer {C m : ℕ} (s : InvFlowStep C m) :
    (Fin (C * (m * m)) → ℝ) ≃ₜ (Fin (C * (m * m)) → ℝ) :=
  Analysis.affineCouplingHomeomorph s.coupSplit s.coupScale s.coupShift
    s.coupScale_prefix s.coupShift_prefix
    (continuous_iff_continuousAt.mpr fun x ↦ (s.coupScale_hasFDerivAt x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x ↦ (s.coupShift_hasFDerivAt x).continuousAt)

/-- Forward homeomorphism of `InvFlowStep` (`Inv_Conv → SA → ActNorm → 1×1 Conv → Coupling`). -/
noncomputable def toHomeomorph {C m : ℕ} (step : InvFlowStep C m) :
    (Fin (C * (m * m)) → ℝ) ≃ₜ (Fin (C * (m * m)) → ℝ) :=
  step.convLayer.trans (step.splineLayer.trans (step.actNormLayer.trans
    (step.conv1x1Layer.trans step.couplingLayer)))

/-- Exact Fréchet derivative of `step.toHomeomorph` at `y`. -/
noncomputable def deriv {C m : ℕ} (s : InvFlowStep C m) (y : Fin (C * (m * m)) → ℝ) :
    (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ) :=
  let y1 := s.convLayer y
  let y4 := s.conv1x1Layer (s.actNormLayer (s.splineLayer y1))
  let d0 : (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ) :=
    @invConvMCFlatCLE C m s.kernelSize ⟨s.kernelSize_pos.ne'⟩ s.convKernel
  let d1 := splineDeriv (C * (m * m)) s.splineAlpha s.splineWeights s.splineKnots s.splineEps y1
  let d2 := actNormDeriv C m m s.actScale
  let d3 := conv1x1CLM C m m (s.conv1x1 : Matrix (Fin C) (Fin C) ℝ)
  let d4 := Analysis.affineCouplingForwardDeriv s.coupSplit s.coupScale s.coupShift
    s.coupScaleDeriv s.coupShiftDeriv y4
  d4.comp (d3.comp (d2.comp (d1.comp d0)))

/-- Exact log-absolute-determinant of `step.toHomeomorph` at `y` (`Inv_Conv` contributes `0`). -/
noncomputable def logDet {C m : ℕ} (s : InvFlowStep C m) (y : Fin (C * (m * m)) → ℝ) : ℝ :=
  let y1 := s.convLayer y
  let y4 := s.conv1x1Layer (s.actNormLayer (s.splineLayer y1))
  (∑ i : Fin (C * (m * m)),
      Real.log (splineScalarDeriv s.splineAlpha s.splineWeights s.splineKnots s.splineEps
        (y1 i))) +
    (m * m : ℝ) * ∑ c : Fin C, Real.log |s.actScale c| +
    (m * m : ℝ) * Real.log |(s.conv1x1 : Matrix (Fin C) (Fin C) ℝ).det| +
    Analysis.affineCouplingLogDet s.coupSplit s.coupScale y4

/-- Sampling pass `(step.toHomeomorph).symm` evaluates the multi-channel causal convolution
`conv2DMC` after inverting trailing layers. -/
theorem symm_apply_eq_conv2DMC {C m : ℕ} (step : InvFlowStep C m) (z : Fin (C * (m * m)) → ℝ)
    (c : Fin C) (p : Fin m × Fin m) :
    let w := step.splineLayer.symm (step.actNormLayer.symm (step.conv1x1Layer.symm
      (Analysis.affineCouplingInverse step.coupSplit step.coupScale step.coupShift z)))
    step.toHomeomorph.symm z (finProdFinEquiv (c, finProdFinEquiv p)) =
      @conv2DMC C m m step.kernelSize step.kernelSize
        ⟨step.kernelSize_pos.ne'⟩ ⟨step.kernelSize_pos.ne'⟩ step.convKernel
        (fun cq ↦ w (finProdFinEquiv (cq.1, finProdFinEquiv cq.2))) (c, p) := by
  unfold toHomeomorph convLayer couplingLayer
  simp only [Homeomorph.symm_trans_apply, Analysis.affineCouplingHomeomorph_symm_apply]
  exact @invConvMCHomeomorph_symm_apply C m step.kernelSize ⟨step.kernelSize_pos.ne'⟩
    step.convKernel _ c p

/-- Every `InvFlowStep` is everywhere Fréchet differentiable with derivative `step.deriv y`. -/
theorem hasFDerivAt_toHomeomorph {C m : ℕ} (s : InvFlowStep C m)
    (y : Fin (C * (m * m)) → ℝ) :
    HasFDerivAt s.toHomeomorph (s.deriv y) y := by
  have hf0 := @hasFDerivAt_invConvMCHomeomorph C m s.kernelSize ⟨s.kernelSize_pos.ne'⟩
    s.convKernel y
  have hf1 := hasFDerivAt_splineHomeomorph (C * (m * m)) s.splineAlpha_pos s.splineWeights_nonneg
    s.splineKnots s.splineEps_pos (s.convLayer y)
  have hf2 := hasFDerivAt_actNormHomeomorph C m m s.actScale s.actBias s.actScale_ne_zero
    (s.splineLayer (s.convLayer y))
  have hf3 := hasFDerivAt_conv1x1Homeomorph C m m s.conv1x1
    (s.actNormLayer (s.splineLayer (s.convLayer y)))
  have hcfun : (s.couplingLayer : (Fin (C * (m * m)) → ℝ) → (Fin (C * (m * m)) → ℝ)) =
      Analysis.affineCouplingForward s.coupSplit s.coupScale s.coupShift := by
    unfold couplingLayer; exact funext (Analysis.affineCouplingHomeomorph_apply _ _ _ _ _ _ _)
  have hf4 : HasFDerivAt s.couplingLayer
      (Analysis.affineCouplingForwardDeriv s.coupSplit s.coupScale s.coupShift
        s.coupScaleDeriv s.coupShiftDeriv
        (s.conv1x1Layer (s.actNormLayer (s.splineLayer (s.convLayer y)))))
      (s.conv1x1Layer (s.actNormLayer (s.splineLayer (s.convLayer y)))) := by
    rw [hcfun]; exact Analysis.hasFDerivAt_affineCouplingForward
      (s.coupScale_hasFDerivAt _) (s.coupShift_hasFDerivAt _)
  have hfun : (s.toHomeomorph : (Fin (C * (m * m)) → ℝ) → (Fin (C * (m * m)) → ℝ)) =
      (s.couplingLayer : _ → _) ∘ (s.conv1x1Layer : _ → _) ∘ (s.actNormLayer : _ → _) ∘
        (s.splineLayer : _ → _) ∘ (s.convLayer : _ → _) :=
    funext fun x ↦ by unfold toHomeomorph; simp [Homeomorph.trans_apply]
  rw [hfun]
  unfold convLayer at hf1 hf2 hf3 hf4
  unfold splineLayer at hf2 hf3 hf4
  unfold actNormLayer at hf3 hf4
  unfold conv1x1Layer at hf4
  unfold deriv convLayer splineLayer actNormLayer conv1x1Layer
  exact hf4.comp y (hf3.comp y (hf2.comp y (hf1.comp y hf0)))

private lemma comp_det_ne_zero {N : ℕ} {A B : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) : (A.comp B).det ≠ 0 := by
  rw [← abs_ne_zero, Analysis.abs_det_comp]
  exact mul_ne_zero (abs_ne_zero.mpr hA) (abs_ne_zero.mpr hB)

private lemma log_abs_det_comp5 {N : ℕ} (A B C D E : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hD : D.det ≠ 0) (hE : E.det ≠ 0) :
    (A.comp (B.comp (C.comp (D.comp E)))).det ≠ 0 ∧
      Real.log |(A.comp (B.comp (C.comp (D.comp E)))).det| =
        Real.log |A.det| + Real.log |B.det| + Real.log |C.det| + Real.log |D.det| +
          Real.log |E.det| := by
  have h1 := comp_det_ne_zero hD hE
  have h2 := comp_det_ne_zero hC h1
  have h3 := comp_det_ne_zero hB h2
  refine ⟨comp_det_ne_zero hA h3, ?_⟩
  rw [Analysis.log_abs_det_comp hA h3, Analysis.log_abs_det_comp hB h2,
    Analysis.log_abs_det_comp hC h1, Analysis.log_abs_det_comp hD hE]; ring

private lemma step_det_props {C m : ℕ} (s : InvFlowStep C m) (y : Fin (C * (m * m)) → ℝ) :
    (s.deriv y).det ≠ 0 ∧ Real.log |(s.deriv y).det| = s.logDet y := by
  let y1 := s.convLayer y
  let y4 := s.conv1x1Layer (s.actNormLayer (s.splineLayer y1))
  let d0 : (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ) :=
    @invConvMCFlatCLE C m s.kernelSize ⟨s.kernelSize_pos.ne'⟩ s.convKernel
  let d1 := splineDeriv (C * (m * m)) s.splineAlpha s.splineWeights s.splineKnots s.splineEps y1
  let d2 := actNormDeriv C m m s.actScale
  let d3 := conv1x1CLM C m m (s.conv1x1 : Matrix (Fin C) (Fin C) ℝ)
  let d4 := Analysis.affineCouplingForwardDeriv s.coupSplit s.coupScale s.coupShift
    s.coupScaleDeriv s.coupShiftDeriv y4
  have hd0 : d0.det = 1 :=
    @det_invConvMCFlatCLE_eq_one C m s.kernelSize ⟨s.kernelSize_pos.ne'⟩ s.convKernel
  have hd1 : d1.det ≠ 0 := (det_splineDeriv_pos (C * (m * m)) s.splineAlpha_pos
    s.splineWeights_nonneg s.splineKnots s.splineEps_pos y1).ne'
  have hd2 : d2.det ≠ 0 := by
    dsimp [d2]; rw [det_actNormDeriv]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun c _ ↦ s.actScale_ne_zero c)
  have hd3 : d3.det ≠ 0 := by
    dsimp [d3]; rw [det_conv1x1CLM]
    exact pow_ne_zero _ (Matrix.GeneralLinearGroup.det s.conv1x1).ne_zero
  have hd4 : d4.det ≠ 0 := by
    dsimp [d4]; rw [Analysis.det_affineCouplingForwardDeriv s.coupScale_prefix s.coupShift_prefix
      (s.coupScale_hasFDerivAt _) (s.coupShift_hasFDerivAt _)]
    exact (Analysis.affineCouplingDet_pos _ _ _).ne'
  rcases log_abs_det_comp5 d4 d3 d2 d1 d0 hd4 hd3 hd2 hd1 (by rw [hd0]; exact one_ne_zero) with
    ⟨hne, hlog⟩
  refine ⟨hne, ?_⟩
  change Real.log |(d4.comp (d3.comp (d2.comp (d1.comp d0)))).det| = s.logDet y
  rw [hlog, hd0, abs_one, Real.log_one, add_zero]
  unfold logDet
  dsimp [d1, d2, d3, d4]
  rw [log_abs_det_splineDeriv (C * (m * m)) s.splineAlpha_pos s.splineWeights_nonneg
      s.splineKnots s.splineEps_pos y1,
    log_abs_det_actNormDeriv _ _ _ s.actScale_ne_zero,
    log_abs_det_conv1x1CLM, Analysis.log_abs_det_affineCouplingForwardDeriv
      s.coupScale_prefix s.coupShift_prefix
      (s.coupScale_hasFDerivAt _) (s.coupShift_hasFDerivAt _)]
  ring

/-- The Jacobian determinant of `step.deriv y` is nonzero everywhere. -/
theorem det_deriv_ne_zero {C m : ℕ} (step : InvFlowStep C m) (y : Fin (C * (m * m)) → ℝ) :
    (step.deriv y).det ≠ 0 := (step_det_props step y).1

/-- Exact log-absolute-determinant of `step.deriv y` (showing `Inv_Conv` contributes `0`). -/
theorem log_abs_det_deriv {C m : ℕ} (step : InvFlowStep C m) (y : Fin (C * (m * m)) → ℝ) :
    Real.log |(step.deriv y).det| = step.logDet y := (step_det_props step y).2

end InvFlowStep

/-- Gaussian pushforward density theorem for a single `InvFlowStep`. -/
theorem map_stdGaussianPiMeasure_invFlowStep {C m : ℕ} (step : InvFlowStep C m) :
    (Analysis.stdGaussianPiMeasure (C * (m * m))).map step.toHomeomorph.symm =
      volume.withDensity (fun y ↦ ENNReal.ofReal (Analysis.pushforwardDensity
        (Analysis.stdGaussianPiPDFReal (C * (m * m))) step.toHomeomorph step.deriv y)) :=
  inverseFlow_pushforward_density step.toHomeomorph step.deriv step.hasFDerivAt_toHomeomorph

/-- Exact log-likelihood theorem for a single `InvFlowStep`. -/
theorem invFlowStep_logLikelihood {C m : ℕ} (step : InvFlowStep C m)
    (y : Fin (C * (m * m)) → ℝ) :
    Real.log (Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal (C * (m * m)))
      step.toHomeomorph step.deriv y) =
      Real.log (Analysis.stdGaussianPiPDFReal (C * (m * m)) (step.toHomeomorph y)) +
        step.logDet y := by
  rw [inverseFlow_logLikelihood step.toHomeomorph step.deriv (step.det_deriv_ne_zero y),
    step.log_abs_det_deriv y]

/-! ### 3. Multi-Scale InverseFlowModel -/

/-- Spatial grid side length at scale depth `numSplits`: `2 ^ (numSplits + 1) * m₀`. -/
def gridSize (numSplits m₀ : ℕ) : ℕ := 2 ^ (numSplits + 1) * m₀

/-- Definitional unfolding of `gridSize`. -/
theorem gridSize_def (numSplits m₀ : ℕ) :
    gridSize numSplits m₀ = 2 ^ (numSplits + 1) * m₀ := by
  unfold gridSize; rfl

/-- Total flattened tensor dimension at scale depth `numSplits`, initial channel count `C`, and
finest grid size `m₀`. -/
def totalDim (numSplits C m₀ : ℕ) : ℕ := C * (gridSize numSplits m₀ * gridSize numSplits m₀)

/-- Definitional unfolding of `totalDim`. -/
theorem totalDim_def (numSplits C m₀ : ℕ) :
    totalDim numSplits C m₀ = C * (gridSize numSplits m₀ * gridSize numSplits m₀) := by
  unfold totalDim; rfl

/-- Multi-scale `Inverse-Flow` model over `L = numSplits + 1` scales with `Squeeze`, sequences
of `InvFlowStep`s, and `Split` layers. -/
inductive InverseFlowModel : ℕ → ℕ → ℕ → Type where
  | final (C m₀ : ℕ) (steps : List (InvFlowStep (4 * C) m₀)) : InverseFlowModel 0 C m₀
  | scale {numSplits C m₀ : ℕ}
      (steps : List (InvFlowStep (4 * C) (gridSize numSplits m₀)))
      (rest : InverseFlowModel numSplits (2 * C) m₀) :
      InverseFlowModel (numSplits + 1) C m₀

private noncomputable def composeStepList {C m : ℕ} :
    List (InvFlowStep C m) → (Fin (C * (m * m)) → ℝ) ≃ₜ (Fin (C * (m * m)) → ℝ)
  | [] => Homeomorph.refl _
  | s :: ss => s.toHomeomorph.trans (composeStepList ss)

private noncomputable def stepListDeriv {C m : ℕ} :
    List (InvFlowStep C m) → (Fin (C * (m * m)) → ℝ) →
      (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)
  | [], _ => ContinuousLinearMap.id ℝ _
  | s :: ss, y => (stepListDeriv ss (s.toHomeomorph y)).comp (s.deriv y)

private noncomputable def stepListLogDet {C m : ℕ} :
    List (InvFlowStep C m) → (Fin (C * (m * m)) → ℝ) → ℝ
  | [], _ => 0
  | s :: ss, y => s.logDet y + stepListLogDet ss (s.toHomeomorph y)

private lemma hasFDerivAt_composeStepList {C m : ℕ} (ss : List (InvFlowStep C m))
    (y : Fin (C * (m * m)) → ℝ) :
    HasFDerivAt (composeStepList ss) (stepListDeriv ss y) y := by
  induction ss generalizing y with
  | nil => simpa [composeStepList, stepListDeriv] using hasFDerivAt_id (𝕜 := ℝ) y
  | cons s ss ih =>
    change HasFDerivAt (fun x ↦ composeStepList ss (s.toHomeomorph x))
      ((stepListDeriv ss (s.toHomeomorph y)).comp (s.deriv y)) y
    exact (ih (s.toHomeomorph y)).comp y (s.hasFDerivAt_toHomeomorph y)

private lemma det_stepListDeriv_ne_zero {C m : ℕ} (ss : List (InvFlowStep C m))
    (y : Fin (C * (m * m)) → ℝ) : (stepListDeriv ss y).det ≠ 0 := by
  induction ss generalizing y with
  | nil => simp [stepListDeriv, ContinuousLinearMap.det]
  | cons s ss ih =>
    rw [stepListDeriv, ← abs_ne_zero, Analysis.abs_det_comp]
    exact mul_ne_zero (abs_ne_zero.mpr (ih _)) (abs_ne_zero.mpr (s.det_deriv_ne_zero y))

private lemma log_abs_det_stepListDeriv {C m : ℕ} (ss : List (InvFlowStep C m))
    (y : Fin (C * (m * m)) → ℝ) :
    Real.log |(stepListDeriv ss y).det| = stepListLogDet ss y := by
  induction ss generalizing y with
  | nil => simp [stepListDeriv, stepListLogDet, ContinuousLinearMap.det]
  | cons s ss ih =>
    rw [stepListDeriv, stepListLogDet,
      Analysis.log_abs_det_comp (det_stepListDeriv_ne_zero ss _) (s.det_deriv_ne_zero y),
      s.log_abs_det_deriv y, ih, add_comm]

private noncomputable def tailProjCLM {M N : ℕ} (e : Fin M ≃ Fin N ⊕ Fin N) :
    (Fin M → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℝ) (e.symm (Sum.inr k))

private noncomputable def liftTailCLM {M N : ℕ} (e : Fin M ≃ Fin N ⊕ Fin N)
    (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    match e i with
    | Sum.inl _ => ContinuousLinearMap.proj (R := ℝ) i
    | Sum.inr k => ((ContinuousLinearMap.proj (R := ℝ) k).comp L).comp (tailProjCLM e)

private lemma liftTailCLM_apply {M N : ℕ} (e : Fin M ≃ Fin N ⊕ Fin N)
    (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (x : Fin M → ℝ) (i : Fin M) :
    liftTailCLM e L x i = match e i with
      | Sum.inl _ => x i
      | Sum.inr k => L (tailProjCLM e x) k := by
  cases he : e i <;> simp [liftTailCLM, he]

private lemma tailProjCLM_inr_eq {M N : ℕ} (e : Fin M ≃ Fin N ⊕ Fin N)
    (x : Fin M → ℝ) (f : Fin N → ℝ) :
    (tailProjCLM e fun j ↦
      match e j with | Sum.inl _ => x j | Sum.inr b => f b) = f :=
  funext fun k ↦ by simp [tailProjCLM]

private noncomputable def liftTailHomeomorph {M N : ℕ} (e : Fin M ≃ Fin N ⊕ Fin N)
    (g : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) : (Fin M → ℝ) ≃ₜ (Fin M → ℝ) where
  toFun x i := match e i with | Sum.inl _ => x i | Sum.inr b => g (tailProjCLM e x) b
  invFun x i := match e i with | Sum.inl _ => x i | Sum.inr b => g.symm (tailProjCLM e x) b
  left_inv x := funext fun i ↦ by
    dsimp only; rw [tailProjCLM_inr_eq]
    cases he : e i with
    | inl _ => rfl
    | inr b =>
      have hi : e.symm (Sum.inr b) = i := e.symm_apply_eq.mpr he.symm
      simp [tailProjCLM, hi]
  right_inv x := funext fun i ↦ by
    dsimp only; rw [tailProjCLM_inr_eq]
    cases he : e i with
    | inl _ => rfl
    | inr b =>
      have hi : e.symm (Sum.inr b) = i := e.symm_apply_eq.mpr he.symm
      simp [tailProjCLM, hi]
  continuous_toFun := continuous_pi fun i ↦ by
    cases he : e i with
    | inl _ => dsimp only; exact continuous_apply i
    | inr b =>
      dsimp only; exact (continuous_apply b).comp (g.continuous.comp (tailProjCLM e).continuous)
  continuous_invFun := continuous_pi fun i ↦ by
    cases he : e i with
    | inl _ => dsimp only; exact continuous_apply i
    | inr b =>
      dsimp only
      exact (continuous_apply b).comp (g.symm.continuous.comp (tailProjCLM e).continuous)

private lemma hasFDerivAt_liftTailHomeomorph {M N : ℕ} (e : Fin M ≃ Fin N ⊕ Fin N)
    (g : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) (Dg : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    {x : Fin M → ℝ} (hg : HasFDerivAt g Dg (tailProjCLM e x)) :
    HasFDerivAt (liftTailHomeomorph e g) (liftTailCLM e Dg) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  cases he : e i with
  | inl a =>
    have hfun : (fun y ↦ liftTailHomeomorph e g y i) = fun y ↦ y i :=
      funext fun y ↦ by simp [liftTailHomeomorph, he]
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp (liftTailCLM e Dg) =
        ContinuousLinearMap.proj (R := ℝ) i := by
      ext v; simp [liftTailCLM_apply, he]
    rw [hfun, hlin]; exact hasFDerivAt_apply i x
  | inr b =>
    have hfun : (fun y ↦ liftTailHomeomorph e g y i) = fun y ↦ g (tailProjCLM e y) b :=
      funext fun y ↦ by simp [liftTailHomeomorph, he]
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp (liftTailCLM e Dg) =
        ((ContinuousLinearMap.proj (R := ℝ) b).comp Dg).comp (tailProjCLM e) := by
      ext v; simp [liftTailCLM_apply, he]
    rw [hfun, hlin]
    have h1 := (hasFDerivAt_apply (𝕜 := ℝ) b (g (tailProjCLM e x))).comp (tailProjCLM e x) hg
    exact h1.comp x (tailProjCLM e).hasFDerivAt

private lemma det_liftTailCLM {M N : ℕ} (e : Fin M ≃ Fin N ⊕ Fin N)
    (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) : (liftTailCLM e L).det = L.det := by
  let B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) 0 0
      (LinearMap.toMatrix' (L : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)))
  have hmat : LinearMap.toMatrix' (liftTailCLM e L : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)) =
      Matrix.reindex e.symm e.symm B := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change liftTailCLM e L (Pi.single j (1 : ℝ)) i = B (e i) (e j)
    rw [liftTailCLM_apply]
    cases hi : e i <;> cases hj : e j
    · rename_i a₁ a₂
      simp only [B, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; rw [hi] at hj; cases hj; simp
      · have hne : a₁ ≠ a₂ := fun h ↦ hij (e.injective (hi.trans (by rw [h]; exact hj.symm)))
        simp [Pi.single_eq_of_ne hij, hne]
    · simp only [B, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
      simp [Pi.single_eq_of_ne hij]
    · simp only [B, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hvec : tailProjCLM e (Pi.single j (1 : ℝ)) = 0 := by
        ext k
        have hne : e.symm (Sum.inr k) ≠ j := fun h ↦ by
          have h1 : Sum.inr k = e j := (e.symm_apply_eq.mp h)
          rw [hj] at h1; cases h1
        simp [tailProjCLM, Pi.single_eq_of_ne hne]
      rw [hvec, map_zero, Pi.zero_apply]
    · rename_i k₁ k₂
      simp only [B, Matrix.fromBlocks_apply₂₂]
      have hvec : tailProjCLM e (Pi.single j (1 : ℝ)) = Pi.single k₂ (1 : ℝ) := by
        ext k
        simp only [tailProjCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
        by_cases hk : k = k₂
        · subst hk; simp [← hj]
        · have hne : e.symm (Sum.inr k) ≠ j := fun h ↦
            hk (Sum.inr.inj ((e.symm_apply_eq.mp h).trans hj))
          simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk]
      rw [hvec]
      change L (Pi.single k₂ (1 : ℝ)) k₁ = LinearMap.toMatrix' (↑L) k₁ k₂
      rw [LinearMap.toMatrix'_apply]; rfl
  change LinearMap.det (liftTailCLM e L : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)) = _
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_reindex_self]
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, LinearMap.det_toMatrix']

namespace InverseFlowModel

private lemma dim_final (C m₀ : ℕ) : totalDim 0 C m₀ = C * ((2 * m₀) * (2 * m₀)) := by
  unfold totalDim gridSize; simp

private lemma dim_final_out (C m₀ : ℕ) : (4 * C) * (m₀ * m₀) = totalDim 0 C m₀ := by
  rw [dim_final]; ring

private lemma dim_scale_in (ns C m₀ : ℕ) :
    totalDim (ns + 1) C m₀ = C * ((2 * gridSize ns m₀) * (2 * gridSize ns m₀)) := by
  unfold totalDim gridSize; rw [pow_succ]; ring

private lemma dim_scale_out (ns C m₀ : ℕ) :
    (4 * C) * (gridSize ns m₀ * gridSize ns m₀) = totalDim (ns + 1) C m₀ := by
  rw [dim_scale_in]; ring

private def eInFinal (C m₀ : ℕ) : Fin (totalDim 0 C m₀) ≃ Fin ((4 * C) * (m₀ * m₀)) :=
  (finCongr (dim_final C m₀)).trans (squeezeFlatEquiv C m₀ m₀)

private def eOutFinal (C m₀ : ℕ) : Fin ((4 * C) * (m₀ * m₀)) ≃ Fin (totalDim 0 C m₀) :=
  finCongr (dim_final_out C m₀)

private def eInScale (ns C m₀ : ℕ) :
    Fin (totalDim (ns + 1) C m₀) ≃ Fin ((4 * C) * (gridSize ns m₀ * gridSize ns m₀)) :=
  (finCongr (dim_scale_in ns C m₀)).trans (squeezeFlatEquiv C (gridSize ns m₀) (gridSize ns m₀))

private def eSplitScale (ns C m₀ : ℕ) :
    Fin ((4 * C) * (gridSize ns m₀ * gridSize ns m₀)) ≃
      Fin (totalDim ns (2 * C) m₀) ⊕ Fin (totalDim ns (2 * C) m₀) :=
  let h1 : (4 * C) * (gridSize ns m₀ * gridSize ns m₀) =
      (2 * (2 * C)) * (gridSize ns m₀ * gridSize ns m₀) := by ring
  let h2 : (2 * C) * (gridSize ns m₀ * gridSize ns m₀) = totalDim ns (2 * C) m₀ := by
    unfold totalDim; rfl
  ((finCongr h1).trans (splitFlatEquiv (2 * C) (gridSize ns m₀) (gridSize ns m₀))).trans
    (Equiv.sumCongr (finCongr h2) (finCongr h2))

private def eOutScale (ns C m₀ : ℕ) :
    Fin ((4 * C) * (gridSize ns m₀ * gridSize ns m₀)) ≃ Fin (totalDim (ns + 1) C m₀) :=
  finCongr (dim_scale_out ns C m₀)

/-- Forward homeomorphism of the multi-scale `InverseFlowModel`. -/
noncomputable def toHomeomorph :
    {ns C m₀ : ℕ} → InverseFlowModel ns C m₀ →
      ((Fin (totalDim ns C m₀) → ℝ) ≃ₜ (Fin (totalDim ns C m₀) → ℝ))
  | _, _, _, .final C m₀ steps =>
    (reindexCLE (eInFinal C m₀)).toHomeomorph.trans
      ((composeStepList steps).trans (reindexCLE (eOutFinal C m₀)).toHomeomorph)
  | _, _, _, .scale (numSplits := ns) (C := C) (m₀ := m₀) steps rest =>
    (reindexCLE (eInScale ns C m₀)).toHomeomorph.trans
      (((composeStepList steps).trans
        (liftTailHomeomorph (eSplitScale ns C m₀) rest.toHomeomorph)).trans
          (reindexCLE (eOutScale ns C m₀)).toHomeomorph)

/-- Exact Fréchet derivative of `model.toHomeomorph` at `y`. -/
noncomputable def deriv :
    {ns C m₀ : ℕ} → InverseFlowModel ns C m₀ →
      (Fin (totalDim ns C m₀) → ℝ) →
      (Fin (totalDim ns C m₀) → ℝ) →L[ℝ] (Fin (totalDim ns C m₀) → ℝ)
  | _, _, _, .final C m₀ steps, y =>
    let LIn : (Fin (totalDim 0 C m₀) → ℝ) →L[ℝ] (Fin ((4 * C) * (m₀ * m₀)) → ℝ) :=
      (reindexCLE (eInFinal C m₀) : _ ≃L[ℝ] _)
    let LOut : (Fin ((4 * C) * (m₀ * m₀)) → ℝ) →L[ℝ] (Fin (totalDim 0 C m₀) → ℝ) :=
      (reindexCLE (eOutFinal C m₀) : _ ≃L[ℝ] _)
    LOut.comp ((stepListDeriv steps (LIn y)).comp LIn)
  | _, _, _, .scale (numSplits := ns) (C := C) (m₀ := m₀) steps rest, y =>
    let m := gridSize ns m₀
    let LIn : (Fin (totalDim (ns + 1) C m₀) → ℝ) →L[ℝ] (Fin ((4 * C) * (m * m)) → ℝ) :=
      (reindexCLE (eInScale ns C m₀) : _ ≃L[ℝ] _)
    let LOut : (Fin ((4 * C) * (m * m)) → ℝ) →L[ℝ] (Fin (totalDim (ns + 1) C m₀) → ℝ) :=
      (reindexCLE (eOutScale ns C m₀) : _ ≃L[ℝ] _)
    let y1 := LIn y
    let y2 := composeStepList steps y1
    let dTail := liftTailCLM (eSplitScale ns C m₀)
      (rest.deriv (tailProjCLM (eSplitScale ns C m₀) y2))
    LOut.comp ((dTail.comp (stepListDeriv steps y1)).comp LIn)

/-- Exact log-det accumulated across all scales and steps (`Inv_Conv`, `Squeeze`, `Split` give
`0`). -/
noncomputable def logDet :
    {ns C m₀ : ℕ} → InverseFlowModel ns C m₀ → (Fin (totalDim ns C m₀) → ℝ) → ℝ
  | _, _, _, .final C m₀ steps, y => stepListLogDet steps (reindexCLE (eInFinal C m₀) y)
  | _, _, _, .scale (numSplits := ns) (C := C) (m₀ := m₀) steps rest, y =>
    let y1 := reindexCLE (eInScale ns C m₀) y
    stepListLogDet steps y1 +
      rest.logDet (tailProjCLM (eSplitScale ns C m₀) (composeStepList steps y1))

/-- Every `InverseFlowModel` is everywhere Fréchet differentiable with derivative
`model.deriv y`. -/
theorem hasFDerivAt_toHomeomorph :
    {ns C m₀ : ℕ} → (model : InverseFlowModel ns C m₀) →
      (y : Fin (totalDim ns C m₀) → ℝ) → HasFDerivAt model.toHomeomorph (model.deriv y) y
  | _, _, _, .final C m₀ steps, y => by
    unfold toHomeomorph deriv
    let LIn := reindexCLE (eInFinal C m₀)
    let LOut := reindexCLE (eOutFinal C m₀)
    have hf1 := LIn.toContinuousLinearMap.hasFDerivAt (x := y)
    have hf2 := hasFDerivAt_composeStepList steps (LIn y)
    have hf3 := LOut.toContinuousLinearMap.hasFDerivAt (x := composeStepList steps (LIn y))
    have hfun : (((reindexCLE (eInFinal C m₀)).toHomeomorph.trans
        ((composeStepList steps).trans (reindexCLE (eOutFinal C m₀)).toHomeomorph) :
        (Fin (totalDim 0 C m₀) → ℝ) ≃ₜ _) : (Fin (totalDim 0 C m₀) → ℝ) → _) =
        (LOut.toContinuousLinearMap : _ → _) ∘ (composeStepList steps : _ → _) ∘
          (LIn.toContinuousLinearMap : _ → _) := rfl
    rw [hfun]
    exact hf3.comp y (hf2.comp y hf1)
  | _, _, _, .scale (numSplits := ns) (C := C) (m₀ := m₀) steps rest, y => by
    unfold toHomeomorph deriv
    let LIn := reindexCLE (eInScale ns C m₀)
    let LOut := reindexCLE (eOutScale ns C m₀)
    have hf1 := LIn.toContinuousLinearMap.hasFDerivAt (x := y)
    have hf2 := hasFDerivAt_composeStepList steps (LIn y)
    have hf3 := hasFDerivAt_liftTailHomeomorph (eSplitScale ns C m₀) rest.toHomeomorph
      (rest.deriv (tailProjCLM (eSplitScale ns C m₀) (composeStepList steps (LIn y))))
      (hasFDerivAt_toHomeomorph rest _)
    have hf4 := LOut.toContinuousLinearMap.hasFDerivAt
      (x := liftTailHomeomorph (eSplitScale ns C m₀) rest.toHomeomorph
        (composeStepList steps (LIn y)))
    have hfun : (((reindexCLE (eInScale ns C m₀)).toHomeomorph.trans
        (((composeStepList steps).trans
          (liftTailHomeomorph (eSplitScale ns C m₀) rest.toHomeomorph)).trans
          (reindexCLE (eOutScale ns C m₀)).toHomeomorph) :
        (Fin (totalDim (ns + 1) C m₀) → ℝ) ≃ₜ _) : (Fin (totalDim (ns + 1) C m₀) → ℝ) → _) =
        (LOut.toContinuousLinearMap : _ → _) ∘
          ((liftTailHomeomorph (eSplitScale ns C m₀) rest.toHomeomorph : _ → _) ∘
            (composeStepList steps : _ → _)) ∘ (LIn.toContinuousLinearMap : _ → _) := rfl
    rw [hfun]
    exact hf4.comp y ((hf3.comp (LIn y) hf2).comp y hf1)

/-- The Jacobian determinant of `model.deriv y` is nonzero everywhere. -/
theorem det_deriv_ne_zero :
    {ns C m₀ : ℕ} → (model : InverseFlowModel ns C m₀) →
      (y : Fin (totalDim ns C m₀) → ℝ) → (model.deriv y).det ≠ 0
  | _, _, _, .final C m₀ steps, y => by
    unfold deriv; rw [← abs_ne_zero, abs_det_reindex_comp, abs_ne_zero]
    exact det_stepListDeriv_ne_zero steps _
  | _, _, _, .scale (numSplits := ns) (C := C) (m₀ := m₀) steps rest, y => by
    unfold deriv
    rw [← abs_ne_zero, abs_det_reindex_comp, Analysis.abs_det_comp, det_liftTailCLM]
    exact mul_ne_zero (abs_ne_zero.mpr (det_deriv_ne_zero rest _))
      (abs_ne_zero.mpr (det_stepListDeriv_ne_zero steps _))

/-- Exact log-absolute-determinant of `model.deriv y`. -/
theorem log_abs_det_deriv :
    {ns C m₀ : ℕ} → (model : InverseFlowModel ns C m₀) →
      (y : Fin (totalDim ns C m₀) → ℝ) → Real.log |(model.deriv y).det| = model.logDet y
  | _, _, _, .final C m₀ steps, y => by
    unfold deriv logDet
    rw [abs_det_reindex_comp, log_abs_det_stepListDeriv]
    rfl
  | _, _, _, .scale (numSplits := ns) (C := C) (m₀ := m₀) steps rest, y => by
    unfold deriv logDet
    let y1 := (reindexCLE (eInScale ns C m₀)).toContinuousLinearMap y
    let yTail := tailProjCLM (eSplitScale ns C m₀) (composeStepList steps y1)
    have hd1 : (liftTailCLM (eSplitScale ns C m₀) (rest.deriv yTail)).det ≠ 0 := by
      rw [det_liftTailCLM]; exact det_deriv_ne_zero rest yTail
    rw [abs_det_reindex_comp,
      Analysis.log_abs_det_comp (A := liftTailCLM (eSplitScale ns C m₀) (rest.deriv yTail))
        (B := stepListDeriv steps y1) hd1 (det_stepListDeriv_ne_zero steps y1),
      det_liftTailCLM, log_abs_det_deriv rest yTail, log_abs_det_stepListDeriv, add_comm]
    rfl

end InverseFlowModel

/-- Gaussian pushforward density theorem for the multi-scale `InverseFlowModel`. -/
theorem map_stdGaussianPiMeasure_invFlowModel {ns C m₀ : ℕ} (model : InverseFlowModel ns C m₀) :
    (Analysis.stdGaussianPiMeasure (totalDim ns C m₀)).map model.toHomeomorph.symm =
      volume.withDensity (fun y ↦ ENNReal.ofReal (Analysis.pushforwardDensity
        (Analysis.stdGaussianPiPDFReal (totalDim ns C m₀))
        model.toHomeomorph model.deriv y)) :=
  inverseFlow_pushforward_density model.toHomeomorph model.deriv model.hasFDerivAt_toHomeomorph

/-- Exact log-likelihood theorem for the multi-scale `InverseFlowModel`. -/
theorem invFlowModel_logLikelihood {ns C m₀ : ℕ} (model : InverseFlowModel ns C m₀)
    (y : Fin (totalDim ns C m₀) → ℝ) :
    Real.log (Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal (totalDim ns C m₀))
      model.toHomeomorph model.deriv y) =
      Real.log (Analysis.stdGaussianPiPDFReal (totalDim ns C m₀) (model.toHomeomorph y)) +
        model.logDet y := by
  rw [inverseFlow_logLikelihood model.toHomeomorph model.deriv (model.det_deriv_ne_zero y),
    model.log_abs_det_deriv y]

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

private lemma dim_ex_pos : 0 < 4 * (gridSize 0 1 * gridSize 0 1) := by
  unfold gridSize; decide

private def exIdx0 : Fin (4 * (gridSize 0 1 * gridSize 0 1)) := ⟨0, dim_ex_pos⟩

/-- Non-degenerate 4-channel `InvFlowStep` on `2 × 2` images (`k = 2`, `B = 1`, non-zero
cross-channel causal weights, non-unit `ActNorm`, `Conv1x1`, and nonlinear prefix-dependent
coupling). -/
noncomputable def exampleInvFlowStep : InvFlowStep 4 (gridSize 0 1) where
  kernelSize := 2
  kernelSize_pos := by decide
  convKernel c c' := Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then (if c = c' then 1 else 0)
    else if c = c' then 0.5 else 0.25
  splineKnotsCount := 1
  splineAlpha := 1
  splineAlpha_pos := one_pos
  splineWeights _ := 1
  splineWeights_nonneg _ := zero_le_one
  splineKnots _ := 0
  splineEps := 1
  splineEps_pos := one_pos
  actScale := ![2, 3, 1.5, 0.5]
  actBias := ![0.5, -0.5, 0, 1]
  actScale_ne_zero c := by fin_cases c <;> norm_num
  conv1x1 := 1
  coupSplit := 8
  coupScale x i := if 8 ≤ i.val then x exIdx0 else 0
  coupShift x i := if 8 ≤ i.val then (x exIdx0) ^ 2 else 0
  coupScaleDeriv _ := ContinuousLinearMap.pi fun i ↦
    if 8 ≤ i.val then ContinuousLinearMap.proj (R := ℝ) exIdx0
    else (0 : (Fin (4 * (gridSize 0 1 * gridSize 0 1)) → ℝ) →L[ℝ] ℝ)
  coupShiftDeriv x := ContinuousLinearMap.pi fun i ↦
    if 8 ≤ i.val then (2 * x exIdx0) • ContinuousLinearMap.proj (R := ℝ) exIdx0
    else (0 : (Fin (4 * (gridSize 0 1 * gridSize 0 1)) → ℝ) →L[ℝ] ℝ)
  coupScale_prefix x y hxy := funext fun i ↦ by simp [hxy exIdx0 (by decide)]
  coupShift_prefix x y hxy := funext fun i ↦ by simp [hxy exIdx0 (by decide)]
  coupScale_hasFDerivAt x := by
    refine hasFDerivAt_pi'' fun i ↦ ?_
    by_cases hi : 8 ≤ i.val
    · simpa [hi] using hasFDerivAt_apply (𝕜 := ℝ) exIdx0 x
    · simpa [hi] using hasFDerivAt_const (0 : ℝ) x
  coupShift_hasFDerivAt x := by
    refine hasFDerivAt_pi'' fun i ↦ ?_
    by_cases hi : 8 ≤ i.val
    · have hfun : (fun y : Fin (4 * (gridSize 0 1 * gridSize 0 1)) → ℝ ↦
          if 8 ≤ i.val then y exIdx0 ^ 2 else 0) = fun y ↦ y exIdx0 * y exIdx0 :=
        funext fun y ↦ by simp [hi, sq]
      have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.pi fun j ↦ if 8 ≤ j.val then
            (2 * x exIdx0) • ContinuousLinearMap.proj (R := ℝ) exIdx0
            else (0 : (Fin (4 * (gridSize 0 1 * gridSize 0 1)) → ℝ) →L[ℝ] ℝ)) =
          x exIdx0 • ContinuousLinearMap.proj (R := ℝ) exIdx0 +
            x exIdx0 • ContinuousLinearMap.proj (R := ℝ) exIdx0 := by
        ext v; simp [hi]; ring
      rw [hfun, hlin]
      exact (hasFDerivAt_apply (𝕜 := ℝ) exIdx0 x).mul (hasFDerivAt_apply (𝕜 := ℝ) exIdx0 x)
    · simpa [hi] using hasFDerivAt_const (0 : ℝ) x

/-- Concrete 2-scale (`L = 2`) `InverseFlowModel` on `1 × 4 × 4` images (`numSplits = 1`,
`C = 1`, `m₀ = 1`) instantiating `InvFlowStep` and `InverseFlowModel`. -/
noncomputable def exampleInverseFlowModel : InverseFlowModel 1 1 1 :=
  .scale [exampleInvFlowStep] (.final 2 1 [])

/-- Exact log-likelihood evaluation on the concrete 2-scale witness
`exampleInverseFlowModel`. -/
theorem exampleInverseFlowModel_logLikelihood (y : Fin (totalDim 1 1 1) → ℝ) :
    Real.log (Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal (totalDim 1 1 1))
      exampleInverseFlowModel.toHomeomorph exampleInverseFlowModel.deriv y) =
      Real.log (Analysis.stdGaussianPiPDFReal (totalDim 1 1 1)
        (exampleInverseFlowModel.toHomeomorph y)) + exampleInverseFlowModel.logDet y :=
  invFlowModel_logLikelihood exampleInverseFlowModel y

end Papers.arxiv_2410_14634
