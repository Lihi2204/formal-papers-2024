module
/- Source paper attribution (adapted work):
   Adapted from Jake Buzhardt, Phanindra Tallapragada (https://arxiv.org/abs/2409.04468);
   copyright (c) 2024 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2409_04468/README.md. -/
/-
Source paper attribution (adapted work):
- Title: Controlled fluid transport by the collective motion of microrotors
- Authors: Jake Buzhardt, Phanindra Tallapragada
- Source: arXiv:2409.04468 (v1), https://arxiv.org/abs/2409.04468
- Copyright © 2024 Jake Buzhardt and Phanindra Tallapragada, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  preprint; nothing herein implies endorsement by the original authors.
-/

public import Papers.arxiv_2409_04468.GalerkinJacobians

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Unconditional `C^2` Galerkin Sensitivities and Multivariate Gaussian Hermite Benchmark

This module complements `Papers.arxiv_2409_04468.GalerkinJacobians` by proving unconditional
(no integral-dominating envelope binder) stochastic Galerkin sensitivity theorems for `C^2` dynamics
with globally bounded first and second Fréchet derivatives on finite-measure probability spaces,
and by verifying finite-moment `L^p(\gamma^d)` membership and an explicit coupled planar
benchmark on `Dynamics.gaussianHermiteGPCBasis 2 3` from Jake Buzhardt and Phanindra Tallapragada,
*Controlled fluid transport by the collective motion of microrotors* (`arXiv:2409.04468v1`):

1. **Unconditional Galerkin sensitivities for globally bounded `C^2` dynamics**:
   - `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_state_of_contDiff` (state Jacobian)
   - `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_state_of_contDiff` (state Hessian, `L^4(\mu)`)
   - `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_control_of_contDiff` (control Jacobian)
   - `Dynamics.GPCBasis.hasDerivAt_galerkinControlJac_control_of_contDiff` (control Hessian)
   - `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_control_of_contDiff` (mixed state-control
     Hessian)
   - `Dynamics.GPCBasis.hasDerivAt_compactGalerkinRHS_sensitivities_of_contDiff` (bundled `C^2`
     sensitivity theorem for `Dynamics.GPCBasis.compactGalerkinRHS`)
   - `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_sensitivities_of_contDiff_equiv` (reindexed bundle)
2. **Multivariate Gaussian Hermite `L^p` membership and nonlinear planar benchmark**:
   - `Dynamics.memLp_hermiteProdPoly_of_ne_top` and
     `Dynamics.memLp_four_gaussianHermiteGPCBasis_phi` showing every Hermite basis mode on
     `(\mathbb{R}^d, \mathcal{N}(0, I_d))` lies in `L^p` for every finite `p < \infty` (in
     particular `L^4`).
   - `Dynamics.planarCoupledDrift` and `Dynamics.planarCoupledDrift_galerkin_sensitivities`,
     establishing all five derivative identities unconditionally on `gaussianHermiteGPCBasis 2 3`
     together with explicit nonzero values (`1`, `-1`, `\cos 2`, `-1`, `1`).

## Main declarations

* `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_state_of_contDiff`,
  `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_state_of_contDiff`,
  `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_control_of_contDiff`,
  `Dynamics.GPCBasis.hasDerivAt_galerkinControlJac_control_of_contDiff`,
  `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_control_of_contDiff`,
  `Dynamics.GPCBasis.hasDerivAt_compactGalerkinRHS_sensitivities_of_contDiff`,
  `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_sensitivities_of_contDiff_equiv`
* `Dynamics.memLp_hermiteProdPoly_of_ne_top`,
  `Dynamics.memLp_four_gaussianHermiteGPCBasis_phi`,
  `Dynamics.planarCoupledDrift`, `Dynamics.planarCoupledDrift_galerkin_sensitivities`

## Source correspondence

- `main.tex`:
  - `\label{sec:ddp}`, Appendix A.1 state, control, and mixed Jacobians and Hessians
    (lines 744–765): `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_state_of_contDiff`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_state_of_contDiff`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_control_of_contDiff`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinControlJac_control_of_contDiff`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_control_of_contDiff`,
    `Dynamics.GPCBasis.hasDerivAt_compactGalerkinRHS_sensitivities_of_contDiff`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_sensitivities_of_contDiff_equiv`.
  - `\label{sec:movingrotors}`, `\label{sec:torquecontrol}` Hermite polynomial chaos instantiation
    (lines 413–427, 581–597, 744–765): `Dynamics.memLp_hermiteProdPoly_of_ne_top`,
    `Dynamics.memLp_four_gaussianHermiteGPCBasis_phi`, `Dynamics.planarCoupledDrift`,
    `Dynamics.planarCoupledDrift_galerkin_sensitivities`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2409_04468

namespace GPCBasis

section UnconditionalSensitivities

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ : Type*} [Fintype κ]

private lemma aesm_stateEval {ι : Type*} [Finite ι] (B : GPCBasis μ κ) (X : ι → κ → ℝ) :
    AEStronglyMeasurable (B.stateEval X) μ := by
  have hae : AEMeasurable (B.stateEval X) μ :=
    aemeasurable_pi_iff.mpr fun m ↦ (B.memLp_stateEval X m).aestronglyMeasurable.aemeasurable
  exact hae.aestronglyMeasurable

private lemma integrable_norm_stateEval_mul_phi {ι : Type*} [Fintype ι]
    (B : GPCBasis μ κ) (X : ι → κ → ℝ) (j : κ) :
    Integrable (fun z ↦ ‖B.stateEval X z‖ * |B.phi j z|) μ := by
  have hmem : MemLp (fun z ↦ ‖B.stateEval X z‖) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun z ↦ ‖B.stateEval X z‖) μ :=
      (aesm_stateEval B X).norm
    have hsum : MemLp (fun z ↦ ∑ m : ι, ‖B.stateEval X z m‖) 2 μ :=
      memLp_finsetSum Finset.univ (fun m _ ↦ (B.memLp_stateEval X m).norm)
    refine hsum.mono hmeas (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    intro m
    exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (B.stateEval X z k)) (Finset.mem_univ m)
  exact hmem.integrable_mul (B.memLp_phi j).norm

private lemma integrable_bounded_mul_phi [IsFiniteMeasure μ] (B : GPCBasis μ κ)
    {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g μ) {M : ℝ} (hbound : ∀ z, |g z| ≤ M)
    (j : κ) : Integrable (fun z ↦ g z * B.phi j z) μ := by
  refine ((B.integrable_phi j).norm.const_mul (max M 0)).mono'
    (hg_meas.fun_mul (B.memLp_phi j).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hbound z).trans (le_max_left M 0)) le_rfl (abs_nonneg _) (le_max_right M 0)

private lemma integrable_bounded_mul_phi_phi (B : GPCBasis μ κ)
    {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g μ) {M : ℝ} (hbound : ∀ z, |g z| ≤ M)
    (b j : κ) : Integrable (fun z ↦ g z * B.phi b z * B.phi j z) μ := by
  have hint_prod : Integrable (fun z ↦ |B.phi b z * B.phi j z|) μ :=
    ((B.memLp_phi b).integrable_mul (B.memLp_phi j)).norm
  refine (hint_prod.const_mul (max M 0)).mono'
    ((hg_meas.fun_mul (B.memLp_phi b).aestronglyMeasurable).fun_mul
      (B.memLp_phi j).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul]
  exact mul_le_mul ((hbound z).trans (le_max_left M 0)) le_rfl (abs_nonneg _) (le_max_right M 0)

private lemma integrable_abs_phi_mul_three (B : GPCBasis μ κ)
    (hL4 : ∀ k, MemLp (B.phi k) 4 μ) (d b j : κ) :
    Integrable (fun z ↦ |B.phi d z * B.phi b z * B.phi j z|) μ := by
  have hpqr : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have h12 : MemLp (fun z ↦ B.phi d z * B.phi b z) 2 μ := (hL4 d).fun_mul (hL4 b)
  exact (h12.integrable_mul (B.memLp_phi j)).norm

private lemma integrable_f_mul_phi_of_lip [IsFiniteMeasure μ] {ι U Θ : Type*} [Fintype ι]
    (B : GPCBasis μ κ) {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i : ι) (j : κ)
    (hf_meas : AEStronglyMeasurable
      (fun z ↦ f (B.stateEval X z) u t (B.stateEval θHat z) i) μ)
    {M₀ M₁ : ℝ}
    (hf₀ : ∀ z, |f 0 u t (B.stateEval θHat z) i| ≤ M₀)
    (hf_diff : ∀ z, Differentiable ℝ (fun y ↦ f y u t (B.stateEval θHat z) i))
    (hf_bound : ∀ z y, ‖fderiv ℝ (fun x ↦ f x u t (B.stateEval θHat z) i) y‖ ≤ M₁) :
    Integrable (fun z ↦ f (B.stateEval X z) u t (B.stateEval θHat z) i * B.phi j z) μ := by
  have hdom : Integrable (fun z ↦ M₀ * |B.phi j z| + M₁ * (‖B.stateEval X z‖ * |B.phi j z|)) μ :=
    ((B.integrable_phi j).norm.const_mul M₀).add
      ((integrable_norm_stateEval_mul_phi B X j).const_mul M₁)
  refine hdom.mono' (hf_meas.fun_mul (B.memLp_phi j).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hf_diff z y) (fun y _ ↦ hf_bound z y)
    (Set.mem_univ 0) (Set.mem_univ (B.stateEval X z))
  rw [sub_zero] at hmv
  have htri : |f (B.stateEval X z) u t (B.stateEval θHat z) i| ≤
      ‖f (B.stateEval X z) u t (B.stateEval θHat z) i - f 0 u t (B.stateEval θHat z) i‖ +
        |f 0 u t (B.stateEval θHat z) i| := by
    simpa [Real.norm_eq_abs] using norm_add_le
      (f (B.stateEval X z) u t (B.stateEval θHat z) i - f 0 u t (B.stateEval θHat z) i)
      (f 0 u t (B.stateEval θHat z) i)
  have hfx : |f (B.stateEval X z) u t (B.stateEval θHat z) i| ≤ M₀ + M₁ * ‖B.stateEval X z‖ := by
    linarith [hmv, hf₀ z, htri]
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |f (B.stateEval X z) u t (B.stateEval θHat z) i| * |B.phi j z|
        ≤ (M₀ + M₁ * ‖B.stateEval X z‖) * |B.phi j z| :=
      mul_le_mul_of_nonneg_right hfx (abs_nonneg _)
    _ = M₀ * |B.phi j z| + M₁ * (‖B.stateEval X z‖ * |B.phi j z|) := by ring

/-- Unconditional stochastic Galerkin state-Jacobian formula (`Eq. A.5a`) for `C^1` dynamics with
globally bounded state derivative on a finite-measure space. -/
theorem hasDerivAt_galerkinRHS_state_of_contDiff [IsFiniteMeasure μ] {ι U Θ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Finite Θ] (B : GPCBasis μ κ)
    {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i a : ι) (j b : κ)
    (hf_cont : Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦ f p.1 u t p.2 i)
    (hf_diff : ∀ θ, ContDiff ℝ 1 (fun y ↦ f y u t θ i))
    (hf_deriv_cont : Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun y ↦ f y u t p.2 i) p.1)
    {M₀ M₁ : ℝ} (_hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hf₀ : ∀ z, |f 0 u t (B.stateEval θHat z) i| ≤ M₀)
    (hf_bound : ∀ z y, ‖fderiv ℝ (fun x ↦ f x u t (B.stateEval θHat z) i) y‖ ≤ M₁) :
    HasDerivAt
        (fun ξ ↦ B.galerkinRHS f θHat (Function.update X a (Function.update (X a) b ξ)) u t i j)
        (B.galerkinStateJac f θHat X u t i j a b) (X a b) ∧
      modalPartial (fun Y ↦ B.galerkinRHS f θHat Y u t i j) a b X =
        gpcInner μ
          (fun z ↦ modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b X)
          (B.phi j) / B.normSq j ∧
      gpcInner μ
          (fun z ↦ modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b X)
          (B.phi j) / B.normSq j =
        B.galerkinStateJac f θHat X u t i j a b := by
  have hθ_meas : AEStronglyMeasurable (B.stateEval θHat) μ := aesm_stateEval B θHat
  have hfx_meas : ∀ ξ, AEStronglyMeasurable
      (fun z ↦ f (B.stateEval (updateModalCoeff X a b ξ) z) u t (B.stateEval θHat z) i) μ :=
    fun ξ ↦ hf_cont.comp_aestronglyMeasurable ((aesm_stateEval B _).prodMk hθ_meas)
  have hpx_meas : AEStronglyMeasurable
      (fun z ↦ partialX f (B.stateEval X z) u t (B.stateEval θHat z) i a) μ := by
    let v : ι → ℝ := Pi.single a 1
    let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    exact (ev.continuous.comp hf_deriv_cont).comp_aestronglyMeasurable
      ((aesm_stateEval B X).prodMk hθ_meas)
  have hint0 : Integrable (fun z ↦ f (B.stateEval X z) u t (B.stateEval θHat z) i * B.phi j z) μ :=
    integrable_f_mul_phi_of_lip B X u t i j
      (hf_cont.comp_aestronglyMeasurable ((aesm_stateEval B X).prodMk hθ_meas))
      hf₀ (fun z ↦ (hf_diff (B.stateEval θHat z)).differentiable one_ne_zero) hf_bound
  refine B.hasDerivAt_galerkinRHS_state (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hfx_meas) hint0 hpx_meas
    (Filter.Eventually.of_forall fun z ξ _ ↦ ?_)
    (((B.memLp_phi b).integrable_mul (B.memLp_phi j)).norm.const_mul M₁)
    (Filter.Eventually.of_forall fun z ξ _ ↦
      (hf_diff (B.stateEval θHat z)).differentiable one_ne_zero _)
  rw [mul_assoc, abs_mul]
  exact mul_le_mul ((norm_partialX_le _ _ _ _ _ _ _).trans (hf_bound z _)) le_rfl
    (abs_nonneg _) hM₁

/-- Unconditional stochastic Galerkin state-Hessian formula (`Eq. A.5b`) for `C^2` dynamics with
globally bounded second state derivative on a finite-measure space whose gPC modes belong to
`L^4(\mu)`. -/
theorem hasDerivAt_galerkinStateJac_state_of_contDiff {ι U Θ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Finite Θ] (B : GPCBasis μ κ)
    (hL4 : ∀ k, MemLp (B.phi k) 4 μ)
    {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i a c : ι) (j b d : κ)
    (hf_diff : ∀ θ, ContDiff ℝ 2 (fun y ↦ f y u t θ i))
    (hf_deriv_cont : Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun y ↦ f y u t p.2 i) p.1)
    (hf_snd_cont : Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun y ↦ partialX f y u t p.2 i a) p.1)
    {M₁ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf₁_bound : ∀ z y, ‖fderiv ℝ (fun x ↦ f x u t (B.stateEval θHat z) i) y‖ ≤ M₁)
    (hf₂_bound : ∀ z y,
      ‖fderiv ℝ (fderiv ℝ (fun x ↦ f x u t (B.stateEval θHat z) i)) y‖ ≤ M₂) :
    HasDerivAt
        (fun ξ ↦ B.galerkinStateJac f θHat
          (Function.update X c (Function.update (X c) d ξ)) u t i j a b)
        (B.galerkinStateHess f θHat X u t i j a b c d) (X c d) ∧
      modalPartial (fun Y ↦ B.galerkinStateJac f θHat Y u t i j a b) c d X =
        gpcInner μ
          (fun z ↦ modalPartial
            (modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b) c d X)
          (B.phi j) / B.normSq j ∧
      gpcInner μ
          (fun z ↦ modalPartial
            (modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b) c d X)
          (B.phi j) / B.normSq j =
        B.galerkinStateHess f θHat X u t i j a b c d := by
  have hθ_meas : AEStronglyMeasurable (B.stateEval θHat) μ := aesm_stateEval B θHat
  let eva : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)
  have hpx_meas : ∀ ξ, AEStronglyMeasurable
      (fun z ↦ partialX f (B.stateEval (updateModalCoeff X c d ξ) z)
        u t (B.stateEval θHat z) i a) μ := fun ξ ↦
    (eva.continuous.comp hf_deriv_cont).comp_aestronglyMeasurable
      ((aesm_stateEval B _).prodMk hθ_meas)
  have hpx_meas0 : AEStronglyMeasurable
      (fun z ↦ partialX f (B.stateEval X z) u t (B.stateEval θHat z) i a) μ :=
    (eva.continuous.comp hf_deriv_cont).comp_aestronglyMeasurable
      ((aesm_stateEval B X).prodMk hθ_meas)
  have hpxx_meas : AEStronglyMeasurable
      (fun z ↦ partialXX f (B.stateEval X z) u t (B.stateEval θHat z) i a c) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single c 1)).continuous.comp
      hf_snd_cont).comp_aestronglyMeasurable ((aesm_stateEval B X).prodMk hθ_meas)
  have hf'_diff : ∀ z y, DifferentiableAt ℝ (fun x ↦ partialX f x u t (B.stateEval θHat z) i a) y :=
    fun z y ↦ (eva.contDiff.comp ((hf_diff (B.stateEval θHat z)).fderiv_right
      (m := 1) le_rfl)).differentiable one_ne_zero y
  refine B.hasDerivAt_galerkinStateJac_state (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hpx_meas)
    (integrable_bounded_mul_phi_phi B hpx_meas0
      (fun z ↦ (norm_partialX_le _ _ _ _ _ _ _).trans (hf₁_bound z _)) b j)
    hpxx_meas (Filter.Eventually.of_forall fun z ξ _ ↦ ?_)
    ((integrable_abs_phi_mul_three B hL4 d b j).const_mul M₂)
    (Filter.Eventually.of_forall fun z ξ _ ↦
      (hf_diff (B.stateEval θHat z)).differentiable (by norm_num) _)
    (Filter.Eventually.of_forall fun z ξ _ ↦ hf'_diff z _)
  have hle : |partialXX f (B.stateEval (updateModalCoeff X c d ξ) z)
      u t (B.stateEval θHat z) i a c| ≤ M₂ :=
    ((norm_partialXX_le _ _ _ _ _ _ _ _).trans
      (norm_fderiv_partialX_le (hf_diff (B.stateEval θHat z)) a)).trans (hf₂_bound z _)
  have hmul : |partialXX f (B.stateEval (updateModalCoeff X c d ξ) z)
      u t (B.stateEval θHat z) i a c * B.phi d z * B.phi b z * B.phi j z| =
      |partialXX f (B.stateEval (updateModalCoeff X c d ξ) z)
        u t (B.stateEval θHat z) i a c| * |B.phi d z * B.phi b z * B.phi j z| := by
    rw [mul_assoc _ (B.phi d z) (B.phi b z), mul_assoc _ (B.phi d z * B.phi b z) (B.phi j z),
      abs_mul, mul_assoc (B.phi d z) (B.phi b z) (B.phi j z)]
  rw [hmul]; exact mul_le_mul hle le_rfl (abs_nonneg _) hM₂

/-- Unconditional stochastic Galerkin control-Jacobian formula (`Eq. A.6a`) for `C^1` dynamics
with globally bounded control derivative on a finite-measure space. -/
theorem hasDerivAt_galerkinRHS_control_of_contDiff [IsFiniteMeasure μ] {ι ν Θ : Type*}
    [Finite ι] [Fintype ν] [DecidableEq ν] [Finite Θ] (B : GPCBasis μ κ)
    {f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i : ι) (j : κ) (g : ν)
    (hf_cont : ∀ v, Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦ f p.1 v t p.2 i)
    (hf_diff : ∀ x θ, ContDiff ℝ 1 (fun v ↦ f x v t θ i))
    (hf_deriv_cont : Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun v ↦ f p.1 v t p.2 i) u)
    {M₀ M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hf₀ : ∀ z, |f (B.stateEval X z) u t (B.stateEval θHat z) i| ≤ M₀)
    (hf_bound : ∀ z v, ‖fderiv ℝ (fun w ↦ f (B.stateEval X z) w t (B.stateEval θHat z) i) v‖ ≤ M₁) :
    HasDerivAt
      (fun ξ ↦ B.galerkinRHS f θHat X (Function.update u g ξ) t i j)
      (B.galerkinControlJac f θHat X u t i j g) (u g) := by
  have hθ_meas : AEStronglyMeasurable (B.stateEval θHat) μ := aesm_stateEval B θHat
  have hx_meas : AEStronglyMeasurable (B.stateEval X) μ := aesm_stateEval B X
  have hfv_meas : ∀ ξ, AEStronglyMeasurable
      (fun z ↦ f (B.stateEval X z) (Function.update u g ξ) t (B.stateEval θHat z) i) μ :=
    fun ξ ↦ (hf_cont _).comp_aestronglyMeasurable (hx_meas.prodMk hθ_meas)
  have hfv_meas0 : AEStronglyMeasurable
      (fun z ↦ f (B.stateEval X z) u t (B.stateEval θHat z) i) μ :=
    (hf_cont u).comp_aestronglyMeasurable (hx_meas.prodMk hθ_meas)
  have hpu_meas : AEStronglyMeasurable
      (fun z ↦ partialU f (B.stateEval X z) u t (B.stateEval θHat z) i g) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single g 1)).continuous.comp
      hf_deriv_cont).comp_aestronglyMeasurable (hx_meas.prodMk hθ_meas)
  refine B.hasDerivAt_galerkinRHS_control (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hfv_meas) (integrable_bounded_mul_phi B hfv_meas0 hf₀ j) hpu_meas
    (Filter.Eventually.of_forall fun z ξ _ ↦ by
      rw [abs_mul]
      exact mul_le_mul ((norm_partialU_le _ _ _ _ _ _ _).trans (hf_bound z _)) le_rfl
        (abs_nonneg _) hM₁)
    ((B.integrable_phi j).norm.const_mul M₁)
    (Filter.Eventually.of_forall fun z ξ _ ↦
      (hf_diff (B.stateEval X z) (B.stateEval θHat z)).differentiable one_ne_zero _)

/-- Unconditional stochastic Galerkin control-Hessian formula (`Eq. A.6b`) for `C^2` dynamics with
globally bounded second control derivative on a finite-measure space. -/
theorem hasDerivAt_galerkinControlJac_control_of_contDiff [IsFiniteMeasure μ] {ι ν Θ : Type*}
    [Finite ι] [Fintype ν] [DecidableEq ν] [Finite Θ] (B : GPCBasis μ κ)
    {f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i : ι) (j : κ) (g h : ν)
    (hf_diff : ∀ x θ, ContDiff ℝ 2 (fun v ↦ f x v t θ i))
    (hf_deriv_cont : ∀ v, Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun w ↦ f p.1 w t p.2 i) v)
    (hf_snd_cont : Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun v ↦ partialU f p.1 v t p.2 i g) u)
    {M₁ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf₁_bound : ∀ z, ‖fderiv ℝ (fun v ↦ f (B.stateEval X z) v t (B.stateEval θHat z) i) u‖ ≤ M₁)
    (hf₂_bound : ∀ z v,
      ‖fderiv ℝ (fderiv ℝ (fun w ↦ f (B.stateEval X z) w t (B.stateEval θHat z) i)) v‖ ≤ M₂) :
    HasDerivAt
      (fun ξ ↦ B.galerkinControlJac f θHat X (Function.update u h ξ) t i j g)
      (B.galerkinControlHess f θHat X u t i j g h) (u h) := by
  have hθ_meas : AEStronglyMeasurable (B.stateEval θHat) μ := aesm_stateEval B θHat
  have hx_meas : AEStronglyMeasurable (B.stateEval X) μ := aesm_stateEval B X
  let evg : ((ν → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single g 1)
  have hpu_meas : ∀ ξ, AEStronglyMeasurable
      (fun z ↦ partialU f (B.stateEval X z) (Function.update u h ξ) t
        (B.stateEval θHat z) i g) μ := fun ξ ↦
    (evg.continuous.comp (hf_deriv_cont _)).comp_aestronglyMeasurable (hx_meas.prodMk hθ_meas)
  have hpu_meas0 : AEStronglyMeasurable
      (fun z ↦ partialU f (B.stateEval X z) u t (B.stateEval θHat z) i g) μ :=
    (evg.continuous.comp (hf_deriv_cont u)).comp_aestronglyMeasurable (hx_meas.prodMk hθ_meas)
  have hpuu_meas : AEStronglyMeasurable
      (fun z ↦ partialUU f (B.stateEval X z) u t (B.stateEval θHat z) i g h) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single h 1)).continuous.comp
      hf_snd_cont).comp_aestronglyMeasurable (hx_meas.prodMk hθ_meas)
  have hf'_diff : ∀ z v, DifferentiableAt ℝ (fun w ↦ partialU f (B.stateEval X z) w t
      (B.stateEval θHat z) i g) v := fun z v ↦
    (evg.contDiff.comp ((hf_diff (B.stateEval X z) (B.stateEval θHat z)).fderiv_right
      (m := 1) le_rfl)).differentiable one_ne_zero v
  refine B.hasDerivAt_galerkinControlJac_control (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hpu_meas)
    (integrable_bounded_mul_phi B hpu_meas0
      (fun z ↦ (norm_partialU_le _ _ _ _ _ _ _).trans (hf₁_bound z)) j)
    hpuu_meas
    (Filter.Eventually.of_forall fun z ξ _ ↦ by
      rw [abs_mul]
      have hle : |partialUU f (B.stateEval X z) (Function.update u h ξ) t
          (B.stateEval θHat z) i g h| ≤ M₂ :=
        ((norm_partialUU_le _ _ _ _ _ _ _ _).trans
          (norm_fderiv_partialU_le (hf_diff (B.stateEval X z) (B.stateEval θHat z)) g)).trans
          (hf₂_bound z _)
      exact mul_le_mul hle le_rfl (abs_nonneg _) hM₂)
    ((B.integrable_phi j).norm.const_mul M₂)
    (Filter.Eventually.of_forall fun z ξ _ ↦ hf'_diff z _)

/-- Unconditional stochastic Galerkin mixed state-control Hessian formula (`Eq. A.6c`) for
`C^2` dynamics with globally bounded mixed derivative on a finite-measure space. -/
theorem hasDerivAt_galerkinStateJac_control_of_contDiff {ι ν Θ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Finite Θ] (B : GPCBasis μ κ)
    {f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i a : ι) (j b : κ) (g : ν)
    (hf_diff : ∀ z,
      ContDiff ℝ 1 (fun v ↦ partialX f (B.stateEval X z) v t (B.stateEval θHat z) i a))
    (hf_deriv_cont : ∀ v, Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun y ↦ f y v t p.2 i) p.1)
    (hf_snd_cont : Continuous fun p : (ι → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun v ↦ partialX f p.1 v t p.2 i a) u)
    {M₁ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf₁_bound : ∀ z, ‖fderiv ℝ (fun y ↦ f y u t (B.stateEval θHat z) i) (B.stateEval X z)‖ ≤ M₁)
    (hf₂_bound : ∀ z v,
      ‖fderiv ℝ (fun w ↦ partialX f (B.stateEval X z) w t (B.stateEval θHat z) i a) v‖ ≤ M₂) :
    HasDerivAt
      (fun ξ ↦ B.galerkinStateJac f θHat X (Function.update u g ξ) t i j a b)
      (B.galerkinMixedHess f θHat X u t i j a b g) (u g) := by
  have hθ_meas : AEStronglyMeasurable (B.stateEval θHat) μ := aesm_stateEval B θHat
  have hx_meas : AEStronglyMeasurable (B.stateEval X) μ := aesm_stateEval B X
  let eva : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)
  have hpx_meas : ∀ ξ, AEStronglyMeasurable
      (fun z ↦ partialX f (B.stateEval X z) (Function.update u g ξ) t
        (B.stateEval θHat z) i a) μ := fun ξ ↦
    (eva.continuous.comp (hf_deriv_cont _)).comp_aestronglyMeasurable (hx_meas.prodMk hθ_meas)
  have hpx_meas0 : AEStronglyMeasurable
      (fun z ↦ partialX f (B.stateEval X z) u t (B.stateEval θHat z) i a) μ :=
    (eva.continuous.comp (hf_deriv_cont u)).comp_aestronglyMeasurable (hx_meas.prodMk hθ_meas)
  have hpxu_meas : AEStronglyMeasurable
      (fun z ↦ partialXU f (B.stateEval X z) u t (B.stateEval θHat z) i a g) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single g 1)).continuous.comp
      hf_snd_cont).comp_aestronglyMeasurable (hx_meas.prodMk hθ_meas)
  refine B.hasDerivAt_galerkinStateJac_control (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hpx_meas)
    (integrable_bounded_mul_phi_phi B hpx_meas0
      (fun z ↦ (norm_partialX_le _ _ _ _ _ _ _).trans (hf₁_bound z)) b j)
    hpxu_meas
    (Filter.Eventually.of_forall fun z ξ _ ↦ by
      rw [mul_assoc, abs_mul]
      exact mul_le_mul ((norm_partialXU_le _ _ _ _ _ _ _ _).trans (hf₂_bound z _)) le_rfl
        (abs_nonneg _) hM₂)
    (((B.memLp_phi b).integrable_mul (B.memLp_phi j)).norm.const_mul M₂)
    (Filter.Eventually.of_forall fun z ξ _ ↦ (hf_diff z).differentiable one_ne_zero _)

/-- Bundled unconditional sensitivity theorem for `B.compactGalerkinRHS` on `C^2` joint
state-control dynamics `(x, u) ↦ f x u t θ i` with globally bounded first and second Fréchet
derivatives on a finite-measure space whose gPC modes belong to `L^4(\mu)`. -/
theorem hasDerivAt_compactGalerkinRHS_sensitivities_of_contDiff [IsFiniteMeasure μ]
    {n K m : ℕ} {Θ : Type*} [Finite Θ] (B : GPCBasis μ (Fin K))
    (hL4 : ∀ k, MemLp (B.phi k) 4 μ)
    {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Θ → ℝ) → Fin n → ℝ} {θHat : Θ → Fin K → ℝ}
    (X : Fin n → Fin K → ℝ) (u : Fin m → ℝ) (t : ℝ)
    (hf_joint : ∀ θ i, ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2 t θ i))
    (hf_cont : ∀ v i, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦ f p.1 v t p.2 i)
    (hf_dx_cont : ∀ v i, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun y ↦ f y v t p.2 i) p.1)
    (hf_dxx_cont : ∀ i a, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun y ↦ partialX f y u t p.2 i a) p.1)
    (hf_du_cont : ∀ v i, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun w ↦ f p.1 w t p.2 i) v)
    (hf_duu_cont : ∀ i g, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun v ↦ partialU f p.1 v t p.2 i g) u)
    (hf_dxu_cont : ∀ i a, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun v ↦ partialX f p.1 v t p.2 i a) u)
    {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₀ : ∀ z i, |f 0 u t (B.stateEval θHat z) i| ≤ M₀)
    (hf_xu_bound : ∀ z i, |f (B.stateEval X z) u t (B.stateEval θHat z) i| ≤ M₀)
    (hf_joint_b1 : ∀ z i p,
      ‖fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ f q.1 q.2 t (B.stateEval θHat z) i) p‖ ≤ M₁)
    (hf_joint_b2 : ∀ z i p,
      ‖fderiv ℝ (fderiv ℝ
        (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ f q.1 q.2 t (B.stateEval θHat z) i)) p‖ ≤ M₂) :
    (∀ i j a b, HasDerivAt
        (fun ξ ↦ B.compactGalerkinRHS f θHat
          (Function.update X a (Function.update (X a) b ξ)) u t (gpcFlatIndex i j))
        (B.galerkinStateJac f θHat X u t i j a b) (X a b)) ∧
    (∀ i j a b c d, HasDerivAt
        (fun ξ ↦ B.galerkinStateJac f θHat
          (Function.update X c (Function.update (X c) d ξ)) u t i j a b)
        (B.galerkinStateHess f θHat X u t i j a b c d) (X c d)) ∧
    (∀ i j g, HasDerivAt
        (fun ξ ↦ B.compactGalerkinRHS f θHat X (Function.update u g ξ) t (gpcFlatIndex i j))
        (B.galerkinControlJac f θHat X u t i j g) (u g)) ∧
    (∀ i j g h, HasDerivAt
        (fun ξ ↦ B.galerkinControlJac f θHat X (Function.update u h ξ) t i j g)
        (B.galerkinControlHess f θHat X u t i j g h) (u h)) ∧
    (∀ i j a b g, HasDerivAt
        (fun ξ ↦ B.galerkinStateJac f θHat X (Function.update u g ξ) t i j a b)
        (B.galerkinMixedHess f θHat X u t i j a b g) (u g)) := by
  have hstate_cont : ∀ θ i, ContDiff ℝ 2 (fun y ↦ f y u t θ i) := fun θ i ↦
    (hf_joint θ i).comp (contDiff_id.prodMk contDiff_const)
  have hctrl_cont : ∀ x θ i, ContDiff ℝ 2 (fun v ↦ f x v t θ i) := fun x θ i ↦
    (hf_joint θ i).comp (contDiff_const.prodMk contDiff_id)
  have hinl : ‖ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]; intro y; simp
  have hinr : ‖ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]; intro v; simp
  have hb1_x : ∀ z i y v, ‖fderiv ℝ (fun w ↦ f w v t (B.stateEval θHat z) i) y‖ ≤ M₁ := by
    intro z i y v
    let G : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun q ↦ f q.1 q.2 t (B.stateEval θHat z) i
    have hdiffG : DifferentiableAt ℝ G (y, v) :=
      (hf_joint (B.stateEval θHat z) i).differentiable (by norm_num) (y, v)
    have hpair : HasFDerivAt (fun w : Fin n → ℝ ↦ (w, v))
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
    have hcomp := (hdiffG.hasFDerivAt.comp y hpair).fderiv
    change ‖fderiv ℝ (G ∘ fun w : Fin n → ℝ ↦ (w, v)) y‖ ≤ M₁
    rw [hcomp]
    exact ((fderiv ℝ G (y, v)).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hinl).trans (hf_joint_b1 z i (y, v)))
  have hb1_u : ∀ z i y v, ‖fderiv ℝ (fun w ↦ f y w t (B.stateEval θHat z) i) v‖ ≤ M₁ := by
    intro z i y v
    let G : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun q ↦ f q.1 q.2 t (B.stateEval θHat z) i
    have hdiffG : DifferentiableAt ℝ G (y, v) :=
      (hf_joint (B.stateEval θHat z) i).differentiable (by norm_num) (y, v)
    have hpair : HasFDerivAt (fun w : Fin m → ℝ ↦ (y, w))
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)) v :=
      (hasFDerivAt_const y v).prodMk (hasFDerivAt_id v)
    have hcomp := (hdiffG.hasFDerivAt.comp v hpair).fderiv
    change ‖fderiv ℝ (G ∘ fun w : Fin m → ℝ ↦ (y, w)) v‖ ≤ M₁
    rw [hcomp]
    exact ((fderiv ℝ G (y, v)).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hinr).trans (hf_joint_b1 z i (y, v)))
  have hb2_x : ∀ z i y,
      ‖fderiv ℝ (fderiv ℝ (fun w ↦ f w u t (B.stateEval θHat z) i)) y‖ ≤ M₂ := by
    intro z i y
    let G : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun q ↦ f q.1 q.2 t (B.stateEval θHat z) i
    let inl := ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)
    let post : ((Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin m → ℝ)) ℝ).flip inl
    have hDG : Differentiable ℝ (fderiv ℝ G) :=
      ((hf_joint (B.stateEval θHat z) i).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have heq_fun : (fun w ↦ fderiv ℝ (fun x ↦ G (x, u)) w) =
        post ∘ fderiv ℝ G ∘ fun w ↦ (w, u) := by
      ext w dx
      have hdiffG : DifferentiableAt ℝ G (w, u) :=
        (hf_joint (B.stateEval θHat z) i).differentiable (by norm_num) (w, u)
      have hpair : HasFDerivAt (fun x : Fin n → ℝ ↦ (x, u)) inl w :=
        (hasFDerivAt_id w).prodMk (hasFDerivAt_const u w)
      have hcomp := (hdiffG.hasFDerivAt.comp w hpair).fderiv
      change (fderiv ℝ (G ∘ fun x ↦ (x, u)) w) dx = (fderiv ℝ G (w, u)) (inl dx)
      rw [hcomp, ContinuousLinearMap.comp_apply]
    have hpair_y : HasFDerivAt (fun w : Fin n → ℝ ↦ (w, u)) inl y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const u y)
    have hderiv_comp : HasFDerivAt (fun w ↦ fderiv ℝ (fun x ↦ G (x, u)) w)
        (post.comp ((fderiv ℝ (fderiv ℝ G) (y, u)).comp inl)) y :=
      heq_fun ▸ post.hasFDerivAt.comp y ((hDG (y, u)).hasFDerivAt.comp y hpair_y)
    have hpost : ‖post‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
      intro L; rw [one_mul]
      exact (L.opNorm_comp_le inl).trans (mul_le_of_le_one_right (norm_nonneg _) hinl)
    change ‖fderiv ℝ (fderiv ℝ (fun w ↦ G (w, u))) y‖ ≤ M₂
    rw [hderiv_comp.fderiv]
    refine (post.opNorm_comp_le _).trans ?_
    refine (mul_le_mul hpost
      (((fderiv ℝ (fderiv ℝ G) (y, u)).opNorm_comp_le inl).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hinl).trans (hf_joint_b2 z i (y, u))))
      (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
  have hb2_u : ∀ z i v,
      ‖fderiv ℝ (fderiv ℝ (fun w ↦ f (B.stateEval X z) w t (B.stateEval θHat z) i)) v‖ ≤ M₂ := by
    intro z i v
    let G : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun q ↦ f q.1 q.2 t (B.stateEval θHat z) i
    let inr := ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)
    let post : ((Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (Fin m → ℝ) ((Fin n → ℝ) × (Fin m → ℝ)) ℝ).flip inr
    have hDG : Differentiable ℝ (fderiv ℝ G) :=
      ((hf_joint (B.stateEval θHat z) i).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have heq_fun : (fun w ↦ fderiv ℝ (fun y ↦ G (B.stateEval X z, y)) w) =
        post ∘ fderiv ℝ G ∘ Prod.mk (B.stateEval X z) := by
      ext w dv
      have hdiffG : DifferentiableAt ℝ G (B.stateEval X z, w) :=
        (hf_joint (B.stateEval θHat z) i).differentiable (by norm_num) (B.stateEval X z, w)
      have hpair : HasFDerivAt (fun y : Fin m → ℝ ↦ (B.stateEval X z, y)) inr w :=
        (hasFDerivAt_const (B.stateEval X z) w).prodMk (hasFDerivAt_id w)
      have hcomp := (hdiffG.hasFDerivAt.comp w hpair).fderiv
      change (fderiv ℝ (G ∘ Prod.mk (B.stateEval X z)) w) dv =
        (fderiv ℝ G (B.stateEval X z, w)) (inr dv)
      rw [hcomp, ContinuousLinearMap.comp_apply]
    have hpair_v : HasFDerivAt (fun w : Fin m → ℝ ↦ (B.stateEval X z, w)) inr v :=
      (hasFDerivAt_const (B.stateEval X z) v).prodMk (hasFDerivAt_id v)
    have hderiv_comp : HasFDerivAt (fun w ↦ fderiv ℝ (fun y ↦ G (B.stateEval X z, y)) w)
        (post.comp ((fderiv ℝ (fderiv ℝ G) (B.stateEval X z, v)).comp inr)) v :=
      heq_fun ▸ post.hasFDerivAt.comp v ((hDG (B.stateEval X z, v)).hasFDerivAt.comp v hpair_v)
    have hpost : ‖post‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
      intro L; rw [one_mul]
      exact (L.opNorm_comp_le inr).trans (mul_le_of_le_one_right (norm_nonneg _) hinr)
    change ‖fderiv ℝ (fderiv ℝ (fun w ↦ G (B.stateEval X z, w))) v‖ ≤ M₂
    rw [hderiv_comp.fderiv]
    refine (post.opNorm_comp_le _).trans ?_
    refine (mul_le_mul hpost
      (((fderiv ℝ (fderiv ℝ G) (B.stateEval X z, v)).opNorm_comp_le inr).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hinr).trans
          (hf_joint_b2 z i (B.stateEval X z, v))))
      (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
  have hb2_xu : ∀ z i a v,
      ‖fderiv ℝ (fun w ↦ partialX f (B.stateEval X z) w t (B.stateEval θHat z) i a) v‖ ≤ M₂ := by
    intro z i a v
    let G : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun q ↦ f q.1 q.2 t (B.stateEval θHat z) i
    let inl := ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)
    let inr := ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)
    let ev : ((Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (inl (Pi.single a 1))
    have hDG : Differentiable ℝ (fderiv ℝ G) :=
      ((hf_joint (B.stateEval θHat z) i).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have heq_fun : (fun w ↦ partialX f (B.stateEval X z) w t (B.stateEval θHat z) i a) =
        ev ∘ fderiv ℝ G ∘ Prod.mk (B.stateEval X z) := by
      ext w
      have hdiffG : DifferentiableAt ℝ G (B.stateEval X z, w) :=
        (hf_joint (B.stateEval θHat z) i).differentiable (by norm_num) (B.stateEval X z, w)
      have hpair : HasFDerivAt (fun x : Fin n → ℝ ↦ (x, w)) inl (B.stateEval X z) :=
        (hasFDerivAt_id (B.stateEval X z)).prodMk (hasFDerivAt_const w (B.stateEval X z))
      have hcomp := (hdiffG.hasFDerivAt.comp (B.stateEval X z) hpair).fderiv
      change (fderiv ℝ (G ∘ fun x ↦ (x, w)) (B.stateEval X z)) (Pi.single a 1) =
        (fderiv ℝ G (B.stateEval X z, w)) (inl (Pi.single a 1))
      rw [hcomp, ContinuousLinearMap.comp_apply]
    have hpair_v : HasFDerivAt (fun w : Fin m → ℝ ↦ (B.stateEval X z, w)) inr v :=
      (hasFDerivAt_const (B.stateEval X z) v).prodMk (hasFDerivAt_id v)
    have hd : fderiv ℝ (fun w ↦ partialX f (B.stateEval X z) w t (B.stateEval θHat z) i a) v =
        ev.comp ((fderiv ℝ (fderiv ℝ G) (B.stateEval X z, v)).comp inr) := by
      rw [heq_fun]
      exact (ev.hasFDerivAt.comp v
        ((hDG (B.stateEval X z, v)).hasFDerivAt.comp v hpair_v)).fderiv
    have hev : ‖ev‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
      intro L; rw [one_mul, ContinuousLinearMap.apply_apply]
      exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
        ((inl.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hinl).trans
          (norm_pi_single_one_le a))))
    rw [hd]
    refine (ev.opNorm_comp_le _).trans ?_
    refine (mul_le_mul hev
      (((fderiv ℝ (fderiv ℝ G) (B.stateEval X z, v)).opNorm_comp_le inr).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hinr).trans
          (hf_joint_b2 z i (B.stateEval X z, v))))
      (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
  refine ⟨fun i j a b ↦ ?_, fun i j a b c d ↦ ?_, fun i j g ↦ ?_, fun i j g h ↦ ?_,
      fun i j a b g ↦ ?_⟩
  · simp_rw [B.compactGalerkinRHS_gpcFlatIndex]
    exact (B.hasDerivAt_galerkinRHS_state_of_contDiff X u t i a j b (hf_cont u i)
      (fun θ ↦ (hstate_cont θ i).of_le one_le_two) (hf_dx_cont u i) hM₀ hM₁ (hf₀ · i)
      (fun z y ↦ hb1_x z i y u)).1
  · exact (B.hasDerivAt_galerkinStateJac_state_of_contDiff hL4 X u t i a c j b d
      (fun θ ↦ hstate_cont θ i) (hf_dx_cont u i) (hf_dxx_cont i a) hM₂
      (fun z y ↦ hb1_x z i y u) (fun z y ↦ hb2_x z i y)).1
  · simp_rw [B.compactGalerkinRHS_gpcFlatIndex]
    exact B.hasDerivAt_galerkinRHS_control_of_contDiff X u t i j g
      (fun v ↦ hf_cont v i) (fun x θ ↦ (hctrl_cont x θ i).of_le one_le_two)
      (hf_du_cont u i) hM₁ (hf_xu_bound · i) (fun z v ↦ hb1_u z i (B.stateEval X z) v)
  · exact B.hasDerivAt_galerkinControlJac_control_of_contDiff X u t i j g h
      (fun x θ ↦ hctrl_cont x θ i) (fun v ↦ hf_du_cont v i) (hf_duu_cont i g) hM₂
      (fun z ↦ hb1_u z i (B.stateEval X z) u) (fun z v ↦ hb2_u z i v)
  · have hpx_cont : ∀ z, ContDiff ℝ 1
        (fun v ↦ partialX f (B.stateEval X z) v t (B.stateEval θHat z) i a) := fun z ↦ by
      let G : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun q ↦ f q.1 q.2 t (B.stateEval θHat z) i
      let inl := ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)
      let ev : ((Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (inl (Pi.single a 1))
      have heq : (fun v ↦ partialX f (B.stateEval X z) v t (B.stateEval θHat z) i a) =
          fun v ↦ ev (fderiv ℝ G (B.stateEval X z, v)) := by
        ext v
        have hdiffG : DifferentiableAt ℝ G (B.stateEval X z, v) :=
          (hf_joint (B.stateEval θHat z) i).differentiable (by norm_num) (B.stateEval X z, v)
        have hpair : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, v)) inl (B.stateEval X z) :=
          (hasFDerivAt_id (B.stateEval X z)).prodMk (hasFDerivAt_const v (B.stateEval X z))
        have hcomp := (hdiffG.hasFDerivAt.comp (B.stateEval X z) hpair).fderiv
        change (fderiv ℝ (G ∘ fun y ↦ (y, v)) (B.stateEval X z)) (Pi.single a 1) =
          (fderiv ℝ G (B.stateEval X z, v)) (inl (Pi.single a 1))
        rw [hcomp, ContinuousLinearMap.comp_apply]
      rw [heq]
      exact ev.contDiff.comp (((hf_joint (B.stateEval θHat z) i).fderiv_right
        (m := 1) le_rfl).comp (contDiff_const.prodMk contDiff_id))
    exact B.hasDerivAt_galerkinStateJac_control_of_contDiff X u t i a j b g
      hpx_cont (fun v ↦ hf_dx_cont v i) (hf_dxu_cont i a) hM₂
      (fun z ↦ hb1_x z i (B.stateEval X z) u) (fun z v ↦ hb2_xu z i a v)

/-- Reindexing an unconditional `C^2` sensitivity bundle along an equivalence `κ' ≃ Fin K` of mode
indices (such as `BoundedMultiIndex 2 3 ≃ Fin 10`). -/
theorem hasDerivAt_galerkinRHS_sensitivities_of_contDiff_equiv [IsFiniteMeasure μ]
    {n K m : ℕ} {κ' Θ : Type*} [Fintype κ'] [DecidableEq κ'] [Finite Θ] (B : GPCBasis μ κ')
    (e : κ' ≃ Fin K) (hL4 : ∀ k, MemLp (B.phi k) 4 μ)
    {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Θ → ℝ) → Fin n → ℝ} {θHat : Θ → κ' → ℝ}
    (X : Fin n → κ' → ℝ) (u : Fin m → ℝ) (t : ℝ)
    (hf_joint : ∀ θ i, ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2 t θ i))
    (hf_cont : ∀ v i, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦ f p.1 v t p.2 i)
    (hf_dx_cont : ∀ v i, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun y ↦ f y v t p.2 i) p.1)
    (hf_dxx_cont : ∀ i a, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun y ↦ partialX f y u t p.2 i a) p.1)
    (hf_du_cont : ∀ v i, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun w ↦ f p.1 w t p.2 i) v)
    (hf_duu_cont : ∀ i g, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun v ↦ partialU f p.1 v t p.2 i g) u)
    (hf_dxu_cont : ∀ i a, Continuous fun p : (Fin n → ℝ) × (Θ → ℝ) ↦
      fderiv ℝ (fun v ↦ partialX f p.1 v t p.2 i a) u)
    {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₀ : ∀ z i, |f 0 u t (B.stateEval θHat z) i| ≤ M₀)
    (hf_xu_bound : ∀ z i, |f (B.stateEval X z) u t (B.stateEval θHat z) i| ≤ M₀)
    (hf_joint_b1 : ∀ z i p,
      ‖fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ f q.1 q.2 t (B.stateEval θHat z) i) p‖ ≤ M₁)
    (hf_joint_b2 : ∀ z i p,
      ‖fderiv ℝ (fderiv ℝ
        (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ f q.1 q.2 t (B.stateEval θHat z) i)) p‖ ≤ M₂) :
    (∀ i j a b, HasDerivAt
        (fun ξ ↦ B.galerkinRHS f θHat
          (Function.update X a (Function.update (X a) b ξ)) u t i j)
        (B.galerkinStateJac f θHat X u t i j a b) (X a b)) ∧
    (∀ i j a b c d, HasDerivAt
        (fun ξ ↦ B.galerkinStateJac f θHat
          (Function.update X c (Function.update (X c) d ξ)) u t i j a b)
        (B.galerkinStateHess f θHat X u t i j a b c d) (X c d)) ∧
    (∀ i j g, HasDerivAt
        (fun ξ ↦ B.galerkinRHS f θHat X (Function.update u g ξ) t i j)
        (B.galerkinControlJac f θHat X u t i j g) (u g)) ∧
    (∀ i j g h, HasDerivAt
        (fun ξ ↦ B.galerkinControlJac f θHat X (Function.update u h ξ) t i j g)
        (B.galerkinControlHess f θHat X u t i j g h) (u h)) ∧
    (∀ i j a b g, HasDerivAt
        (fun ξ ↦ B.galerkinStateJac f θHat X (Function.update u g ξ) t i j a b)
        (B.galerkinMixedHess f θHat X u t i j a b g) (u g)) := by
  let Be : GPCBasis μ (Fin K) :=
    { phi := fun k ↦ B.phi (e.symm k)
      zeroIdx := e B.zeroIdx
      phi_zeroIdx := by simpa using B.phi_zeroIdx
      memLp_phi := fun k ↦ B.memLp_phi (e.symm k)
      inner_eq_zero := fun hne ↦ B.inner_eq_zero (fun h ↦ hne (e.symm.injective.eq_iff.mp h))
      inner_self_pos := fun k ↦ B.inner_self_pos (e.symm k) }
  let Xe : Fin n → Fin K → ℝ := fun i k ↦ X i (e.symm k)
  let θe : Θ → Fin K → ℝ := fun θ k ↦ θHat θ (e.symm k)
  have hse_x : ∀ (Y : Fin n → κ' → ℝ) z,
      Be.stateEval (fun i k ↦ Y i (e.symm k)) z = B.stateEval Y z := by
    intro Y z; ext i
    simp only [GPCBasis.stateEval_def, GPCBasis.eval_def, Be]
    exact e.symm.sum_comp (fun k ↦ Y i k * B.phi k z)
  have hse_θ : ∀ z, Be.stateEval θe z = B.stateEval θHat z := by
    intro z; ext th
    simp only [GPCBasis.stateEval_def, GPCBasis.eval_def, Be, θe]
    exact e.symm.sum_comp (fun k ↦ θHat th k * B.phi k z)
  have hrhs : ∀ (Y : Fin n → κ' → ℝ) (v : Fin m → ℝ) i j,
      Be.galerkinRHS f θe (fun a k ↦ Y a (e.symm k)) v t i (e j) =
        B.galerkinRHS f θHat Y v t i j := by
    intro Y v i j
    rw [GPCBasis.galerkinRHS_eq_div, GPCBasis.galerkinRHS_eq_div,
      GPCBasis.normSq_def, GPCBasis.normSq_def]
    change gpcInner μ (fun z ↦ f (Be.stateEval (fun a k ↦ Y a (e.symm k)) z)
        v t (Be.stateEval θe z) i) (B.phi (e.symm (e j))) /
        gpcInner μ (B.phi (e.symm (e j))) (B.phi (e.symm (e j))) =
      gpcInner μ (fun z ↦ f (B.stateEval Y z) v t (B.stateEval θHat z) i) (B.phi j) /
        gpcInner μ (B.phi j) (B.phi j)
    simp_rw [hse_x, hse_θ, e.symm_apply_apply]
  have hsj : ∀ (Y : Fin n → κ' → ℝ) (v : Fin m → ℝ) i j a b,
      Be.galerkinStateJac f θe (fun r k ↦ Y r (e.symm k)) v t i (e j) a (e b) =
        B.galerkinStateJac f θHat Y v t i j a b := fun Y v i j a b ↦ by
    rw [GPCBasis.galerkinStateJac_def, GPCBasis.galerkinStateJac_def,
      GPCBasis.normSq_def, GPCBasis.normSq_def]
    change gpcInner μ (fun z ↦ partialX f (Be.stateEval (fun r k ↦ Y r (e.symm k)) z)
        v t (Be.stateEval θe z) i a * B.phi (e.symm (e b)) z) (B.phi (e.symm (e j))) /
        gpcInner μ (B.phi (e.symm (e j))) (B.phi (e.symm (e j))) =
      gpcInner μ (fun z ↦ partialX f (B.stateEval Y z) v t (B.stateEval θHat z) i a * B.phi b z)
        (B.phi j) / gpcInner μ (B.phi j) (B.phi j)
    simp_rw [hse_x, hse_θ, e.symm_apply_apply]
  have hsh : ∀ i j a b c d,
      Be.galerkinStateHess f θe Xe u t i (e j) a (e b) c (e d) =
        B.galerkinStateHess f θHat X u t i j a b c d := fun i j a b c d ↦ by
    rw [GPCBasis.galerkinStateHess_def, GPCBasis.galerkinStateHess_def,
      GPCBasis.normSq_def, GPCBasis.normSq_def]
    change gpcInner μ (fun z ↦ partialXX f (Be.stateEval Xe z) u t (Be.stateEval θe z) i a c *
        B.phi (e.symm (e b)) z * B.phi (e.symm (e d)) z) (B.phi (e.symm (e j))) /
        gpcInner μ (B.phi (e.symm (e j))) (B.phi (e.symm (e j))) =
      gpcInner μ (fun z ↦ partialXX f (B.stateEval X z) u t (B.stateEval θHat z) i a c *
        B.phi b z * B.phi d z) (B.phi j) / gpcInner μ (B.phi j) (B.phi j)
    simp_rw [Xe, hse_x, hse_θ, e.symm_apply_apply]
  have hcj : ∀ (v : Fin m → ℝ) i j g,
      Be.galerkinControlJac f θe Xe v t i (e j) g =
        B.galerkinControlJac f θHat X v t i j g := fun v i j g ↦ by
    rw [GPCBasis.galerkinControlJac_def, GPCBasis.galerkinControlJac_def,
      GPCBasis.normSq_def, GPCBasis.normSq_def]
    change gpcInner μ (fun z ↦ partialU f (Be.stateEval Xe z) v t (Be.stateEval θe z) i g)
        (B.phi (e.symm (e j))) / gpcInner μ (B.phi (e.symm (e j))) (B.phi (e.symm (e j))) =
      gpcInner μ (fun z ↦ partialU f (B.stateEval X z) v t (B.stateEval θHat z) i g) (B.phi j) /
        gpcInner μ (B.phi j) (B.phi j)
    simp_rw [Xe, hse_x, hse_θ, e.symm_apply_apply]
  have hch : ∀ i j g h,
      Be.galerkinControlHess f θe Xe u t i (e j) g h =
        B.galerkinControlHess f θHat X u t i j g h := fun i j g h ↦ by
    rw [GPCBasis.galerkinControlHess_def, GPCBasis.galerkinControlHess_def,
      GPCBasis.normSq_def, GPCBasis.normSq_def]
    change gpcInner μ (fun z ↦ partialUU f (Be.stateEval Xe z) u t (Be.stateEval θe z) i g h)
        (B.phi (e.symm (e j))) / gpcInner μ (B.phi (e.symm (e j))) (B.phi (e.symm (e j))) =
      gpcInner μ (fun z ↦ partialUU f (B.stateEval X z) u t (B.stateEval θHat z) i g h)
        (B.phi j) / gpcInner μ (B.phi j) (B.phi j)
    simp_rw [Xe, hse_x, hse_θ, e.symm_apply_apply]
  have hmh : ∀ i j a b g,
      Be.galerkinMixedHess f θe Xe u t i (e j) a (e b) g =
        B.galerkinMixedHess f θHat X u t i j a b g := fun i j a b g ↦ by
    rw [GPCBasis.galerkinMixedHess_def, GPCBasis.galerkinMixedHess_def,
      GPCBasis.normSq_def, GPCBasis.normSq_def]
    change gpcInner μ (fun z ↦ partialXU f (Be.stateEval Xe z) u t (Be.stateEval θe z) i a g *
        B.phi (e.symm (e b)) z) (B.phi (e.symm (e j))) /
        gpcInner μ (B.phi (e.symm (e j))) (B.phi (e.symm (e j))) =
      gpcInner μ (fun z ↦ partialXU f (B.stateEval X z) u t (B.stateEval θHat z) i a g * B.phi b z)
        (B.phi j) / gpcInner μ (B.phi j) (B.phi j)
    simp_rw [Xe, hse_x, hse_θ, e.symm_apply_apply]
  have hmain := Be.hasDerivAt_compactGalerkinRHS_sensitivities_of_contDiff
    (fun k ↦ hL4 (e.symm k)) Xe u t hf_joint hf_cont hf_dx_cont hf_dxx_cont
    hf_du_cont hf_duu_cont hf_dxu_cont hM₀ hM₁ hM₂
    (fun z i ↦ by rw [hse_θ]; exact hf₀ z i)
    (fun z i ↦ by rw [hse_x, hse_θ]; exact hf_xu_bound z i)
    (fun z i p ↦ by rw [hse_θ]; exact hf_joint_b1 z i p)
    (fun z i p ↦ by rw [hse_θ]; exact hf_joint_b2 z i p)
  rcases hmain with ⟨h1, h2, h3, h4, h5⟩
  have hupd_eq : ∀ (Y : Fin n → κ' → ℝ) (c : Fin n) (d : κ') (ξ : ℝ),
      (fun a k ↦ Function.update Y c (Function.update (Y c) d ξ) a (e.symm k)) =
        Function.update (fun a k ↦ Y a (e.symm k)) c
          (Function.update (fun k ↦ Y c (e.symm k)) (e d) ξ) := by
    intro Y c d ξ; ext a k
    by_cases ha : a = c
    · subst ha
      by_cases hk : k = e d
      · subst hk; simp
      · have hne : e.symm k ≠ d := fun h ↦ hk (by rw [← h, e.apply_symm_apply])
        simp [hk, hne]
    · simp [ha]
  refine ⟨fun i j a b ↦ ?_, fun i j a b c d ↦ ?_, fun i j g ↦ ?_, fun i j g h ↦ ?_,
      fun i j a b g ↦ ?_⟩
  · have hstep := h1 i (e j) a (e b)
    simp only [Be.compactGalerkinRHS_gpcFlatIndex] at hstep
    have hlhs : (fun ξ ↦ B.galerkinRHS f θHat
        (Function.update X a (Function.update (X a) b ξ)) u t i j) =
        (fun ξ ↦ Be.galerkinRHS f θe
          (Function.update Xe a (Function.update (Xe a) (e b) ξ)) u t i (e j)) := by
      ext ξ; rw [← hrhs _ u i j, hupd_eq]
    rw [hlhs, ← hsj X u i j a b]; simpa [Xe] using hstep
  · have hstep := h2 i (e j) a (e b) c (e d)
    have hlhs : (fun ξ ↦ B.galerkinStateJac f θHat
        (Function.update X c (Function.update (X c) d ξ)) u t i j a b) =
        (fun ξ ↦ Be.galerkinStateJac f θe
          (Function.update Xe c (Function.update (Xe c) (e d) ξ)) u t i (e j) a (e b)) := by
      ext ξ; rw [← hsj _ u i j a b, hupd_eq]
    rw [hlhs, ← hsh i j a b c d]; simpa [Xe] using hstep
  · have hstep := h3 i (e j) g
    simp only [Be.compactGalerkinRHS_gpcFlatIndex] at hstep
    have hlhs : (fun ξ ↦ B.galerkinRHS f θHat X (Function.update u g ξ) t i j) =
        (fun ξ ↦ Be.galerkinRHS f θe Xe (Function.update u g ξ) t i (e j)) := by
      ext ξ; exact (hrhs X _ i j).symm
    rw [hlhs, ← hcj u i j g]; exact hstep
  · have hstep := h4 i (e j) g h
    have hlhs : (fun ξ ↦ B.galerkinControlJac f θHat X (Function.update u h ξ) t i j g) =
        (fun ξ ↦ Be.galerkinControlJac f θe Xe (Function.update u h ξ) t i (e j) g) := by
      ext ξ; exact (hcj _ i j g).symm
    rw [hlhs, ← hch i j g h]; exact hstep
  · have hstep := h5 i (e j) a (e b) g
    have hlhs : (fun ξ ↦ B.galerkinStateJac f θHat X (Function.update u g ξ) t i j a b) =
        (fun ξ ↦ Be.galerkinStateJac f θe Xe (Function.update u g ξ) t i (e j) a (e b)) := by
      ext ξ; exact (hsj X _ i j a b).symm
    rw [hlhs, ← hmh i j a b g]; exact hstep

end UnconditionalSensitivities

end GPCBasis

/-! ### Multivariate Gaussian Hermite `L^p` Membership and Coupled Planar Benchmark -/

section GaussianHermiteSensitivities

/-- Every multivariate Hermite product polynomial `H_\alpha(z) = \prod_i H_{\alpha_i}(z_i)` belongs
to `L^p(\gamma^d)` for every finite exponent `p < \infty`. -/
theorem memLp_hermiteProdPoly_of_ne_top {d : ℕ} (α : Fin d → ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (hermiteProdPoly α) p
      (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let γd : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)
  have haeval : ∀ i (x : ℝ), (aeval x (hermite (α i)) : ℝ) =
      ((hermite (α i)).map (algebraMap ℤ ℝ)).eval x := fun i x ↦ by
    simp [Polynomial.aeval_def, Polynomial.eval_map]
  have hmeas : AEStronglyMeasurable (hermiteProdPoly α) γd := by
    have hcont : Continuous (hermiteProdPoly α) := by
      have heq : hermiteProdPoly α = fun z ↦
          ∏ i : Fin d, ((hermite (α i)).map (algebraMap ℤ ℝ)).eval (z i) := by
        ext z
        simp only [hermiteProdPoly_def, haeval]
      rw [heq]
      exact continuous_finsetProd Finset.univ fun i _ ↦
        (Polynomial.continuous _).comp (continuous_apply i)
    exact hcont.aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  · let q : ℕ := Nat.ceil p.toReal + 1
    have hq_pos : 0 < q := Nat.succ_pos _
    have hpq : p ≤ (q : ℝ≥0∞) := by
      have hp_le : p.toReal ≤ (q : ℝ) :=
        (Nat.le_ceil p.toReal).trans (by exact_mod_cast Nat.le_succ _)
      have hcast : ENNReal.ofReal p.toReal ≤ ENNReal.ofReal (q : ℝ) :=
        ENNReal.ofReal_le_ofReal hp_le
      simpa [ENNReal.ofReal_toReal hp] using hcast
    have hcoord : ∀ i : Fin d,
        Integrable (fun x : ℝ ↦ |(aeval x (hermite (α i)) : ℝ)| ^ q) (gaussianReal 0 1) := by
      intro i
      have hmeas_i : AEStronglyMeasurable
          (fun x : ℝ ↦ |(aeval x (hermite (α i)) : ℝ)| ^ q) (gaussianReal 0 1) := by
        have heq_i : (fun x : ℝ ↦ |(aeval x (hermite (α i)) : ℝ)| ^ q) =
            fun x ↦ |((hermite (α i)).map (algebraMap ℤ ℝ)).eval x| ^ q := by
          ext x; rw [haeval]
        rw [heq_i]
        exact ((Polynomial.continuous _).abs.pow q).aestronglyMeasurable
      have hpow : Integrable (fun x : ℝ ↦ (aeval x (hermite (α i)) : ℝ) ^ (2 * q))
          (gaussianReal 0 1) := by
        have heq : (fun x : ℝ ↦ (aeval x (hermite (α i)) : ℝ) ^ (2 * q)) =
            fun x : ℝ ↦ ((hermite (α i)).map (algebraMap ℤ ℝ) ^ (2 * q)).eval x := by
          ext x; simp [Polynomial.eval_pow, Polynomial.aeval_def, Polynomial.eval_map]
        rw [heq]
        exact TauCeti.integrable_eval_of_forall_integrable_pow
          (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) _
      refine ((integrable_const (1 : ℝ)).add hpow).mono' hmeas_i (.of_forall fun x ↦ ?_)
      change ‖|(aeval x (hermite (α i)) : ℝ)| ^ q‖ ≤ 1 + (aeval x (hermite (α i)) : ℝ) ^ (2 * q)
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]
      have hsq : |aeval x (hermite (α i))| ^ q ≤ 1 + (|aeval x (hermite (α i))| ^ q) ^ 2 := by
        nlinarith [sq_nonneg (|aeval x (hermite (α i))| ^ q - 1)]
      have hpow2 : ((|(aeval x (hermite (α i)) : ℝ)|) ^ q) ^ 2 =
          ((aeval x (hermite (α i)) : ℝ)) ^ (2 * q) := by
        rw [← pow_mul, mul_comm q 2, pow_mul, sq_abs, ← pow_mul]
      linarith [hpow2]
    have hprod_int : Integrable (fun z : Fin d → ℝ ↦ ‖hermiteProdPoly α z‖ ^ q) γd := by
      have heq : (fun z : Fin d → ℝ ↦ ‖hermiteProdPoly α z‖ ^ q) =
          fun z : Fin d → ℝ ↦ ∏ i : Fin d, |(aeval (z i) (hermite (α i)) : ℝ)| ^ q := by
        ext z
        simp_rw [Real.norm_eq_abs, hermiteProdPoly_def, Finset.abs_prod, Finset.prod_pow]
      rw [heq]
      exact Integrable.fintype_prod hcoord
    have hmem_q : MemLp (hermiteProdPoly α) (q : ℝ≥0∞) γd := by
      have htoReal : ((q : ℝ≥0∞)).toReal = (q : ℝ) := by simp
      have hq_ne0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      rw [← integrable_norm_rpow_iff hmeas hq_ne0 (ENNReal.natCast_ne_top q)]
      simpa [Real.rpow_natCast, htoReal] using hprod_int
    exact hmem_q.mono_exponent hpq

/-- Every basis function in `gaussianHermiteGPCBasis d r` belongs to `L^4(\gamma^d)`. -/
theorem memLp_four_gaussianHermiteGPCBasis_phi (d r : ℕ) (α : BoundedMultiIndex d r) :
    MemLp ((gaussianHermiteGPCBasis d r).phi α) 4
      (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  rw [gaussianHermiteGPCBasis_phi]
  exact memLp_hermiteProdPoly_of_ne_top α.1 (by simp)

/-- Coupled smooth bounded planar drift on `Fin 2` with control in `Fin 2`, having globally bounded
`C^2` derivatives and nonvanishing state-state, control-control, and mixed state-control Hessians:
`f(x, u, t, \theta)_0 = \sin(x_0 + x_1) + \sin(u_0 + u_1)`,
`f(x, u, t, \theta)_1 = \cos(x_0) \cos(u_0) + \sin(\theta_0)`. -/
noncomputable def planarCoupledDrift (x u : Fin 2 → ℝ) (_t : ℝ) (θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.sin (x 0 + x 1) + Real.sin (u 0 + u 1),
    Real.cos (x 0) * Real.cos (u 0) + Real.sin (θ 0)]

@[simp] lemma planarCoupledDrift_zero (x u : Fin 2 → ℝ) (t : ℝ) (θ : Fin 2 → ℝ) :
    planarCoupledDrift x u t θ 0 = Real.sin (x 0 + x 1) + Real.sin (u 0 + u 1) := rfl

@[simp] lemma planarCoupledDrift_one (x u : Fin 2 → ℝ) (t : ℝ) (θ : Fin 2 → ℝ) :
    planarCoupledDrift x u t θ 1 = Real.cos (x 0) * Real.cos (u 0) + Real.sin (θ 0) := rfl

private noncomputable def coordProj (k : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k

private lemma partialX_planarCoupledDrift_zero (x u : Fin 2 → ℝ) (t : ℝ) (θ : Fin 2 → ℝ) :
    partialX planarCoupledDrift x u t θ 0 0 = Real.cos (x 0 + x 1) := by
  have hlin : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + y 1) (coordProj 0 + coordProj 1) x :=
    (coordProj 0).hasFDerivAt.add (coordProj 1).hasFDerivAt
  have hsin := (Real.hasDerivAt_sin (x 0 + x 1)).comp_hasFDerivAt x hlin
  have hg : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.sin (y 0 + y 1) + Real.sin (u 0 + u 1))
      ((Real.cos (x 0 + x 1)) • (coordProj 0 + coordProj 1)) x := hsin.add_const _
  rw [partialX_def]
  change fderiv ℝ (fun y : Fin 2 → ℝ ↦ Real.sin (y 0 + y 1) + Real.sin (u 0 + u 1)) x
    (Pi.single 0 1) = _
  rw [hg.fderiv]; simp [coordProj]

private lemma partialXX_planarCoupledDrift_zero (x u : Fin 2 → ℝ) (t : ℝ) (θ : Fin 2 → ℝ) :
    partialXX planarCoupledDrift x u t θ 0 0 0 = -Real.sin (x 0 + x 1) := by
  have heq : (fun y : Fin 2 → ℝ ↦ partialX planarCoupledDrift y u t θ 0 0) =
      fun y ↦ Real.cos (y 0 + y 1) := funext fun y ↦ partialX_planarCoupledDrift_zero y u t θ
  have hlin : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + y 1) (coordProj 0 + coordProj 1) x :=
    (coordProj 0).hasFDerivAt.add (coordProj 1).hasFDerivAt
  have hcos := (Real.hasDerivAt_cos (x 0 + x 1)).comp_hasFDerivAt x hlin
  rw [partialXX_def, heq]
  change fderiv ℝ (Real.cos ∘ fun y : Fin 2 → ℝ ↦ y 0 + y 1) x (Pi.single 0 1) = _
  rw [hcos.fderiv]; simp [coordProj]

private lemma partialU_planarCoupledDrift_zero (x u : Fin 2 → ℝ) (t : ℝ) (θ : Fin 2 → ℝ) :
    partialU planarCoupledDrift x u t θ 0 0 = Real.cos (u 0 + u 1) := by
  have hlin : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 + v 1) (coordProj 0 + coordProj 1) u :=
    (coordProj 0).hasFDerivAt.add (coordProj 1).hasFDerivAt
  have hsin := (Real.hasDerivAt_sin (u 0 + u 1)).comp_hasFDerivAt u hlin
  have hg : HasFDerivAt (fun v : Fin 2 → ℝ ↦ Real.sin (x 0 + x 1) + Real.sin (v 0 + v 1))
      ((Real.cos (u 0 + u 1)) • (coordProj 0 + coordProj 1)) u := hsin.const_add _
  rw [partialU_def]
  change fderiv ℝ (fun v : Fin 2 → ℝ ↦ Real.sin (x 0 + x 1) + Real.sin (v 0 + v 1)) u
    (Pi.single 0 1) = _
  rw [hg.fderiv]; simp [coordProj]

private lemma partialUU_planarCoupledDrift_zero (x u : Fin 2 → ℝ) (t : ℝ) (θ : Fin 2 → ℝ) :
    partialUU planarCoupledDrift x u t θ 0 0 1 = -Real.sin (u 0 + u 1) := by
  have heq : (fun v : Fin 2 → ℝ ↦ partialU planarCoupledDrift x v t θ 0 0) =
      fun v ↦ Real.cos (v 0 + v 1) := funext fun v ↦ partialU_planarCoupledDrift_zero x v t θ
  have hlin : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 + v 1) (coordProj 0 + coordProj 1) u :=
    (coordProj 0).hasFDerivAt.add (coordProj 1).hasFDerivAt
  have hcos := (Real.hasDerivAt_cos (u 0 + u 1)).comp_hasFDerivAt u hlin
  rw [partialUU_def, heq]
  change fderiv ℝ (Real.cos ∘ fun v : Fin 2 → ℝ ↦ v 0 + v 1) u (Pi.single 1 1) = _
  rw [hcos.fderiv]; simp [coordProj]

private lemma partialX_planarCoupledDrift_one (x u : Fin 2 → ℝ) (t : ℝ) (θ : Fin 2 → ℝ) :
    partialX planarCoupledDrift x u t θ 1 0 = -Real.sin (x 0) * Real.cos (u 0) := by
  have hcos := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (coordProj 0).hasFDerivAt
  have hg : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.cos (y 0) * Real.cos (u 0) + Real.sin (θ 0))
      ((Real.cos (u 0)) • ((-Real.sin (x 0)) • coordProj 0)) x :=
    (hcos.mul_const (Real.cos (u 0))).add_const (Real.sin (θ 0))
  rw [partialX_def]
  change fderiv ℝ (fun y : Fin 2 → ℝ ↦ Real.cos (y 0) * Real.cos (u 0) + Real.sin (θ 0)) x
    (Pi.single 0 1) = _
  rw [hg.fderiv]; simp [coordProj, mul_comm]

private lemma partialXU_planarCoupledDrift_one (x u : Fin 2 → ℝ) (t : ℝ) (θ : Fin 2 → ℝ) :
    partialXU planarCoupledDrift x u t θ 1 0 0 = Real.sin (x 0) * Real.sin (u 0) := by
  have heq : (fun v : Fin 2 → ℝ ↦ partialX planarCoupledDrift x v t θ 1 0) =
      fun v ↦ -Real.sin (x 0) * Real.cos (v 0) :=
    funext fun v ↦ partialX_planarCoupledDrift_one x v t θ
  have hcos := (Real.hasDerivAt_cos (u 0)).comp_hasFDerivAt u (coordProj 0).hasFDerivAt
  have hg : HasFDerivAt (fun v : Fin 2 → ℝ ↦ -Real.sin (x 0) * Real.cos (v 0))
      ((-Real.sin (x 0)) • ((-Real.sin (u 0)) • coordProj 0)) u := hcos.const_mul (-Real.sin (x 0))
  rw [partialXU_def, heq, hg.fderiv]
  simp [coordProj, mul_comm]

private lemma norm_proj_fin_le {ι : Type*} [Fintype ι] (k : ι) :
    ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k‖ ≤ 1 := by
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro x
  rw [one_mul, ContinuousLinearMap.proj_apply]
  exact norm_le_pi_norm x k

private lemma stateEval_const_zeroIdx {d r : ℕ} {c : Fin 2 → ℝ} (z : Fin d → ℝ) :
    (gaussianHermiteGPCBasis d r).stateEval (fun i α ↦ if α = 0 then c i else 0) z = c := by
  ext i
  rw [GPCBasis.stateEval_def, GPCBasis.eval_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

private lemma stateEval_zero_coeff {d r : ℕ} (z : Fin d → ℝ) :
    (gaussianHermiteGPCBasis d r).stateEval
      (fun (_ : Fin 2) (_ : BoundedMultiIndex d r) ↦ (0 : ℝ)) z = 0 := by
  ext i
  simp [GPCBasis.stateEval_def, GPCBasis.eval_def]

private lemma planarCoupledDrift_contDiff_joint (θ : Fin 2 → ℝ) (i : Fin 2) :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift p.1 p.2 0 θ i) := by
  fin_cases i
  · exact (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst).add
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst)).sin.add
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).add
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd)).sin
  · exact ((((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst).cos).mul
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).cos)).add contDiff_const

private lemma planarCoupledDrift_contDiff_stateParam (v : Fin 2 → ℝ) (i : Fin 2) :
    ContDiff ℝ 2 fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift q.1 v 0 q.2 i := by
  fin_cases i
  · exact (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst).add
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst)).sin.add contDiff_const
  · exact ((((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst).cos).mul
      contDiff_const).add ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).sin

private lemma planarCoupledDrift_contDiff_ctrlStateParam (i : Fin 2) :
    ContDiff ℝ 2 fun q : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      planarCoupledDrift q.2.1 q.1 0 q.2.2 i := by
  fin_cases i
  · exact (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_fst.comp contDiff_snd)).add
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp
        (contDiff_fst.comp contDiff_snd))).sin.add
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst).add
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst)).sin
  · exact ((((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
        (contDiff_fst.comp contDiff_snd)).cos).mul
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst).cos)).add
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_snd.comp contDiff_snd)).sin

private noncomputable def inlPost {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    (E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip (ContinuousLinearMap.inl ℝ E₁ E₂)

private lemma continuous_fderiv_eval_post {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ × E₂ → ℝ} (hcd : ContDiff ℝ 2 F) (u₀ : E₁) (v : E₁ × E₂) :
    Continuous fun p : E₂ ↦
      inlPost (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ F) (u₀, p)) :=
  (inlPost (E₁ := E₁) (E₂ := E₂)).continuous.comp
    ((((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
      (hcd.fderiv_right (m := 1) le_rfl)).continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id))

private lemma fderiv_comp_inl_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {G : E₁ × E₂ → ℝ} {x₀ : E₁} {p : E₂} (hd : DifferentiableAt ℝ G (x₀, p)) (v : E₁) :
    (fderiv ℝ (fun y ↦ G (y, p)) x₀) v =
      (fderiv ℝ G (x₀, p)) (ContinuousLinearMap.inl ℝ E₁ E₂ v) := by
  have hpair : HasFDerivAt (fun y : E₁ ↦ (y, p)) (ContinuousLinearMap.inl ℝ E₁ E₂) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const p x₀)
  have hcomp := (hd.hasFDerivAt.comp x₀ hpair).fderiv
  change (fderiv ℝ (G ∘ fun y ↦ (y, p)) x₀) v = (fderiv ℝ G (x₀, p)) _
  rw [hcomp, ContinuousLinearMap.comp_apply]

private lemma fderiv_eval_inl_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ × E₂ → ℝ} (hcd : ContDiff ℝ 2 F) (u₀ : E₁) (v : E₁ × E₂) (g : E₁ → E₂ → ℝ)
    (hg : ∀ y p, g y p = (ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ F) (y, p)) :
    (fun p : E₂ ↦ fderiv ℝ (fun y ↦ g y p) u₀) =
      fun p ↦ inlPost (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ F) (u₀, p)) := by
  ext p dy
  have heq : (fun y ↦ g y p) = fun y ↦ (ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ F) (y, p) :=
    funext fun y ↦ hg y p
  rw [heq]
  have hd : DifferentiableAt ℝ (ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ F) (u₀, p) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
      (hcd.fderiv_right (m := 1) le_rfl)).differentiable one_ne_zero (u₀, p)
  exact fderiv_comp_inl_eq hd dy

private lemma planarCoupledDrift_dx_cont (v : Fin 2 → ℝ) (i : Fin 2) :
    Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      fderiv ℝ (fun y ↦ planarCoupledDrift y v 0 p.2 i) p.1 := by
  let F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ planarCoupledDrift q.1 v 0 q.2 i
  have hcd : ContDiff ℝ 2 F := planarCoupledDrift_contDiff_stateParam v i
  have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        fderiv ℝ (fun y ↦ planarCoupledDrift y v 0 p.2 i) p.1) =
      fun p ↦ inlPost (fderiv ℝ F p) := by
    ext p dx; exact fderiv_comp_inl_eq (hcd.differentiable (by norm_num) p) dx
  rw [heq]
  exact (inlPost (E₁ := Fin 2 → ℝ) (E₂ := Fin 2 → ℝ)).continuous.comp
    (hcd.continuous_fderiv (by norm_num))

private lemma planarCoupledDrift_dxx_cont (u₀ : Fin 2 → ℝ) (i a : Fin 2) :
    Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      fderiv ℝ (fun y ↦ partialX planarCoupledDrift y u₀ 0 p.2 i a) p.1 := by
  let ev_inl : ((Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
    (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) (Pi.single a 1))
  let F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ planarCoupledDrift q.1 u₀ 0 q.2 i
  have hcd : ContDiff ℝ 2 F := planarCoupledDrift_contDiff_stateParam u₀ i
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ F) := hcd.fderiv_right (m := 1) le_rfl
  have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        fderiv ℝ (fun y ↦ partialX planarCoupledDrift y u₀ 0 p.2 i a) p.1) =
      fun p ↦ inlPost (fderiv ℝ (ev_inl ∘ fderiv ℝ F) p) := by
    ext p dy
    have heq_px : (fun y ↦ partialX planarCoupledDrift y u₀ 0 p.2 i a) =
        fun y ↦ (ev_inl ∘ fderiv ℝ F) (y, p.2) := by
      ext y; exact fderiv_comp_inl_eq (hcd.differentiable (by norm_num) (y, p.2)) (Pi.single a 1)
    rw [heq_px]
    exact fderiv_comp_inl_eq ((ev_inl.contDiff.comp hcd1).differentiable one_ne_zero p) dy
  rw [heq]
  exact (inlPost (E₁ := Fin 2 → ℝ) (E₂ := Fin 2 → ℝ)).continuous.comp
    ((ev_inl.contDiff.comp hcd1).continuous_fderiv one_ne_zero)

private lemma planarCoupledDrift_du_cont (v : Fin 2 → ℝ) (i : Fin 2) :
    Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      fderiv ℝ (fun w ↦ planarCoupledDrift p.1 w 0 p.2 i) v := by
  let F : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    fun q ↦ planarCoupledDrift q.2.1 q.1 0 q.2.2 i
  have hcd : ContDiff ℝ 2 F := planarCoupledDrift_contDiff_ctrlStateParam i
  have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        fderiv ℝ (fun w ↦ planarCoupledDrift p.1 w 0 p.2 i) v) =
      fun p ↦ inlPost (fderiv ℝ F (v, p)) := by
    ext p dw; exact fderiv_comp_inl_eq (hcd.differentiable (by norm_num) (v, p)) dw
  rw [heq]
  exact (inlPost (E₁ := Fin 2 → ℝ) (E₂ := (Fin 2 → ℝ) × (Fin 2 → ℝ))).continuous.comp
    ((hcd.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id))

private lemma planarCoupledDrift_duu_cont (u₀ : Fin 2 → ℝ) (i g : Fin 2) :
    Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      fderiv ℝ (fun v ↦ partialU planarCoupledDrift p.1 v 0 p.2 i g) u₀ := by
  let inl := ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ((Fin 2 → ℝ) × (Fin 2 → ℝ))
  let F : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    fun q ↦ planarCoupledDrift q.2.1 q.1 0 q.2.2 i
  have hcd : ContDiff ℝ 2 F := planarCoupledDrift_contDiff_ctrlStateParam i
  rw [fderiv_eval_inl_eq hcd u₀ (inl (Pi.single g 1))
    (fun v p ↦ partialU planarCoupledDrift p.1 v 0 p.2 i g)
    (fun v p ↦ fderiv_comp_inl_eq (hcd.differentiable (by norm_num) (v, p)) (Pi.single g 1))]
  exact continuous_fderiv_eval_post hcd u₀ (inl (Pi.single g 1))

private lemma planarCoupledDrift_dxu_cont (u₀ : Fin 2 → ℝ) (i a : Fin 2) :
    Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      fderiv ℝ (fun v ↦ partialX planarCoupledDrift p.1 v 0 p.2 i a) u₀ := by
  let inr := ContinuousLinearMap.inr ℝ (Fin 2 → ℝ) ((Fin 2 → ℝ) × (Fin 2 → ℝ))
  let inl2 := ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
  let F : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    fun q ↦ planarCoupledDrift q.2.1 q.1 0 q.2.2 i
  have hcd : ContDiff ℝ 2 F := planarCoupledDrift_contDiff_ctrlStateParam i
  rw [fderiv_eval_inl_eq hcd u₀ (inr (inl2 (Pi.single a 1)))
    (fun v p ↦ partialX planarCoupledDrift p.1 v 0 p.2 i a) (fun v p ↦ by
      have hpair : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (v, (y, p.2))) (inr.comp inl2) p.1 :=
        (hasFDerivAt_prodMk_right v (p.1, p.2)).comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
      have hcomp := ((hcd.differentiable (by norm_num) (v, p)).hasFDerivAt.comp p.1 hpair).fderiv
      change (fderiv ℝ (F ∘ fun y ↦ (v, (y, p.2))) p.1) (Pi.single a 1) =
        (fderiv ℝ F (v, p)) (inr (inl2 (Pi.single a 1)))
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply])]
  exact continuous_fderiv_eval_post hcd u₀ (inr (inl2 (Pi.single a 1)))

private noncomputable def pProjFst (k : Fin 2) : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))

private noncomputable def pProjSnd (k : Fin 2) : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))

private lemma opNorm_pProjFst_le (k : Fin 2) : ‖pProjFst k‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_proj_fin_le k)).trans
      (ContinuousLinearMap.norm_fst_le ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))

private lemma opNorm_pProjSnd_le (k : Fin 2) : ‖pProjSnd k‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_proj_fin_le k)).trans
      (ContinuousLinearMap.norm_snd_le ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))

private lemma norm_smul_trig_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) {L : E} (hL : ‖L‖ ≤ 1) :
    ‖a • (b • L)‖ ≤ 1 := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |b| * ‖L‖ ≤ 1 :=
    (mul_le_mul hb hL (norm_nonneg L) zero_le_one).trans (by norm_num)
  exact (mul_le_mul ha h1 (by positivity) zero_le_one).trans (by norm_num)

private lemma norm_smulRightL_comp_trig_le
    (c L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ‖c‖ ≤ M) (hL : ‖L‖ ≤ M) :
    ‖(ContinuousLinearMap.smulRightL ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ c).comp L‖ ≤ M * M := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hc' : ‖ContinuousLinearMap.smulRightL ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ c‖ ≤ M := by
    simpa [ContinuousLinearMap.norm_smulRightL] using hc
  exact mul_le_mul hc' hL (norm_nonneg L) hM

private lemma planarCoupledDrift_b1_joint (θ : Fin 2 → ℝ) (i : Fin 2)
    (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ‖fderiv ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift q.1 q.2 0 θ i) p‖ ≤ 4 := by
  let p0 := pProjFst 0; let p1 := pProjFst 1
  let q0 := pProjSnd 0; let q1 := pProjSnd 1
  have hp0 : ‖p0‖ ≤ 1 := opNorm_pProjFst_le 0; have hp1 : ‖p1‖ ≤ 1 := opNorm_pProjFst_le 1
  have hq0 : ‖q0‖ ≤ 1 := opNorm_pProjSnd_le 0; have hq1 : ‖q1‖ ≤ 1 := opNorm_pProjSnd_le 1
  fin_cases i
  · have hsum : HasFDerivAt
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift q.1 q.2 0 θ 0)
        (Real.cos (p0 p + p1 p) • (p0 + p1) + Real.cos (q0 p + q1 p) • (q0 + q1)) p :=
      (p0.hasFDerivAt.add p1.hasFDerivAt).sin.add (q0.hasFDerivAt.add q1.hasFDerivAt).sin
    change ‖fderiv ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift q.1 q.2 0 θ 0) p‖ ≤ 4
    rw [hsum.fderiv]
    have hp01 : ‖p0 + p1‖ ≤ 2 := (norm_add_le p0 p1).trans (by linarith)
    have hq01 : ‖q0 + q1‖ ≤ 2 := (norm_add_le q0 q1).trans (by linarith)
    have hn1 : ‖Real.cos (p0 p + p1 p) • (p0 + p1)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (Real.abs_cos_le_one _) hp01 (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    have hn2 : ‖Real.cos (q0 p + q1 p) • (q0 + q1)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (Real.abs_cos_le_one _) hq01 (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    exact (norm_add_le _ _).trans (by linarith)
  · have hfd : HasFDerivAt
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift q.1 q.2 0 θ 1)
        (Real.cos (p0 p) • (-Real.sin (q0 p) • q0) + Real.cos (q0 p) • (-Real.sin (p0 p) • p0))
        p := (p0.hasFDerivAt.cos.mul q0.hasFDerivAt.cos).add_const _
    change ‖fderiv ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift q.1 q.2 0 θ 1) p‖ ≤ 4
    rw [hfd.fderiv]
    have hn1 : ‖Real.cos (p0 p) • (-Real.sin (q0 p) • q0)‖ ≤ 1 :=
      norm_smul_trig_le _ _ (Real.abs_cos_le_one _)
        (by simpa [abs_neg] using Real.abs_sin_le_one (q0 p)) hq0
    have hn2 : ‖Real.cos (q0 p) • (-Real.sin (p0 p) • p0)‖ ≤ 1 :=
      norm_smul_trig_le _ _ (Real.abs_cos_le_one _)
        (by simpa [abs_neg] using Real.abs_sin_le_one (p0 p)) hp0
    exact (norm_add_le _ _).trans (by linarith)

private lemma planarCoupledDrift_b2_joint_zero (θ : Fin 2 → ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ‖fderiv ℝ (fderiv ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      planarCoupledDrift q.1 q.2 0 θ 0)) p‖ ≤ 8 := by
  let p0 := pProjFst 0; let p1 := pProjFst 1
  let q0 := pProjSnd 0; let q1 := pProjSnd 1
  let smulL := ContinuousLinearMap.smulRightL ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ
  have heq : (fderiv ℝ fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift q.1 q.2 0 θ 0) =
      fun q ↦ (smulL (p0 + p1)) (Real.cos (p0 q + p1 q)) +
        (smulL (q0 + q1)) (Real.cos (q0 q + q1 q)) := by
    funext q
    have hsum : HasFDerivAt (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift w.1 w.2 0 θ 0)
        (Real.cos (p0 q + p1 q) • (p0 + p1) + Real.cos (q0 q + q1 q) • (q0 + q1)) q :=
      (p0.hasFDerivAt.add p1.hasFDerivAt).sin.add (q0.hasFDerivAt.add q1.hasFDerivAt).sin
    rw [hsum.fderiv]; apply ContinuousLinearMap.ext; intro v; simp [smulL, mul_comm]
  rw [heq]
  have hd1 : HasFDerivAt
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (smulL (p0 + p1)) (Real.cos (p0 q + p1 q)))
      ((smulL (p0 + p1)).comp (-Real.sin (p0 p + p1 p) • (p0 + p1))) p :=
    (smulL (p0 + p1)).hasFDerivAt.comp p (p0.hasFDerivAt.add p1.hasFDerivAt).cos
  have hd2 : HasFDerivAt
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (smulL (q0 + q1)) (Real.cos (q0 q + q1 q)))
      ((smulL (q0 + q1)).comp (-Real.sin (q0 p + q1 p) • (q0 + q1))) p :=
    (smulL (q0 + q1)).hasFDerivAt.comp p (q0.hasFDerivAt.add q1.hasFDerivAt).cos
  rw [fderiv_fun_add hd1.differentiableAt hd2.differentiableAt, hd1.fderiv, hd2.fderiv]
  have hp01 : ‖p0 + p1‖ ≤ 2 :=
    (norm_add_le p0 p1).trans (by linarith [opNorm_pProjFst_le 0, opNorm_pProjFst_le 1])
  have hq01 : ‖q0 + q1‖ ≤ 2 :=
    (norm_add_le q0 q1).trans (by linarith [opNorm_pProjSnd_le 0, opNorm_pProjSnd_le 1])
  have h1 : ‖(smulL (p0 + p1)).comp (-Real.sin (p0 p + p1 p) • (p0 + p1))‖ ≤ 4 := by
    have hR : ‖-Real.sin (p0 p + p1 p) • (p0 + p1)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact (mul_le_mul (Real.abs_sin_le_one _) hp01 (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    exact (norm_smulRightL_comp_trig_le (p0 + p1) _ (by norm_num) hp01 hR).trans (by norm_num)
  have h2 : ‖(smulL (q0 + q1)).comp (-Real.sin (q0 p + q1 p) • (q0 + q1))‖ ≤ 4 := by
    have hR : ‖-Real.sin (q0 p + q1 p) • (q0 + q1)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact (mul_le_mul (Real.abs_sin_le_one _) hq01 (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    exact (norm_smulRightL_comp_trig_le (q0 + q1) _ (by norm_num) hq01 hR).trans (by norm_num)
  exact (ContinuousLinearMap.opNorm_add_le _ _).trans (by linarith)

private lemma planarCoupledDrift_b2_joint_one (θ : Fin 2 → ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ‖fderiv ℝ (fderiv ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      planarCoupledDrift q.1 q.2 0 θ 1)) p‖ ≤ 8 := by
  let p0 := pProjFst 0; let q0 := pProjSnd 0
  have hp0 : ‖p0‖ ≤ 1 := opNorm_pProjFst_le 0
  have hq0 : ‖q0‖ ≤ 1 := opNorm_pProjSnd_le 0
  let smulL := ContinuousLinearMap.smulRightL ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ
  have heq : (fderiv ℝ fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift q.1 q.2 0 θ 1) =
      fun q ↦ (smulL q0) (-Real.cos (p0 q) * Real.sin (q0 q)) +
        (smulL p0) (-Real.cos (q0 q) * Real.sin (p0 q)) := by
    funext q
    have hfd : HasFDerivAt
        (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift w.1 w.2 0 θ 1)
        (Real.cos (p0 q) • (-Real.sin (q0 q) • q0) + Real.cos (q0 q) • (-Real.sin (p0 q) • p0))
        q := (p0.hasFDerivAt.cos.mul q0.hasFDerivAt.cos).add_const _
    rw [hfd.fderiv]
    apply ContinuousLinearMap.ext; intro v
    simp [smulL, mul_neg, neg_mul, mul_comm, mul_left_comm]
  rw [heq]
  have hd1 : HasFDerivAt
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (smulL q0) (-Real.cos (p0 q) * Real.sin (q0 q)))
      ((smulL q0).comp
        (-Real.cos (p0 p) • (Real.cos (q0 p) • q0) + Real.sin (q0 p) • (Real.sin (p0 p) • p0)))
      p := by
    have hm : HasFDerivAt (fun q ↦ -Real.cos (p0 q) * Real.sin (q0 q))
        (-Real.cos (p0 p) • (Real.cos (q0 p) • q0) + Real.sin (q0 p) • (Real.sin (p0 p) • p0))
        p := by
      refine ((p0.hasFDerivAt (x := p)).cos.neg.mul (q0.hasFDerivAt (x := p)).sin).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp
    exact (smulL q0).hasFDerivAt.comp p hm
  have hd2 : HasFDerivAt
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (smulL p0) (-Real.cos (q0 q) * Real.sin (p0 q)))
      ((smulL p0).comp
        (-Real.cos (q0 p) • (Real.cos (p0 p) • p0) + Real.sin (p0 p) • (Real.sin (q0 p) • q0)))
      p := by
    have hm : HasFDerivAt (fun q ↦ -Real.cos (q0 q) * Real.sin (p0 q))
        (-Real.cos (q0 p) • (Real.cos (p0 p) • p0) + Real.sin (p0 p) • (Real.sin (q0 p) • q0))
        p := by
      refine ((q0.hasFDerivAt (x := p)).cos.neg.mul (p0.hasFDerivAt (x := p)).sin).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp
    exact (smulL p0).hasFDerivAt.comp p hm
  rw [fderiv_fun_add hd1.differentiableAt hd2.differentiableAt, hd1.fderiv, hd2.fderiv]
  have h1 : ‖(smulL q0).comp
      (-Real.cos (p0 p) • (Real.cos (q0 p) • q0) + Real.sin (q0 p) • (Real.sin (p0 p) • p0))‖ ≤ 4 :=
    (norm_smulRightL_comp_trig_le q0 _ (M := 2) (by norm_num) (hq0.trans (by norm_num))
      ((norm_add_le _ _).trans ((add_le_add
        (norm_smul_trig_le _ _ (by simpa [abs_neg] using Real.abs_cos_le_one (p0 p))
          (Real.abs_cos_le_one _) hq0)
        (norm_smul_trig_le _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) hp0)).trans
          (by norm_num)))).trans (by norm_num)
  have h2 : ‖(smulL p0).comp
      (-Real.cos (q0 p) • (Real.cos (p0 p) • p0) + Real.sin (p0 p) • (Real.sin (q0 p) • q0))‖ ≤ 4 :=
    (norm_smulRightL_comp_trig_le p0 _ (M := 2) (by norm_num) (hp0.trans (by norm_num))
      ((norm_add_le _ _).trans ((add_le_add
        (norm_smul_trig_le _ _ (by simpa [abs_neg] using Real.abs_cos_le_one (q0 p))
          (Real.abs_cos_le_one _) hp0)
        (norm_smul_trig_le _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) hq0)).trans
          (by norm_num)))).trans (by norm_num)
  exact (ContinuousLinearMap.opNorm_add_le _ _).trans (by linarith)

/-- Concrete non-vacuous benchmark instantiating all five stochastic Galerkin sensitivity formulas
on the `10`-mode degree-`3` planar Gaussian Hermite basis `gaussianHermiteGPCBasis 2 3` for
`planarCoupledDrift`, computing explicit nonzero state-Jacobian, state-Hessian, control-Jacobian,
control-Hessian, and mixed state-control Hessian entries without any integral-dominating envelope
binder. -/
theorem planarCoupledDrift_galerkin_sensitivities :
    let B := gaussianHermiteGPCBasis 2 3
    let X₀ : Fin 2 → BoundedMultiIndex 2 3 → ℝ := fun _ _ ↦ 0
    let θ₀ : Fin 2 → BoundedMultiIndex 2 3 → ℝ := fun _ _ ↦ 0
    let u₀ : Fin 2 → ℝ := ![0, 0]
    (∀ i j a b, HasDerivAt
        (fun ξ ↦ B.galerkinRHS planarCoupledDrift θ₀
          (Function.update X₀ a (Function.update (X₀ a) b ξ)) u₀ 0 i j)
        (B.galerkinStateJac planarCoupledDrift θ₀ X₀ u₀ 0 i j a b) (X₀ a b)) ∧
    (∀ i j a b c d, HasDerivAt
        (fun ξ ↦ B.galerkinStateJac planarCoupledDrift θ₀
          (Function.update X₀ c (Function.update (X₀ c) d ξ)) u₀ 0 i j a b)
        (B.galerkinStateHess planarCoupledDrift θ₀ X₀ u₀ 0 i j a b c d) (X₀ c d)) ∧
    (∀ i j g, HasDerivAt
        (fun ξ ↦ B.galerkinRHS planarCoupledDrift θ₀ X₀ (Function.update u₀ g ξ) 0 i j)
        (B.galerkinControlJac planarCoupledDrift θ₀ X₀ u₀ 0 i j g) (u₀ g)) ∧
    (∀ i j g h, HasDerivAt
        (fun ξ ↦ B.galerkinControlJac planarCoupledDrift θ₀ X₀ (Function.update u₀ h ξ) 0 i j g)
        (B.galerkinControlHess planarCoupledDrift θ₀ X₀ u₀ 0 i j g h) (u₀ h)) ∧
    (∀ i j a b g, HasDerivAt
        (fun ξ ↦ B.galerkinStateJac planarCoupledDrift θ₀ X₀ (Function.update u₀ g ξ) 0 i j a b)
        (B.galerkinMixedHess planarCoupledDrift θ₀ X₀ u₀ 0 i j a b g) (u₀ g)) ∧
    B.galerkinStateJac planarCoupledDrift θ₀ X₀ u₀ 0 0 0 0 0 = 1 ∧
    B.galerkinStateHess planarCoupledDrift θ₀
      (fun _ α ↦ if α = 0 then Real.pi / 4 else 0) u₀ 0 0 0 0 0 0 0 = -1 ∧
    B.galerkinControlJac planarCoupledDrift θ₀ X₀ ![1, 1] 0 0 0 0 = Real.cos 2 ∧
    B.galerkinControlHess planarCoupledDrift θ₀ X₀ ![Real.pi / 4, Real.pi / 4] 0 0 0 0 1 = -1 ∧
    B.galerkinMixedHess planarCoupledDrift θ₀
      (fun _ α ↦ if α = 0 then Real.pi / 2 else 0) ![Real.pi / 2, 0] 0 1 0 0 0 0 = 1 := by
  intro B X₀ θ₀ u₀
  have hcont : ∀ (v : Fin 2 → ℝ) (i : Fin 2),
      Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planarCoupledDrift p.1 v 0 p.2 i := by
    intro v i; fin_cases i
    · change Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        Real.sin (p.1 0 + p.1 1) + Real.sin (v 0 + v 1)
      fun_prop
    · change Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        Real.cos (p.1 0) * Real.cos (v 0) + Real.sin (p.2 0)
      fun_prop
  have hb0_0 : ∀ (z : Fin 2 → ℝ) (i : Fin 2),
      |planarCoupledDrift 0 u₀ 0 (B.stateEval θ₀ z) i| ≤ 2 := by
    intro z i; fin_cases i <;> dsimp [planarCoupledDrift]
    · exact (abs_add_le _ _).trans (by
        linarith [Real.abs_sin_le_one (0 + 0 : ℝ), Real.abs_sin_le_one (u₀ 0 + u₀ 1)])
    · have h1 : |Real.cos (0 : ℝ) * Real.cos (u₀ 0)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
          zero_le_one).trans (by norm_num)
      exact (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (B.stateEval θ₀ z 0)])
  have hb0_x0 : ∀ (z : Fin 2 → ℝ) (i : Fin 2),
      |planarCoupledDrift (B.stateEval X₀ z) u₀ 0 (B.stateEval θ₀ z) i| ≤ 2 := fun z i ↦ by
    have h0 : B.stateEval X₀ z = 0 := stateEval_zero_coeff z
    exact h0 ▸ hb0_0 z i
  let e : BoundedMultiIndex 2 3 ≃ Fin 10 :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans card_boundedMultiIndices_two_three)
  have hmain := B.hasDerivAt_galerkinRHS_sensitivities_of_contDiff_equiv e
    (memLp_four_gaussianHermiteGPCBasis_phi 2 3) X₀ u₀ 0
    planarCoupledDrift_contDiff_joint hcont planarCoupledDrift_dx_cont
    (planarCoupledDrift_dxx_cont u₀) planarCoupledDrift_du_cont
    (planarCoupledDrift_duu_cont u₀) (planarCoupledDrift_dxu_cont u₀)
    (M₀ := 2) (M₁ := 4) (M₂ := 8) (by norm_num) (by norm_num) (by norm_num)
    hb0_0 hb0_x0 (fun z ↦ planarCoupledDrift_b1_joint (B.stateEval θ₀ z)) (fun z i p ↦ by
      fin_cases i
      · exact planarCoupledDrift_b2_joint_zero (B.stateEval θ₀ z) p
      · exact planarCoupledDrift_b2_joint_one (B.stateEval θ₀ z) p)
  rcases hmain with ⟨h1, h2, h3, h4, h5⟩
  have hnormSq0 : B.normSq 0 = 1 := by rw [gaussianHermiteGPCBasis_normSq]; simp
  have hphi0 : ∀ z : Fin 2 → ℝ, B.phi 0 z = 1 := fun z ↦ by
    rw [gaussianHermiteGPCBasis_phi, val_zero_boundedMultiIndex, hermiteProdPoly_zero]
  have hint_const : ∀ (c : ℝ),
      (∫ _ : Fin 2 → ℝ, c ∂Measure.pi fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) /
        B.normSq 0 = c := fun c ↦ by
    rw [hnormSq0, div_one, integral_const]
    simp
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [GPCBasis.galerkinStateJac_def, gpcInner_def]
    have hint : ∀ z : Fin 2 → ℝ,
        partialX planarCoupledDrift (B.stateEval X₀ z) u₀ 0 (B.stateEval θ₀ z) 0 0 * B.phi 0 z *
          B.phi 0 z = 1 := fun z ↦ by
      have h0 : B.stateEval X₀ z = 0 := stateEval_zero_coeff z
      rw [hphi0, h0, partialX_planarCoupledDrift_zero]; simp
    simp_rw [hint]; exact hint_const 1
  · rw [GPCBasis.galerkinStateHess_def, gpcInner_def]
    have hint : ∀ z : Fin 2 → ℝ,
        partialXX planarCoupledDrift
            (B.stateEval (fun _ α ↦ if α = 0 then Real.pi / 4 else 0) z) u₀ 0
            (B.stateEval θ₀ z) 0 0 0 * B.phi 0 z * B.phi 0 z * B.phi 0 z = -1 := fun z ↦ by
      rw [hphi0, stateEval_const_zeroIdx, partialXX_planarCoupledDrift_zero]
      have hpi : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
      rw [hpi, Real.sin_pi_div_two]; norm_num
    simp_rw [hint]; exact hint_const (-1)
  · rw [GPCBasis.galerkinControlJac_def, gpcInner_def]
    have hint : ∀ z : Fin 2 → ℝ,
        partialU planarCoupledDrift (B.stateEval X₀ z) ![1, 1] 0 (B.stateEval θ₀ z) 0 0 *
          B.phi 0 z = Real.cos 2 := fun z ↦ by
      have h0 : B.stateEval X₀ z = 0 := stateEval_zero_coeff z
      rw [hphi0, h0, partialU_planarCoupledDrift_zero]; norm_num
    simp_rw [hint]; exact hint_const (Real.cos 2)
  · rw [GPCBasis.galerkinControlHess_def, gpcInner_def]
    have hint : ∀ z : Fin 2 → ℝ,
        partialUU planarCoupledDrift (B.stateEval X₀ z) ![Real.pi / 4, Real.pi / 4] 0
          (B.stateEval θ₀ z) 0 0 1 * B.phi 0 z = -1 := fun z ↦ by
      have h0 : B.stateEval X₀ z = 0 := stateEval_zero_coeff z
      rw [hphi0, h0, partialUU_planarCoupledDrift_zero]
      have hpi : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, hpi, Real.sin_pi_div_two]
    simp_rw [hint]; exact hint_const (-1)
  · rw [GPCBasis.galerkinMixedHess_def, gpcInner_def]
    have hint : ∀ z : Fin 2 → ℝ,
        partialXU planarCoupledDrift
            (B.stateEval (fun _ α ↦ if α = 0 then Real.pi / 2 else 0) z)
            ![Real.pi / 2, 0] 0 (B.stateEval θ₀ z) 1 0 0 * B.phi 0 z * B.phi 0 z = 1 := fun z ↦ by
      rw [hphi0, stateEval_const_zeroIdx, partialXU_planarCoupledDrift_one]
      norm_num [Real.sin_pi_div_two]
    simp_rw [hint]; exact hint_const 1

end GaussianHermiteSensitivities

end Papers.arxiv_2409_04468
