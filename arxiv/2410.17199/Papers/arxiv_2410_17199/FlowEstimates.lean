module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching,
   "On the control of recurrent neural networks using constant inputs", arXiv:2410.17199 (v2),
   https://arxiv.org/abs/2410.17199, DOI: https://doi.org/10.1109/TAC.2025.3615934. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17199.Defs
public import TauCeti.Dynamics.Flow.Variational
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.Matrix.DissipativeExponential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Drift Regularity, Variational Equations, and Flow Estimates

This file establishes the first- and second-order Fréchet regularity of the Hopfield RNN drift
`N(x) = -D x + W f(x)`, the `C²` joint and `C³` temporal regularity of its autonomous and
controlled flows, the first-order variational equations and inverse differential identities
`[Dφ_t(x)]⁻¹ = Dψ_t(φ_t(x))`, the dissipative matrix/Jacobian exponential estimates, and the
exponential contraction and time-reparameterized gradient bounds for the autonomous flow. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_17199.HopfieldNetwork.actDerivDiag`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.driftDeriv`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.firingRateSecondDeriv`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.driftSecondDeriv`: first and second Fréchet
  derivatives `Df`, `DN`, `D²f`, and `D²N`.
* `Papers.arxiv_2410_17199.HopfieldNetwork.contDiff_drift`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.hasFDerivAt_drift`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_fderiv_drift_le`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.hasFDerivAt_fderiv_drift`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_fderiv_fderiv_drift_le`: `C²` regularity and
  uniform Jacobian bounds `‖DN(x)‖ ≤ Λ` and `‖D²N(x)‖ ≤ Λ₁`.
* `Papers.arxiv_2410_17199.HopfieldNetwork.contDiff_flow_uncurry`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.contDiff_stateSol`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.fderiv_invFlow_comp_fderiv_flow`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.hasDerivAt_fderiv_flow`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.hasDerivAt_fderiv_invFlow`: flow regularity,
  variational equations, and inverse differential identities.
* `Papers.arxiv_2410_17199.HopfieldNetwork.logNorm_fderiv_drift_le`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_exp_smul_fderiv_drift_invFlow_le`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_exp_smul_fderiv_drift_flow_le`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_exp_smul_systemMatrix_le_one`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_exp_smul_systemMatrix_lt_one`:
  logarithmic-norm and dissipativity estimates for `DN` and `A = -D + W`.
* `Papers.arxiv_2410_17199.HopfieldNetwork.norm_fderiv_flow_le_exp_neg_dissipativityGap`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.exp_dissipativityGap_mul_le_norm_fderiv_invFlow`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_fderiv_flow_comp_le`: exponential bounds on
  `Dφ_t`, `Dψ_t`, and `Dφ_{γ(t)}`.

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v2`):
  * Section 2 (L221–234, L246, L271): flow regularity, inverse differential identity
    `\label{inverse of the differential of the flow}`, and `C³` solution regularity.
  * Appendix A, `\label{lem:properties on N}` (L965–988): `DN`, `D²N`, and bounds `Λ`, `Λ₁`.
  * Appendix A, `\label{lem:general estimates flows}` Part 1 (L1016–1021):
    `norm_fderiv_flow_comp_le`.
  * Appendix A, `\label{lem:differential-Phi enhance}` (L1073–1082):
    `norm_fderiv_flow_le_exp_neg_dissipativityGap` and
    `exp_dissipativityGap_mul_le_norm_fderiv_invFlow`.
  * Appendix C, `\label{lem:key}` (L1132–1140) and `\label{lem:dissipativity of A}`
    (L1158–1167): Jacobian exponential bounds and dissipativity of `A`.

## Formalization Notes

None for the results in this file.
-/

open Filter Set Topology
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace NNReal

public section

namespace Papers.arxiv_2410_17199

section DriftProperties

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Diagonal Jacobian matrix `Df(x) = diag(f₁'(x₁), …, f_d'(x_d))`. -/
noncomputable def HopfieldNetwork.actDerivDiag
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ deriv (net.act i) (x i)

theorem HopfieldNetwork.actDerivDiag_def (x : EuclideanSpace ℝ (Fin d)) :
    net.actDerivDiag x = Matrix.diagonal fun i ↦ deriv (net.act i) (x i) := by rfl

@[simp]
theorem HopfieldNetwork.actDerivDiag_apply (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    net.actDerivDiag x i j = if i = j then deriv (net.act i) (x i) else 0 := by
  simp [HopfieldNetwork.actDerivDiag_def, Matrix.diagonal_apply]

theorem HopfieldNetwork.norm_actDerivDiag_le (x : EuclideanSpace ℝ (Fin d)) :
    ‖net.actDerivDiag x‖ ≤ 1 := by
  rw [HopfieldNetwork.actDerivDiag_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  simpa [Real.norm_eq_abs] using net.actDerivBound i (x i)

/-- Fréchet derivative `DN(x) = -D + W Df(x)` of the drift vector field `N`. -/
noncomputable def HopfieldNetwork.driftDeriv (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  -(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix) +
    (Matrix.toEuclideanCLM (𝕜 := ℝ) net.W).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag x))

theorem HopfieldNetwork.driftDeriv_def (x : EuclideanSpace ℝ (Fin d)) :
    net.driftDeriv x = -(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix) +
      (Matrix.toEuclideanCLM (𝕜 := ℝ) net.W).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag x)) := by rfl

@[simp]
theorem HopfieldNetwork.driftDeriv_apply (x v : EuclideanSpace ℝ (Fin d)) :
    net.driftDeriv x v = -(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix v) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) net.W
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag x) v) := by
  simp [HopfieldNetwork.driftDeriv_def]

theorem HopfieldNetwork.contDiff_firingRate : ContDiff ℝ 2 net.firingRate := by
  rw [show net.firingRate = fun x ↦ WithLp.toLp 2 fun i ↦ net.act i (x i) from
    funext net.firingRate_def]
  refine contDiff_piLp' 2 fun i ↦ ?_
  exact (net.actContDiff i).comp (contDiff_piLp_apply (p := 2) (i := i))

theorem HopfieldNetwork.contDiff_drift : ContDiff ℝ 2 net.drift := by
  rw [show net.drift = fun x ↦ -(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix x) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) net.W (net.firingRate x) from funext net.drift_def]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix).contDiff.neg.add
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) net.W).contDiff.comp net.contDiff_firingRate)

theorem HopfieldNetwork.contDiff_controlledDrift (u : EuclideanSpace ℝ (Fin k)) :
    ContDiff ℝ 2 (net.controlledDrift u) := by
  rw [show net.controlledDrift u = fun x ↦ net.drift x + inputOp net.B u from
    funext (net.controlledDrift_def u)]
  exact net.contDiff_drift.add contDiff_const

theorem HopfieldNetwork.hasFDerivAt_firingRate (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt net.firingRate (Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag x)) x := by
  have hcomp : ∀ i : Fin d,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ net.act i (y i))
        (deriv (net.act i) (x i) • PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i) x := fun i ↦ by
    have hact : HasDerivAt (net.act i) (deriv (net.act i) (x i)) (x i) :=
      ((net.actContDiff i).differentiable (by norm_num) (x i)).hasDerivAt
    exact hact.comp_hasFDerivAt (𝕜 := ℝ) x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i)
  have hpi := (PiLp.hasFDerivAt_toLp (p := 2) fun i ↦ net.act i (x i)).comp x
    (hasFDerivAt_pi.mpr hcomp)
  refine (hpi.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    net.firingRate_def y)).congr_fderiv ?_
  ext v i
  simp [Matrix.mulVec, dotProduct]

theorem HopfieldNetwork.hasFDerivAt_drift (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt net.drift (net.driftDeriv x) x := by
  have hd := (Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix).hasFDerivAt.neg.add
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) net.W).hasFDerivAt.comp x (net.hasFDerivAt_firingRate x))
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    net.drift_def y)).congr_fderiv (net.driftDeriv_def x).symm

theorem HopfieldNetwork.fderiv_drift (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ net.drift x = net.driftDeriv x :=
  (net.hasFDerivAt_drift x).fderiv

theorem HopfieldNetwork.differentiable_drift : Differentiable ℝ net.drift :=
  fun x ↦ (net.hasFDerivAt_drift x).differentiableAt

theorem HopfieldNetwork.continuous_fderiv_drift :
    Continuous fun x ↦ fderiv ℝ net.drift x :=
  net.contDiff_drift.continuous_fderiv (by norm_num)

theorem HopfieldNetwork.norm_driftDeriv_le [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖net.driftDeriv x‖ ≤ net.driftLipschitzConst := by
  rw [HopfieldNetwork.driftDeriv_def, HopfieldNetwork.driftLipschitzConst_def]
  calc
    ‖-(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix) +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) net.W).comp
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag x))‖
      ≤ ‖-(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix)‖ +
          ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) net.W).comp
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag x))‖ := norm_add_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W‖ *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag x)‖ := by
        rw [norm_neg]
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖net.decayMatrix‖ + ‖net.W‖ * ‖net.actDerivDiag x‖ := by
        simp only [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ net.lambdaMaxD + ‖net.W‖ * 1 := by
        rw [net.norm_decayMatrix]
        gcongr
        exact net.norm_actDerivDiag_le x
    _ = net.lambdaMaxD + ‖net.W‖ := by ring

theorem HopfieldNetwork.norm_fderiv_drift_le [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ net.drift x‖ ≤ net.driftLipschitzConst := by
  rw [net.fderiv_drift x]
  exact net.norm_driftDeriv_le x

private lemma sum_sq_mul_sq_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∑ i : ι, (a i) ^ 2 * (b i) ^ 2 ≤ (∑ i : ι, (a i) ^ 2) * (∑ j : ι, (b j) ^ 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i)

theorem HopfieldNetwork.norm_actSecondDeriv_toLp_le (x y z : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (fun i : Fin d ↦ iteratedDeriv 2 (net.act i) (x i) * y i * z i)‖ ≤
      (Finset.univ.sup fun i : Fin d ↦ ‖iteratedDeriv 2 (net.act i) (x i)‖₊ : ℝ≥0) *
        ‖y‖ * ‖z‖ := by
  let M : ℝ := (Finset.univ.sup fun i : Fin d ↦ ‖iteratedDeriv 2 (net.act i) (x i)‖₊ : ℝ≥0)
  have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hM_nn (norm_nonneg y))
    (norm_nonneg z))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq y,
    EuclideanSpace.norm_sq_eq z]
  have hcoord : ∀ i : Fin d,
      ‖iteratedDeriv 2 (net.act i) (x i) * y i * z i‖ ^ 2 ≤
        M ^ 2 * (‖y i‖ ^ 2 * ‖z i‖ ^ 2) := fun i ↦ by
    have hi : ‖iteratedDeriv 2 (net.act i) (x i)‖ ≤ M := by
      exact_mod_cast (Finset.le_sup (f := fun j : Fin d ↦
        ‖iteratedDeriv 2 (net.act j) (x j)‖₊) (Finset.mem_univ i))
    have hsq : ‖iteratedDeriv 2 (net.act i) (x i)‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hi 2
    rw [Real.norm_eq_abs, sq_abs] at hsq
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    have hle := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg (y i)) (sq_nonneg (z i)))
    nlinarith
  calc
    ∑ i : Fin d, ‖(WithLp.toLp 2 fun j : Fin d ↦
          iteratedDeriv 2 (net.act j) (x j) * y j * z j) i‖ ^ 2
      ≤ ∑ i : Fin d, M ^ 2 * (‖y i‖ ^ 2 * ‖z i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = M ^ 2 * ∑ i : Fin d, ‖y i‖ ^ 2 * ‖z i‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ M ^ 2 * ((∑ i : Fin d, ‖y i‖ ^ 2) * ∑ j : Fin d, ‖z j‖ ^ 2) := by
        gcongr
        exact sum_sq_mul_sq_le _ _
    _ = M ^ 2 * (∑ i : Fin d, ‖y i‖ ^ 2) * ∑ i : Fin d, ‖z i‖ ^ 2 := by ring

/-- Second Fréchet derivative `D²f(x)` as a continuous bilinear map. -/
noncomputable def HopfieldNetwork.firingRateSecondDeriv (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun y z ↦ WithLp.toLp 2 fun i ↦ iteratedDeriv 2 (net.act i) (x i) * y i * z i)
      (fun y₁ y₂ z ↦ by
        ext i
        simp [add_mul, mul_add])
      (fun c y z ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring)
      (fun y z₁ z₂ ↦ by
        ext i
        simp [mul_add])
      (fun c y z ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring))
    (Finset.univ.sup fun i : Fin d ↦ ‖iteratedDeriv 2 (net.act i) (x i)‖₊ : ℝ≥0)
    (net.norm_actSecondDeriv_toLp_le x)

theorem HopfieldNetwork.firingRateSecondDeriv_def (x y z : EuclideanSpace ℝ (Fin d)) :
    net.firingRateSecondDeriv x y z =
      WithLp.toLp 2 fun i ↦ iteratedDeriv 2 (net.act i) (x i) * y i * z i := by
  rfl

@[simp]
theorem HopfieldNetwork.firingRateSecondDeriv_apply (x y z : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    net.firingRateSecondDeriv x y z i = iteratedDeriv 2 (net.act i) (x i) * y i * z i := by
  rfl

theorem HopfieldNetwork.norm_firingRateSecondDeriv_apply_le [NeZero d]
    (x y z : EuclideanSpace ℝ (Fin d)) :
    ‖net.firingRateSecondDeriv x y z‖ ≤ net.actSecondDerivNorm * ‖y‖ * ‖z‖ := by
  have hnn : 0 ≤ net.actSecondDerivNorm := net.actSecondDerivNorm_nonneg
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hnn (norm_nonneg y))
    (norm_nonneg z))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq y,
    EuclideanSpace.norm_sq_eq z]
  have hcoord : ∀ i : Fin d,
      ‖net.firingRateSecondDeriv x y z i‖ ^ 2 ≤
        net.actSecondDerivNorm ^ 2 * (‖y i‖ ^ 2 * ‖z i‖ ^ 2) := fun i ↦ by
    have hsq : |iteratedDeriv 2 (net.act i) (x i)| ^ 2 ≤ net.actSecondDerivNorm ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (net.abs_iteratedDeriv_two_le i (x i)) 2
    rw [sq_abs] at hsq
    simp only [HopfieldNetwork.firingRateSecondDeriv_apply, Real.norm_eq_abs, sq_abs,
      mul_pow]
    have hle := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg (y i)) (sq_nonneg (z i)))
    nlinarith
  calc
    ∑ i : Fin d, ‖net.firingRateSecondDeriv x y z i‖ ^ 2
      ≤ ∑ i : Fin d, net.actSecondDerivNorm ^ 2 * (‖y i‖ ^ 2 * ‖z i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = net.actSecondDerivNorm ^ 2 * ∑ i : Fin d, ‖y i‖ ^ 2 * ‖z i‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ net.actSecondDerivNorm ^ 2 * ((∑ i : Fin d, ‖y i‖ ^ 2) * ∑ j : Fin d, ‖z j‖ ^ 2) := by
        gcongr
        exact sum_sq_mul_sq_le _ _
    _ = net.actSecondDerivNorm ^ 2 * (∑ i : Fin d, ‖y i‖ ^ 2) * ∑ i : Fin d, ‖z i‖ ^ 2 := by
        ring

theorem HopfieldNetwork.norm_firingRateSecondDeriv_le [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖net.firingRateSecondDeriv x‖ ≤ net.actSecondDerivNorm :=
  ContinuousLinearMap.opNorm_le_bound₂ _ net.actSecondDerivNorm_nonneg
    (net.norm_firingRateSecondDeriv_apply_le x)

/-- Second Fréchet derivative `D²N(x) = W D²f(x)` of the drift vector field `N`. -/
noncomputable def HopfieldNetwork.driftSecondDeriv (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (Matrix.toEuclideanCLM (𝕜 := ℝ) net.W)).comp
    (net.firingRateSecondDeriv x)

theorem HopfieldNetwork.driftSecondDeriv_def (x : EuclideanSpace ℝ (Fin d)) :
    net.driftSecondDeriv x =
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) (Matrix.toEuclideanCLM (𝕜 := ℝ) net.W)).comp
        (net.firingRateSecondDeriv x) := by rfl

@[simp]
theorem HopfieldNetwork.driftSecondDeriv_apply (x y : EuclideanSpace ℝ (Fin d)) :
    net.driftSecondDeriv x y =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) net.W).comp (net.firingRateSecondDeriv x y) := by
  simp [HopfieldNetwork.driftSecondDeriv_def]

theorem HopfieldNetwork.driftSecondDeriv_apply_apply (x y z : EuclideanSpace ℝ (Fin d)) :
    net.driftSecondDeriv x y z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) net.W (net.firingRateSecondDeriv x y z) := by
  simp

private noncomputable def diagToEuclideanCLM (d : ℕ) :
    (Fin d → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal v)
      map_add' := fun u v ↦ by
        have h : Matrix.diagonal (u + v) = Matrix.diagonal u + Matrix.diagonal v := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
        rw [h, map_add]
      map_smul' := fun c u ↦ by
        have h : Matrix.diagonal (c • u) = c • Matrix.diagonal u := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
        rw [h, map_smul]
        rfl }
    1 fun v ↦ by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal v)‖ ≤ 1 * ‖v‖
      rw [one_mul, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]

theorem HopfieldNetwork.hasFDerivAt_driftDeriv (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt net.driftDeriv (net.driftSecondDeriv x) x := by
  have hcomp : ∀ i : Fin d,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ deriv (net.act i) (z i))
        (iteratedDeriv 2 (net.act i) (x i) • PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i) x := fun i ↦ by
    have hderiv : HasDerivAt (deriv (net.act i)) (iteratedDeriv 2 (net.act i) (x i)) (x i) := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
      exact ((net.actContDiff i).differentiable_deriv_two (x i)).hasDerivAt
    exact hderiv.comp_hasFDerivAt (𝕜 := ℝ) x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i)
  have hdiag :
      HasFDerivAt (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag z))
        ((diagToEuclideanCLM d).comp (ContinuousLinearMap.pi fun i ↦
          iteratedDeriv 2 (net.act i) (x i) • PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i)) x := by
    have h0 := (diagToEuclideanCLM d).hasFDerivAt.comp x (hasFDerivAt_pi.mpr hcomp)
    exact h0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [diagToEuclideanCLM, HopfieldNetwork.actDerivDiag_def])
  have hW :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (Matrix.toEuclideanCLM (𝕜 := ℝ) net.W)).hasFDerivAt.comp x hdiag
  have hfull := (hasFDerivAt_const (-(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix)) x).add hW
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    net.driftDeriv_def z)).congr_fderiv ?_
  rw [zero_add]
  refine ContinuousLinearMap.ext fun y ↦ ContinuousLinearMap.ext fun z ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    HopfieldNetwork.driftSecondDeriv_apply_apply]
  congr 1
  ext j
  simp only [diagToEuclideanCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.coe_pi', smul_apply, PiLp.proj_apply, smul_eq_mul,
    Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal,
    HopfieldNetwork.firingRateSecondDeriv_apply]

theorem HopfieldNetwork.hasFDerivAt_fderiv_drift (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z ↦ fderiv ℝ net.drift z) (net.driftSecondDeriv x) x := by
  have hfun : (fun z ↦ fderiv ℝ net.drift z) = net.driftDeriv := funext net.fderiv_drift
  rw [hfun]
  exact net.hasFDerivAt_driftDeriv x

theorem HopfieldNetwork.fderiv_fderiv_drift (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ fderiv ℝ net.drift z) x = net.driftSecondDeriv x :=
  (net.hasFDerivAt_fderiv_drift x).fderiv

theorem HopfieldNetwork.differentiable_fderiv_drift :
    Differentiable ℝ fun z ↦ fderiv ℝ net.drift z :=
  fun x ↦ (net.hasFDerivAt_fderiv_drift x).differentiableAt

theorem HopfieldNetwork.norm_driftSecondDeriv_le [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖net.driftSecondDeriv x‖ ≤ net.secondDerivBound := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ net.secondDerivBound_nonneg fun y z ↦ ?_
  rw [net.driftSecondDeriv_apply_apply, HopfieldNetwork.secondDerivBound_def]
  calc
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W (net.firingRateSecondDeriv x y z)‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W‖ * ‖net.firingRateSecondDeriv x y z‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖net.W‖ * (net.actSecondDerivNorm * ‖y‖ * ‖z‖) := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        gcongr
        exact net.norm_firingRateSecondDeriv_apply_le x y z
    _ = ‖net.W‖ * net.actSecondDerivNorm * ‖y‖ * ‖z‖ := by ring

theorem HopfieldNetwork.norm_fderiv_fderiv_drift_le [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun z ↦ fderiv ℝ net.drift z) x‖ ≤ net.secondDerivBound := by
  rw [net.fderiv_fderiv_drift x]
  exact net.norm_driftSecondDeriv_le x

end DriftProperties

section FlowRegularityAndVariational

variable {d k : ℕ} (net : HopfieldNetwork d k)

theorem HopfieldNetwork.contDiff_flow_uncurry :
    ContDiff ℝ 2 (Function.uncurry net.flow) := by
  rw [HopfieldNetwork.flow_def]
  have h2 : ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) net.drift := by
    convert net.contDiff_drift
    norm_num
  convert TauCeti.contDiff_flowOfLipschitz 1 net.drift net.lipschitzWith_drift_base h2
  norm_num

theorem HopfieldNetwork.contDiff_invFlow_uncurry :
    ContDiff ℝ 2 (Function.uncurry net.invFlow) := by
  have hfun : Function.uncurry net.invFlow =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Function.uncurry net.flow (-p.1, p.2) :=
    funext fun ⟨t, x⟩ ↦ net.invFlow_def t x
  rw [hfun]
  exact net.contDiff_flow_uncurry.comp (contDiff_fst.neg.prodMk contDiff_snd)

theorem HopfieldNetwork.contDiff_flow (t : ℝ) : ContDiff ℝ 2 (net.flow t) := by
  rw [HopfieldNetwork.flow_def]
  have h2 : ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) net.drift := by
    convert net.contDiff_drift
    norm_num
  convert TauCeti.contDiff_flowOfLipschitz_apply 1 net.drift net.lipschitzWith_drift_base h2 t
  norm_num

theorem HopfieldNetwork.contDiff_invFlow (t : ℝ) : ContDiff ℝ 2 (net.invFlow t) := by
  have hfun : net.invFlow t = net.flow (-t) := funext fun x ↦ net.invFlow_def t x
  rw [hfun]
  exact net.contDiff_flow (-t)

theorem HopfieldNetwork.contDiff_stateSol (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 3 fun t ↦ net.stateSol u t x₀ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ net.stateSol u t x₀
  have hderiv_γ : ∀ t : ℝ, HasDerivAt γ (net.controlledDrift u (γ t)) t := fun t ↦ by
    simpa only [γ, HopfieldNetwork.controlledDrift_def] using net.hasDerivAt_stateSol u x₀ t
  have hdiff : Differentiable ℝ γ := fun t ↦ (hderiv_γ t).differentiableAt
  have hderiv_eq : deriv γ = fun t ↦ net.controlledDrift u (γ t) :=
    funext fun t ↦ (hderiv_γ t).deriv
  have h0 : ContDiff ℝ 0 γ := contDiff_zero.mpr hdiff.continuous
  have h1 : ContDiff ℝ 1 γ := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩
    rw [hderiv_eq]
    exact ((net.contDiff_controlledDrift u).of_le (by norm_num)).comp h0
  have h2 : ContDiff ℝ 2 γ := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩
    rw [hderiv_eq]
    exact ((net.contDiff_controlledDrift u).of_le (by norm_num)).comp h1
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩
  rw [hderiv_eq]
  exact (net.contDiff_controlledDrift u).comp h2

theorem HopfieldNetwork.contDiff_flow_time (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 3 fun t ↦ net.flow t x₀ := by
  have hfun : (fun t ↦ net.flow t x₀) = fun t ↦ net.stateSol 0 t x₀ :=
    funext fun t ↦ (net.stateSol_zero_control t x₀).symm
  rw [hfun]
  exact net.contDiff_stateSol 0 x₀

theorem HopfieldNetwork.contDiff_invFlow_time (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 3 fun t ↦ net.invFlow t x₀ := by
  have hfun : (fun t ↦ net.invFlow t x₀) = fun t ↦ net.flow (-t) x₀ :=
    funext fun t ↦ net.invFlow_def t x₀
  rw [hfun]
  exact (net.contDiff_flow_time x₀).comp contDiff_neg

theorem HopfieldNetwork.differentiable_flow (t : ℝ) : Differentiable ℝ (net.flow t) :=
  (net.contDiff_flow t).differentiable (by norm_num)

theorem HopfieldNetwork.differentiable_invFlow (t : ℝ) : Differentiable ℝ (net.invFlow t) :=
  (net.contDiff_invFlow t).differentiable (by norm_num)

theorem HopfieldNetwork.continuous_fderiv_flow (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun t ↦ fderiv ℝ (net.flow t) x := by
  rw [HopfieldNetwork.flow_def]
  exact TauCeti.continuous_fderiv_flowOfLipschitz net.lipschitzWith_drift_base
    (net.contDiff_drift.of_le (by norm_num)) x

theorem HopfieldNetwork.continuous_fderiv_invFlow (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun t ↦ fderiv ℝ (net.invFlow t) x := by
  have hfun : (fun t ↦ fderiv ℝ (net.invFlow t) x) = fun t ↦ fderiv ℝ (net.flow (-t)) x :=
    funext fun t ↦ by congr 1; exact funext fun y ↦ net.invFlow_def t y
  rw [hfun]
  exact (net.continuous_fderiv_flow x).comp continuous_neg

theorem HopfieldNetwork.continuous_fderiv_invFlow_flow (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun t ↦ fderiv ℝ (net.invFlow t) (net.flow t x) := by
  have hfun : (fun t ↦ fderiv ℝ (net.invFlow t) (net.flow t x)) =
      fun t ↦ fderiv ℝ (net.flow (-t)) (net.flow t x) :=
    funext fun t ↦ by congr 1; exact funext fun y ↦ net.invFlow_def t y
  rw [hfun, HopfieldNetwork.flow_def]
  exact TauCeti.continuous_fderiv_flowOfLipschitz_neg net.lipschitzWith_drift_base
    (net.contDiff_drift.of_le (by norm_num)) x

theorem HopfieldNetwork.fderiv_flow_zero (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (net.flow 0) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hfun : net.flow 0 = id := funext net.flow_zero
  rw [hfun, fderiv_id]

@[simp]
theorem HopfieldNetwork.fderiv_invFlow_zero (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (net.invFlow 0) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hfun : net.invFlow 0 = id := funext net.invFlow_zero
  rw [hfun, fderiv_id]

theorem HopfieldNetwork.fderiv_flow_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (net.flow (s + t)) x =
      (fderiv ℝ (net.flow s) (net.flow t x)).comp (fderiv ℝ (net.flow t) x) :=
  Flow.fderiv_add (net.differentiable_flow s _) (net.differentiable_flow t x)

@[simp]
theorem HopfieldNetwork.fderiv_invFlow_comp_fderiv_flow (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (net.invFlow t) (net.flow t x)).comp (fderiv ℝ (net.flow t) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hfun : net.invFlow t = net.flow (-t) := funext fun y ↦ net.invFlow_def t y
  rw [hfun]
  exact Flow.fderiv_neg_comp (net.differentiable_flow (-t) _) (net.differentiable_flow t x)

@[simp]
theorem HopfieldNetwork.fderiv_flow_comp_fderiv_invFlow (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (net.flow t) x).comp (fderiv ℝ (net.invFlow t) (net.flow t x)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hfun : net.invFlow t = net.flow (-t) := funext fun y ↦ net.invFlow_def t y
  rw [hfun]
  exact Flow.fderiv_comp_neg (net.differentiable_flow (-t) _) (net.differentiable_flow t x)

@[simp]
theorem HopfieldNetwork.fderiv_flow_comp_fderiv_invFlow_self (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (net.flow t) (net.invFlow t x)).comp (fderiv ℝ (net.invFlow t) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have h := net.fderiv_invFlow_comp_fderiv_flow (-t) x
  have hinv : net.invFlow (-t) = net.flow t := funext fun y ↦ by simp [net.invFlow_def]
  have hfl : net.flow (-t) = net.invFlow t := funext fun y ↦ (net.invFlow_def t y).symm
  rwa [hinv, hfl] at h

@[simp]
theorem HopfieldNetwork.fderiv_invFlow_comp_fderiv_flow_self (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (net.invFlow t) x).comp (fderiv ℝ (net.flow t) (net.invFlow t x)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have h := net.fderiv_flow_comp_fderiv_invFlow (-t) x
  have hinv : net.invFlow (-t) = net.flow t := funext fun y ↦ by simp [net.invFlow_def]
  have hfl : net.flow (-t) = net.invFlow t := funext fun y ↦ (net.invFlow_def t y).symm
  rwa [hinv, hfl] at h

theorem HopfieldNetwork.ringInverse_fderiv_flow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Ring.inverse (fderiv ℝ (net.flow t) x) = fderiv ℝ (net.invFlow t) (net.flow t x) := by
  have hfun : net.invFlow t = net.flow (-t) := funext fun y ↦ net.invFlow_def t y
  rw [hfun]
  exact Flow.ringInverse_fderiv (net.differentiable_flow t x)

theorem HopfieldNetwork.isInvertible_fderiv_flow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (net.flow t) x).IsInvertible :=
  Flow.isInvertible_fderiv net.flow (net.differentiable_flow (-t) _) (net.differentiable_flow t x)

theorem HopfieldNetwork.fderiv_flow_drift (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (net.flow t) x (net.drift x) = net.drift (net.flow t x) := by
  refine Flow.fderiv_apply_of_hasDerivAt ?_ ?_ (net.differentiable_flow t x)
  · simpa [net.flow_zero] using net.hasDerivAt_flow x 0
  · simpa [net.flow_zero] using net.hasDerivAt_flow (net.flow t x) 0

theorem HopfieldNetwork.fderiv_invFlow_drift (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (net.invFlow t) x (net.drift x) = net.drift (net.invFlow t x) := by
  have hfun : net.invFlow t = net.flow (-t) := funext fun y ↦ net.invFlow_def t y
  rw [hfun]
  exact net.fderiv_flow_drift (-t) x

theorem HopfieldNetwork.hasDerivAt_fderiv_flow (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (net.flow s) x)
      ((fderiv ℝ net.drift (net.flow t x)).comp (fderiv ℝ (net.flow t) x)) t := by
  rw [HopfieldNetwork.flow_def]
  exact TauCeti.hasDerivAt_fderiv_flowOfLipschitz net.lipschitzWith_drift_base
    (net.contDiff_drift.of_le (by norm_num)) x t

theorem HopfieldNetwork.hasDerivAt_fderiv_invFlow (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (net.invFlow s) x)
      (-((fderiv ℝ net.drift (net.invFlow t x)).comp (fderiv ℝ (net.invFlow t) x))) t := by
  have h := (net.hasDerivAt_fderiv_flow x (-t)).scomp t (hasDerivAt_neg t)
  have hfun : (fun s ↦ fderiv ℝ (net.flow (-s)) x) = fun s ↦ fderiv ℝ (net.invFlow s) x :=
    funext fun s ↦ by congr 1; exact funext fun y ↦ (net.invFlow_def s y).symm
  have hinv : net.flow (-t) = net.invFlow t := funext fun y ↦ (net.invFlow_def t y).symm
  rw [Function.comp_def, hfun] at h
  refine h.congr_deriv ?_
  rw [neg_one_smul, hinv]

theorem HopfieldNetwork.norm_fderiv_flow_le [NeZero d] (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (net.flow t) x‖ ≤ Real.exp (net.driftLipschitzConst * |t|) := by
  rw [HopfieldNetwork.flow_def]
  have h := TauCeti.norm_fderiv_flowOfLipschitz_le net.lipschitzWith_drift_base x t
  have hK : ((‖net.decayMatrix‖ + ‖net.W‖).toNNReal : ℝ) = net.driftLipschitzConst := by
    rw [Real.coe_toNNReal _ (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      net.norm_decayMatrix, HopfieldNetwork.driftLipschitzConst_def]
  rwa [hK] at h

theorem HopfieldNetwork.norm_fderiv_invFlow_le [NeZero d] (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (net.invFlow t) x‖ ≤ Real.exp (net.driftLipschitzConst * |t|) := by
  have hfun : net.invFlow t = net.flow (-t) := funext fun y ↦ net.invFlow_def t y
  rw [hfun]
  simpa only [abs_neg] using net.norm_fderiv_flow_le (-t) x

end FlowRegularityAndVariational

section DissipativityAndLogNorm

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma nontrivial_euclideanSpace_fin [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h
    simp at hv⟩⟩

theorem HopfieldNetwork.inner_fderiv_drift_le [NeZero d] (z v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, fderiv ℝ net.drift z v⟫_ℝ ≤ -net.dissipativityGap * ‖v‖ ^ 2 := by
  rw [net.fderiv_drift z, net.driftDeriv_apply, inner_add_right, inner_neg_right,
    HopfieldNetwork.dissipativityGap_def]
  have hD : net.lambdaMinD * ‖v‖ ^ 2 ≤
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix v⟫_ℝ := by
    have hinner : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix v⟫_ℝ =
        ∑ i : Fin d, net.decay i * ‖v i‖ ^ 2 := by
      rw [real_inner_comm, HopfieldNetwork.decayMatrix_def, Matrix.toEuclideanCLM_apply]
      have hre := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) net.decay v
      simp only [RCLike.re_to_real] at hre
      exact hre.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    rw [hinner, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (net.lambdaMinD_le i) (sq_nonneg _)
  have hW : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) net.W
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag z) v)⟫_ℝ ≤ ‖net.W‖ * ‖v‖ ^ 2 := by
    calc
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) net.W
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag z) v)⟫_ℝ
        ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag z) v)‖ :=
            real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W‖ *
              (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag z)‖ * ‖v‖)) := by
          gcongr
          exact (Matrix.toEuclideanCLM (𝕜 := ℝ) net.W).le_opNorm_of_le
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) (net.actDerivDiag z)).le_opNorm v)
      _ ≤ ‖v‖ * (‖net.W‖ * (1 * ‖v‖)) := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]
          gcongr
          exact net.norm_actDerivDiag_le z
      _ = ‖net.W‖ * ‖v‖ ^ 2 := by ring
  linarith

theorem HopfieldNetwork.logNorm_fderiv_drift_le [NeZero d] (z : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ net.drift z).logNorm ≤ -net.dissipativityGap := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  rw [ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
  refine csSup_le ⟨_, EuclideanSpace.single 0 1, by simp, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  simpa [hv1] using net.inner_fderiv_drift_le z v

theorem HopfieldNetwork.norm_exp_smul_fderiv_drift_le [NeZero d] {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖NormedSpace.exp (t • fderiv ℝ net.drift z)‖ ≤ Real.exp (-t * net.dissipativityGap) := by
  let A₀ := fderiv ℝ net.drift z
  have hprop : NormedSpace.exp (t • A₀) = ODE.l1LinearPropagator (fun _ ↦ A₀) t 0 := by
    simpa only [sub_zero] using (ODE.l1LinearPropagator_const A₀ t 0).symm
  rw [hprop]
  refine (ODE.norm_l1LinearPropagator_le_exp_logNorm ht MeasureTheory.aestronglyMeasurable_const
    (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))).trans
    (Real.exp_le_exp.mpr ?_)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  calc
    t * A₀.logNorm ≤ t * (-net.dissipativityGap) :=
      mul_le_mul_of_nonneg_left (net.logNorm_fderiv_drift_le z) ht
    _ = -t * net.dissipativityGap := by ring

theorem HopfieldNetwork.norm_exp_smul_fderiv_drift_invFlow_le [NeZero d] {t : ℝ} (ht : 0 ≤ t)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖NormedSpace.exp (t • fderiv ℝ net.drift (net.invFlow t y))‖ ≤
      Real.exp (-t * net.dissipativityGap) :=
  net.norm_exp_smul_fderiv_drift_le ht (net.invFlow t y)

theorem HopfieldNetwork.norm_exp_smul_fderiv_drift_flow_le [NeZero d] {t : ℝ} (ht : 0 ≤ t)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖NormedSpace.exp (t • fderiv ℝ net.drift (net.flow t y))‖ ≤
      Real.exp (-t * net.dissipativityGap) :=
  net.norm_exp_smul_fderiv_drift_le ht (net.flow t y)

theorem HopfieldNetwork.inner_systemMatrix_le [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix v⟫_ℝ ≤
      -net.dissipativityGap * ‖v‖ ^ 2 := by
  rw [HopfieldNetwork.systemMatrix_def, map_add, map_neg]
  simp only [add_apply, neg_apply, inner_add_right, inner_neg_right,
    HopfieldNetwork.dissipativityGap_def]
  have hD : net.lambdaMinD * ‖v‖ ^ 2 ≤
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix v⟫_ℝ := by
    have hinner : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix v⟫_ℝ =
        ∑ i : Fin d, net.decay i * ‖v i‖ ^ 2 := by
      rw [real_inner_comm, HopfieldNetwork.decayMatrix_def, Matrix.toEuclideanCLM_apply]
      have hre := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) net.decay v
      simp only [RCLike.re_to_real] at hre
      exact hre.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    rw [hinner, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (net.lambdaMinD_le i) (sq_nonneg _)
  have hW : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) net.W v⟫_ℝ ≤ ‖net.W‖ * ‖v‖ ^ 2 := by
    calc
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) net.W v⟫_ℝ
        ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W‖ * ‖v‖) := by
          gcongr
          exact (Matrix.toEuclideanCLM (𝕜 := ℝ) net.W).le_opNorm v
      _ = ‖net.W‖ * ‖v‖ ^ 2 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
          ring
  linarith

theorem HopfieldNetwork.logNorm_systemMatrix_le [NeZero d] :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix).logNorm ≤ -net.dissipativityGap := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  rw [ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
  refine csSup_le ⟨_, EuclideanSpace.single 0 1, by simp, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  simpa [hv1] using net.inner_systemMatrix_le v

theorem HopfieldNetwork.isDissipative_systemMatrix_of_norm_W_le [NeZero d]
    (hW : ‖net.W‖ ≤ net.lambdaMinD) :
    net.systemMatrix.IsDissipative := by
  rw [Matrix.isDissipative_def]
  intro v
  have hgap : 0 ≤ net.dissipativityGap := by
    rw [HopfieldNetwork.dissipativityGap_def]
    linarith
  exact (net.inner_systemMatrix_le v).trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hgap) (sq_nonneg _))

theorem HopfieldNetwork.norm_exp_smul_systemMatrix_le_one [NeZero d]
    (hW : ‖net.W‖ ≤ net.lambdaMinD) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • net.systemMatrix)‖ ≤ 1 :=
  Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp
    (net.isDissipative_systemMatrix_of_norm_W_le hW) t ht

theorem HopfieldNetwork.norm_exp_smul_systemMatrix_le [NeZero d] {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • net.systemMatrix)‖ ≤ Real.exp (-t * net.dissipativityGap) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, Matrix.toEuclideanCLM_exp_smul]
  let A₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix
  have hprop : NormedSpace.exp (t • A₀) = ODE.l1LinearPropagator (fun _ ↦ A₀) t 0 := by
    simpa only [sub_zero] using (ODE.l1LinearPropagator_const A₀ t 0).symm
  rw [hprop]
  refine (ODE.norm_l1LinearPropagator_le_exp_logNorm ht MeasureTheory.aestronglyMeasurable_const
    (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))).trans
    (Real.exp_le_exp.mpr ?_)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  calc
    t * A₀.logNorm ≤ t * (-net.dissipativityGap) :=
      mul_le_mul_of_nonneg_left net.logNorm_systemMatrix_le ht
    _ = -t * net.dissipativityGap := by ring

theorem HopfieldNetwork.norm_exp_smul_systemMatrix_lt_one [NeZero d]
    (hW : ‖net.W‖ < net.lambdaMinD) {t : ℝ} (ht : 0 < t) :
    ‖NormedSpace.exp (t • net.systemMatrix)‖ < 1 := by
  refine (net.norm_exp_smul_systemMatrix_le ht.le).trans_lt ?_
  rw [Real.exp_lt_one_iff]
  have hgap : 0 < net.dissipativityGap := by
    rw [HopfieldNetwork.dissipativityGap_def]
    linarith
  nlinarith

end DissipativityAndLogNorm

section FlowDerivativeEstimates

variable {d k : ℕ} (net : HopfieldNetwork d k)

theorem HopfieldNetwork.fderiv_flow_eq_l1LinearPropagator (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    fderiv ℝ (net.flow t) x =
      ODE.l1LinearPropagator (fun s ↦ fderiv ℝ net.drift (net.flow s x)) t 0 := by
  let A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun s ↦ fderiv ℝ net.drift (net.flow s x)
  have hA_cont : Continuous A :=
    net.continuous_fderiv_drift.comp (net.flow.continuous continuous_id continuous_const)
  refine ContinuousLinearMap.ext fun w ↦ ?_
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ fderiv ℝ (net.flow s) x w
  have hz_cont : Continuous z := (net.continuous_fderiv_flow x).clm_apply continuous_const
  have hz_deriv : ∀ τ : ℝ, HasDerivAt z (A τ (z τ)) τ := fun τ ↦
    ((net.hasDerivAt_fderiv_flow x τ).clm_apply (hasDerivAt_const τ w)).congr_deriv
      (by simp [A, z])
  have hz_int : ∀ r ∈ uIcc (0 : ℝ) t, z r = z 0 + ∫ τ in (0 : ℝ)..r, A τ (z τ) := fun r _ ↦ by
    have hint : IntervalIntegrable (fun τ ↦ A τ (z τ)) MeasureTheory.volume 0 r :=
      ((hA_cont.clm_apply hz_cont).continuousOn).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hz_deriv τ) hint
    rw [hftc]
    abel
  have heq := ODE.eq_l1LinearPropagator_apply hA_cont.aestronglyMeasurable
    (hA_cont.norm.continuousOn.integrableOn_uIcc) hz_cont.continuousOn hz_int
  simpa [z, net.fderiv_flow_zero] using heq

theorem HopfieldNetwork.norm_fderiv_flow_le_exp_neg_dissipativityGap [NeZero d] {t : ℝ}
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (net.flow t) x‖ ≤ Real.exp (-net.dissipativityGap * t) := by
  let A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun s ↦ fderiv ℝ net.drift (net.flow s x)
  have hA_cont : Continuous A :=
    net.continuous_fderiv_drift.comp (net.flow.continuous continuous_id continuous_const)
  rw [net.fderiv_flow_eq_l1LinearPropagator x t]
  refine (ODE.norm_l1LinearPropagator_le_exp_logNorm ht hA_cont.aestronglyMeasurable
    (hA_cont.norm.continuousOn.integrableOn_Icc)).trans (Real.exp_le_exp.mpr ?_)
  have hlog_int : IntervalIntegrable (fun τ ↦ (A τ).logNorm) MeasureTheory.volume 0 t :=
    (ContinuousLinearMap.continuous_logNorm.comp hA_cont).intervalIntegrable 0 t
  have hmono := intervalIntegral.integral_mono_on ht hlog_int intervalIntegrable_const
    fun τ _ ↦ net.logNorm_fderiv_drift_le (net.flow τ x)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono

theorem HopfieldNetwork.exp_dissipativityGap_mul_le_norm_fderiv_invFlow [NeZero d] {t : ℝ}
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (net.dissipativityGap * t) ≤ ‖fderiv ℝ (net.invFlow t) x‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  have hid : (1 : ℝ) ≤ Real.exp (-net.dissipativityGap * t) * ‖fderiv ℝ (net.invFlow t) x‖ := by
    calc
      (1 : ℝ) = ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ := by simp
      _ = ‖(fderiv ℝ (net.flow t) (net.invFlow t x)).comp (fderiv ℝ (net.invFlow t) x)‖ := by
          rw [net.fderiv_flow_comp_fderiv_invFlow_self t x]
      _ ≤ ‖fderiv ℝ (net.flow t) (net.invFlow t x)‖ * ‖fderiv ℝ (net.invFlow t) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Real.exp (-net.dissipativityGap * t) * ‖fderiv ℝ (net.invFlow t) x‖ := by
          gcongr
          exact net.norm_fderiv_flow_le_exp_neg_dissipativityGap ht (net.invFlow t x)
  have hmul := mul_le_mul_of_nonneg_left hid (Real.exp_pos (net.dissipativityGap * t)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add,
    show net.dissipativityGap * t + -net.dissipativityGap * t = 0 by ring,
    Real.exp_zero, one_mul] at hmul
  exact hmul

theorem HopfieldNetwork.norm_fderiv_flow_comp_le [NeZero d] {γ γ' : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hγ0 : 0 ≤ γ 0) (hγ_cont : ContinuousOn γ (Icc 0 t))
    (hγ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt γ (γ' s) s)
    (hγ'_cont : ContinuousOn γ' (Icc 0 t)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (net.flow (γ t)) y‖ ≤
      Real.exp (-γ 0 * net.dissipativityGap) *
        Real.exp (net.driftLipschitzConst * ∫ s in (0 : ℝ)..t, |γ' s|) := by
  have hsplit : γ t = (γ t - γ 0) + γ 0 := by ring
  have hcomp : fderiv ℝ (net.flow (γ t)) y =
      (fderiv ℝ (net.flow (γ t - γ 0)) (net.flow (γ 0) y)).comp
        (fderiv ℝ (net.flow (γ 0)) y) := by
    conv_lhs => rw [hsplit, net.fderiv_flow_add (γ t - γ 0) (γ 0) y]
  have h1 : ‖fderiv ℝ (net.flow (γ 0)) y‖ ≤ Real.exp (-γ 0 * net.dissipativityGap) := by
    simpa [mul_comm] using net.norm_fderiv_flow_le_exp_neg_dissipativityGap hγ0 y
  have hint : IntervalIntegrable γ' MeasureTheory.volume 0 t :=
    hγ'_cont.intervalIntegrable_of_Icc ht
  have hftc : ∫ s in (0 : ℝ)..t, γ' s = γ t - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hγ_cont hγ_deriv hint
  have hvar : |γ t - γ 0| ≤ ∫ s in (0 : ℝ)..t, |γ' s| := by
    rw [← hftc]
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := γ') ht
  have h2 : ‖fderiv ℝ (net.flow (γ t - γ 0)) (net.flow (γ 0) y)‖ ≤
      Real.exp (net.driftLipschitzConst * ∫ s in (0 : ℝ)..t, |γ' s|) :=
    (net.norm_fderiv_flow_le (γ t - γ 0) (net.flow (γ 0) y)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar net.driftLipschitzConst_pos.le))
  calc
    ‖fderiv ℝ (net.flow (γ t)) y‖
      = ‖(fderiv ℝ (net.flow (γ t - γ 0)) (net.flow (γ 0) y)).comp
          (fderiv ℝ (net.flow (γ 0)) y)‖ := by rw [hcomp]
    _ ≤ ‖fderiv ℝ (net.flow (γ t - γ 0)) (net.flow (γ 0) y)‖ *
          ‖fderiv ℝ (net.flow (γ 0)) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ Real.exp (net.driftLipschitzConst * ∫ s in (0 : ℝ)..t, |γ' s|) *
          Real.exp (-γ 0 * net.dissipativityGap) := by gcongr
    _ = Real.exp (-γ 0 * net.dissipativityGap) *
          Real.exp (net.driftLipschitzConst * ∫ s in (0 : ℝ)..t, |γ' s|) := mul_comm _ _

theorem HopfieldNetwork.norm_fderiv_flow_comp_le_of_contDiffOn [NeZero d] {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ici 0)) (hγ0 : 0 ≤ γ 0) {t : ℝ} (ht : 0 ≤ t)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (net.flow (γ t)) y‖ ≤
      Real.exp (-γ 0 * net.dissipativityGap) *
        Real.exp (net.driftLipschitzConst * ∫ s in (0 : ℝ)..t, |derivWithin γ (Ici 0) s|) := by
  have hsub : Icc 0 t ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hpair := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici (0 : ℝ))).mp hγ
  refine net.norm_fderiv_flow_comp_le ht hγ0 (hpair.1.continuousOn.mono hsub) (fun s hs ↦ ?_)
    (hpair.2.mono hsub) y
  exact (hpair.1 s (hsub (Ioo_subset_Icc_self hs))).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds hs.1)

end FlowDerivativeEstimates

end Papers.arxiv_2410_17199
