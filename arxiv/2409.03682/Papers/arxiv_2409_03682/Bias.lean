module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Martin Jaggi, "A New
   First-Order Meta-Learning Algorithm with Convergence Guarantees", arXiv:2409.03682 (v1),
   https://arxiv.org/abs/2409.03682. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_03682.MetaGradient
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.Gradient

/-!
# Forward and Symmetric Meta-Gradient Estimator Bias and Inexact Solver Error

This module establishes the finite-difference bias bounds, Hessian interpolation inequalities,
higher-order solution-path derivative bounds, inexact inner-solver error propagation, and optimal
perturbation-scale rates for First-Order Bi-Level MAML (FO-B-MAML) on a complete real Hilbert
space `H` under standard Lean axioms:

1. First- and second-order Taylor remainder bounds for gradients on real Hilbert spaces.
2. Forward estimator gradient-difference identity, proximal contraction bias inequality, explicit
   `μ`-strongly convex bias bound, and fixed-parameter `O(lam * ν)` asymptotics.
3. Landau–Kolmogorov Hessian interpolation `‖fderiv ℝ (gradient f) x‖ ^ 2 ≤ 2 * L₀ * L₂`,
   second-derivative formula and bound on `ν ↦ perturbedSol f fHat lam ν θ`, `C^3` symmetric
   difference bound, even perturbation sum bound, explicit and Landau–Kolmogorov-refined symmetric
   bias bounds, and `O(lam * ν ^ 2)` asymptotics.
4. Deterministic and stochastic inexact inner-solver error propagation (with Bochner
   integrability) and total bias bounds at optimal scales `ν ~ δ ^ (1 / 2)` and
   `ν ~ δ ^ (1 / 3)`.

## Main declarations

* `Papers.arxiv_2409_03682.norm_gradient_sub_fderiv_le`,
  `Papers.arxiv_2409_03682.TrainHigherRegularity.norm_gradient_taylor_two_le`.
* `Papers.arxiv_2409_03682.forwardApprox_eq_grad_add_diff`,
  `Papers.arxiv_2409_03682.forwardApprox_bias_contraction_le`,
  `Papers.arxiv_2409_03682.forwardApprox_bias_le_of_two_mul_le`,
  `Papers.arxiv_2409_03682.forwardApprox_bias_le`,
  `Papers.arxiv_2409_03682.forwardApprox_bias_isBigO`.
* `Papers.arxiv_2409_03682.TestHigherRegularity.norm_hessian_sq_le`,
  `Papers.arxiv_2409_03682.hasDerivAt_deriv_perturbedSol`,
  `Papers.arxiv_2409_03682.norm_deriv2_perturbedSol_le`,
  `Papers.arxiv_2409_03682.symmetricApprox_bias_le_of_contDiff_three`,
  `Papers.arxiv_2409_03682.norm_perturbedSol_add_sub_two_innerSol_le`,
  `Papers.arxiv_2409_03682.symmetricApprox_bias_explicit_le`,
  `Papers.arxiv_2409_03682.symmetricApprox_bias_le`,
  `Papers.arxiv_2409_03682.symmetricApprox_bias_isBigO`.
* `Papers.arxiv_2409_03682.inexactForwardEst_sub_forwardApprox_norm_le`,
  `Papers.arxiv_2409_03682.inexactSymmetricEst_sub_symmetricApprox_norm_le`,
  `Papers.arxiv_2409_03682.forwardBiasConst`, `Papers.arxiv_2409_03682.symmetricBiasConst`,
  `Papers.arxiv_2409_03682.inexactForwardEst_total_bias_sqrt_delta`,
  `Papers.arxiv_2409_03682.inexactSymmetricEst_total_bias_rpow_two_thirds`.

## Source correspondence

* `arXiv:2409.03682v1`, Section 4 (`eq:Bias`, `eq:ApproxSol`, `eq:overallbias`):
  `forwardApprox_bias_isBigO`, `symmetricApprox_bias_isBigO`,
  `inexactForwardEst_sub_forwardApprox_norm_le`,
  `inexactSymmetricEst_sub_symmetricApprox_norm_le`,
  `integrable_inexactForwardEst_sub_forwardApprox`, `integral_norm_inexactForwardEst_sub_le`,
  `integrable_inexactSymmetricEst_sub_symmetricApprox`,
  `integral_norm_inexactSymmetricEst_sub_le`.
* `arXiv:2409.03682v1`, Section 5.2 (`prop:refined_bias`, `corr1`):
  `forwardApprox_bias_le`, `symmetricApprox_bias_explicit_le`, `symmetricApprox_bias_le`,
  `forwardBiasConst`, `symmetricBiasConst`, `inexactForwardEst_total_bias_le`,
  `inexactForwardEst_total_bias_sqrt_delta`, `integral_inexactForwardEst_total_bias_le`,
  `integral_inexactForwardEst_total_bias_sqrt_delta`, `inexactSymmetricEst_total_bias_le`,
  `inexactSymmetricEst_total_bias_rpow_two_thirds`, `integral_inexactSymmetricEst_total_bias_le`,
  `integral_inexactSymmetricEst_total_bias_rpow_two_thirds`.
* `arXiv:2409.03682v1`, Appendix C.2 (`eq:A2`, `eq:ABias1`, `eq:AppOVB`):
  `forwardApprox_eq_grad_add_diff`, `forwardApprox_bias_contraction_le`,
  `forwardApprox_bias_le_of_two_mul_le`, `inexactForwardEst_total_bias_optimal_nu`.
* `arXiv:2409.03682v1`, Appendix C.3 (`App:symmetricProof`):
  `TestHigherRegularity.norm_hessian_sq_le`, `hasDerivAt_deriv_perturbedSol`,
  `norm_deriv2_perturbedSol_le`, `symmetricApprox_bias_le_of_contDiff_three`,
  `norm_perturbedSol_add_sub_two_innerSol_le`,
  `inexactSymmetricEst_total_bias_of_contDiff_three_optimal_nu`,
  `inexactSymmetricEst_total_bias_optimal_nu`.

## Formalization Notes

In `arXiv:2409.03682v1`, the refined bias displays (`prop:refined_bias`) omit one factor of the
solution-path velocity bound `L₀ / μ` in the forward bound and `(L₀ / μ) ^ 2` in the symmetric
bound when read as parameter-uniform inequalities across problem constants (while holding as
stated as `O(lam * ν)` and `O(lam * ν ^ 2)` for fixed parameters as `ν → 0`), and Equation
`eq:AppOVB` writes `2 * δ / ν` in place of `2 * |lam| * δ / |ν|`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_03682

open Asymptotics Filter Function MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### First- and Second-Order Taylor Remainder Bounds on Hilbert Spaces -/

section TaylorRemainders
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sub_fderiv_le_half_mul_sq {G : H → H} {L : ℝ} (hG : Differentiable ℝ G)
    (hlip : ∀ x y : H, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖) (x y : H) :
    ‖G y - G x - fderiv ℝ G x (y - x)‖ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  set d : H := y - x
  set u : ℝ → H := fun t ↦ G (x + t • d) - G x - t • fderiv ℝ G x d
  set u' : ℝ → H := fun t ↦ (fderiv ℝ G (x + t • d) - fderiv ℝ G x) d
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add x
    have hcomp := (hG (x + t • d)).hasFDerivAt.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ G x d) (fderiv ℝ G x d) t := by
      simpa using (hasDerivAt_id' t).smul_const (fderiv ℝ G x d)
    simpa [u, u', sub_apply, Pi.sub_def] using (hcomp.sub_const (G x)).sub hlin
  set B : ℝ → ℝ := fun t ↦ (L / 2) * ‖d‖ ^ 2 * t ^ 2
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (L * ‖d‖ ^ 2 * t) t := fun t ↦
    ((hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖d‖ ^ 2)).congr_deriv (by ring)
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := u) (f' := u')
    (a := 0) (b := 1) (fun t _ ↦ (hu_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hu_deriv t).hasDerivWithinAt) (by simp [u, B]) hB_deriv (fun t ht ↦ ?_)
    (right_mem_Icc.mpr zero_le_one)
  · simpa [u, B, d] using hbound
  · exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg d))).trans_eq
      (by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; ring)

section Complete
variable [CompleteSpace H]

/-- First-order Taylor remainder bound for the gradient of a `C^2` functional with `L₂`-Lipschitz
Hessian on a complete real Hilbert space. -/
theorem norm_gradient_sub_fderiv_le {g : H → ℝ} {L₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (hlip : ∀ x y : H, ‖fderiv ℝ (gradient g) x - fderiv ℝ (gradient g) y‖ ≤ L₂ * ‖x - y‖)
    (x y : H) :
    ‖gradient g y - gradient g x - fderiv ℝ (gradient g) x (y - x)‖ ≤ (L₂ / 2) * ‖y - x‖ ^ 2 :=
  norm_sub_fderiv_le_half_mul_sq
    ((hg.gradient_right (m := 1) le_rfl).differentiable one_ne_zero) hlip x y

/-- Second-order Taylor remainder bound for `gradient fHat` under `TrainHigherRegularity`. -/
theorem TrainHigherRegularity.norm_gradient_taylor_two_le {LHat₁ LHat₂ LHat₃ : ℝ} {fHat : H → ℝ}
    (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat) (x y : H) :
    ‖gradient fHat y - gradient fHat x - fderiv ℝ (gradient fHat) x (y - x) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (gradient fHat)) x (y - x) (y - x)‖ ≤
      (LHat₃ / 6) * ‖y - x‖ ^ 3 := by
  set d : H := y - x
  have hL₃ : 0 ≤ LHat₃ := htrain.nonneg_LHat₃
  have hdiff_hess : Differentiable ℝ (fderiv ℝ (gradient fHat)) :=
    ((htrain.contDiff_four.gradient_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).differentiable (by decide)
  set Gd : H → H := fun z ↦ fderiv ℝ (gradient fHat) z d
  have hGd_fderiv : ∀ z : H, HasFDerivAt Gd
      ((ContinuousLinearMap.apply ℝ H d).comp (fderiv ℝ (fderiv ℝ (gradient fHat)) z)) z :=
    fun z ↦ (ContinuousLinearMap.apply ℝ H d).hasFDerivAt.comp z (hdiff_hess z).hasFDerivAt
  have hGd_lip : ∀ z₁ z₂ : H, ‖fderiv ℝ Gd z₁ - fderiv ℝ Gd z₂‖ ≤ (LHat₃ * ‖d‖) * ‖z₁ - z₂‖ := by
    intro z₁ z₂; rw [(hGd_fderiv z₁).fderiv, (hGd_fderiv z₂).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact ((ContinuousLinearMap.le_opNorm _ d).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (htrain.lipschitz_third_deriv z₁ z₂) (norm_nonneg v)))
      (norm_nonneg d))).trans_eq (by ring)
  set H₁ := fderiv ℝ (gradient fHat) x; set H₂ := fderiv ℝ (fderiv ℝ (gradient fHat)) x
  set u : ℝ → H := fun t ↦
    gradient fHat (x + t • d) - gradient fHat x - t • H₁ d - (t ^ 2 / 2) • H₂ d d
  set u' : ℝ → H := fun t ↦ Gd (x + t • d) - H₁ d - t • H₂ d d
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ gradient fHat (x + s • d)) (Gd (x + t • d)) t := by
      simpa [Gd, Function.comp_def] using
        (htrain.differentiable_gradient (x + t • d)).hasFDerivAt.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s • H₁ d) (H₁ d) t := by
      simpa using (hasDerivAt_id' t).smul_const (H₁ d)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    simpa [u, u', Pi.sub_def] using
      (((hcomp.sub_const (gradient fHat x)).sub hlin).sub (hsq.smul_const (H₂ d d)))
  set B : ℝ → ℝ := fun t ↦ (LHat₃ / 6) * ‖d‖ ^ 3 * t ^ 3
  have hB_deriv : ∀ t : ℝ, HasDerivAt B ((LHat₃ / 2) * ‖d‖ ^ 3 * t ^ 2) t := fun t ↦
    ((hasDerivAt_pow 3 t).const_mul ((LHat₃ / 6) * ‖d‖ ^ 3)).congr_deriv (by ring)
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := u) (f' := u')
    (a := 0) (b := 1) (fun t _ ↦ (hu_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hu_deriv t).hasDerivWithinAt) (by simp [u, B]) hB_deriv (fun t ht ↦ ?_)
    (right_mem_Icc.mpr zero_le_one)
  · simpa [u, B, d] using hbound
  · have hrem := norm_sub_fderiv_le_half_mul_sq (fun z ↦ (hGd_fderiv z).differentiableAt)
      hGd_lip x (x + t • d)
    have hfderiv_td : fderiv ℝ Gd x ((x + t • d) - x) = t • H₂ d d := by
      rw [add_sub_cancel_left, (hGd_fderiv x).fderiv]; simp [H₂]
    have hrhs : (LHat₃ * ‖d‖ / 2) * ‖(x + t • d) - x‖ ^ 2 = (LHat₃ / 2) * ‖d‖ ^ 3 * t ^ 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; ring
    rwa [hfderiv_td, hrhs] at hrem

end Complete
end TaylorRemainders

/-! ### Forward Finite-Difference Estimator Identity, Contraction, and Bias Bounds -/

section ForwardBias
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Gradient-difference representation of the forward finite-difference estimator whenever
`|ν| * L₁ < μ` and `ν ≠ 0`. -/
theorem forwardApprox_eq_grad_add_diff {L₀ L₁ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htest : TestRegularity L₀ L₁ f)
    (hdiff : Differentiable ℝ fHat) (hν : |ν| * L₁ < μ) (hν_ne : ν ≠ 0) (θ : H) :
    forwardApprox f fHat lam ν θ =
      gradient f (perturbedSol f fHat lam ν θ) +
        ν⁻¹ • (gradient fHat (perturbedSol f fHat lam ν θ) -
          gradient fHat (innerSol fHat lam θ)) := by
  set zν := perturbedSol f fHat lam ν θ; set z₀ := innerSol fHat lam θ
  have hstatν := gradient_perturbedInnerObj_perturbedSol hinner htest hdiff hν θ
  have hstat₀ := hinner.gradient_innerSol hdiff θ
  have hdiff_stat : -lam • (zν - z₀) =
      ν • gradient f zν + (gradient fHat zν - gradient fHat z₀) := by
    have hsub : (ν • gradient f zν + gradient fHat zν + lam • (zν - θ)) -
        (gradient fHat z₀ + lam • (z₀ - θ)) =
        (ν • gradient f zν + (gradient fHat zν - gradient fHat z₀)) - (-lam • (zν - z₀)) := by
      simp only [smul_sub, neg_smul]; abel
    rw [hstatν, hstat₀, sub_self] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm
  rw [forwardApprox_apply, smul_comm (-lam) ν⁻¹, hdiff_stat, smul_add, inv_smul_smul₀ hν_ne]

/-- Proximal contraction inequality for the forward estimator bias (`0 < lam`, `LHat₁ < lam`). -/
theorem forwardApprox_bias_contraction_le {L₀ L₁ LHat₁ LHat₂ lam ν : ℝ} {f fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hlam_pos : 0 < lam) (hlt : LHat₁ < lam) (hν : |ν| * L₁ < lam - LHat₁) (hν_ne : ν ≠ 0)
    (θ : H) :
    (1 - LHat₁ / lam) * ‖gradient (bmamlTaskObj f fHat lam) θ - forwardApprox f fHat lam ν θ‖ ≤
      ‖perturbedSol f fHat lam ν θ - innerSol fHat lam θ‖ *
        (L₁ + (LHat₂ / (2 * |ν|)) * ‖perturbedSol f fHat lam ν θ - innerSol fHat lam θ‖) := by
  have hinner := htrain.isInnerStronglyConvex_of_lt hlt
  set zν := perturbedSol f fHat lam ν θ; set z₀ := innerSol fHat lam θ
  set gF := gradient (bmamlTaskObj f fHat lam) θ; set gFor := forwardApprox f fHat lam ν θ
  set H₀ := fderiv ℝ (gradient fHat) z₀
  set R := gradient fHat zν - gradient fHat z₀ - H₀ (zν - z₀)
  have hgF : gF = gradient f z₀ - lam⁻¹ • H₀ gF :=
    gradient_bmamlTaskObj_fixedPoint hinner htrain htest.differentiable hlam_pos.ne' θ
  have hgFor : gFor = gradient f zν + ν⁻¹ • (gradient fHat zν - gradient fHat z₀) :=
    forwardApprox_eq_grad_add_diff hinner htest htrain.differentiable hν hν_ne θ
  have hz_quo : ν⁻¹ • (zν - z₀) = -(lam⁻¹ • gFor) := by
    change ν⁻¹ • (zν - z₀) = -(lam⁻¹ • forwardApprox f fHat lam ν θ)
    rw [forwardApprox_apply, neg_smul, smul_neg, inv_smul_smul₀ hlam_pos.ne', neg_neg]
  have hquo_R : ν⁻¹ • (gradient fHat zν - gradient fHat z₀) = ν⁻¹ • R - lam⁻¹ • H₀ gFor := by
    have hsplit : gradient fHat zν - gradient fHat z₀ = R + H₀ (zν - z₀) := by simp [R, H₀]
    rw [hsplit, smul_add, ← map_smul H₀, hz_quo, map_neg, map_smul, sub_eq_add_neg]
  have herr : gF - gFor =
      ((gradient f z₀ - gradient f zν) - ν⁻¹ • R) - lam⁻¹ • H₀ (gF - gFor) := by
    rw [map_sub H₀ gF gFor, smul_sub lam⁻¹ (H₀ gF) (H₀ gFor)]
    nth_rw 1 [hgF, hgFor]; rw [hquo_R]; abel
  have hI : ‖gradient f z₀ - gradient f zν‖ ≤ L₁ * ‖zν - z₀‖ := by
    simpa [norm_sub_rev] using htest.lipschitz_grad z₀ zν
  have hR : ‖ν⁻¹ • R‖ ≤ (LHat₂ / (2 * |ν|)) * ‖zν - z₀‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    exact (mul_le_mul_of_nonneg_left
      (norm_gradient_sub_fderiv_le htrain.contDiff_two htrain.lipschitz_hessian z₀ zν)
      (inv_nonneg.mpr (abs_nonneg ν))).trans_eq (by ring)
  have hH : ‖lam⁻¹ • H₀ (gF - gFor)‖ ≤ (LHat₁ / lam) * ‖gF - gFor‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam_pos]
    exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm H₀ _).trans
      (mul_le_mul_of_nonneg_right (htrain.norm_hessian_le z₀) (norm_nonneg _)))
      (inv_nonneg.mpr hlam_pos.le)).trans_eq (by ring)
  have htri1 := norm_sub_le ((gradient f z₀ - gradient f zν) - ν⁻¹ • R) (lam⁻¹ • H₀ (gF - gFor))
  have htri2 := norm_sub_le (gradient f z₀ - gradient f zν) (ν⁻¹ • R)
  rw [← herr] at htri1; nlinarith

/-- Forward estimator bias bound `(4 * L₀ / lam) * (L₁ + L₀ * LHat₂ / lam) * |ν|` under proximal
convexification `2 * LHat₁ ≤ lam` and `0 < lam`. -/
theorem forwardApprox_bias_le_of_two_mul_le {L₀ L₁ LHat₁ LHat₂ lam ν : ℝ} {f fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (hν : |ν| * L₁ < lam - LHat₁) (hν_ne : ν ≠ 0)
    (θ : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - forwardApprox f fHat lam ν θ‖ ≤
      (4 * L₀ / lam) * (L₁ + L₀ * LHat₂ / lam) * |ν| := by
  have hL₀ : 0 ≤ L₀ := htest.nonneg_L₀
  have hlt : LHat₁ < lam := by linarith [htrain.nonneg_LHat₁]
  have hν_pos : 0 < |ν| := abs_pos.mpr hν_ne
  have hcon := forwardApprox_bias_contraction_le htrain htest hlam_pos hlt hν hν_ne θ
  have hstep := norm_perturbedSol_sub_innerSol_le_two_mul htrain htest hlam_pos hlam hν θ
  have hhalf : (1 / 2 : ℝ) ≤ 1 - LHat₁ / lam := by
    rw [le_sub_comm, div_le_iff₀ hlam_pos]; linarith
  have hinner_term :
      (LHat₂ / (2 * |ν|)) * ‖perturbedSol f fHat lam ν θ - innerSol fHat lam θ‖ ≤
        L₀ * LHat₂ / lam :=
    (mul_le_mul_of_nonneg_left hstep
      (div_nonneg htrain.nonneg_LHat₂ (by positivity : (0 : ℝ) ≤ 2 * |ν|))).trans_eq
      (by field_simp [hν_pos.ne', hlam_pos.ne'])
  have hrhs :
      ‖perturbedSol f fHat lam ν θ - innerSol fHat lam θ‖ *
        (L₁ + (LHat₂ / (2 * |ν|)) * ‖perturbedSol f fHat lam ν θ - innerSol fHat lam θ‖) ≤
      ((2 * |ν| * L₀) / lam) * (L₁ + L₀ * LHat₂ / lam) :=
    mul_le_mul hstep (by linarith)
      (add_nonneg htest.nonneg_L₁
        (mul_nonneg (div_nonneg htrain.nonneg_LHat₂ (by positivity)) (norm_nonneg _)))
      (by positivity)
  have h1 := (mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)).trans (hcon.trans hrhs)
  linarith [show 2 * (((2 * |ν| * L₀) / lam) * (L₁ + L₀ * LHat₂ / lam)) =
    (4 * L₀ / lam) * (L₁ + L₀ * LHat₂ / lam) * |ν| by ring]

/-- Parameter-uniform `μ`-strongly convex bias bound for the forward meta-gradient estimator. -/
theorem forwardApprox_bias_le {L₀ L₁ LHat₁ LHat₂ lam μ ν : ℝ} {f fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hinner : IsInnerStronglyConvex lam μ fHat) (hν : |ν| * L₁ < μ) (hν_ne : ν ≠ 0) (θ : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - forwardApprox f fHat lam ν θ‖ ≤
      |lam| * |ν| * (L₀ / μ) * (L₁ / μ + (L₀ * LHat₂) / (2 * μ ^ 2)) := by
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
  have hν_pos : 0 < |ν| := abs_pos.mpr hν_ne
  set z₀ := innerSol fHat lam θ; set zν := perturbedSol f fHat lam ν θ
  set A₀ := innerHessian fHat lam z₀; set Ainv := Ring.inverse A₀
  set R := gradient fHat zν - gradient fHat z₀ - fderiv ℝ (gradient fHat) z₀ (zν - z₀)
  have hlin : A₀ (zν - z₀) = -(ν • gradient f zν + R) := by
    have hstatν := gradient_perturbedInnerObj_perturbedSol hinner htest htrain.differentiable hν θ
    have hstat₀ := hinner.gradient_innerSol htrain.differentiable θ
    rw [show A₀ (zν - z₀) = fderiv ℝ (gradient fHat) z₀ (zν - z₀) + lam • (zν - z₀) from
      innerHessian_apply fHat lam z₀ (zν - z₀)]
    have halg : (fderiv ℝ (gradient fHat) z₀ (zν - z₀) + lam • (zν - z₀)) -
        -(ν • gradient f zν + R) =
        (ν • gradient f zν + gradient fHat zν + lam • (zν - θ)) -
          (gradient fHat z₀ + lam • (z₀ - θ)) := by simp only [R, smul_sub]; abel
    rw [hstatν, hstat₀, sub_self] at halg; exact sub_eq_zero.mp halg
  have hz_diff : zν - z₀ = -Ainv (ν • gradient f zν + R) := by
    have happ := congrArg Ainv hlin
    rwa [inverse_innerHessian_apply hinner htrain z₀, map_neg] at happ
  have hfor_eq : forwardApprox f fHat lam ν θ = lam • Ainv (gradient f zν + ν⁻¹ • R) := by
    rw [forwardApprox_apply, hz_diff, smul_neg, neg_smul, smul_neg, neg_neg,
      ← map_smul Ainv ν⁻¹, smul_add, inv_smul_smul₀ hν_ne]
  have herr_eq : gradient (bmamlTaskObj f fHat lam) θ - forwardApprox f fHat lam ν θ =
      lam • Ainv ((gradient f z₀ - gradient f zν) - ν⁻¹ • R) := by
    rw [gradient_bmamlTaskObj hinner htrain htest.differentiable θ, hfor_eq, ← smul_sub,
      ← map_sub Ainv]; congr 2; abel
  have hstep := norm_perturbedSol_sub_innerSol_le hinner htest htrain.differentiable hν θ
  have hI : ‖gradient f z₀ - gradient f zν‖ ≤ L₁ * ((|ν| * L₀) / μ) :=
    (by simpa [norm_sub_rev] using htest.lipschitz_grad z₀ zν :
      ‖gradient f z₀ - gradient f zν‖ ≤ L₁ * ‖zν - z₀‖).trans
      (mul_le_mul_of_nonneg_left hstep htest.nonneg_L₁)
  have hR : ‖ν⁻¹ • R‖ ≤ |ν|⁻¹ * ((LHat₂ / 2) * ((|ν| * L₀) / μ) ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    exact mul_le_mul_of_nonneg_left
      ((norm_gradient_sub_fderiv_le htrain.contDiff_two htrain.lipschitz_hessian z₀ zν).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hstep 2)
          (div_nonneg htrain.nonneg_LHat₂ zero_le_two)))
      (inv_nonneg.mpr (abs_nonneg ν))
  have hw : ‖(gradient f z₀ - gradient f zν) - ν⁻¹ • R‖ ≤
      |ν| * L₀ * (L₁ / μ + (L₀ * LHat₂) / (2 * μ ^ 2)) :=
    ((norm_sub_le _ _).trans (add_le_add hI hR)).trans_eq (by field_simp [hν_pos.ne', hμ.ne'])
  rw [herr_eq, norm_smul, Real.norm_eq_abs]
  have hop := (ContinuousLinearMap.le_opNorm Ainv _).trans
    (mul_le_mul (norm_inverse_innerHessian_le hinner htrain z₀) hw
      (norm_nonneg _) (inv_nonneg.mpr hμ.le))
  exact (mul_le_mul_of_nonneg_left hop (abs_nonneg lam)).trans_eq (by field_simp [hμ.ne'])

/-- Fixed-parameter `O(lam * ν)` asymptotic rate of the forward meta-gradient estimator as
`ν → 0` through `ν ≠ 0`. -/
theorem forwardApprox_bias_isBigO {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hinner : IsInnerStronglyConvex lam μ fHat) (θ : H) :
    (fun ν ↦ gradient (bmamlTaskObj f fHat lam) θ - forwardApprox f fHat lam ν θ) =O[𝓝[≠] 0]
      (fun ν ↦ lam * ν) := by
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
  have hev_lt : ∀ᶠ ν : ℝ in 𝓝[≠] 0, |ν| * L₁ < μ :=
    nhdsWithin_le_nhds (((continuous_abs.mul continuous_const).tendsto 0).eventually
      (gt_mem_nhds (by simpa using hμ : |(0 : ℝ)| * L₁ < μ)))
  refine IsBigO.of_bound ((L₀ / μ) * (L₁ / μ + (L₀ * LHat₂) / (2 * μ ^ 2))) ?_
  filter_upwards [hev_lt, self_mem_nhdsWithin] with ν hν hν_ne
  simpa [Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm, mul_comm] using
    forwardApprox_bias_le htrain htest hinner hν hν_ne θ

end ForwardBias

/-! ### Landau–Kolmogorov Hessian Interpolation and Solution-Path Higher Derivatives -/

section SmoothCurveTaylor
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {z : ℝ → H} {ξ : ℝ} (m : ℕ)
    (hm : (m : WithTop ℕ∞) < 3) (hz : ContDiffAt ℝ 3 z ξ) :
    HasDerivAt (iteratedDeriv m z) (iteratedDeriv (m + 1) z ξ) ξ := by
  have heq : iteratedDeriv m z =
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) H).symm ∘ iteratedFDeriv ℝ m z := by
    rw [← iteratedDerivWithin_univ, iteratedDerivWithin_eq_equiv_comp, iteratedFDerivWithin_univ]
  rw [iteratedDeriv_succ]
  refine DifferentiableAt.hasDerivAt ?_; rw [heq]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m)
    H).symm.toContinuousLinearEquiv.differentiableAt).comp ξ
    (hz.differentiableAt_iteratedFDeriv hm)

/-- General symmetric finite-difference Taylor bound for any curve `z : ℝ → H` that is `C^3` at
every point of `[-|ν|, |ν|]` (`ν ≠ 0`) with `‖iteratedDeriv 3 z ξ‖ ≤ C₃`. -/
theorem symmetricApprox_bias_le_of_contDiff_three {z : ℝ → H} {lam ν C₃ : ℝ}
    (hν_ne : ν ≠ 0) (hz : ∀ ξ ∈ Icc (-|ν|) |ν|, ContDiffAt ℝ 3 z ξ)
    (hbound : ∀ ξ ∈ Icc (-|ν|) |ν|, ‖iteratedDeriv 3 z ξ‖ ≤ C₃) :
    ‖(-lam • deriv z 0) - (-lam • ((2 * ν)⁻¹ • (z ν - z (-ν))))‖ ≤ |lam| * ν ^ 2 * C₃ / 6 := by
  set r : ℝ := |ν|
  have hr_pos : 0 < r := abs_pos.mpr hν_ne
  have hpos_mem : ∀ {t : ℝ}, t ∈ Icc 0 r → t ∈ Icc (-r) r := fun ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hneg_mem : ∀ {t : ℝ}, t ∈ Icc 0 r → -t ∈ Icc (-r) r := fun ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd_on : ∀ m : ℕ, (m : WithTop ℕ∞) < 3 → ∀ t ∈ Icc 0 r,
      HasDerivAt (iteratedDeriv m z) (iteratedDeriv (m + 1) z t) t ∧
        HasDerivAt (fun s ↦ iteratedDeriv m z (-s)) (-(iteratedDeriv (m + 1) z (-t))) t :=
    fun m hm t ht ↦ ⟨hasDerivAt_iteratedDeriv_of_contDiffAt m hm (hz t (hpos_mem ht)),
      by simpa [Function.comp_def] using
        (hasDerivAt_iteratedDeriv_of_contDiffAt m hm (hz (-t) (hneg_mem ht))).scomp t
          (hasDerivAt_id' t).neg⟩
  set u₂ : ℝ → H := fun t ↦ iteratedDeriv 2 z t - iteratedDeriv 2 z (-t)
  set u₂' : ℝ → H := fun t ↦ iteratedDeriv 3 z t + iteratedDeriv 3 z (-t)
  have hu₂_d : ∀ t ∈ Icc 0 r, HasDerivAt u₂ (u₂' t) t := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hd_on 2 (by norm_num) t ht
    simpa [u₂, u₂', Pi.sub_def, sub_neg_eq_add] using h1.sub h2
  have hB₂ : ∀ t ∈ Icc 0 r, ‖u₂ t‖ ≤ 2 * C₃ * t := fun t ht ↦
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := u₂) (f' := u₂') (a := 0) (b := r)
      (B := fun s ↦ 2 * C₃ * s) (B' := fun _ ↦ 2 * C₃)
      (fun s hs ↦ (hu₂_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hu₂_d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [u₂])
      (fun s ↦ ((hasDerivAt_id' s).const_mul (2 * C₃)).congr_deriv (mul_one _))
      (fun s hs ↦ (norm_add_le _ _).trans (by
        have hmem := Ico_subset_Icc_self hs
        linarith [hbound s (hpos_mem hmem), hbound (-s) (hneg_mem hmem)])) ht
  set u₁ : ℝ → H := fun t ↦ iteratedDeriv 1 z t + iteratedDeriv 1 z (-t) - (2 : ℝ) • deriv z 0
  have hu₁_d : ∀ t ∈ Icc 0 r, HasDerivAt u₁ (u₂ t) t := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hd_on 1 (by norm_num) t ht
    simpa [u₁, u₂, Pi.add_def, sub_eq_add_neg] using
      (h1.add h2).sub_const ((2 : ℝ) • deriv z 0)
  have hB₁ : ∀ t ∈ Icc 0 r, ‖u₁ t‖ ≤ C₃ * t ^ 2 := fun t ht ↦
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := u₁) (f' := u₂) (a := 0) (b := r)
      (B := fun s ↦ C₃ * s ^ 2) (B' := fun s ↦ 2 * C₃ * s)
      (fun s hs ↦ (hu₁_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hu₁_d s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [u₁, iteratedDeriv_succ, two_smul])
      (fun s ↦ ((hasDerivAt_pow 2 s).const_mul C₃).congr_deriv (by ring))
      (fun s hs ↦ hB₂ s (Ico_subset_Icc_self hs)) ht
  set u₀ : ℝ → H := fun t ↦ z t - z (-t) - (2 * t) • deriv z 0
  have hu₀_d : ∀ t ∈ Icc 0 r, HasDerivAt u₀ (u₁ t) t := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hd_on 0 (by norm_num) t ht
    have hlin := (((hasDerivAt_id' t).const_mul 2).congr_deriv (mul_one 2)).smul_const (deriv z 0)
    have h1' : HasDerivAt z (iteratedDeriv 1 z t) t := by simpa using h1
    have h2' : HasDerivAt (fun s ↦ z (-s)) (-(iteratedDeriv 1 z (-t))) t := by simpa using h2
    simpa [u₀, u₁, Pi.sub_def, sub_neg_eq_add] using (h1'.sub h2').sub hlin
  have hB₀ : ‖u₀ r‖ ≤ (C₃ / 3) * r ^ 3 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := u₀) (f' := u₁) (a := 0) (b := r)
      (B := fun s ↦ (C₃ / 3) * s ^ 3) (B' := fun s ↦ C₃ * s ^ 2)
      (fun s hs ↦ (hu₀_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hu₀_d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [u₀])
      (fun s ↦ ((hasDerivAt_pow 3 s).const_mul (C₃ / 3)).congr_deriv (by ring))
      (fun s hs ↦ hB₁ s (Ico_subset_Icc_self hs)) (right_mem_Icc.mpr hr_pos.le)
  have hquo_sym : (2 * ν)⁻¹ • (z ν - z (-ν)) = (2 * r)⁻¹ • (z r - z (-r)) := by
    rcases lt_or_gt_of_ne hν_ne with hlt | hgt
    · rw [show r = -ν from abs_of_neg hlt, neg_neg, mul_neg, inv_neg, neg_smul, ← smul_neg,
        neg_sub]
    · rw [show r = ν from abs_of_pos hgt]
  have herr_eq : (-lam • deriv z 0) - (-lam • ((2 * ν)⁻¹ • (z ν - z (-ν)))) =
      lam • ((2 * r)⁻¹ • u₀ r) := by
    rw [hquo_sym]; have h2r : 2 * r ≠ 0 := by positivity
    simp only [u₀, smul_sub, inv_smul_smul₀ h2r, neg_smul, sub_neg_eq_add]; abel
  rw [herr_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by positivity : 0 < 2 * r)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hB₀ (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * r)))
    (abs_nonneg lam)).trans_eq
    (by rw [show r ^ 3 = r * r ^ 2 by ring, sq_abs]; field_simp [hr_pos.ne']; ring)

end SmoothCurveTaylor

section LandauKolmogorovAndHigherDerivatives
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sq_le_mul_of_forall_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → 2 * b * s ≤ c + a * s ^ 2) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa using mul_nonneg ha hc
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hs := h ((c + 1) / (2 * b)) (by positivity)
      linarith [show 2 * b * ((c + 1) / (2 * b)) = c + 1 by field_simp [hb_pos.ne']]
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hs := h (b / a) (div_pos hb_pos ha_pos)
        have hpos : 0 < b ^ 2 / a := div_pos (sq_pos_of_pos hb_pos) ha_pos
        linarith [show 2 * b * (b / a) = 2 * (b ^ 2 / a) by ring,
          show 0 + a * (b / a) ^ 2 = b ^ 2 / a by field_simp [ha_pos.ne']; ring]
      · set s : ℝ := Real.sqrt (c / a)
        have hs_sq : s ^ 2 = c / a := Real.sq_sqrt (div_nonneg hc_pos.le ha_pos.le)
        have hineq := h s (Real.sqrt_pos.mpr (div_pos hc_pos ha_pos))
        have hrhs : c + a * s ^ 2 = 2 * c := by rw [hs_sq]; field_simp [ha_pos.ne']; ring
        have hsq : (b * s) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        rw [mul_pow, hs_sq] at hsq
        exact ((mul_le_mul_of_nonneg_right hsq (div_nonneg ha_pos.le hc_pos.le)).trans_eq
          (by field_simp [hc_pos.ne'])).trans' (by field_simp [ha_pos.ne', hc_pos.ne']; rfl)

/-- Landau–Kolmogorov Hessian operator-norm interpolation inequality on a real Hilbert space:
under `TestHigherRegularity L₀ L₁ L₂ f`, `‖fderiv ℝ (gradient f) x‖ ^ 2 ≤ 2 * L₀ * L₂`. -/
theorem TestHigherRegularity.norm_hessian_sq_le {L₀ L₁ L₂ : ℝ} {f : H → ℝ}
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (x : H) :
    ‖fderiv ℝ (gradient f) x‖ ^ 2 ≤ 2 * L₀ * L₂ := by
  have hL₀ : 0 ≤ L₀ := htest.nonneg_L₀; have hL₂ : 0 ≤ L₂ := htest.nonneg_L₂
  have hf2 : ContDiff ℝ 2 f := htest.contDiff_three.of_le (by norm_num)
  set Hf := fderiv ℝ (gradient f) x
  have hop : ‖Hf‖ ≤ Real.sqrt (2 * L₀ * L₂) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hu_sq : ‖Hf u‖ ^ 2 ≤ (2 * L₀ * L₂) * ‖u‖ ^ 2 := by
      refine (sq_le_mul_of_forall_pos (a := L₂ * ‖u‖ ^ 2) (b := ‖Hf u‖) (c := 2 * L₀)
        (by positivity) (norm_nonneg _) (by positivity) (fun s hs ↦ ?_)).trans_eq (by ring)
      set R₁ := gradient f (x + s • u) - gradient f x - Hf (s • u)
      set R₂ := gradient f (x - s • u) - gradient f x - Hf (-(s • u))
      have hident : (2 * s) • Hf u =
          (gradient f (x + s • u) - gradient f (x - s • u)) - (R₁ - R₂) := by
        simp only [R₁, R₂, map_smul, map_neg, two_mul, add_smul]; abel
      have hR₁ : ‖R₁‖ ≤ (L₂ / 2) * (s ^ 2 * ‖u‖ ^ 2) := by
        simpa [R₁, Hf, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
          using norm_gradient_sub_fderiv_le hf2 htest.lipschitz_hessian x (x + s • u)
      have hR₂ : ‖R₂‖ ≤ (L₂ / 2) * (s ^ 2 * ‖u‖ ^ 2) := by
        have h2 := norm_gradient_sub_fderiv_le hf2 htest.lipschitz_hessian x (x - s • u)
        rw [show (x - s • u) - x = -(s • u) by abel] at h2
        simpa [R₂, Hf, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow] using h2
      have hgf : ‖gradient f (x + s • u) - gradient f (x - s • u)‖ ≤ 2 * L₀ :=
        (norm_sub_le _ _).trans
          (by linarith [htest.norm_grad_le (x + s • u), htest.norm_grad_le (x - s • u)])
      have hnorm : 2 * s * ‖Hf u‖ = ‖(2 * s) • Hf u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * s)]
      have ht1 := norm_sub_le (gradient f (x + s • u) - gradient f (x - s • u)) (R₁ - R₂)
      rw [← hident, ← hnorm] at ht1; linarith [norm_sub_le R₁ R₂]
    have hsqrt := Real.sqrt_le_sqrt hu_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact (pow_le_pow_left₀ (norm_nonneg Hf) hop 2).trans_eq (Real.sq_sqrt (by positivity))

/-- Square-root form `‖fderiv ℝ (gradient f) x‖ ≤ Real.sqrt (2 * L₀ * L₂)` of the
Landau–Kolmogorov Hessian interpolation bound. -/
theorem TestHigherRegularity.norm_hessian_le_sqrt {L₀ L₁ L₂ : ℝ} {f : H → ℝ}
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (x : H) :
    ‖fderiv ℝ (gradient f) x‖ ≤ Real.sqrt (2 * L₀ * L₂) :=
  Real.le_sqrt_of_sq_le (htest.norm_hessian_sq_le x)

/-- Global `Real.sqrt (2 * L₀ * L₂)`-Lipschitz continuity of `gradient f` deduced from
`TestHigherRegularity L₀ L₁ L₂ f`. -/
theorem TestHigherRegularity.norm_gradient_sub_le_sqrt {L₀ L₁ L₂ : ℝ} {f : H → ℝ}
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (x y : H) :
    ‖gradient f x - gradient f y‖ ≤ Real.sqrt (2 * L₀ * L₂) * ‖x - y‖ := by
  have hd_grad : Differentiable ℝ (gradient f) :=
    ((htest.contDiff_three.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).gradient_right
      (m := 1) le_rfl).differentiable one_ne_zero
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd_grad z)
    (fun z _ ↦ htest.norm_hessian_le_sqrt z) (mem_univ y) (mem_univ x)

/-- Explicit second derivative of the perturbed solution path `s ↦ perturbedSol f fHat lam s θ`
at any `ν` with `|ν| * L₁ < μ`. -/
theorem hasDerivAt_deriv_perturbedSol {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat)
    (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hν : |ν| * L₁ < μ) (θ : H) :
    HasDerivAt (deriv (fun s ↦ perturbedSol f fHat lam s θ))
      (-(Ring.inverse (perturbedHessian f fHat lam ν (perturbedSol f fHat lam ν θ))
        ((2 : ℝ) • fderiv ℝ (gradient f) (perturbedSol f fHat lam ν θ)
            (deriv (fun s ↦ perturbedSol f fHat lam s θ) ν) +
          (ν • fderiv ℝ (fderiv ℝ (gradient f)) (perturbedSol f fHat lam ν θ)
              (deriv (fun s ↦ perturbedSol f fHat lam s θ) ν) +
            fderiv ℝ (fderiv ℝ (gradient fHat)) (perturbedSol f fHat lam ν θ)
              (deriv (fun s ↦ perturbedSol f fHat lam s θ) ν))
            (deriv (fun s ↦ perturbedSol f fHat lam s θ) ν)))) ν := by
  have hf2 : ContDiff ℝ 2 f := htest.contDiff_three.of_le (by norm_num)
  set z : ℝ → H := fun s ↦ perturbedSol f fHat lam s θ
  set zν := z ν; set z' := deriv z ν
  have hz_sol := hasDerivAt_perturbedSol hinner htrain.toTrainRegularity htest.toTestRegularity
    hf2 hν θ
  have hz_deriv : HasDerivAt z z' ν := hz_sol.differentiableAt.hasDerivAt
  have hz'_eq : z' = -(Ring.inverse (perturbedHessian f fHat lam ν zν) (gradient f zν)) :=
    hz_sol.deriv
  set M : ℝ → H →L[ℝ] H := fun s ↦ perturbedHessian f fHat lam s (z s)
  set w : ℝ → H := fun s ↦ -(gradient f (z s))
  have hright : (M ν).comp (Ring.inverse (M ν)) = ContinuousLinearMap.id ℝ H := by
    ext y; exact perturbedHessian_apply_inverse hinner htrain.toTrainRegularity
      htest.toTestRegularity hf2 hν zν y
  have hleft : (Ring.inverse (M ν)).comp (M ν) = ContinuousLinearMap.id ℝ H := by
    ext x; exact inverse_perturbedHessian_apply hinner htrain.toTrainRegularity
      htest.toTestRegularity hf2 hν zν x
  have hMν_inv : (M ν).IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hright hleft
  have hdf_grad : Differentiable ℝ (gradient f) :=
    (hf2.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hdf_hess : Differentiable ℝ (fderiv ℝ (gradient f)) :=
    ((htest.contDiff_three.gradient_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiable one_ne_zero
  have hdfHat_hess : Differentiable ℝ (fderiv ℝ (gradient fHat)) :=
    ((htrain.contDiff_four.gradient_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).differentiable (by decide)
  have hw_deriv : HasDerivAt w (-(fderiv ℝ (gradient f) zν z')) ν :=
    ((hdf_grad zν).hasFDerivAt.comp_hasDerivAt ν hz_deriv).neg
  set M' : H →L[ℝ] H := fderiv ℝ (gradient f) zν +
    (ν • fderiv ℝ (fderiv ℝ (gradient f)) zν z' + fderiv ℝ (fderiv ℝ (gradient fHat)) zν z')
  have hM_deriv : HasDerivAt M M' ν := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ (gradient f) (z s))
        (ν • fderiv ℝ (fderiv ℝ (gradient f)) zν z' + fderiv ℝ (gradient f) zν) ν :=
      ((hasDerivAt_id' ν).smul ((hdf_hess zν).hasFDerivAt.comp_hasDerivAt ν hz_deriv)).congr_deriv
        (by simp [zν])
    have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (gradient fHat) (z s))
        (fderiv ℝ (fderiv ℝ (gradient fHat)) zν z') ν := by
      simpa [Function.comp_def] using (hdfHat_hess zν).hasFDerivAt.comp_hasDerivAt ν hz_deriv
    have hsum := (h1.add h2).add_const (lam • ContinuousLinearMap.id ℝ H)
    have hM_eq : (fun s : ℝ ↦ (s • fderiv ℝ (gradient f) (z s) + fderiv ℝ (gradient fHat) (z s)) +
        lam • ContinuousLinearMap.id ℝ H) = M := by ext s v; simp [M, perturbedHessian_apply]
    have hM'_eq : (ν • fderiv ℝ (fderiv ℝ (gradient f)) zν z' + fderiv ℝ (gradient f) zν) +
        fderiv ℝ (fderiv ℝ (gradient fHat)) zν z' = M' := by simp only [M']; abel
    simpa only [Pi.add_def, hM_eq, hM'_eq] using hsum
  have hclm := hM_deriv.clm_inverse_apply_of_completeSpace hMν_inv hw_deriv
  have hev : (fun s : ℝ ↦ (M s).inverse (w s)) =ᶠ[𝓝 ν] deriv z := by
    filter_upwards [((continuous_abs.mul continuous_const).tendsto ν).eventually (gt_mem_nhds hν)]
      with s hs
    rw [(hasDerivAt_perturbedSol hinner htrain.toTrainRegularity htest.toTestRegularity hf2 hs
      θ).deriv, ← ContinuousLinearMap.ringInverse_eq_inverse]
    simp [M, w, z, map_neg]
  refine (hclm.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hinv_w : (M ν).inverse (w ν) = z' := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse, hz'_eq]; simp [M, w, zν, map_neg]
  rw [hinv_w, ← ContinuousLinearMap.ringInverse_eq_inverse]
  have hinner_vec : M' z' + fderiv ℝ (gradient f) zν z' =
      (2 : ℝ) • fderiv ℝ (gradient f) zν z' +
        (ν • fderiv ℝ (fderiv ℝ (gradient f)) zν z' +
          fderiv ℝ (fderiv ℝ (gradient fHat)) zν z') z' := by
    simp only [M', add_apply, two_smul]; abel
  rw [map_neg, sub_eq_neg_add, ← neg_add, ← map_add, hinner_vec]

/-- Norm bound on the second derivative of the perturbed solution path `s ↦ perturbedSol ... s θ`
at `ν` (`|ν| * L₁ < μ`), specializing at `ν = 0` to
`(1 / μ) * (2 * L₁ * (L₀ / μ) + LHat₂ * (L₀ / μ) ^ 2)`. -/
theorem norm_deriv2_perturbedSol_le {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat)
    (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hν : |ν| * L₁ < μ) (θ : H) :
    ‖deriv (deriv (fun s ↦ perturbedSol f fHat lam s θ)) ν‖ ≤
      (1 / (μ - |ν| * L₁)) *
        (2 * L₁ * (L₀ / (μ - |ν| * L₁)) + (|ν| * L₂ + LHat₂) * (L₀ / (μ - |ν| * L₁)) ^ 2) := by
  have hf2 : ContDiff ℝ 2 f := htest.contDiff_three.of_le (by norm_num)
  have hμν : 0 < μ - |ν| * L₁ := sub_pos.mpr hν
  rw [(hasDerivAt_deriv_perturbedSol hinner htrain htest hν θ).deriv, norm_neg]
  set z : ℝ → H := fun s ↦ perturbedSol f fHat lam s θ
  set zν := z ν; set z' := deriv z ν
  have hz' : ‖z'‖ ≤ L₀ / (μ - |ν| * L₁) :=
    norm_deriv_perturbedSol_le hinner htrain.toTrainRegularity htest.toTestRegularity hf2 hν θ
  have hterm1 : ‖(2 : ℝ) • fderiv ℝ (gradient f) zν z'‖ ≤ 2 * L₁ * (L₀ / (μ - |ν| * L₁)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg zero_le_two]
    linarith [(ContinuousLinearMap.le_opNorm (fderiv ℝ (gradient f) zν) z').trans
      (mul_le_mul (htest.norm_hessian_le zν) hz' (norm_nonneg _) htest.nonneg_L₁)]
  have hterm2 : ‖(ν • fderiv ℝ (fderiv ℝ (gradient f)) zν z' +
      fderiv ℝ (fderiv ℝ (gradient fHat)) zν z') z'‖ ≤
      (|ν| * L₂ + LHat₂) * (L₀ / (μ - |ν| * L₁)) ^ 2 := by
    have hA : ‖ν • fderiv ℝ (fderiv ℝ (gradient f)) zν z'‖ ≤
        |ν| * L₂ * (L₀ / (μ - |ν| * L₁)) := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ (gradient f)) zν) z').trans
          (mul_le_mul (htest.norm_third_deriv_le zν) hz' (norm_nonneg _) htest.nonneg_L₂))
        (abs_nonneg ν)
    have hB : ‖fderiv ℝ (fderiv ℝ (gradient fHat)) zν z'‖ ≤ LHat₂ * (L₀ / (μ - |ν| * L₁)) :=
      (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ (gradient fHat)) zν) z').trans
        (mul_le_mul (htrain.norm_third_deriv_le zν) hz' (norm_nonneg _) htrain.nonneg_LHat₂)
    have hsum : ‖ν • fderiv ℝ (fderiv ℝ (gradient f)) zν z' +
        fderiv ℝ (fderiv ℝ (gradient fHat)) zν z'‖ ≤ (|ν| * L₂ + LHat₂) * (L₀ / (μ - |ν| * L₁)) :=
      (norm_add_le _ _).trans (by linarith)
    exact ((ContinuousLinearMap.le_opNorm _ z').trans (mul_le_mul hsum hz' (norm_nonneg _)
      (mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg ν) htest.nonneg_L₂) htrain.nonneg_LHat₂)
        (div_nonneg htest.nonneg_L₀ hμν.le)))).trans_eq (by ring)
  simpa [one_div] using (ContinuousLinearMap.le_opNorm
    (Ring.inverse (perturbedHessian f fHat lam ν zν)) _).trans (mul_le_mul
      (norm_inverse_perturbedHessian_le hinner htrain.toTrainRegularity htest.toTestRegularity
        hf2 hν zν)
      ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
      (norm_nonneg _) (inv_nonneg.mpr hμν.le))

end LandauKolmogorovAndHigherDerivatives

/-! ### Even Perturbation Sum and Sharp Symmetric Meta-Gradient Estimator Bias -/

section SymmetricBias
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma bilinear_half_sq_diff_norm_le {T : H →L[ℝ] H →L[ℝ] H} {LT : ℝ}
    (hT : ‖T‖ ≤ LT) (u v : H) :
    ‖(1 / 2 : ℝ) • (T u u - T v v)‖ ≤ (1 / 2) * LT * ‖u + v‖ * ‖u - v‖ := by
  have hpol : (1 / 2 : ℝ) • (T u u - T v v) =
      (1 / 4 : ℝ) • (T (u + v) (u - v) + T (u - v) (u + v)) := by
    simp only [map_add, map_sub, add_apply, sub_apply, smul_sub, smul_add]; module
  have hpair : ∀ x y : H, ‖T x y‖ ≤ LT * ‖x‖ * ‖y‖ := fun x y ↦
    ((ContinuousLinearMap.le_opNorm (T x) y).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm T x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x)))
      (norm_nonneg y))).trans_eq (by ring)
  rw [hpol, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
  have h1 : ‖T (u + v) (u - v)‖ ≤ LT * ‖u + v‖ * ‖u - v‖ := hpair (u + v) (u - v)
  have h2 : ‖T (u - v) (u + v)‖ ≤ LT * ‖u + v‖ * ‖u - v‖ :=
    (hpair (u - v) (u + v)).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
    (by positivity : (0 : ℝ) ≤ 1 / 4)]

section Complete
variable [CompleteSpace H]

/-- Quadratic `O(ν ^ 2)` bound on the even perturbation sum when `|ν| * L₁ < μ`. -/
theorem norm_perturbedSol_add_sub_two_innerSol_le {L₀ L₁ LHat₁ LHat₂ lam μ ν : ℝ}
    {f fHat : H → ℝ} (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hν : |ν| * L₁ < μ) (θ : H) :
    ‖(perturbedSol f fHat lam ν θ - innerSol fHat lam θ) +
        (perturbedSol f fHat lam (-ν) θ - innerSol fHat lam θ)‖ ≤
      (1 / μ) * ((2 * L₀ * L₁ / μ) + (L₀ ^ 2 * LHat₂ / μ ^ 2)) * ν ^ 2 := by
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
  have hν_neg : |-ν| * L₁ < μ := by simpa only [abs_neg] using hν
  set z₀ := innerSol fHat lam θ
  set zPos := perturbedSol f fHat lam ν θ; set zNeg := perturbedSol f fHat lam (-ν) θ
  set dPos := zPos - z₀; set dNeg := zNeg - z₀
  set A₀ := innerHessian fHat lam z₀; set Ainv := Ring.inverse A₀
  set RPos := gradient fHat zPos - gradient fHat z₀ - fderiv ℝ (gradient fHat) z₀ dPos
  set RNeg := gradient fHat zNeg - gradient fHat z₀ - fderiv ℝ (gradient fHat) z₀ dNeg
  have hsum_lin :
      A₀ (dPos + dNeg) = -(ν • (gradient f zPos - gradient f zNeg) + (RPos + RNeg)) := by
    have hstatPos := gradient_perturbedInnerObj_perturbedSol hinner htest htrain.differentiable
      hν θ
    have hstatNeg := gradient_perturbedInnerObj_perturbedSol hinner htest htrain.differentiable
      hν_neg θ
    have hstat₀ := hinner.gradient_innerSol htrain.differentiable θ
    rw [show A₀ (dPos + dNeg) = fderiv ℝ (gradient fHat) z₀ (dPos + dNeg) + lam • (dPos + dNeg)
      from innerHessian_apply fHat lam z₀ (dPos + dNeg)]
    have halg : (fderiv ℝ (gradient fHat) z₀ (dPos + dNeg) + lam • (dPos + dNeg)) -
        -(ν • (gradient f zPos - gradient f zNeg) + (RPos + RNeg)) =
        (ν • gradient f zPos + gradient fHat zPos + lam • (zPos - θ)) +
          ((-ν) • gradient f zNeg + gradient fHat zNeg + lam • (zNeg - θ)) -
          (2 : ℝ) • (gradient fHat z₀ + lam • (z₀ - θ)) := by
      simp only [dPos, dNeg, RPos, RNeg, map_add, smul_add, smul_sub, neg_smul, two_smul]; abel
    rw [hstatPos, hstatNeg, hstat₀, add_zero, smul_zero, sub_self] at halg
    exact sub_eq_zero.mp halg
  have hsum_eq :
      dPos + dNeg = -Ainv (ν • (gradient f zPos - gradient f zNeg) + (RPos + RNeg)) := by
    have happ := congrArg Ainv hsum_lin
    rwa [inverse_innerHessian_apply hinner htrain z₀, map_neg] at happ
  have hdPos : ‖dPos‖ ≤ (|ν| * L₀) / μ :=
    norm_perturbedSol_sub_innerSol_le hinner htest htrain.differentiable hν θ
  have hdNeg : ‖dNeg‖ ≤ (|ν| * L₀) / μ := by
    simpa only [abs_neg] using
      norm_perturbedSol_sub_innerSol_le hinner htest htrain.differentiable hν_neg θ
  have hdiff_z : ‖zPos - zNeg‖ ≤ 2 * ((|ν| * L₀) / μ) := by
    rw [show zPos - zNeg = dPos - dNeg by simp [dPos, dNeg]]
    exact (norm_sub_le _ _).trans (by linarith)
  have hgf : ‖ν • (gradient f zPos - gradient f zNeg)‖ ≤ (2 * L₀ * L₁ / μ) * ν ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      ((htest.lipschitz_grad zPos zNeg).trans (mul_le_mul_of_nonneg_left hdiff_z htest.nonneg_L₁))
      (abs_nonneg ν)).trans_eq (by rw [← sq_abs ν]; ring)
  have hRPos : ‖RPos‖ ≤ (1 / 2) * ((L₀ ^ 2 * LHat₂ / μ ^ 2) * ν ^ 2) :=
    ((norm_gradient_sub_fderiv_le htrain.contDiff_two htrain.lipschitz_hessian z₀ zPos).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdPos 2)
        (div_nonneg htrain.nonneg_LHat₂ zero_le_two))).trans_eq
      (by rw [div_pow, mul_pow, sq_abs]; ring)
  have hRNeg : ‖RNeg‖ ≤ (1 / 2) * ((L₀ ^ 2 * LHat₂ / μ ^ 2) * ν ^ 2) :=
    ((norm_gradient_sub_fderiv_le htrain.contDiff_two htrain.lipschitz_hessian z₀ zNeg).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdNeg 2)
        (div_nonneg htrain.nonneg_LHat₂ zero_le_two))).trans_eq
      (by rw [div_pow, mul_pow, sq_abs]; ring)
  have hrhs_in : ‖ν • (gradient f zPos - gradient f zNeg) + (RPos + RNeg)‖ ≤
      ((2 * L₀ * L₁ / μ) + (L₀ ^ 2 * LHat₂ / μ ^ 2)) * ν ^ 2 := by
    linarith [norm_add_le (ν • (gradient f zPos - gradient f zNeg)) (RPos + RNeg),
      norm_add_le RPos RNeg]
  rw [hsum_eq, norm_neg]
  simpa [one_div, mul_assoc] using (ContinuousLinearMap.le_opNorm Ainv _).trans
    (mul_le_mul (norm_inverse_innerHessian_le hinner htrain z₀) hrhs_in
      (norm_nonneg _) (inv_nonneg.mpr hμ.le))

/-- Explicit algebraic bound on the symmetric meta-gradient estimator bias (prior to applying
Landau–Kolmogorov interpolation to `L₁ ^ 2`). -/
theorem symmetricApprox_bias_explicit_le {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ν : ℝ}
    {f fHat : H → ℝ} (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hν : |ν| * L₁ < μ) (hν_ne : ν ≠ 0) (θ : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - symmetricApprox f fHat lam ν θ‖ ≤
      |lam| * ν ^ 2 * (L₀ / μ) *
        (L₀ * L₂ / (2 * μ ^ 2) + L₁ ^ 2 / μ ^ 2 +
          3 * L₀ * L₁ * LHat₂ / (2 * μ ^ 3) + L₀ ^ 2 * LHat₃ / (6 * μ ^ 3) +
          L₀ ^ 2 * LHat₂ ^ 2 / (2 * μ ^ 4)) := by
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
  have hν_pos : 0 < |ν| := abs_pos.mpr hν_ne
  have hν_neg : |-ν| * L₁ < μ := by simpa only [abs_neg] using hν
  have hf2 : ContDiff ℝ 2 f := htest.contDiff_three.of_le (by norm_num)
  set z₀ := innerSol fHat lam θ
  set zPos := perturbedSol f fHat lam ν θ; set zNeg := perturbedSol f fHat lam (-ν) θ
  set dPos := zPos - z₀; set dNeg := zNeg - z₀
  set A₀ := innerHessian fHat lam z₀; set Ainv := Ring.inverse A₀
  set Hf := fderiv ℝ (gradient f) z₀; set Hhat := fderiv ℝ (gradient fHat) z₀
  set That := fderiv ℝ (fderiv ℝ (gradient fHat)) z₀
  set RfPos := gradient f zPos - gradient f z₀ - Hf dPos
  set RfNeg := gradient f zNeg - gradient f z₀ - Hf dNeg
  set R2Pos := gradient fHat zPos - gradient fHat z₀ - Hhat dPos - (1 / 2 : ℝ) • That dPos dPos
  set R2Neg := gradient fHat zNeg - gradient fHat z₀ - Hhat dNeg - (1 / 2 : ℝ) • That dNeg dNeg
  set E := ν • Hf (dPos + dNeg) + ν • (RfPos + RfNeg) +
    (1 / 2 : ℝ) • (That dPos dPos - That dNeg dNeg) + (R2Pos - R2Neg)
  have hodd_lin : A₀ (dPos - dNeg) + (2 * ν) • gradient f z₀ + E = 0 := by
    have hstatPos := gradient_perturbedInnerObj_perturbedSol hinner htest.toTestRegularity
      htrain.differentiable hν θ
    have hstatNeg := gradient_perturbedInnerObj_perturbedSol hinner htest.toTestRegularity
      htrain.differentiable hν_neg θ
    rw [show A₀ (dPos - dNeg) = Hhat (dPos - dNeg) + lam • (dPos - dNeg) from
      innerHessian_apply fHat lam z₀ (dPos - dNeg)]
    have halg : (Hhat (dPos - dNeg) + lam • (dPos - dNeg)) + (2 * ν) • gradient f z₀ + E =
        (ν • gradient f zPos + gradient fHat zPos + lam • (zPos - θ)) -
          ((-ν) • gradient f zNeg + gradient fHat zNeg + lam • (zNeg - θ)) := by
      simp only [E, dPos, dNeg, RfPos, RfNeg, R2Pos, R2Neg, map_add, map_sub, smul_add, smul_sub,
        neg_smul, two_mul, add_smul]; abel
    rw [halg, hstatPos, hstatNeg, sub_self]
  have h2ν_ne : 2 * ν ≠ 0 := mul_ne_zero two_ne_zero hν_ne
  have hsym_eq : gradient (bmamlTaskObj f fHat lam) θ - symmetricApprox f fHat lam ν θ =
      -(lam • ((2 * ν)⁻¹ • Ainv E)) := by
    have happ := congrArg Ainv hodd_lin
    rw [map_add, map_add, inverse_innerHessian_apply hinner htrain.toTrainRegularity z₀,
      map_smul, map_zero] at happ
    have hquo : (2 * ν)⁻¹ • (dPos - dNeg) = -(Ainv (gradient f z₀) + (2 * ν)⁻¹ • Ainv E) := by
      have hsmul := congrArg ((2 * ν)⁻¹ • ·)
        (eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using happ))
      simpa only [smul_neg, smul_add, inv_smul_smul₀ h2ν_ne] using hsmul
    rw [gradient_bmamlTaskObj hinner htrain.toTrainRegularity htest.differentiable θ,
      symmetricApprox_apply, show zPos - zNeg = dPos - dNeg by simp [dPos, dNeg],
      hquo, smul_neg, neg_smul, neg_neg, smul_add]; abel
  have hdPos : ‖dPos‖ ≤ (|ν| * L₀) / μ :=
    norm_perturbedSol_sub_innerSol_le hinner htest.toTestRegularity htrain.differentiable hν θ
  have hdNeg : ‖dNeg‖ ≤ (|ν| * L₀) / μ := by
    simpa only [abs_neg] using norm_perturbedSol_sub_innerSol_le hinner htest.toTestRegularity
      htrain.differentiable hν_neg θ
  have heven := norm_perturbedSol_add_sub_two_innerSol_le htrain.toTrainRegularity
    htest.toTestRegularity hinner hν θ
  set S := (1 / μ) * ((2 * L₀ * L₁ / μ) + (L₀ ^ 2 * LHat₂ / μ ^ 2)) * ν ^ 2
  have hE1 : ‖ν • Hf (dPos + dNeg)‖ ≤ |ν| * L₁ * S := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm Hf _).trans
        (mul_le_mul (htest.norm_hessian_le z₀) heven (norm_nonneg _) htest.nonneg_L₁))
      (abs_nonneg ν)
  have hRfPos : ‖RfPos‖ ≤ (1 / 2) * (L₂ * (L₀ ^ 2 / μ ^ 2) * ν ^ 2) :=
    ((norm_gradient_sub_fderiv_le hf2 htest.lipschitz_hessian z₀ zPos).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdPos 2)
        (div_nonneg htest.nonneg_L₂ zero_le_two))).trans_eq
      (by rw [div_pow, mul_pow, sq_abs]; ring)
  have hRfNeg : ‖RfNeg‖ ≤ (1 / 2) * (L₂ * (L₀ ^ 2 / μ ^ 2) * ν ^ 2) :=
    ((norm_gradient_sub_fderiv_le hf2 htest.lipschitz_hessian z₀ zNeg).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdNeg 2)
        (div_nonneg htest.nonneg_L₂ zero_le_two))).trans_eq
      (by rw [div_pow, mul_pow, sq_abs]; ring)
  have hE2 : ‖ν • (RfPos + RfNeg)‖ ≤ |ν| * (L₂ * (L₀ ^ 2 / μ ^ 2) * ν ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_add_le RfPos RfNeg]) (abs_nonneg ν)
  have hE3 : ‖(1 / 2 : ℝ) • (That dPos dPos - That dNeg dNeg)‖ ≤ (LHat₂ * L₀ / μ) * |ν| * S := by
    have hdiff_d : ‖dPos - dNeg‖ ≤ 2 * ((|ν| * L₀) / μ) := (norm_sub_le _ _).trans (by linarith)
    have hbil := bilinear_half_sq_diff_norm_le (htrain.norm_third_deriv_le z₀) dPos dNeg
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul heven hdiff_d (norm_nonneg _) ((norm_nonneg _).trans heven))
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) htrain.nonneg_LHat₂)
    linarith [show (1 / 2) * LHat₂ * (S * (2 * ((|ν| * L₀) / μ))) =
      (LHat₂ * L₀ / μ) * |ν| * S by ring]
  have hR2Pos : ‖R2Pos‖ ≤ (1 / 2) * ((LHat₃ / 3) * (L₀ ^ 3 / μ ^ 3) * |ν| * ν ^ 2) :=
    ((htrain.norm_gradient_taylor_two_le z₀ zPos).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdPos 3)
        (div_nonneg htrain.nonneg_LHat₃ (by positivity)))).trans_eq
      (by rw [div_pow, mul_pow, show |ν| ^ 3 = |ν| * |ν| ^ 2 by ring, sq_abs]; ring)
  have hR2Neg : ‖R2Neg‖ ≤ (1 / 2) * ((LHat₃ / 3) * (L₀ ^ 3 / μ ^ 3) * |ν| * ν ^ 2) :=
    ((htrain.norm_gradient_taylor_two_le z₀ zNeg).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdNeg 3)
        (div_nonneg htrain.nonneg_LHat₃ (by positivity)))).trans_eq
      (by rw [div_pow, mul_pow, show |ν| ^ 3 = |ν| * |ν| ^ 2 by ring, sq_abs]; ring)
  have hE4 : ‖R2Pos - R2Neg‖ ≤ (LHat₃ / 3) * (L₀ ^ 3 / μ ^ 3) * |ν| * ν ^ 2 := by
    linarith [norm_sub_le R2Pos R2Neg]
  have hE_norm : ‖E‖ ≤ |ν| * L₁ * S + |ν| * (L₂ * (L₀ ^ 2 / μ ^ 2) * ν ^ 2) +
      (LHat₂ * L₀ / μ) * |ν| * S + (LHat₃ / 3) * (L₀ ^ 3 / μ ^ 3) * |ν| * ν ^ 2 := by
    linarith [norm_add_le
      (ν • Hf (dPos + dNeg) + ν • (RfPos + RfNeg) +
        (1 / 2 : ℝ) • (That dPos dPos - That dNeg dNeg)) (R2Pos - R2Neg),
      norm_add_le (ν • Hf (dPos + dNeg) + ν • (RfPos + RfNeg))
        ((1 / 2 : ℝ) • (That dPos dPos - That dNeg dNeg)),
      norm_add_le (ν • Hf (dPos + dNeg)) (ν • (RfPos + RfNeg))]
  rw [hsym_eq, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    show |(2 * ν)⁻¹| = (2 * |ν|)⁻¹ by rw [abs_inv, abs_mul, abs_of_pos zero_lt_two]]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.le_opNorm Ainv E).trans
      (mul_le_mul (norm_inverse_innerHessian_le hinner htrain.toTrainRegularity z₀) hE_norm
        (norm_nonneg _) (inv_nonneg.mpr hμ.le)))
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * |ν|))) (abs_nonneg lam)).trans_eq ?_
  simp only [S]; field_simp [hν_pos.ne', hμ.ne']; ring

/-- Refined `μ`-strongly convex bias bound for the symmetric meta-gradient estimator incorporating
Landau–Kolmogorov Hessian interpolation. -/
theorem symmetricApprox_bias_le {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ν : ℝ}
    {f fHat : H → ℝ} (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hν : |ν| * L₁ < μ) (hν_ne : ν ≠ 0) (θ : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - symmetricApprox f fHat lam ν θ‖ ≤
      (5 / 2 : ℝ) * |lam| * ν ^ 2 * (L₀ / μ) ^ 2 *
        (L₂ / μ + (L₁ * LHat₂ + L₀ * LHat₃) / μ ^ 2 + (L₀ * LHat₂ ^ 2) / μ ^ 3) := by
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
  have hL₀ : 0 ≤ L₀ := htest.nonneg_L₀; have hL₁ : 0 ≤ L₁ := htest.nonneg_L₁
  have hL₂ : 0 ≤ L₂ := htest.nonneg_L₂; have hLHat₂ : 0 ≤ LHat₂ := htrain.nonneg_LHat₂
  have hLHat₃ : 0 ≤ LHat₃ := htrain.nonneg_LHat₃
  set K₁ : ℝ := min L₁ (Real.sqrt (2 * L₀ * L₂))
  have hK₁_nonneg : 0 ≤ K₁ := le_min hL₁ (Real.sqrt_nonneg _)
  have hK₁_le_L₁ : K₁ ≤ L₁ := min_le_left _ _
  have hK₁_sq : K₁ ^ 2 ≤ 2 * L₀ * L₂ :=
    (pow_le_pow_left₀ hK₁_nonneg (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  have htest_K₁ : TestHigherRegularity L₀ K₁ L₂ f := by
    rw [testHigherRegularity_iff, testRegularity_iff]
    refine ⟨⟨hL₀, hK₁_nonneg, htest.differentiable, htest.norm_grad_le, fun x y ↦ ?_⟩,
      hL₂, htest.contDiff_three, htest.lipschitz_hessian⟩
    rw [min_mul_of_nonneg _ _ (norm_nonneg (x - y))]
    exact le_min (htest.lipschitz_grad x y) (htest.norm_gradient_sub_le_sqrt x y)
  have hν_K₁ : |ν| * K₁ < μ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hK₁_le_L₁ (abs_nonneg ν)) hν
  refine (symmetricApprox_bias_explicit_le htrain htest_K₁ hinner hν_K₁ hν_ne θ).trans ?_
  have hbracket :
      L₀ * L₂ / (2 * μ ^ 2) + K₁ ^ 2 / μ ^ 2 +
        3 * L₀ * K₁ * LHat₂ / (2 * μ ^ 3) + L₀ ^ 2 * LHat₃ / (6 * μ ^ 3) +
        L₀ ^ 2 * LHat₂ ^ 2 / (2 * μ ^ 4) ≤
      (5 / 2 : ℝ) * (L₀ / μ) *
        (L₂ / μ + (L₁ * LHat₂ + L₀ * LHat₃) / μ ^ 2 + (L₀ * LHat₂ ^ 2) / μ ^ 3) := by
    have hdiff_nonneg : 0 ≤ (2 * L₀ * L₂ - K₁ ^ 2) / μ ^ 2 +
        L₀ * (5 * L₁ - 3 * K₁) * LHat₂ / (2 * μ ^ 3) +
        (7 * L₀ ^ 2 * LHat₃) / (3 * μ ^ 3) + (2 * L₀ ^ 2 * LHat₂ ^ 2) / μ ^ 4 := by
      have : 0 ≤ 2 * L₀ * L₂ - K₁ ^ 2 := sub_nonneg.mpr hK₁_sq
      have : 0 ≤ 5 * L₁ - 3 * K₁ := by linarith
      positivity
    have halg : (5 / 2 : ℝ) * (L₀ / μ) *
        (L₂ / μ + (L₁ * LHat₂ + L₀ * LHat₃) / μ ^ 2 + (L₀ * LHat₂ ^ 2) / μ ^ 3) -
        (L₀ * L₂ / (2 * μ ^ 2) + K₁ ^ 2 / μ ^ 2 +
          3 * L₀ * K₁ * LHat₂ / (2 * μ ^ 3) + L₀ ^ 2 * LHat₃ / (6 * μ ^ 3) +
          L₀ ^ 2 * LHat₂ ^ 2 / (2 * μ ^ 4)) =
        (2 * L₀ * L₂ - K₁ ^ 2) / μ ^ 2 + L₀ * (5 * L₁ - 3 * K₁) * LHat₂ / (2 * μ ^ 3) +
          (7 * L₀ ^ 2 * LHat₃) / (3 * μ ^ 3) + (2 * L₀ ^ 2 * LHat₂ ^ 2) / μ ^ 4 := by
      field_simp [hμ.ne']; ring
    linarith
  exact (mul_le_mul_of_nonneg_left hbracket (by positivity)).trans_eq (by ring)

/-- Fixed-parameter `O(lam * ν ^ 2)` asymptotic rate of the symmetric meta-gradient estimator as
`ν → 0` through `ν ≠ 0`. -/
theorem symmetricApprox_bias_isBigO {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ : ℝ}
    {f fHat : H → ℝ} (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (θ : H) :
    (fun ν ↦ gradient (bmamlTaskObj f fHat lam) θ - symmetricApprox f fHat lam ν θ) =O[𝓝[≠] 0]
      (fun ν ↦ lam * ν ^ 2) := by
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
  have hev_lt : ∀ᶠ ν : ℝ in 𝓝[≠] 0, |ν| * L₁ < μ :=
    nhdsWithin_le_nhds (((continuous_abs.mul continuous_const).tendsto 0).eventually
      (gt_mem_nhds (by simpa using hμ : |(0 : ℝ)| * L₁ < μ)))
  refine IsBigO.of_bound ((5 / 2 : ℝ) * (L₀ / μ) ^ 2 *
    (L₂ / μ + (L₁ * LHat₂ + L₀ * LHat₃) / μ ^ 2 + (L₀ * LHat₂ ^ 2) / μ ^ 3)) ?_
  filter_upwards [hev_lt, self_mem_nhdsWithin] with ν hν hν_ne
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ν)]
  linarith [symmetricApprox_bias_le htrain htest hinner hν hν_ne θ]

end Complete
end SymmetricBias

/-! ### Inexact Inner-Solver Error Propagation and Optimal Perturbation Rates -/

section InexactSolverAndOptimalRates

/-- Curvature constant `(L₀ / μ) * (L₁ / μ + (L₀ * LHat₂) / (2 * μ ^ 2))` governing the forward
finite-difference bias bound. -/
noncomputable def forwardBiasConst (L₀ L₁ LHat₂ μ : ℝ) : ℝ :=
  (L₀ / μ) * (L₁ / μ + (L₀ * LHat₂) / (2 * μ ^ 2))
theorem forwardBiasConst_def : forwardBiasConst =
    fun L₀ L₁ LHat₂ μ : ℝ ↦ (L₀ / μ) * (L₁ / μ + (L₀ * LHat₂) / (2 * μ ^ 2)) := by rfl
@[simp, grind =] theorem forwardBiasConst_apply (L₀ L₁ LHat₂ μ : ℝ) :
    forwardBiasConst L₀ L₁ LHat₂ μ = (L₀ / μ) * (L₁ / μ + (L₀ * LHat₂) / (2 * μ ^ 2)) := by rfl

/-- Curvature constant governing the Landau–Kolmogorov-refined symmetric finite-difference bias
bound. -/
noncomputable def symmetricBiasConst (L₀ L₁ L₂ LHat₂ LHat₃ μ : ℝ) : ℝ :=
  (5 / 2 : ℝ) * (L₀ / μ) ^ 2 *
    (L₂ / μ + (L₁ * LHat₂ + L₀ * LHat₃) / μ ^ 2 + (L₀ * LHat₂ ^ 2) / μ ^ 3)
theorem symmetricBiasConst_def : symmetricBiasConst = fun L₀ L₁ L₂ LHat₂ LHat₃ μ : ℝ ↦
    (5 / 2 : ℝ) * (L₀ / μ) ^ 2 *
      (L₂ / μ + (L₁ * LHat₂ + L₀ * LHat₃) / μ ^ 2 + (L₀ * LHat₂ ^ 2) / μ ^ 3) := by rfl
@[simp, grind =] theorem symmetricBiasConst_apply (L₀ L₁ L₂ LHat₂ LHat₃ μ : ℝ) :
    symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ = (5 / 2 : ℝ) * (L₀ / μ) ^ 2 *
      (L₂ / μ + (L₁ * LHat₂ + L₀ * LHat₃) / μ ^ 2 + (L₀ * LHat₂ ^ 2) / μ ^ 3) := by rfl

private lemma integral_norm_sub_le_add {Ω H : Type*} [MeasurableSpace Ω] {μ_alg : Measure Ω}
    [IsProbabilityMeasure μ_alg] [NormedAddCommGroup H] (gF gApprox : H)
    (gEst : Ω → H) (hint : Integrable (fun ω ↦ gEst ω - gApprox) μ_alg) :
    Integrable (fun ω ↦ gF - gEst ω) μ_alg ∧
      (∫ ω, ‖gF - gEst ω‖ ∂μ_alg) ≤ ‖gF - gApprox‖ + ∫ ω, ‖gEst ω - gApprox‖ ∂μ_alg := by
  have htot : (fun ω ↦ gF - gEst ω) = fun ω ↦ (gF - gApprox) - (gEst ω - gApprox) := by
    ext ω; abel
  have hint_tot : Integrable (fun ω ↦ gF - gEst ω) μ_alg := by
    rw [htot]; exact (integrable_const (gF - gApprox)).sub hint
  refine ⟨hint_tot, (integral_mono hint_tot.norm ((integrable_const ‖gF - gApprox‖).add hint.norm)
    fun ω ↦ ?_).trans_eq ?_⟩
  · simp only [Pi.add_apply]; rw [show gF - gEst ω = (gF - gApprox) - (gEst ω - gApprox) by abel]
    exact norm_sub_le (gF - gApprox) (gEst ω - gApprox)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hint.norm, integral_const, probReal_univ, one_smul]

private lemma forward_sqrt_delta_eq {lam C₁ ν δ c_ν : ℝ} (hδ : 0 < δ) (hc_ν : 0 < c_ν)
    (hν_eq : ν = c_ν * Real.sqrt δ) :
    0 < ν ∧ |lam| * (C₁ * |ν| + (2 * δ) / |ν|) =
      |lam| * (C₁ * c_ν + 2 / c_ν) * Real.sqrt δ := by
  have hsqrt : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hν_pos : 0 < ν := by rw [hν_eq]; positivity
  refine ⟨hν_pos, ?_⟩; rw [abs_of_pos hν_pos, hν_eq]
  have hdiv : (2 * δ) / (c_ν * Real.sqrt δ) = (2 / c_ν) * Real.sqrt δ := by
    nth_rw 1 [(Real.mul_self_sqrt hδ.le).symm]; field_simp [hc_ν.ne', hsqrt.ne']
  rw [hdiv]; ring

private lemma symmetric_rpow_two_thirds_eq {lam C₂ ν δ c_ν : ℝ} (hδ : 0 < δ) (hc_ν : 0 < c_ν)
    (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ)) :
    0 < ν ∧ |lam| * (C₂ * ν ^ 2 + δ / |ν|) =
      |lam| * (C₂ * c_ν ^ 2 + 1 / c_ν) * δ ^ (2 / 3 : ℝ) := by
  have hr : 0 < δ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hδ (1 / 3)
  have hν_pos : 0 < ν := by rw [hν_eq]; positivity
  refine ⟨hν_pos, ?_⟩
  have hsq : ν ^ 2 = c_ν ^ 2 * δ ^ (2 / 3 : ℝ) := by
    rw [hν_eq, mul_pow, sq (δ ^ (1 / 3 : ℝ)), ← Real.rpow_add hδ]; norm_num
  have hdiv : δ / |ν| = (1 / c_ν) * δ ^ (2 / 3 : ℝ) := by
    rw [abs_of_pos hν_pos, hν_eq]
    have hδ1 : δ = δ ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hδ]; norm_num
    nth_rw 1 [hδ1]; field_simp [hc_ν.ne', hr.ne']
  rw [hsq, hdiv]; ring

private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 < x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  calc (x ^ (1 / 3 : ℝ)) ^ 3 = x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) := by ring
    _ = x ^ ((1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    _ = x := by norm_num

private lemma optimal_cube_root_balance {lam δ C₃ ν : ℝ} (hδ : 0 < δ) (hC₃ : 0 < C₃)
    (hν_eq : ν = (3 * δ / C₃) ^ (1 / 3 : ℝ)) :
    0 < ν ∧ |lam| * ((C₃ / 6) * ν ^ 2 + δ / |ν|) =
      (|lam| / 2) * (3 * δ) ^ (2 / 3 : ℝ) * C₃ ^ (1 / 3 : ℝ) := by
  have hν_pos : 0 < ν := by rw [hν_eq]; exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨hν_pos, ?_⟩
  set u := (3 * δ) ^ (1 / 3 : ℝ); set v := C₃ ^ (1 / 3 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hC₃ _
  have hu3 : u ^ 3 = 3 * δ := rpow_one_third_cubed (by positivity)
  have hv3 : v ^ 3 = C₃ := rpow_one_third_cubed hC₃
  have hu2 : (3 * δ) ^ (2 / 3 : ℝ) = u ^ 2 := by
    rw [sq u, ← Real.rpow_add (by positivity)]; norm_num
  rw [abs_of_pos hν_pos, show ν = u / v by rw [hν_eq, Real.div_rpow (by positivity) hC₃.le],
    hu2, ← hv3, show δ = u ^ 3 / 3 by linarith]
  field_simp [hu_pos.ne', hv_pos.ne']; ring

section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inexactForwardEst_sub_forwardApprox_eq (f fHat : H → ℝ) (lam ν : ℝ)
    (θ φNu φZero : H) :
    inexactForwardEst lam ν φNu φZero - forwardApprox f fHat lam ν θ =
      (-lam) • (ν⁻¹ • ((φNu - perturbedSol f fHat lam ν θ) -
        (φZero - perturbedSol f fHat lam 0 θ))) := by
  rw [inexactForwardEst_apply, forwardApprox_apply, ← perturbedSol_zero f fHat lam θ]
  simp only [smul_sub, neg_smul]; abel

private lemma inexactSymmetricEst_sub_symmetricApprox_eq (f fHat : H → ℝ) (lam ν : ℝ)
    (θ φPos φNeg : H) :
    inexactSymmetricEst lam ν φPos φNeg - symmetricApprox f fHat lam ν θ =
      (-lam) • ((2 * ν)⁻¹ • ((φPos - perturbedSol f fHat lam ν θ) -
        (φNeg - perturbedSol f fHat lam (-ν) θ))) := by
  rw [inexactSymmetricEst_apply, symmetricApprox_apply]; simp only [smul_sub, neg_smul]; abel

private lemma mul_norm_inexactForwardEst_sub_le (f fHat : H → ℝ) (lam ν : ℝ) (hν_ne : ν ≠ 0)
    (θ φNu φZero : H) :
    |ν| * ‖inexactForwardEst lam ν φNu φZero - forwardApprox f fHat lam ν θ‖ ≤
      |lam| * (‖φNu - perturbedSol f fHat lam ν θ‖ + ‖φZero - perturbedSol f fHat lam 0 θ‖) := by
  rw [← Real.norm_eq_abs ν, ← norm_smul, inexactForwardEst_sub_forwardApprox_eq,
    smul_comm ν (-lam), smul_inv_smul₀ hν_ne, norm_smul, Real.norm_eq_abs, abs_neg]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg lam)

private lemma two_mul_norm_inexactSymmetricEst_sub_le (f fHat : H → ℝ) (lam ν : ℝ)
    (hν_ne : ν ≠ 0) (θ φPos φNeg : H) :
    (2 * |ν|) * ‖inexactSymmetricEst lam ν φPos φNeg - symmetricApprox f fHat lam ν θ‖ ≤
      |lam| * (‖φPos - perturbedSol f fHat lam ν θ‖ +
        ‖φNeg - perturbedSol f fHat lam (-ν) θ‖) := by
  have h2ν_ne : 2 * ν ≠ 0 := mul_ne_zero two_ne_zero hν_ne
  rw [show 2 * |ν| = ‖2 * ν‖ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)],
    ← norm_smul, inexactSymmetricEst_sub_symmetricApprox_eq, smul_comm (2 * ν) (-lam),
    smul_inv_smul₀ h2ν_ne, norm_smul, Real.norm_eq_abs, abs_neg]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg lam)

/-- Deterministic inner-solver error bound for the forward estimator (`ν ≠ 0`). -/
theorem inexactForwardEst_sub_forwardApprox_norm_le {f fHat : H → ℝ} {lam ν δ : ℝ}
    {θ φNu φZero : H} (hν_ne : ν ≠ 0) (hNu : IsApproxPerturbedSol f fHat lam ν δ θ φNu)
    (hZero : IsApproxPerturbedSol f fHat lam 0 δ θ φZero) :
    ‖inexactForwardEst lam ν φNu φZero - forwardApprox f fHat lam ν θ‖ ≤
      (2 * |lam| * δ) / |ν| := by
  rw [isApproxPerturbedSol_iff] at hNu hZero
  rw [le_div_iff₀ (abs_pos.mpr hν_ne), mul_comm _ |ν|]
  exact ((mul_norm_inexactForwardEst_sub_le f fHat lam ν hν_ne θ φNu φZero).trans
    (mul_le_mul_of_nonneg_left (add_le_add hNu hZero) (abs_nonneg lam))).trans_eq (by ring)

/-- Deterministic inner-solver error bound for the symmetric estimator (`ν ≠ 0`). -/
theorem inexactSymmetricEst_sub_symmetricApprox_norm_le {f fHat : H → ℝ} {lam ν δ : ℝ}
    {θ φPos φNeg : H} (hν_ne : ν ≠ 0) (hPos : IsApproxPerturbedSol f fHat lam ν δ θ φPos)
    (hNeg : IsApproxPerturbedSol f fHat lam (-ν) δ θ φNeg) :
    ‖inexactSymmetricEst lam ν φPos φNeg - symmetricApprox f fHat lam ν θ‖ ≤
      (|lam| * δ) / |ν| := by
  rw [isApproxPerturbedSol_iff] at hPos hNeg
  rw [← mul_div_mul_left (|lam| * δ) |ν| two_ne_zero,
    le_div_iff₀ (mul_pos zero_lt_two (abs_pos.mpr hν_ne)), mul_comm _ (2 * |ν|)]
  exact ((two_mul_norm_inexactSymmetricEst_sub_le f fHat lam ν hν_ne θ φPos φNeg).trans
    (mul_le_mul_of_nonneg_left (add_le_add hPos hNeg) (abs_nonneg lam))).trans_eq (by ring)

/-- Bochner integrability of the stochastic forward solver-error vector when `φNu` and `φZero`
are a.e. strongly measurable. -/
theorem integrable_inexactForwardEst_sub_forwardApprox {Ω : Type*} [MeasurableSpace Ω]
    {μ_alg : Measure Ω} {f fHat : H → ℝ} {lam ν δ : ℝ} {θ : H} {φNu φZero : Ω → H}
    (hmeasNu : AEStronglyMeasurable φNu μ_alg) (hmeasZero : AEStronglyMeasurable φZero μ_alg)
    (hNu : IsStochasticApproxPerturbedSol μ_alg f fHat lam ν δ θ φNu)
    (hZero : IsStochasticApproxPerturbedSol μ_alg f fHat lam 0 δ θ φZero) :
    Integrable (fun ω ↦ inexactForwardEst lam ν (φNu ω) (φZero ω) -
      forwardApprox f fHat lam ν θ) μ_alg := by
  rw [isStochasticApproxPerturbedSol_iff] at hNu hZero
  have iNu := (integrable_norm_iff (hmeasNu.sub aestronglyMeasurable_const)).mp hNu.1
  have iZero := (integrable_norm_iff (hmeasZero.sub aestronglyMeasurable_const)).mp hZero.1
  rw [funext fun ω ↦ inexactForwardEst_sub_forwardApprox_eq f fHat lam ν θ (φNu ω) (φZero ω)]
  exact ((iNu.sub iZero).smul ν⁻¹).smul (-lam)

/-- Bochner integrability of the stochastic symmetric solver-error vector when `φPos` and `φNeg`
are a.e. strongly measurable. -/
theorem integrable_inexactSymmetricEst_sub_symmetricApprox {Ω : Type*} [MeasurableSpace Ω]
    {μ_alg : Measure Ω} {f fHat : H → ℝ} {lam ν δ : ℝ} {θ : H} {φPos φNeg : Ω → H}
    (hmeasPos : AEStronglyMeasurable φPos μ_alg) (hmeasNeg : AEStronglyMeasurable φNeg μ_alg)
    (hPos : IsStochasticApproxPerturbedSol μ_alg f fHat lam ν δ θ φPos)
    (hNeg : IsStochasticApproxPerturbedSol μ_alg f fHat lam (-ν) δ θ φNeg) :
    Integrable (fun ω ↦ inexactSymmetricEst lam ν (φPos ω) (φNeg ω) -
      symmetricApprox f fHat lam ν θ) μ_alg := by
  rw [isStochasticApproxPerturbedSol_iff] at hPos hNeg
  have iPos := (integrable_norm_iff (hmeasPos.sub aestronglyMeasurable_const)).mp hPos.1
  have iNeg := (integrable_norm_iff (hmeasNeg.sub aestronglyMeasurable_const)).mp hNeg.1
  rw [funext fun ω ↦ inexactSymmetricEst_sub_symmetricApprox_eq f fHat lam ν θ (φPos ω) (φNeg ω)]
  exact ((iPos.sub iNeg).smul (2 * ν)⁻¹).smul (-lam)

/-- Expected inner-solver error bound `(2 * |lam| * δ) / |ν|` for the stochastic inexact forward
estimator (`ν ≠ 0`). -/
theorem integral_norm_inexactForwardEst_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ_alg : Measure Ω}
    {f fHat : H → ℝ} {lam ν δ : ℝ} {θ : H} {φNu φZero : Ω → H} (hν_ne : ν ≠ 0)
    (hmeasNu : AEStronglyMeasurable φNu μ_alg) (hmeasZero : AEStronglyMeasurable φZero μ_alg)
    (hNu : IsStochasticApproxPerturbedSol μ_alg f fHat lam ν δ θ φNu)
    (hZero : IsStochasticApproxPerturbedSol μ_alg f fHat lam 0 δ θ φZero) :
    (∫ ω, ‖inexactForwardEst lam ν (φNu ω) (φZero ω) - forwardApprox f fHat lam ν θ‖ ∂μ_alg) ≤
      (2 * |lam| * δ) / |ν| := by
  have hint := (integrable_inexactForwardEst_sub_forwardApprox hmeasNu hmeasZero hNu hZero).norm
  rw [isStochasticApproxPerturbedSol_iff] at hNu hZero
  rw [le_div_iff₀ (abs_pos.mpr hν_ne), mul_comm _ |ν|, ← integral_const_mul]
  have hmono := integral_mono (hint.const_mul |ν|) ((hNu.1.add hZero.1).const_mul |lam|)
    fun ω ↦ by
      simpa only [Pi.add_apply] using
        mul_norm_inexactForwardEst_sub_le f fHat lam ν hν_ne θ (φNu ω) (φZero ω)
  have hrhs : (∫ ω, |lam| * ((fun ω ↦ ‖φNu ω - perturbedSol f fHat lam ν θ‖) +
      fun ω ↦ ‖φZero ω - perturbedSol f fHat lam 0 θ‖) ω ∂μ_alg) =
      |lam| * ((∫ ω, ‖φNu ω - perturbedSol f fHat lam ν θ‖ ∂μ_alg) +
        ∫ ω, ‖φZero ω - perturbedSol f fHat lam 0 θ‖ ∂μ_alg) := by
    rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add hNu.1 hZero.1]
  exact ((hmono.trans_eq hrhs).trans (mul_le_mul_of_nonneg_left (add_le_add hNu.2 hZero.2)
    (abs_nonneg lam))).trans_eq (by ring)

/-- Expected inner-solver error bound `(|lam| * δ) / |ν|` for the stochastic inexact symmetric
estimator (`ν ≠ 0`). -/
theorem integral_norm_inexactSymmetricEst_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ_alg : Measure Ω} {f fHat : H → ℝ} {lam ν δ : ℝ} {θ : H} {φPos φNeg : Ω → H}
    (hν_ne : ν ≠ 0) (hmeasPos : AEStronglyMeasurable φPos μ_alg)
    (hmeasNeg : AEStronglyMeasurable φNeg μ_alg)
    (hPos : IsStochasticApproxPerturbedSol μ_alg f fHat lam ν δ θ φPos)
    (hNeg : IsStochasticApproxPerturbedSol μ_alg f fHat lam (-ν) δ θ φNeg) :
    (∫ ω, ‖inexactSymmetricEst lam ν (φPos ω) (φNeg ω) - symmetricApprox f fHat lam ν θ‖ ∂μ_alg) ≤
      (|lam| * δ) / |ν| := by
  have hint :=
    (integrable_inexactSymmetricEst_sub_symmetricApprox hmeasPos hmeasNeg hPos hNeg).norm
  rw [isStochasticApproxPerturbedSol_iff] at hPos hNeg
  rw [← mul_div_mul_left (|lam| * δ) |ν| two_ne_zero,
    le_div_iff₀ (mul_pos zero_lt_two (abs_pos.mpr hν_ne)), mul_comm _ (2 * |ν|),
    ← integral_const_mul]
  have hmono := integral_mono (hint.const_mul (2 * |ν|)) ((hPos.1.add hNeg.1).const_mul |lam|)
    fun ω ↦ by
      simpa only [Pi.add_apply] using
        two_mul_norm_inexactSymmetricEst_sub_le f fHat lam ν hν_ne θ (φPos ω) (φNeg ω)
  have hrhs : (∫ ω, |lam| * ((fun ω ↦ ‖φPos ω - perturbedSol f fHat lam ν θ‖) +
      fun ω ↦ ‖φNeg ω - perturbedSol f fHat lam (-ν) θ‖) ω ∂μ_alg) =
      |lam| * ((∫ ω, ‖φPos ω - perturbedSol f fHat lam ν θ‖ ∂μ_alg) +
        ∫ ω, ‖φNeg ω - perturbedSol f fHat lam (-ν) θ‖ ∂μ_alg) := by
    rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add hPos.1 hNeg.1]
  exact ((hmono.trans_eq hrhs).trans (mul_le_mul_of_nonneg_left (add_le_add hPos.2 hNeg.2)
    (abs_nonneg lam))).trans_eq (by ring)

end InnerProduct

section Complete
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Combined deterministic forward total-bias bound for general `ν ≠ 0` and solver accuracy
`δ`. -/
theorem inexactForwardEst_total_bias_le {L₀ L₁ LHat₁ LHat₂ lam μ ν δ : ℝ} {f fHat : H → ℝ}
    {θ φNu φZero : H} (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hν : |ν| * L₁ < μ) (hν_ne : ν ≠ 0)
    (hNu : IsApproxPerturbedSol f fHat lam ν δ θ φNu)
    (hZero : IsApproxPerturbedSol f fHat lam 0 δ θ φZero) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - inexactForwardEst lam ν φNu φZero‖ ≤
      |lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * |ν| + (2 * δ) / |ν|) := by
  have h1 := forwardApprox_bias_le htrain htest hinner hν hν_ne θ
  have h2 : ‖forwardApprox f fHat lam ν θ - inexactForwardEst lam ν φNu φZero‖ ≤
      (2 * |lam| * δ) / |ν| := by
    rw [norm_sub_rev]; exact inexactForwardEst_sub_forwardApprox_norm_le hν_ne hNu hZero
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans_eq
    (by simp only [forwardBiasConst_apply]; ring)

/-- Forward total-bias `O(|lam| * δ ^ (1 / 2))` bound for `ν = c_ν * Real.sqrt δ` (`0 < δ`,
`0 < c_ν`, `|ν| * L₁ < μ`). -/
theorem inexactForwardEst_total_bias_sqrt_delta {L₀ L₁ LHat₁ LHat₂ lam μ ν δ c_ν : ℝ}
    {f fHat : H → ℝ} {θ φNu φZero : H} (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * Real.sqrt δ) (hν : |ν| * L₁ < μ)
    (hNu : IsApproxPerturbedSol f fHat lam ν δ θ φNu)
    (hZero : IsApproxPerturbedSol f fHat lam 0 δ θ φZero) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - inexactForwardEst lam ν φNu φZero‖ ≤
      |lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * c_ν + 2 / c_ν) * Real.sqrt δ := by
  obtain ⟨hν_pos, heq⟩ :=
    forward_sqrt_delta_eq (lam := lam) (C₁ := forwardBiasConst L₀ L₁ LHat₂ μ) hδ hc_ν hν_eq
  exact (inexactForwardEst_total_bias_le htrain htest hinner hν hν_pos.ne' hNu hZero).trans_eq heq

/-- Exact optimal perturbation-scale forward total-bias bound at
`ν = Real.sqrt (2 * δ / forwardBiasConst L₀ L₁ LHat₂ μ)`. -/
theorem inexactForwardEst_total_bias_optimal_nu {L₀ L₁ LHat₁ LHat₂ lam μ ν δ : ℝ}
    {f fHat : H → ℝ} {θ φNu φZero : H} (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hδ : 0 < δ) (hC : 0 < forwardBiasConst L₀ L₁ LHat₂ μ)
    (hν_eq : ν = Real.sqrt (2 * δ / forwardBiasConst L₀ L₁ LHat₂ μ)) (hν : |ν| * L₁ < μ)
    (hNu : IsApproxPerturbedSol f fHat lam ν δ θ φNu)
    (hZero : IsApproxPerturbedSol f fHat lam 0 δ θ φZero) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - inexactForwardEst lam ν φNu φZero‖ ≤
      2 * |lam| * Real.sqrt (2 * forwardBiasConst L₀ L₁ LHat₂ μ * δ) := by
  set C₁ := forwardBiasConst L₀ L₁ LHat₂ μ; set c_ν := Real.sqrt (2 / C₁)
  have hc_ν : 0 < c_ν := Real.sqrt_pos.mpr (div_pos zero_lt_two hC)
  have hν_c : ν = c_ν * Real.sqrt δ := by
    rw [hν_eq, show 2 * δ / C₁ = (2 / C₁) * δ by ring, Real.sqrt_mul (by positivity)]
  refine (inexactForwardEst_total_bias_sqrt_delta htrain htest hinner hδ hc_ν hν_c hν hNu
    hZero).trans_eq ?_
  have hc_sq : c_ν * c_ν = 2 / C₁ := Real.mul_self_sqrt (div_nonneg zero_le_two hC.le)
  have h1 : 2 / c_ν = C₁ * c_ν :=
    (div_eq_iff hc_ν.ne').mpr (by rw [mul_assoc, hc_sq]; field_simp [hC.ne'])
  have h2 : C₁ * c_ν = Real.sqrt 2 * Real.sqrt C₁ := by
    have hsc_ne : Real.sqrt C₁ ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    rw [show c_ν = Real.sqrt 2 / Real.sqrt C₁ from Real.sqrt_div zero_le_two C₁]
    nth_rw 1 [(Real.mul_self_sqrt hC.le).symm]; field_simp [hsc_ne]
  have hrhs : Real.sqrt (2 * C₁ * δ) = Real.sqrt 2 * Real.sqrt C₁ * Real.sqrt δ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
  change |lam| * (C₁ * c_ν + 2 / c_ν) * Real.sqrt δ = 2 * |lam| * Real.sqrt (2 * C₁ * δ)
  rw [h1, h2, hrhs]; ring

/-- Combined stochastic forward total-bias bound for general `ν ≠ 0` over a probability space. -/
theorem integral_inexactForwardEst_total_bias_le {Ω : Type*} [MeasurableSpace Ω]
    {μ_alg : Measure Ω} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ LHat₁ LHat₂ lam μ ν δ : ℝ} {f fHat : H → ℝ} {θ : H} {φNu φZero : Ω → H}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hinner : IsInnerStronglyConvex lam μ fHat) (hν : |ν| * L₁ < μ) (hν_ne : ν ≠ 0)
    (hmeasNu : AEStronglyMeasurable φNu μ_alg) (hmeasZero : AEStronglyMeasurable φZero μ_alg)
    (hNu : IsStochasticApproxPerturbedSol μ_alg f fHat lam ν δ θ φNu)
    (hZero : IsStochasticApproxPerturbedSol μ_alg f fHat lam 0 δ θ φZero) :
    Integrable (fun ω ↦ gradient (bmamlTaskObj f fHat lam) θ -
        inexactForwardEst lam ν (φNu ω) (φZero ω)) μ_alg ∧
      (∫ ω, ‖gradient (bmamlTaskObj f fHat lam) θ -
          inexactForwardEst lam ν (φNu ω) (φZero ω)‖ ∂μ_alg) ≤
        |lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * |ν| + (2 * δ) / |ν|) := by
  obtain ⟨hint, hsplit⟩ := integral_norm_sub_le_add (μ_alg := μ_alg)
    (gradient (bmamlTaskObj f fHat lam) θ) (forwardApprox f fHat lam ν θ)
    (fun ω ↦ inexactForwardEst lam ν (φNu ω) (φZero ω))
    (integrable_inexactForwardEst_sub_forwardApprox hmeasNu hmeasZero hNu hZero)
  refine ⟨hint, (hsplit.trans (add_le_add
    (forwardApprox_bias_le htrain htest hinner hν hν_ne θ)
    (integral_norm_inexactForwardEst_sub_le hν_ne hmeasNu hmeasZero hNu hZero))).trans_eq ?_⟩
  simp only [forwardBiasConst_apply]; ring

/-- Stochastic expectation counterpart of `inexactForwardEst_total_bias_sqrt_delta`. -/
theorem integral_inexactForwardEst_total_bias_sqrt_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ_alg : Measure Ω} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ LHat₁ LHat₂ lam μ ν δ c_ν : ℝ} {f fHat : H → ℝ} {θ : H} {φNu φZero : Ω → H}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hinner : IsInnerStronglyConvex lam μ fHat) (hδ : 0 < δ) (hc_ν : 0 < c_ν)
    (hν_eq : ν = c_ν * Real.sqrt δ) (hν : |ν| * L₁ < μ)
    (hmeasNu : AEStronglyMeasurable φNu μ_alg) (hmeasZero : AEStronglyMeasurable φZero μ_alg)
    (hNu : IsStochasticApproxPerturbedSol μ_alg f fHat lam ν δ θ φNu)
    (hZero : IsStochasticApproxPerturbedSol μ_alg f fHat lam 0 δ θ φZero) :
    (∫ ω, ‖gradient (bmamlTaskObj f fHat lam) θ -
        inexactForwardEst lam ν (φNu ω) (φZero ω)‖ ∂μ_alg) ≤
      |lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * c_ν + 2 / c_ν) * Real.sqrt δ := by
  obtain ⟨hν_pos, heq⟩ :=
    forward_sqrt_delta_eq (lam := lam) (C₁ := forwardBiasConst L₀ L₁ LHat₂ μ) hδ hc_ν hν_eq
  exact (integral_inexactForwardEst_total_bias_le htrain htest hinner hν hν_pos.ne' hmeasNu
    hmeasZero hNu hZero).2.trans_eq heq

/-- Combined deterministic symmetric total-bias bound for general `ν ≠ 0` and solver accuracy `δ`.
-/
theorem inexactSymmetricEst_total_bias_le {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ν δ : ℝ}
    {f fHat : H → ℝ} {θ φPos φNeg : H} (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hν : |ν| * L₁ < μ) (hν_ne : ν ≠ 0)
    (hPos : IsApproxPerturbedSol f fHat lam ν δ θ φPos)
    (hNeg : IsApproxPerturbedSol f fHat lam (-ν) δ θ φNeg) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - inexactSymmetricEst lam ν φPos φNeg‖ ≤
      |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * ν ^ 2 + δ / |ν|) := by
  have h1 := symmetricApprox_bias_le htrain htest hinner hν hν_ne θ
  have h2 : ‖symmetricApprox f fHat lam ν θ - inexactSymmetricEst lam ν φPos φNeg‖ ≤
      (|lam| * δ) / |ν| := by
    rw [norm_sub_rev]; exact inexactSymmetricEst_sub_symmetricApprox_norm_le hν_ne hPos hNeg
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans_eq
    (by simp only [symmetricBiasConst_apply]; ring)

/-- Symmetric total-bias `O(|lam| * δ ^ (2 / 3))` bound for `ν = c_ν * δ ^ (1 / 3 : ℝ)`. -/
theorem inexactSymmetricEst_total_bias_rpow_two_thirds
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ν δ c_ν : ℝ}
    {f fHat : H → ℝ} {θ φPos φNeg : H} (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ)) (hν : |ν| * L₁ < μ)
    (hPos : IsApproxPerturbedSol f fHat lam ν δ θ φPos)
    (hNeg : IsApproxPerturbedSol f fHat lam (-ν) δ θ φNeg) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - inexactSymmetricEst lam ν φPos φNeg‖ ≤
      |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * c_ν ^ 2 + 1 / c_ν) *
        δ ^ (2 / 3 : ℝ) := by
  obtain ⟨hν_pos, heq⟩ := symmetric_rpow_two_thirds_eq (lam := lam)
    (C₂ := symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ) hδ hc_ν hν_eq
  exact (inexactSymmetricEst_total_bias_le htrain htest hinner hν hν_pos.ne' hPos
    hNeg).trans_eq heq

/-- Optimal symmetric perturbation scale `ν = (3 * δ / C₃) ^ (1 / 3 : ℝ)` for a `C^3` solution
path with third-derivative bound `0 < C₃`. -/
theorem inexactSymmetricEst_total_bias_of_contDiff_three_optimal_nu
    {L₀ L₁ LHat₁ LHat₂ lam μ ν δ C₃ : ℝ} {f fHat : H → ℝ} {θ φPos φNeg : H}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hinner : IsInnerStronglyConvex lam μ fHat) (hδ : 0 < δ) (hC₃ : 0 < C₃)
    (hν_eq : ν = (3 * δ / C₃) ^ (1 / 3 : ℝ))
    (hz : ∀ ξ ∈ Icc (-|ν|) |ν|, ContDiffAt ℝ 3 (fun s ↦ perturbedSol f fHat lam s θ) ξ)
    (hbound : ∀ ξ ∈ Icc (-|ν|) |ν|,
      ‖iteratedDeriv 3 (fun s ↦ perturbedSol f fHat lam s θ) ξ‖ ≤ C₃)
    (hPos : IsApproxPerturbedSol f fHat lam ν δ θ φPos)
    (hNeg : IsApproxPerturbedSol f fHat lam (-ν) δ θ φNeg) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - inexactSymmetricEst lam ν φPos φNeg‖ ≤
      (|lam| / 2) * (3 * δ) ^ (2 / 3 : ℝ) * C₃ ^ (1 / 3 : ℝ) := by
  obtain ⟨hν_pos, hbal⟩ := optimal_cube_root_balance (lam := lam) hδ hC₃ hν_eq
  have h1 : ‖gradient (bmamlTaskObj f fHat lam) θ - symmetricApprox f fHat lam ν θ‖ ≤
      |lam| * ν ^ 2 * C₃ / 6 := by
    rw [gradient_bmamlTaskObj_eq_neg_smul_deriv_perturbedSol hinner htrain htest θ,
      symmetricApprox_apply]
    exact symmetricApprox_bias_le_of_contDiff_three hν_pos.ne' hz hbound
  have h2 : ‖symmetricApprox f fHat lam ν θ - inexactSymmetricEst lam ν φPos φNeg‖ ≤
      (|lam| * δ) / |ν| := by
    rw [norm_sub_rev]; exact inexactSymmetricEst_sub_symmetricApprox_norm_le hν_pos.ne' hPos hNeg
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans_eq
    ((by ring : |lam| * ν ^ 2 * C₃ / 6 + (|lam| * δ) / |ν| =
      |lam| * ((C₃ / 6) * ν ^ 2 + δ / |ν|)).trans hbal)

/-- Exact optimal perturbation-scale symmetric total-bias bound under `TrainHigherRegularity` and
`TestHigherRegularity` with `C₃ = 6 * symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ > 0`. -/
theorem inexactSymmetricEst_total_bias_optimal_nu
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ν δ C₃ : ℝ} {f fHat : H → ℝ} {θ φPos φNeg : H}
    (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hδ : 0 < δ) (hC₃_eq : C₃ = 6 * symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ) (hC₃ : 0 < C₃)
    (hν_eq : ν = (3 * δ / C₃) ^ (1 / 3 : ℝ)) (hν : |ν| * L₁ < μ)
    (hPos : IsApproxPerturbedSol f fHat lam ν δ θ φPos)
    (hNeg : IsApproxPerturbedSol f fHat lam (-ν) δ θ φNeg) :
    ‖gradient (bmamlTaskObj f fHat lam) θ - inexactSymmetricEst lam ν φPos φNeg‖ ≤
      (|lam| / 2) * (3 * δ) ^ (2 / 3 : ℝ) * C₃ ^ (1 / 3 : ℝ) := by
  obtain ⟨hν_pos, hbal⟩ := optimal_cube_root_balance (lam := lam) hδ hC₃ hν_eq
  refine (inexactSymmetricEst_total_bias_le htrain htest hinner hν hν_pos.ne' hPos
    hNeg).trans_eq ?_
  rwa [show symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ = C₃ / 6 by linarith]

/-- Combined stochastic symmetric total-bias bound for general `ν ≠ 0` over a probability
space. -/
theorem integral_inexactSymmetricEst_total_bias_le {Ω : Type*} [MeasurableSpace Ω]
    {μ_alg : Measure Ω} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ν δ : ℝ} {f fHat : H → ℝ} {θ : H} {φPos φNeg : Ω → H}
    (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hν : |ν| * L₁ < μ) (hν_ne : ν ≠ 0)
    (hmeasPos : AEStronglyMeasurable φPos μ_alg) (hmeasNeg : AEStronglyMeasurable φNeg μ_alg)
    (hPos : IsStochasticApproxPerturbedSol μ_alg f fHat lam ν δ θ φPos)
    (hNeg : IsStochasticApproxPerturbedSol μ_alg f fHat lam (-ν) δ θ φNeg) :
    Integrable (fun ω ↦ gradient (bmamlTaskObj f fHat lam) θ -
        inexactSymmetricEst lam ν (φPos ω) (φNeg ω)) μ_alg ∧
      (∫ ω, ‖gradient (bmamlTaskObj f fHat lam) θ -
          inexactSymmetricEst lam ν (φPos ω) (φNeg ω)‖ ∂μ_alg) ≤
        |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * ν ^ 2 + δ / |ν|) := by
  obtain ⟨hint, hsplit⟩ := integral_norm_sub_le_add (μ_alg := μ_alg)
    (gradient (bmamlTaskObj f fHat lam) θ) (symmetricApprox f fHat lam ν θ)
    (fun ω ↦ inexactSymmetricEst lam ν (φPos ω) (φNeg ω))
    (integrable_inexactSymmetricEst_sub_symmetricApprox hmeasPos hmeasNeg hPos hNeg)
  refine ⟨hint, (hsplit.trans (add_le_add
    (symmetricApprox_bias_le htrain htest hinner hν hν_ne θ)
    (integral_norm_inexactSymmetricEst_sub_le hν_ne hmeasPos hmeasNeg hPos hNeg))).trans_eq ?_⟩
  simp only [symmetricBiasConst_apply]; ring

/-- Stochastic expectation counterpart of `inexactSymmetricEst_total_bias_rpow_two_thirds`. -/
theorem integral_inexactSymmetricEst_total_bias_rpow_two_thirds {Ω : Type*} [MeasurableSpace Ω]
    {μ_alg : Measure Ω} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ν δ c_ν : ℝ} {f fHat : H → ℝ} {θ : H}
    {φPos φNeg : Ω → H} (htrain : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat)
    (htest : TestHigherRegularity L₀ L₁ L₂ f) (hinner : IsInnerStronglyConvex lam μ fHat)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ)) (hν : |ν| * L₁ < μ)
    (hmeasPos : AEStronglyMeasurable φPos μ_alg) (hmeasNeg : AEStronglyMeasurable φNeg μ_alg)
    (hPos : IsStochasticApproxPerturbedSol μ_alg f fHat lam ν δ θ φPos)
    (hNeg : IsStochasticApproxPerturbedSol μ_alg f fHat lam (-ν) δ θ φNeg) :
    (∫ ω, ‖gradient (bmamlTaskObj f fHat lam) θ -
        inexactSymmetricEst lam ν (φPos ω) (φNeg ω)‖ ∂μ_alg) ≤
      |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * c_ν ^ 2 + 1 / c_ν) *
        δ ^ (2 / 3 : ℝ) := by
  obtain ⟨hν_pos, heq⟩ := symmetric_rpow_two_thirds_eq (lam := lam)
    (C₂ := symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ) hδ hc_ν hν_eq
  exact (integral_inexactSymmetricEst_total_bias_le htrain htest hinner hν hν_pos.ne' hmeasPos
    hmeasNeg hPos hNeg).2.trans_eq heq

end Complete
end InexactSolverAndOptimalRates

end Papers.arxiv_2409_03682
