module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.ProbabilityFlowInvariance
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.PosteriorComparison

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2410_23285.CondDensityBounds
import Papers.arxiv_2410_23285.DiscretizationMap
import Papers.arxiv_2410_23285.ProbabilityFlowJacobian
import Papers.arxiv_2410_23285.ProbabilityFlowODE
import Papers.arxiv_2410_23285.ScoreFlowCalc
import Papers.arxiv_2410_23285.ScoreFlowExpr
import Papers.arxiv_2410_23285.ScoreFlowU1Bounds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Jacobian Determinant, Density Ratio, and Interpolated Fourth-Moment Bound

Formalizes the fourth-moment bound `eq:J-l2norm-ub` on the rescaled score Jacobian evaluated
along the linear interpolation between the exact probability flow midpoint and the Euler midpoint
`yStarMid` (`proof-lemma-disc.tex`). Replacing the unsound matrix inequality
`\det(\gamma I + (1 - \gamma) A) \ge \det(A)^{1 - \gamma}` in the source proof, we prove a
dimension-free determinant lower bound `|\det(I + H)| \ge 1/2` via Frobenius and trace estimates
for `H = D F_\gamma - I`, establish injectivity and a `2`-factor density ratio via ball-MVT, and
apply the change-of-variables formula together with the fourth-moment bound on `tildeJ`.

## Main declarations

* `moment_tildeJ_pow_four_le`
* `integrable_and_integral_tildeJ_interp_pow_four_le`
* `sup_integral_tildeJ_interp_pow_four_le`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory Real

/-! ### 1. Dimension-free matrix perturbation and determinant lower bound -/

section MatrixDetBound

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self A, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobenius_norm_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A.transpose‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_comm]; rfl)

private lemma frobenius_norm_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sq_eq_sum, mul_pow, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  calc ∑ i, ∑ j, ((A * B) i j) ^ 2
      ≤ ∑ i, ∑ j, (∑ k, (A i k) ^ 2) * (∑ k, (B k j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [Matrix.mul_apply]; exact Finset.sum_mul_sq_le_sq_mul_sq _ (A i) (B · j)
    _ = (∑ i, ∑ k, (A i k) ^ 2) * (∑ j, ∑ k, (B k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i, ∑ k, (A i k) ^ 2) * (∑ k, ∑ j, (B k j) ^ 2) := by congr 1; exact Finset.sum_comm

private lemma abs_trace_mul_le_frobenius {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [sq_abs, mul_pow, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [show (∑ i : Fin d, ∑ j : Fin d, A i j * B j i) =
      ∑ p : Fin d × Fin d, A p.1 p.2 * B p.2 p.1 from
    (Fintype.sum_prod_type (fun p : Fin d × Fin d ↦ A p.1 p.2 * B p.2 p.1)).symm]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin d × Fin d ↦ A p.1 p.2)
    (fun p : Fin d × Fin d ↦ B p.2 p.1)).trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; congr 1; exact Finset.sum_comm

private lemma abs_det_one_add_ge_half {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hF : ‖H‖ ≤ 1 / 8) (hTr : |H.trace| ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ |(1 + H).det| := by
  let S : Matrix (Fin d) (Fin d) ℝ := H + H.transpose + H.transpose * H
  have hprod : (1 + H).transpose * (1 + H) = 1 + S := by
    simp only [S, Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, one_mul, mul_one]
    abel
  have hdet_sq : (1 + H).det ^ 2 = (1 + S).det := by
    calc (1 + H).det ^ 2 = (1 + H).transpose.det * (1 + H).det := by
          rw [sq, Matrix.det_transpose]
      _ = ((1 + H).transpose * (1 + H)).det := (Matrix.det_mul _ _).symm
      _ = (1 + S).det := by rw [hprod]
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [S, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]; abel
  have hS_frob : ‖S‖ ≤ 17 / 64 := by
    have h1 : ‖S‖ ≤ ‖H‖ + ‖H.transpose‖ + ‖H.transpose * H‖ := by
      linarith [norm_add_le (H + H.transpose) (H.transpose * H), norm_add_le H H.transpose]
    have h2 : ‖H.transpose * H‖ ≤ ‖H‖ ^ 2 := by
      rw [sq]; exact (frobenius_norm_mul_le _ _).trans_eq (by rw [frobenius_norm_transpose])
    rw [frobenius_norm_transpose] at h1; nlinarith [norm_nonneg H]
  have hS_det : (1 + S).det = ∏ j : Fin d, (1 + hS_herm.eigenvalues j) := by
    simpa [neg_smul, sub_neg_eq_add] using hS_herm.det_one_sub_smul (-1 : ℝ)
  have hsum_sq : ∑ j : Fin d, (hS_herm.eigenvalues j) ^ 2 = ‖S‖ ^ 2 := by
    have htr2 : (S ^ 2).trace = ∑ j : Fin d, (hS_herm.eigenvalues j) ^ 2 := by
      simpa using hS_herm.trace_pow_eq_sum_eigenvalues_pow 2
    rw [← htr2, sq, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self S,
      show S.transpose = S by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm.eq]
  have heig_le : ∀ j : Fin d, -(1 / 2 : ℝ) ≤ hS_herm.eigenvalues j := fun j ↦ by
    have hsq : (hS_herm.eigenvalues j) ^ 2 ≤ (17 / 64 : ℝ) ^ 2 :=
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (hsum_sq.trans_le (pow_le_pow_left₀ (norm_nonneg _) hS_frob 2))
    nlinarith
  have hS_pos : 0 < (1 + S).det := hS_det ▸ Finset.prod_pos fun j _ ↦ by linarith [heig_le j]
  have hS_tr : S.trace = 2 * H.trace + ‖H‖ ^ 2 := by
    simp only [S, Matrix.trace_add, Matrix.trace_transpose,
      ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]; ring
  have hlog_ge : -(1 / 2 : ℝ) ≤ Real.log (1 + S).det := by
    rw [hS_det, Real.log_prod fun j _ ↦ (by linarith [heig_le j] : 1 + hS_herm.eigenvalues j ≠ 0)]
    have hsum_eig : ∑ j : Fin d, hS_herm.eigenvalues j = S.trace := by
      simpa using (hS_herm.trace_pow_eq_sum_eigenvalues_pow 1).symm
    have hlog_pt : ∀ u : ℝ, -(1 / 2 : ℝ) ≤ u → u - 2 * u ^ 2 ≤ Real.log (1 + u) := fun u hu ↦ by
      have h1u : 0 < 1 + u := by linarith
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
      rw [Real.log_inv] at hl
      have hlow : u / (1 + u) ≤ Real.log (1 + u) := by
        have : u / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp [h1u.ne']; ring
        linarith
      exact ((le_div_iff₀ h1u).mpr (by nlinarith [sq_nonneg u])).trans hlow
    have hS_sq : ‖S‖ ^ 2 ≤ (17 / 64 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS_frob 2
    calc -(1 / 2 : ℝ) ≤ S.trace - 2 * ‖S‖ ^ 2 := by
          rw [hS_tr]; nlinarith [(abs_le.mp hTr).1, sq_nonneg ‖H‖]
      _ = ∑ j, (hS_herm.eigenvalues j - 2 * (hS_herm.eigenvalues j) ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_eig, hsum_sq]
      _ ≤ ∑ j, Real.log (1 + hS_herm.eigenvalues j) :=
          Finset.sum_le_sum fun j _ ↦ hlog_pt _ (heig_le j)
  have hexp_ge : (1 / 2 : ℝ) ≤ (1 + S).det := by
    calc (1 / 2 : ℝ) = -(1 / 2 : ℝ) + 1 := by norm_num
      _ ≤ Real.exp (-(1 / 2 : ℝ)) := Real.add_one_le_exp _
      _ ≤ Real.exp (Real.log (1 + S).det) := Real.exp_le_exp.mpr hlog_ge
      _ = (1 + S).det := Real.exp_log hS_pos
  exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp (by rw [sq_abs, hdet_sq]; linarith)

end MatrixDetBound

/-! ### 2. Derivative of the interpolated map and perturbation estimates -/

section FlowJacobianBounds

private lemma differentiableAt_yStarMid {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} {t : ℕ} (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) : DifferentiableAt ℝ (yStarMid P₀ T C₀ C₁ t) x := by
  rw [show yStarMid P₀ T C₀ C₁ t = fun y ↦ (√(alpha T C₀ C₁ t))⁻¹ •
      (y + ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) • tildeScore P₀ (tau T C₀ C₁ t) y)
      from funext (yStarMid_def P₀ T C₀ C₁ t)]
  exact ((differentiableAt_id.add
    (((contDiff_tildeScore P₀ hτ).differentiable (by simp) x).const_smul
      ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t) : ℝ))).const_smul
    ((√(alpha T C₀ C₁ t))⁻¹ : ℝ))

private lemma one_sub_tauMid_le_two_mul {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) :
    1 - tauMid T C₀ C₁ t ≤ 2 * (1 - tau T C₀ C₁ t) := by
  have ha_half : 1 / 2 < alpha T C₀ C₁ t := alpha_gt_half hT hC₀ hC₁ hStep t
  have h1 : 1 - tauMid T C₀ C₁ t = (1 - tau T C₀ C₁ t) / alpha T C₀ C₁ t := by
    rw [tauMid_def, sub_sub_cancel, tau_def, sub_sub_cancel, alpha_of_two_le T C₀ C₁ ht₁]
    field_simp [(alphaBar_pos hT hC₀ hC₁ hStep t).ne', (alphaBar_pos hT hC₀ hC₁ hStep (t - 1)).ne']
  rw [h1, div_le_iff₀ (by linarith)]
  nlinarith [tau_lt_one hT hC₀ hC₁ hStep t]

private lemma fderiv_yStarMid_comp_probFlow {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (z : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (yStarMid P₀ T C₀ C₁ t ∘ probFlow P₀ (tauMid T C₀ C₁ t) (tau T C₀ C₁ t)) z =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((tau T C₀ C₁ t - tauMid T C₀ C₁ t) / 2) •
          tildeJ P₀ (tau T C₀ C₁ t) (probFlow P₀ (tauMid T C₀ C₁ t) (tau T C₀ C₁ t) z)).comp
        (fderiv ℝ (probFlowHeat P₀ (heatTime (tauMid T C₀ C₁ t)) (heatTime (tau T C₀ C₁ t)))
          ((√(1 - tauMid T C₀ C₁ t))⁻¹ • z)) := by
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτm : τm ∈ Set.Ioo 0 1 :=
    ⟨(tauPrev_pos hT hC₀ hC₁ hStep ht₁).trans (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂),
      (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂).trans hτt.2⟩
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have ha_pos : 0 < alpha T C₀ C₁ t := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have hbar_pos : 0 < alphaBar T C₀ C₁ t := alphaBar_pos hT hC₀ hC₁ hStep t
  have hprev_pos : 0 < alphaBar T C₀ C₁ (t - 1) := alphaBar_pos hT hC₀ hC₁ hStep (t - 1)
  have hf_ym : ∀ x, fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x = (√(alpha T C₀ C₁ t))⁻¹ •
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((τt - τm) / 2) • tildeJ P₀ τt x) := fun x ↦ by
    have hfd : HasFDerivAt (yStarMid P₀ T C₀ C₁ t)
        ((√(alpha T C₀ C₁ t))⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) • tildeJacobian P₀ τt x)) x := by
      rw [show yStarMid P₀ T C₀ C₁ t = fun y ↦ (√(alpha T C₀ C₁ t))⁻¹ •
          (y + ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) • tildeScore P₀ τt y)
          from funext (yStarMid_def P₀ T C₀ C₁ t), tildeJacobian_def]
      exact ((hasFDerivAt_id x).add (((contDiff_tildeScore P₀ hτt).differentiable
        (by simp) x).hasFDerivAt.const_smul
          ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t) : ℝ))).const_smul
        ((√(alpha T C₀ C₁ t))⁻¹ : ℝ)
    rw [hfd.fderiv]; congr 2
    rw [show tildeJacobian P₀ τt x = (1 - τt) • tildeJ P₀ τt x by
      rw [tildeJ_def, smul_smul, mul_inv_cancel₀ h1τt.ne', one_smul], smul_smul]
    congr 1; dsimp only [τt, τm]
    rw [tau_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁, tau_def, sub_sub_cancel,
      show alphaBar T C₀ C₁ t = alpha T C₀ C₁ t * alphaBar T C₀ C₁ (t - 1) by
        rw [alpha_of_two_le T C₀ C₁ ht₁, div_mul_cancel₀ _ hprev_pos.ne']]
    field_simp [ha_pos.ne']
  have hpf : fderiv ℝ (probFlow P₀ τm τt) z = (√(1 - τt) * (√(1 - τm))⁻¹) •
      fderiv ℝ (probFlowHeat P₀ (heatTime τm) (heatTime τt)) ((√(1 - τm))⁻¹ • z) := by
    have hcomp := (((contDiff_probFlowHeat P₀ (heatTime_pos hτm) (heatTime_pos hτt)).differentiable
      (by simp) ((√(1 - τm))⁻¹ • z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul ((√(1 - τm))⁻¹ : ℝ))).const_smul (√(1 - τt) : ℝ)
    rw [show probFlow P₀ τm τt = √(1 - τt) •
        probFlowHeat P₀ (heatTime τm) (heatTime τt) ∘ HSMul.hSMul (√(1 - τm))⁻¹ from
      funext (probFlow_def P₀ τm τt), hcomp.fderiv, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id, smul_smul]
  rw [fderiv_comp z (differentiableAt_yStarMid P₀ hτt _)
      ((contDiff_probFlow P₀ hτm hτt).differentiable (by simp) z),
    hf_ym, hpf, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  have hcancel : (√(alpha T C₀ C₁ t))⁻¹ * (√(1 - τt) * (√(1 - τm))⁻¹) = 1 := by
    dsimp only [τt, τm]
    rw [tau_def, sub_sub_cancel, tauMid_def, sub_sub_cancel, alpha_of_two_le T C₀ C₁ ht₁,
      Real.sqrt_div hbar_pos.le]
    field_simp [(Real.sqrt_pos.mpr hbar_pos).ne', (Real.sqrt_pos.mpr hprev_pos).ne']
  rw [hcancel, one_smul]

private lemma hasDerivAt_fderiv_probFlowHeat_time {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] {τm r : ℝ}
    (hτm : τm ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) (z : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ fderiv ℝ (probFlowHeat P₀ (heatTime τm) (heatTime s))
        ((√(1 - τm))⁻¹ • z))
      (-(1 / 2 : ℝ) • (tildeJ P₀ r (probFlow P₀ τm r z)).comp
        (fderiv ℝ (probFlowHeat P₀ (heatTime τm) (heatTime r)) ((√(1 - τm))⁻¹ • z))) r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hs1r : 0 < √(1 - r) := Real.sqrt_pos.mpr h1r
  let y := probFlowHeat P₀ (heatTime τm) (heatTime r) ((√(1 - τm))⁻¹ • z)
  have hd := (hasDerivAt_fderiv_probFlowHeat P₀ (heatTime_pos hτm) (heatTime_pos hr)
    ((√(1 - τm))⁻¹ • z)).scomp r (hasDerivAt_heatTime hr.2.ne)
  dsimp only [Function.comp_def] at hd
  refine hd.congr_deriv ?_
  have hfg : fderiv ℝ (gradLogHeatConv P₀ (heatTime r)) y =
      (1 - r) ^ 2 • tildeJ P₀ r (probFlow P₀ τm r z) := by
    have heq : gradLogHeatConv P₀ (heatTime r) =
        fun u ↦ √(1 - r) • tildeScore P₀ r (√(1 - r) • u) := funext fun u ↦ by
      rw [tildeScore_eq_gradLogHeatConv P₀ hr, smul_smul, mul_inv_cancel₀ hs1r.ne', one_smul,
        smul_smul, inv_mul_cancel₀ hs1r.ne', one_smul]
    have hcomp := (((contDiff_tildeScore P₀ hr).differentiable (by simp)
      (√(1 - r) • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul (√(1 - r) : ℝ))).const_smul
      (√(1 - r) : ℝ)
    change HasFDerivAt (fun u ↦ √(1 - r) • tildeScore P₀ r (√(1 - r) • u)) _ y at hcomp
    rw [heq, hcomp.fderiv, tildeJ_def, tildeJacobian_def, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id, smul_smul, smul_smul, Real.mul_self_sqrt h1r.le, sq,
      mul_assoc, mul_inv_cancel₀ h1r.ne', mul_one, probFlow_def]
  change (2 * (1 - r) ^ 2)⁻¹ • -(fderiv ℝ (gradLogHeatConv P₀ (heatTime r)) y).comp _ = _
  rw [hfg, ContinuousLinearMap.smul_comp, smul_neg, smul_smul]
  rw [show ((2 * (1 - r) ^ 2)⁻¹ * (1 - r) ^ 2 : ℝ) = 1 / 2 by field_simp [h1r.ne']]
  exact (neg_smul (1 / 2 : ℝ) _).symm

section FrobeniusFlowEstimate

open scoped Matrix.Norms.Frobenius

private lemma flow_perturbation_frobenius_trace {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τm τt M : ℝ} (hτm : τm ∈ Set.Ioo 0 1) (hτt : τt ∈ Set.Ioo 0 1) (hlt : τm < τt)
    (hM : 0 ≤ M) (hη : ((τt - τm) / 2) * M ≤ 1 / 32)
    (z : EuclideanSpace ℝ (Fin d))
    (hJ_frob : ∀ r ∈ Set.Icc τm τt,
      ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
        (tildeJ P₀ r (probFlow P₀ τm r z))‖ ≤ M)
    (hJ_tr : ∀ r ∈ Set.Icc τm τt,
      |((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
        (tildeJ P₀ r (probFlow P₀ τm r z))).trace| ≤ M)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let L := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
    let Φ := fderiv ℝ (probFlowHeat P₀ (heatTime τm) (heatTime τt)) ((√(1 - τm))⁻¹ • z)
    let J := tildeJ P₀ τt (probFlow P₀ τm τt z)
    let H : E →L[ℝ] E := (1 - γ) •
      ((ContinuousLinearMap.id ℝ E + ((τt - τm) / 2) • J).comp Φ - ContinuousLinearMap.id ℝ E)
    ‖L H‖ ≤ 1 / 8 ∧ |(L H).trace| ≤ 1 / 8 := by
  intro E L Φ J H
  have hsub : Set.Icc τm τt ⊆ Set.Ioo 0 1 :=
    fun r hr ↦ ⟨hτm.1.trans_le hr.1, hr.2.trans_lt hτt.2⟩
  let Φf : ℝ → E →L[ℝ] E := fun r ↦
    fderiv ℝ (probFlowHeat P₀ (heatTime τm) (heatTime r)) ((√(1 - τm))⁻¹ • z)
  let LCLM : (E →L[ℝ] E) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap L.toAlgEquiv.toLinearEquiv.toLinearMap
  have hL_mul : ∀ A B : E →L[ℝ] E, L (A.comp B) = L A * L B := fun A B ↦ L.map_mul A B
  have hL_one : L (ContinuousLinearMap.id ℝ E) = 1 := L.map_one
  have hΦ_init : Φf τm = ContinuousLinearMap.id ℝ E := by
    dsimp only [Φf]
    rw [show probFlowHeat P₀ (heatTime τm) (heatTime τm) = id from
      funext (probFlowHeat_init P₀ (heatTime τm)), fderiv_id]
  have hΦ_cont : ContinuousOn Φf (Set.Icc τm τt) := fun r hr ↦
    (hasDerivAt_fderiv_probFlowHeat_time P₀ hτm (hsub hr) z).continuousAt.continuousWithinAt
  have hJ_cont : ContinuousOn (fun r ↦ tildeJ P₀ r (probFlow P₀ τm r z)) (Set.Icc τm τt) :=
    (continuousOn_tildeJ_probFlow P₀ hτm z).mono hsub
  have hderiv_cont : ContinuousOn
      (fun r ↦ -(1 / 2 : ℝ) • (tildeJ P₀ r (probFlow P₀ τm r z)).comp (Φf r)) (Set.Icc τm τt) :=
    (ContinuousOn.clm_comp hJ_cont hΦ_cont).const_smul (-(1 / 2 : ℝ))
  let D : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ L (Φf r - ContinuousLinearMap.id ℝ E)
  have hD_int : ∀ r ∈ Set.Icc τm τt, D r = ∫ s in τm..r, -(1 / 2 : ℝ) •
      (L (tildeJ P₀ s (probFlow P₀ τm s z)) + L (tildeJ P₀ s (probFlow P₀ τm s z)) * D s) := by
    intro r hr
    have hr_sub : Set.uIcc τm r ⊆ Set.Icc τm τt := by
      rw [Set.uIcc_of_le hr.1]; exact Set.Icc_subset_Icc_right hr.2
    have hint : IntervalIntegrable
        (fun s ↦ -(1 / 2 : ℝ) • (tildeJ P₀ s (probFlow P₀ τm s z)).comp (Φf s)) volume τm r :=
      (hderiv_cont.mono hr_sub).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_fderiv_probFlowHeat_time P₀ hτm (hsub (hr_sub hs)) z) hint
    change (∫ s in τm..r, -(1 / 2 : ℝ) • (tildeJ P₀ s (probFlow P₀ τm s z)).comp (Φf s)) =
      Φf r - Φf τm at hftc
    rw [hΦ_init] at hftc
    change LCLM (Φf r - ContinuousLinearMap.id ℝ E) = _
    rw [← hftc]
    refine (LCLM.intervalIntegral_comp_comm hint).symm.trans ?_
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change L (-(1 / 2 : ℝ) • (tildeJ P₀ s (probFlow P₀ τm s z)).comp (Φf s)) = _
    rw [map_smul, hL_mul, show L (Φf s) = 1 + D s by dsimp only [D]; rw [map_sub, hL_one]; abel,
      mul_add, mul_one]
  have hD_cont : ContinuousOn D (Set.Icc τm τt) :=
    LCLM.continuous.comp_continuousOn
      (hΦ_cont.sub (continuousOn_const (c := ContinuousLinearMap.id ℝ E)))
  obtain ⟨r_max, hr_max_mem, hr_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨τm, Set.left_mem_Icc.mpr hlt.le⟩ hD_cont.norm
  set S : ℝ := ‖D r_max‖; set η : ℝ := ((τt - τm) / 2) * M
  have hη_nn : 0 ≤ η := by dsimp only [η]; nlinarith
  have hS_le : S ≤ 2 * η := by
    have hbd : S ≤ ((r_max - τm) / 2) * (M * (1 + S)) := by
      conv_lhs => dsimp only [S]; rw [hD_int r_max hr_max_mem]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 2 : ℝ) * (M * (1 + S)))
        fun s hs ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hr_max_mem.1)]; ring)
      have hsm : s ∈ Set.Icc τm τt := by
        rw [Set.uIoc_of_le hr_max_mem.1] at hs; exact ⟨hs.1.le, hs.2.trans hr_max_mem.2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by norm_num)
      have hJs := hJ_frob s hsm; have hDs : ‖D s‖ ≤ S := hr_max hsm
      linarith [(frobenius_norm_mul_le _ _).trans (mul_le_mul hJs hDs (norm_nonneg _) hM)]
    have hbd2 : S ≤ η * (1 + S) := hbd.trans (by
      have h1S : 0 ≤ 1 + S := by linarith [norm_nonneg (D r_max)]
      exact (mul_le_mul_of_nonneg_right (show (r_max - τm) / 2 ≤ (τt - τm) / 2 by
        linarith [hr_max_mem.2]) (mul_nonneg hM h1S)).trans_eq (by dsimp only [η]; ring))
    nlinarith
  have hD_norm : ‖D τt‖ ≤ 2 * η := (hr_max (Set.right_mem_Icc.mpr hlt.le)).trans hS_le
  have hD_tr : |(D τt).trace| ≤ η + 2 * η ^ 2 := by
    let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin d) ℝ ℝ)
    let trL : (E →L[ℝ] E) →L[ℝ] ℝ := trCLM.comp LCLM
    have hsub_full : Set.uIcc τm τt ⊆ Set.Icc τm τt := by rw [Set.uIcc_of_le hlt.le]
    have hint_full : IntervalIntegrable
        (fun s ↦ -(1 / 2 : ℝ) • (tildeJ P₀ s (probFlow P₀ τm s z)).comp (Φf s)) volume τm τt :=
      (hderiv_cont.mono hsub_full).intervalIntegrable
    have hftc_full := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_fderiv_probFlowHeat_time P₀ hτm (hsub (hsub_full hs)) z) hint_full
    change (∫ s in τm..τt, -(1 / 2 : ℝ) • (tildeJ P₀ s (probFlow P₀ τm s z)).comp (Φf s)) =
      Φf τt - Φf τm at hftc_full
    rw [hΦ_init] at hftc_full
    have htr_eq : (D τt).trace = ∫ s in τm..τt, -(1 / 2 : ℝ) *
        ((L (tildeJ P₀ s (probFlow P₀ τm s z))).trace +
          (L (tildeJ P₀ s (probFlow P₀ τm s z)) * D s).trace) := by
      change trL (Φf τt - ContinuousLinearMap.id ℝ E) = _
      rw [← hftc_full, ← trL.intervalIntegral_comp_comm hint_full]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        change (L (-(1 / 2 : ℝ) • (tildeJ P₀ s (probFlow P₀ τm s z)).comp (Φf s))).trace = _
        rw [map_smul, hL_mul, show L (Φf s) = 1 + D s by dsimp only [D]; rw [map_sub, hL_one]; abel,
          mul_add, mul_one, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
    rw [htr_eq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (1 / 2 : ℝ) * (M + M * (2 * η))) fun s hs ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]; dsimp only [η]; ring)
    have hsm : s ∈ Set.Icc τm τt := by rw [Set.uIoc_of_le hlt.le] at hs; exact ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hJ_tr s hsm)
      ((abs_trace_mul_le_frobenius _ _).trans (mul_le_mul (hJ_frob s hsm)
        ((hr_max hsm).trans hS_le) (norm_nonneg _) hM)))) (by norm_num)
  have hLH : L H = (1 - γ) • (((τt - τm) / 2) • L J + D τt + ((τt - τm) / 2) • (L J * D τt)) := by
    have hsplit : L Φ = 1 + D τt := by dsimp only [D, Φ, Φf]; rw [map_sub, hL_one]; abel
    dsimp only [H]; rw [map_smul, map_sub, hL_mul, map_add, map_smul, hL_one, hsplit]
    congr 1; simp only [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc]; abel
  have h1γ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  have h1γ_le : 1 - γ ≤ 1 := by linarith [hγ.1]
  have hLJ_f : ‖L J‖ ≤ M := hJ_frob τt (Set.right_mem_Icc.mpr hlt.le)
  have hLJ_t : |(L J).trace| ≤ M := hJ_tr τt (Set.right_mem_Icc.mpr hlt.le)
  have hδ : 0 ≤ (τt - τm) / 2 := by linarith
  have hmul_f : ((τt - τm) / 2) * ‖L J * D τt‖ ≤ η * (2 * η) :=
    (mul_le_mul_of_nonneg_left ((frobenius_norm_mul_le _ _).trans
      (mul_le_mul hLJ_f hD_norm (norm_nonneg _) hM)) hδ).trans_eq (by dsimp only [η]; ring)
  have hmul_t : ((τt - τm) / 2) * |(L J * D τt).trace| ≤ η * (2 * η) :=
    (mul_le_mul_of_nonneg_left ((abs_trace_mul_le_frobenius _ _).trans
      (mul_le_mul hLJ_f hD_norm (norm_nonneg _) hM)) hδ).trans_eq (by dsimp only [η]; ring)
  constructor
  · rw [hLH, norm_smul, Real.norm_of_nonneg h1γ_nn]
    have h1 : ‖((τt - τm) / 2) • L J + D τt + ((τt - τm) / 2) • (L J * D τt)‖ ≤
        η + 2 * η + η * (2 * η) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left hLJ_f hδ)
        hD_norm)) (by rw [norm_smul, Real.norm_of_nonneg hδ]; exact hmul_f))
    nlinarith [norm_nonneg (((τt - τm) / 2) • L J + D τt + ((τt - τm) / 2) • (L J * D τt))]
  · rw [hLH, Matrix.trace_smul, smul_eq_mul, abs_mul, abs_of_nonneg h1γ_nn]
    have h1 : |(((τt - τm) / 2) • L J + D τt + ((τt - τm) / 2) • (L J * D τt)).trace| ≤
        η + (η + 2 * η ^ 2) + η * (2 * η) := by
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left hLJ_t hδ) hD_tr))
        (by rw [abs_mul, abs_of_nonneg hδ]; exact hmul_t))
    nlinarith [abs_nonneg (((τt - τm) / 2) • L J + D τt + ((τt - τm) / 2) • (L J * D τt)).trace]

private lemma abs_det_clm_ge_half_of_frobenius {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hF : ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm H‖ ≤ 1 / 8)
    (hTr : |((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm H).trace| ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ |(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + H).det| := by
  let L := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
  have hdet_eq : (1 + L H).det =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + H).det := by
    rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ) (1 + L H)]
    congr 1; rw [map_add, map_one, (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply]
    rfl
  exact hdet_eq ▸ abs_det_one_add_ge_half hF hTr

end FrobeniusFlowEstimate

section OpNormFromFrobenius

open scoped Matrix.Norms.L2Operator

private lemma clm_norm_le_frobenius_norm {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖H‖ ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm H) := by
  let M := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm H
  conv_lhs => rw [← (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply H]
  exact (Matrix.l2_opNorm_toEuclideanCLM M).trans_le (Matrix.l2_opNorm_le_frobeniusNorm M)

end OpNormFromFrobenius

end FlowJacobianBounds

/-! ### 3. Displacement, injectivity, and density-ratio bounds on the typical pullback -/

section DisplacementAndDensityRatio

private lemma step_le_four_mul_small {d T : ℕ} {C₀ C₁ c_small : ℝ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep4 : C₁ * Real.log T / T ≤ 1 / 4) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hSmall : (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small) :
    C₁ * Real.log T / T ≤ 4 * c_small := by
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hbar_pos := alphaBar_pos hT hC₀ hC₁ hStep t
  have hbar_lt := alphaBar_lt_one hT hC₀ hC₁ hStep t
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hC₁_pos : 0 < C₁ := by linarith
  set c : ℝ := C₁ * Real.log T / T
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hstep_eq : alphaBar T C₀ C₁ (t - 1) =
      alphaBar T C₀ C₁ t * (1 + c * (1 - alphaBar T C₀ C₁ t)) := by
    rw [alphaBar_step C₀ C₁ (by omega : 1 ≤ t) ht₂]; dsimp only [c]; ring
  have hden_pos : 0 < 1 + c * (1 - alphaBar T C₀ C₁ t) := by nlinarith
  have hden_le : 1 + c * (1 - alphaBar T C₀ C₁ t) ≤ 2 := by nlinarith
  have hdiv : (1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t =
      c / (1 + c * (1 - alphaBar T C₀ C₁ t)) := by
    rw [tau_def, alpha_of_two_le T C₀ C₁ ht₁, hstep_eq, div_mul_eq_div_div, div_self hbar_pos.ne',
      one_div, div_eq_div_iff (sub_pos.mpr hbar_lt).ne' hden_pos.ne', sub_mul, one_mul,
      inv_mul_cancel₀ hden_pos.ne']; ring
  have hc_div : c / 2 ≤ (1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t :=
    hdiv ▸ div_le_div_of_nonneg_left hc_nn hden_pos hden_le
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (c / 2) * (1 / 2) ≤ ((1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t) *
      ((d : ℝ) * Real.log T) :=
    mul_le_mul hc_div (by nlinarith) (by norm_num)
      (div_nonneg (sub_nonneg.mpr (alpha_le_one hT hC₀ hC₁ hStep t))
        (tau_pos hT hC₀ hC₁ hStep t).le)
  have h2 : (1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t * ((d : ℝ) * Real.log T) =
      (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t := by ring
  dsimp only [c] at h1; linarith

private lemma abs_trace_tildeJ_matrix_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T) :
    |((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)).trace| ≤
      (2 * c + 32) * (θ * d * Real.log T) / (τ * (1 - τ)) := by
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have htr_eq : ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)).trace =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ τ x) := by
    let bE := EuclideanSpace.basisFun (Fin d) ℝ
    rw [LinearMap.trace_eq_sum_inner _ bE, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hGG : tildeJ P₀ τ x (bE i) i =
        ∑ j, (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x) i j * bE i j := by
      conv_lhs =>
        rw [← (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply (tildeJ P₀ τ x)]
      exact Matrix.toEuclideanCLM_apply_apply _ (bE i) i
    rw [Matrix.diag_apply, ← bE.repr_apply_apply, EuclideanSpace.basisFun_repr]
    change _ = tildeJ P₀ τ x (bE i) i; rw [hGG]; simp [bE, EuclideanSpace.basisFun_apply]
  rw [htr_eq, abs_le]
  constructor
  · have hge := trace_tildeJ_ge P₀ hτ x
    have hθlog : 1 ≤ 2 * θ * Real.log T := by nlinarith
    have hd_le : (d : ℝ) ≤ (2 * c + 32) * (θ * d * Real.log T) := by
      have : (d : ℝ) ≤ 2 * (θ * d * Real.log T) := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ θ) hd_nn) (by linarith : 0 ≤ Real.log T)]
    have hdiv := div_le_div_of_nonneg_right hd_le (mul_pos hτ0 h1τ).le
    linarith [show -(d : ℝ) / (τ * (1 - τ)) = -((d : ℝ) / (τ * (1 - τ))) by ring]
  · have hmom := posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx 2
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Nat.factorial_two,
      Nat.cast_ofNat] at hmom
    have hmul := mul_le_mul_of_nonneg_left hmom (inv_nonneg.mpr (mul_nonneg (sq_nonneg τ) h1τ.le))
    have hneg_le : -(d : ℝ) / (τ * (1 - τ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hτ0 h1τ).le
    have hsimp : (τ ^ 2 * (1 - τ))⁻¹ * (((2 * c + 6) + (1 + 2) * 8) * (θ * d * τ * Real.log T)) =
        (2 * c + 30) * (θ * d * Real.log T) / (τ * (1 - τ)) := by
      field_simp [hτ0.ne', h1τ.ne']; ring
    have hle32 : (2 * c + 30) * (θ * d * Real.log T) / (τ * (1 - τ)) ≤
        (2 * c + 32) * (θ * d * Real.log T) / (τ * (1 - τ)) :=
      div_le_div_of_nonneg_right
        (by
          have hnn : 0 ≤ θ * d * Real.log T :=
            mul_nonneg (mul_nonneg (by linarith) hd_nn) (by linarith)
          nlinarith)
        (mul_pos hτ0 h1τ).le
    linarith [trace_tildeJ_le P₀ hτ x]

private lemma norm_yStarMid_sub_probFlow_le {C₀ C₁ C₂ : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ K > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {t : ℕ}, 1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      2 * C₁ * Real.log T / T ≤ (32 * (2 * C₁ + 21))⁻¹ →
      ∀ {x : EuclideanSpace ℝ (Fin d)},
      -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T →
      ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x‖ ≤
        K * (1 - alpha T C₀ C₁ t) ^ 2 * ((d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ ((3 : ℝ) / 2) := by
  obtain ⟨Cu1, hCu1_pos, hu1⟩ := norm_u1Expr_le_of_neg_log_density (by linarith : 0 ≤ 2 * C₁ + 2)
  refine ⟨2 * √2 * Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2), by positivity,
    fun {d T} P₀ _ {t} hd hT ht₁ ht₂ hStep4 hStep_sm {x} hx ↦ ?_⟩
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set τp := tauPrev T C₀ C₁ t
  set a := alpha T C₀ C₁ t
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have hτp_lt_τm : τp < τm := tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_lt_τt : τm < τt := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_pos : 0 < τm := (tauPrev_pos hT hC₀_pos hC₁ hStep ht₁).trans hτp_lt_τm
  have hs1τm : 0 < √(1 - τm) := Real.sqrt_pos.mpr (sub_pos.mpr (hτm_lt_τt.trans hτt.2))
  have hsub_ioo : Set.Icc τm τt ⊆ Set.Ioo 0 1 :=
    fun r hr ↦ ⟨hτm_pos.trans_le hr.1, hr.2.trans_lt hτt.2⟩
  have hdiff_eq : (√(1 - τm))⁻¹ • (yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x) =
      (1 / 2 : ℝ) • ∫ r in τt..τm, (u0Expr P₀ r (probFlow P₀ τt r x) - u0Expr P₀ τt x) := by
    have hu_sub : Set.uIcc τt τm ⊆ Set.Ioo 0 1 := by
      rw [Set.uIcc_of_ge hτm_lt_τt.le]; exact hsub_ioo
    have hint_u0 : IntervalIntegrable (fun r ↦ u0Expr P₀ r (probFlow P₀ τt r x)) volume τt τm :=
      ((continuousOn_u0Flow P₀ hτt x).mono hu_sub).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hasDerivAt_probFlow_div_sqrt_u0 P₀ hτt (hu_sub hr) x)
      (hint_u0.smul (-(1 / 2 : ℝ)))
    simp_rw [neg_smul] at hftc
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul,
      probFlow_init P₀ hτt.2 x] at hftc
    have hflow_int : (√(1 - τm))⁻¹ • probFlow P₀ τt τm x =
        (√(1 - τt))⁻¹ • x - (1 / 2 : ℝ) • ∫ r in τt..τm, u0Expr P₀ r (probFlow P₀ τt r x) := by
      have h := congrArg (fun v ↦ v + (√(1 - τt))⁻¹ • x) hftc
      rw [sub_add_cancel] at h
      rw [← h, sub_eq_add_neg]; abel
    rw [smul_sub, yStarMid_div_sqrt_eq P₀ hT hC₀_pos hC₁ hStep ht₁ x, hflow_int,
      intervalIntegral.integral_sub hint_u0 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_sub, smul_smul]
    abel
  set M_u1 : ℝ := Cu1 * (1 - τt)⁻¹ *
    ((4 * C₂ * d * Real.log T) / (τt * (1 - τt))) ^ ((3 : ℝ) / 2)
  have hM_u1_nn : 0 ≤ M_u1 := by
    have hτt0 : 0 < τt := hτt.1; dsimp only [M_u1]; positivity
  have hu1_bd : ∀ s ∈ Set.Icc τm τt, ‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ≤ M_u1 := fun s hs ↦ by
    have hs_icc : s ∈ Set.Icc τp τt := ⟨hτp_lt_τm.le.trans hs.1, hs.2⟩
    have h1 := hu1 P₀ hd hT (by linarith : 1 ≤ 2 * C₂) (hsub_ioo hs)
      ((tauMid_rpow_lb hT hC₀ hC₁ hStep ht₁).trans hs.1)
      (neg_log_tildeDensity_probFlow_schedule_le P₀ hd hT hC₀ hC₁ hStep_sm hC₂ ht₁ ht₂ hx hs_icc)
    have hprod_ge := tau_mul_one_sub_le_of_mem_Icc hT hC₀_pos hC₁ hStep4 ht₁ hs_icc
    have hτt0 : 0 < τt := hτt.1
    have hs_pos : 0 < s * (1 - s) := mul_pos (hsub_ioo hs).1 (sub_pos.mpr (hsub_ioo hs).2)
    have hfrac : (2 * C₂ * d * Real.log T) / (s * (1 - s)) ≤
        (4 * C₂ * d * Real.log T) / (τt * (1 - τt)) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge).trans_eq
        (by dsimp only [τt]; field_simp [hτt0.ne', h1τt.ne']; ring)
    exact h1.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (inv_anti₀ h1τt (by linarith [hs.2])) hCu1_pos.le)
      (Real.rpow_le_rpow (by positivity) hfrac (by norm_num))
      (by positivity) (by positivity))
  have hrescaled_bd : ‖(√(1 - τm))⁻¹ • (yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x)‖ ≤
      (1 / 2 : ℝ) * (τt - τm) ^ 2 * M_u1 := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r ↦ u0Expr P₀ r (probFlow P₀ τt r x) - u0Expr P₀ τt x) (C := (τt - τm) * M_u1)
      (a := τt) (b := τm) fun r hr ↦ by
        have hr_mem : r ∈ Set.Icc τm τt := by
          rw [Set.uIoc_of_ge hτm_lt_τt.le] at hr; exact ⟨hr.1.le, hr.2⟩
        have hr_sub : Set.uIcc τt r ⊆ Set.Icc τm τt := by
          rw [Set.uIcc_of_ge hr_mem.2]; exact Set.Icc_subset_Icc_left hr_mem.1
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hasDerivAt_u0Flow P₀ hτt (hsub_ioo (hr_sub hs)) x)
          ((continuousOn_u1Flow P₀ hτt x).mono (hr_sub.trans hsub_ioo)).intervalIntegrable
        rw [probFlow_init P₀ hτt.2 x] at hftc; rw [← hftc]
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_u1) fun s hs ↦
          hu1_bd s (hr_sub (Set.uIoc_subset_uIcc hs))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr_mem.2)] at h2
        exact h2.trans ((mul_le_mul_of_nonneg_left
          (show τt - r ≤ τt - τm by linarith [hr_mem.1]) hM_u1_nn).trans_eq (mul_comm _ _))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτm_lt_τt.le)] at hnorm; nlinarith
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs1τm.le),
    inv_mul_le_iff₀ hs1τm] at hrescaled_bd
  have h1τm_le : 1 - τm ≤ 2 * (1 - τt) := one_sub_tauMid_le_two_mul hT hC₀_pos hC₁ hStep ht₁
  have hs1τm_le : √(1 - τm) ≤ √2 * √(1 - τt) :=
    (Real.sqrt_le_sqrt h1τm_le).trans_eq (Real.sqrt_mul (by norm_num) _)
  have hdiff_le : τt - τm ≤ 2 * (1 - τt) * (1 - a) := by
    rw [show τt - τm = (1 - τm) * (1 - a) from by
      dsimp only [τt, τm, a]; rw [tau_sub_tauMid_eq hT hC₀_pos hC₁ hStep ht₁, tauMid_def]; ring]
    exact mul_le_mul_of_nonneg_right h1τm_le (sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t))
  have hτt0 : 0 < τt := hτt.1
  have hM_u1_eq : M_u1 = Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) *
      ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) * (1 - τt) ^ (-(5 : ℝ) / 2) := by
    dsimp only [M_u1]
    rw [show (4 * C₂ * d * Real.log T) / (τt * (1 - τt)) =
        (4 * C₂) * ((d : ℝ) * Real.log T / τt) * (1 - τt)⁻¹ by
        field_simp [hτt0.ne', h1τt.ne'],
      Real.mul_rpow (by positivity) (inv_nonneg.mpr h1τt.le),
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow h1τt.le, ← Real.rpow_neg h1τt.le]
    have hpow : (1 - τt)⁻¹ * (1 - τt) ^ (-((3 : ℝ) / 2)) = (1 - τt) ^ (-(5 : ℝ) / 2) := by
      rw [show (1 - τt)⁻¹ = (1 - τt) ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add h1τt]
      congr 1; ring
    calc Cu1 * (1 - τt)⁻¹ * ((4 * C₂) ^ ((3 : ℝ) / 2) *
            ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) * (1 - τt) ^ (-((3 : ℝ) / 2)))
        = Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) * ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) *
            ((1 - τt)⁻¹ * (1 - τt) ^ (-((3 : ℝ) / 2))) := by ring
      _ = _ := by rw [hpow]
  have hcancel : √(1 - τt) * (1 - τt) ^ 2 * (1 - τt) ^ (-(5 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - τt) 2, ← Real.rpow_add h1τt,
      ← Real.rpow_add h1τt]; norm_num
  calc ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖
      ≤ √(1 - τm) * ((1 / 2 : ℝ) * (τt - τm) ^ 2 * M_u1) := hrescaled_bd
    _ ≤ (√2 * √(1 - τt)) * ((1 / 2 : ℝ) * (2 * (1 - τt) * (1 - a)) ^ 2 * M_u1) :=
        mul_le_mul hs1τm_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr hτm_lt_τt.le) hdiff_le 2) (by norm_num)) hM_u1_nn)
          (by positivity) (by positivity)
    _ = 2 * √2 * Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) * (1 - a) ^ 2 *
          ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) *
          (√(1 - τt) * (1 - τt) ^ 2 * (1 - τt) ^ (-(5 : ℝ) / 2)) := by rw [hM_u1_eq]; ring
    _ = _ := by rw [hcancel, mul_one]

private lemma abs_log_tildeDensity_sub_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ R C : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (hR : 0 ≤ R)
    {z y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.closedBall z R)
    (hscore : ∀ w ∈ Metric.closedBall z R, ‖tildeScore P₀ τ w‖ ≤ C) :
    |Real.log (tildeDensity P₀ τ y) - Real.log (tildeDensity P₀ τ z)| ≤ C * ‖y - z‖ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun u ↦ Real.log (tildeDensity P₀ τ u)) (s := Metric.closedBall z R) (C := C)
    (fun w _ ↦ ((Real.contDiffAt_log (n := 1).2 (tildeDensity_pos P₀ hτ w).ne').differentiableAt
      (by simp)).comp w ((contDiff_tildeDensity P₀ hτ).differentiable (by simp) w))
    (fun w hw ↦ by
      have hnorm : ‖fderiv ℝ (fun u ↦ Real.log (tildeDensity P₀ τ u)) w‖ =
          ‖tildeScore P₀ τ w‖ := by
        rw [tildeScore_def, LinearIsometryEquiv.norm_map]
      exact hnorm.le.trans (hscore w hw))
    (convex_closedBall z R) (Metric.mem_closedBall_self hR) hy
  simpa [Real.norm_eq_abs] using hmvt

private lemma density_ratio_of_disp {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τm R Cs K C₂ A h1a : ℝ} (hτm : τm ∈ Set.Ioo 0 1) (hR : 0 ≤ R)
    (hCs : 0 < Cs) (hK : 0 < K) (hC₂ : 0 < C₂) (hA : 0 ≤ A) (hh1a : 0 ≤ h1a)
    {z y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.closedBall z R)
    (hscore : ∀ w ∈ Metric.closedBall z R, ‖tildeScore P₀ τm w‖ ≤ Cs * √(8 * C₂ * A))
    (hdisp : ‖y - z‖ ≤ K * h1a ^ 2 * A ^ ((3 : ℝ) / 2))
    (hε1 : h1a * A ≤ 1) (hε4 : (1 + 8 * K * Cs * √(2 * C₂)) * (h1a * A) ≤ 1) :
    tildeDensity P₀ τm z ≤ 2 * tildeDensity P₀ τm y := by
  have hmvt := abs_log_tildeDensity_sub_le P₀ hτm hR hy hscore
  have hstep1 : Cs * √(8 * C₂ * A) * (K * h1a ^ 2 * A ^ ((3 : ℝ) / 2)) =
      2 * K * Cs * √(2 * C₂) * (h1a * A) ^ 2 := by
    have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [show 8 * C₂ * A = 4 * (2 * C₂) * A by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), h4]
    have hrp : √A * A ^ ((3 : ℝ) / 2) = A ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hA (by norm_num)]; norm_num
    calc Cs * (2 * √(2 * C₂) * √A) * (K * h1a ^ 2 * A ^ ((3 : ℝ) / 2))
        = 2 * K * Cs * √(2 * C₂) * h1a ^ 2 * (√A * A ^ ((3 : ℝ) / 2)) := by ring
      _ = 2 * K * Cs * √(2 * C₂) * (h1a * A) ^ 2 := by rw [hrp]; ring
  have hhalf : 2 * K * Cs * √(2 * C₂) * (h1a * A) ^ 2 ≤ 1 / 2 := by
    have hε2 : (h1a * A) ^ 2 ≤ h1a * A := by
      rw [sq]; exact mul_le_of_le_one_right (mul_nonneg hh1a hA) hε1
    calc 2 * K * Cs * √(2 * C₂) * (h1a * A) ^ 2
        ≤ 2 * K * Cs * √(2 * C₂) * (h1a * A) := mul_le_mul_of_nonneg_left hε2 (by positivity)
      _ ≤ ((1 + 8 * K * Cs * √(2 * C₂)) * (h1a * A)) / 2 := by
          have h1 : 0 ≤ h1a * A := mul_nonneg hh1a hA
          have h2 : 0 ≤ 2 * K * Cs * √(2 * C₂) * (h1a * A) := by positivity
          linarith
      _ ≤ 1 / 2 := by linarith
  have hprod : Cs * √(8 * C₂ * A) * ‖y - z‖ ≤ Real.log 2 :=
    ((mul_le_mul_of_nonneg_left hdisp (by positivity)).trans_eq hstep1).trans
      (hhalf.trans (by simpa using log_ge_half (T := 2) le_rfl))
  have hexp := Real.exp_le_exp.mpr (show Real.log (tildeDensity P₀ τm z) ≤
      Real.log 2 + Real.log (tildeDensity P₀ τm y) by linarith [(abs_le.mp (hmvt.trans hprod)).1])
  rwa [Real.exp_log (tildeDensity_pos P₀ hτm z), Real.exp_add, Real.exp_log zero_lt_two,
    Real.exp_log (tildeDensity_pos P₀ hτm y)] at hexp

private lemma interpMap_fderiv_eq {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) (γ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    let τt := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    let F := fun z ↦ γ • z + (1 - γ) • yStarMid P₀ T C₀ C₁ t (probFlow P₀ τm τt z)
    let Hw := (1 - γ) • ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
      ((τt - τm) / 2) • tildeJ P₀ τt (probFlow P₀ τm τt w)).comp
      (fderiv ℝ (probFlowHeat P₀ (heatTime τm) (heatTime τt)) ((√(1 - τm))⁻¹ • w)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    DifferentiableAt ℝ F w ∧
      fderiv ℝ F w = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + Hw ∧
      fderiv ℝ (fun u ↦ F u - u) w = Hw := by
  intro τt τm F Hw
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτm : τm ∈ Set.Ioo 0 1 :=
    ⟨(tauPrev_pos hT hC₀ hC₁ hStep ht₁).trans (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂),
      (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂).trans hτt.2⟩
  have hcomp_diff : DifferentiableAt ℝ (yStarMid P₀ T C₀ C₁ t ∘ probFlow P₀ τm τt) w :=
    DifferentiableAt.comp w (differentiableAt_yStarMid P₀ hτt _)
      ((contDiff_probFlow P₀ hτm hτt).differentiable (by simp) w)
  have hfd : HasFDerivAt F (γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
      (1 - γ) • fderiv ℝ (yStarMid P₀ T C₀ C₁ t ∘ probFlow P₀ τm τt) w) w :=
    ((hasFDerivAt_id w).const_smul γ).add (hcomp_diff.hasFDerivAt.const_smul (1 - γ))
  have hfd_eq : fderiv ℝ F w = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + Hw := by
    rw [hfd.fderiv, fderiv_yStarMid_comp_probFlow P₀ hT hC₀ hC₁ hStep ht₁ ht₂ w]
    dsimp only [Hw, τt, τm]; module
  have hsub_fd : fderiv ℝ (fun u ↦ F u - u) w = Hw := by
    have h := (hfd.sub (hasFDerivAt_id w)).fderiv
    change fderiv ℝ (fun u ↦ F u - u) w = _ at h
    rw [h, ← hfd.fderiv, hfd_eq, add_sub_cancel_left]
  exact ⟨hfd.differentiableAt, hfd_eq, hsub_fd⟩

private lemma interpMap_injOn_det_density {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ c_small > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {t : ℕ},
      1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small →
      ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      let τt := tau T C₀ C₁ t
      let τm := tauMid T C₀ C₁ t
      let U := (probFlow P₀ τm τt) ⁻¹' (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)
      let F := fun z ↦ γ • z + (1 - γ) • yStarMid P₀ T C₀ C₁ t (probFlow P₀ τm τt z)
      Set.InjOn F U ∧
      (∀ z ∈ U, (1 / 2 : ℝ) ≤ |(fderiv ℝ F z).det|) ∧
      (∀ z ∈ U, tildeDensity P₀ τm z ≤ 2 * tildeDensity P₀ τm (F z)) := by
  obtain ⟨K, hK_pos, hdisp⟩ := norm_yStarMid_sub_probFlow_le hC₀ hC₁ hC₂
  set c_rpow : ℝ := 2 * C₁ + 2
  have hc_rpow_nn : 0 ≤ c_rpow := by dsimp only [c_rpow]; linarith
  set Cs : ℝ := √(2 * c_rpow + 6) + 2 * √8
  have hCs_pos : 0 < Cs := by dsimp only [Cs]; positivity
  set c1 : ℝ := (256 * (c_rpow + 20))⁻¹
  set c2 : ℝ := (64 * (2 * (2 * c_rpow + 32) * (8 * C₂)))⁻¹
  set c3 : ℝ := (1 + 8 * K * Cs * √2)⁻¹
  set c4 : ℝ := (1 + 8 * K * Cs * √(2 * C₂))⁻¹
  set c_small : ℝ := min (min c1 c2) (min (min c3 c4) (1 / 4))
  have hc_pos : 0 < c_small := lt_min (lt_min (by dsimp only [c1]; positivity)
    (by dsimp only [c2]; positivity)) (lt_min (lt_min (by dsimp only [c3]; positivity)
      (by dsimp only [c4]; positivity)) (by norm_num))
  refine ⟨c_small, hc_pos, fun {d T} P₀ _ {t} hd hT ht₁ ht₂ hStep4 hSmall γ hγ ↦ ?_⟩
  intro τt τm U F
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hStep_c := step_le_four_mul_small hd hT hC₀_pos hC₁ hStep4 ht₁ ht₂ hSmall
  have hc_le1 : c_small ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le2 : c_small ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le3 : c_small ≤ c3 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc_le4 : c_small ≤ c4 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc_q : c_small ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have h2step : 2 * C₁ * Real.log T / T ≤ 8 * c1 := by
    rw [show 2 * C₁ * Real.log T / T = 2 * (C₁ * Real.log T / T) by ring]; linarith
  have hStep_sm : 2 * C₁ * Real.log T / T ≤ (32 * (2 * C₁ + 21))⁻¹ := by
    have h1 : 8 * c1 = (32 * (2 * C₁ + 22))⁻¹ := by
      dsimp only [c1, c_rpow]
      rw [show (256 * (2 * C₁ + 2 + 20) : ℝ) = 8 * (32 * (2 * C₁ + 22)) by ring,
        mul_inv, mul_inv_cancel_left₀ (by norm_num)]
    exact h2step.trans (h1 ▸ inv_anti₀ (by linarith) (by linarith))
  set a := alpha T C₀ C₁ t; set τp := tauPrev T C₀ C₁ t
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτt0 : 0 < τt := hτt.1; have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have hτp_lt_τm : τp < τm := tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_lt_τt : τm < τt := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_pos : 0 < τm := (tauPrev_pos hT hC₀_pos hC₁ hStep ht₁).trans hτp_lt_τm
  have hτm : τm ∈ Set.Ioo 0 1 := ⟨hτm_pos, hτm_lt_τt.trans hτt.2⟩
  have h1τm : 0 < 1 - τm := sub_pos.mpr hτm.2
  have hτm_lb : (T : ℝ) ^ (-c_rpow) ≤ τm := tauMid_rpow_lb hT hC₀ hC₁ hStep ht₁
  have hτm_ge : (1 / 2) * τt ≤ τm := tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t)
  set ε : ℝ := (1 - a) * (d : ℝ) * Real.log T / τt
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ c_small := hSmall
  have hdiff_τm : |τt - τm| ≤ (32 * (c_rpow + 20))⁻¹ * (τm * (1 - τm)) := by
    rw [abs_of_pos (sub_pos.mpr hτm_lt_τt)]
    have hdeq : τt - τm = (1 - τm) * (1 - a) := by
      dsimp only [τt, τm, a]; rw [tau_sub_tauMid_eq hT hC₀_pos hC₁ hStep ht₁, tauMid_def]; ring
    have h1a_le : 1 - a ≤ (C₁ * Real.log T / T) * τt := by
      have hq := one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁
      rw [← tau_def, div_le_iff₀ hτt0] at hq; exact hq
    have hC₁_pos : 0 < C₁ := by linarith
    have hStep_nn : 0 ≤ C₁ * Real.log T / T := by positivity
    have h1a_τm : 1 - a ≤ (2 * C₁ * Real.log T / T) * τm :=
      h1a_le.trans ((mul_le_mul_of_nonneg_left (by linarith : τt ≤ 2 * τm) hStep_nn).trans_eq
        (by ring))
    have h8c : 2 * C₁ * Real.log T / T ≤ (32 * (c_rpow + 20))⁻¹ := by
      have : 8 * c1 = (32 * (c_rpow + 20))⁻¹ := by
        dsimp only [c1]
        rw [show (256 * (c_rpow + 20) : ℝ) = 8 * (32 * (c_rpow + 20)) by ring,
          mul_inv, mul_inv_cancel_left₀ (by norm_num)]
      linarith
    calc τt - τm = (1 - τm) * (1 - a) := hdeq
      _ ≤ (1 - τm) * ((2 * C₁ * Real.log T / T) * τm) := mul_le_mul_of_nonneg_left h1a_τm h1τm.le
      _ = (2 * C₁ * Real.log T / T) * (τm * (1 - τm)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h8c (mul_pos hτm_pos h1τm).le
  set R_ball : ℝ := (2 * Cs)⁻¹ * √(2 * C₂ * d * τm * Real.log T / 2)
  have hR_pos : 0 < R_ball := by dsimp only [R_ball]; positivity
  have hdisp_U : ∀ z ∈ U,
      ‖F z - z‖ ≤ K * (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) :=
    fun z hz ↦ by
      have hxE := ((mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t _).mp hz).1
      have hFz : F z - z = (1 - γ) •
          (yStarMid P₀ T C₀ C₁ t (probFlow P₀ τm τt z) -
            probFlow P₀ τt τm (probFlow P₀ τm τt z)) := by
        dsimp only [F]; rw [probFlow_inv P₀ hτm hτt z]; module
      rw [hFz, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hγ.2)]
      exact (mul_le_mul (by linarith [hγ.1]) (hdisp P₀ hd hT ht₁ ht₂ hStep4 hStep_sm hxE)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdisp_half : K * (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) ≤ R_ball / 2 := by
    have hsqrt_le : √((d : ℝ) * τt * Real.log T / 2) ≤ √(2 * C₂ * d * τm * Real.log T / 2) :=
      Real.sqrt_le_sqrt (by
        have h1 : (d : ℝ) * τt * Real.log T ≤ 2 * (d : ℝ) * τm * Real.log T := by
          have : 0 ≤ (d : ℝ) * Real.log T := by positivity
          nlinarith
        have h2 : 0 ≤ (d : ℝ) * τm * Real.log T := by positivity
        nlinarith)
    have hratio : K * (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) =
        K * ε * ((1 - a) / τt) * √((d : ℝ) * τt * Real.log T) := by
      have hA : 0 < (d : ℝ) * Real.log T := by positivity
      rw [show ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) =
          ((d : ℝ) * Real.log T / τt) * √((d : ℝ) * Real.log T / τt) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num,
        show √((d : ℝ) * Real.log T / τt) = √((d : ℝ) * τt * Real.log T) / τt by
          rw [show (d : ℝ) * τt * Real.log T = ((d : ℝ) * Real.log T) * τt by ring,
            Real.sqrt_div hA.le, Real.sqrt_mul hA.le,
            div_eq_div_iff (Real.sqrt_pos.mpr hτt0).ne' hτt0.ne', mul_assoc,
            Real.mul_self_sqrt hτt0.le]]
      dsimp only [ε]; field_simp [hτt0.ne']
    have h1a_τt : (1 - a) / τt ≤ 2 * ε := by
      have h1 : (1 - a) / τt * (1 / 2) ≤ (1 - a) / τt * ((d : ℝ) * Real.log T) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg h1a_nn hτt0.le)
      rw [show (1 - a) / τt * ((d : ℝ) * Real.log T) = ε from by dsimp only [ε]; ring] at h1
      linarith
    have hcoef : K * ε * (2 * ε) * √2 ≤ (4 * Cs)⁻¹ := by
      have hpos : 0 < 1 + 8 * K * Cs * √2 := by positivity
      have h2 : (1 + 8 * K * Cs * √2) * ε ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hε_le.trans hc_le3) hpos.le).trans_eq (mul_inv_cancel₀ hpos.ne')
      have hε1 : ε ≤ 1 := by linarith
      have hε2 : ε * ε ≤ ε := mul_le_of_le_one_right hε_nn hε1
      have hmul : 4 * Cs * (K * ε * (2 * ε) * √2) ≤ 1 :=
        calc 4 * Cs * (K * ε * (2 * ε) * √2)
            = (8 * K * Cs * √2) * (ε * ε) := by ring
          _ ≤ (8 * K * Cs * √2) * ε := mul_le_mul_of_nonneg_left hε2 (by positivity)
          _ ≤ (1 + 8 * K * Cs * √2) * ε := by linarith
          _ ≤ 1 := h2
      rw [inv_eq_one_div, le_div_iff₀' (by positivity : (0 : ℝ) < 4 * Cs)]
      exact hmul
    have hsq_half : √((d : ℝ) * τt * Real.log T) = √2 * √((d : ℝ) * τt * Real.log T / 2) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    calc K * (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2)
        = K * ε * ((1 - a) / τt) * (√2 * √((d : ℝ) * τt * Real.log T / 2)) := by
          rw [hratio, hsq_half]
      _ ≤ (K * ε * (2 * ε) * √2) * √((d : ℝ) * τt * Real.log T / 2) := by
          have h := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1a_τt (by positivity : 0 ≤ K * ε))
            (by positivity : 0 ≤ √2 * √((d : ℝ) * τt * Real.log T / 2))
          linarith
      _ ≤ (4 * Cs)⁻¹ * √(2 * C₂ * d * τm * Real.log T / 2) :=
          mul_le_mul hcoef hsqrt_le (by positivity) (by positivity)
      _ = R_ball / 2 := by dsimp only [R_ball]; rw [mul_inv, mul_inv]; ring
  have hball_dens : ∀ z ∈ U, ∀ w ∈ Metric.closedBall z R_ball,
      -Real.log (tildeDensity P₀ τm w) ≤ 4 * C₂ * d * Real.log T := fun z hz w hw ↦ by
    have hz_dens : -Real.log (tildeDensity P₀ τm z) ≤ 2 * C₂ * d * Real.log T := by
      have h := neg_log_tildeDensity_probFlow_schedule_le P₀ hd hT hC₀ hC₁ hStep_sm hC₂ ht₁ ht₂
        ((mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t _).mp hz).1 ⟨hτp_lt_τm.le, hτm_lt_τt.le⟩
      rwa [probFlow_inv P₀ hτm hτt z] at h
    have hw' : ‖w - z‖ ≤
        (2 * (√(2 * c_rpow + 6) + 2 * √8))⁻¹ * √(2 * C₂ * d * τm * Real.log T / 2) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, R_ball, Cs] using hw
    have h := neg_log_tildeDensity_ball_le P₀ hd hT hc_rpow_nn (by linarith : 1 ≤ 2 * C₂)
      hτm hτm_lb hz_dens hw'
    linarith
  have hF_all : ∀ w, DifferentiableAt ℝ F w ∧
      fderiv ℝ F w = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (1 - γ) • ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          ((τt - τm) / 2) • tildeJ P₀ τt (probFlow P₀ τm τt w)).comp
          (fderiv ℝ (probFlowHeat P₀ (heatTime τm) (heatTime τt)) ((√(1 - τm))⁻¹ • w)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) ∧
      fderiv ℝ (fun u ↦ F u - u) w =
        (1 - γ) • ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          ((τt - τm) / 2) • tildeJ P₀ τt (probFlow P₀ τm τt w)).comp
          (fderiv ℝ (probFlowHeat P₀ (heatTime τm) (heatTime τt)) ((√(1 - τm))⁻¹ • w)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := fun w ↦
    interpMap_fderiv_eq P₀ hT hC₀_pos hC₁ hStep ht₁ ht₂ γ w
  have hball_pert : ∀ z ∈ U, ∀ w ∈ Metric.closedBall z R_ball,
      ‖fderiv ℝ (fun u ↦ F u - u) w‖ ≤ 1 / 8 ∧ (1 / 2 : ℝ) ≤ |(fderiv ℝ F w).det| := by
    intro z hz w hw
    have hflow_dens : ∀ r ∈ Set.Icc τm τt,
        -Real.log (tildeDensity P₀ r (probFlow P₀ τm r w)) ≤ 8 * C₂ * d * Real.log T :=
      fun r hr ↦ by
      have h := neg_log_tildeDensity_probFlow_le_of_mem_uIcc P₀ hd hT hc_rpow_nn
        (by linarith : 1 ≤ 4 * C₂) hτm hτm_lb hτt hdiff_τm (hball_dens z hz w hw) r
        (Set.Icc_subset_uIcc hr)
      linarith
    set M : ℝ := 2 * (2 * c_rpow + 32) * (8 * C₂ * d * Real.log T) / (τt * (1 - τt))
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hη_le : ((τt - τm) / 2) * M ≤ 1 / 32 := by
      have hdiff_le : (τt - τm) / 2 ≤ (1 - τt) * (1 - a) := by
        have hdeq : τt - τm = (1 - τm) * (1 - a) := by
          dsimp only [τt, τm, a]; rw [tau_sub_tauMid_eq hT hC₀_pos hC₁ hStep ht₁, tauMid_def]; ring
        have h1τm_le := one_sub_tauMid_le_two_mul hT hC₀_pos hC₁ hStep ht₁
        rw [hdeq, div_le_iff₀ zero_lt_two]
        exact (mul_le_mul_of_nonneg_right h1τm_le h1a_nn).trans_eq (by ring)
      have hprod : ((τt - τm) / 2) * M ≤ (2 * (2 * c_rpow + 32) * (8 * C₂)) * ε :=
        (mul_le_mul_of_nonneg_right hdiff_le hM_nn).trans_eq
          (by dsimp only [M, ε]; field_simp [hτt0.ne', h1τt.ne'])
      have hpos : 0 < 2 * (2 * c_rpow + 32) * (8 * C₂) := by positivity
      calc ((τt - τm) / 2) * M
          ≤ (2 * (2 * c_rpow + 32) * (8 * C₂)) * ε := hprod
        _ ≤ (2 * (2 * c_rpow + 32) * (8 * C₂)) * c2 :=
            mul_le_mul_of_nonneg_left (hε_le.trans hc_le2) hpos.le
        _ = 1 / 64 := by
            dsimp only [c2]; rw [mul_inv, mul_comm (64 : ℝ)⁻¹, ← mul_assoc,
              mul_inv_cancel₀ hpos.ne', one_mul, inv_eq_one_div]
        _ ≤ 1 / 32 := by norm_num
    have hdiv_M : ∀ r ∈ Set.Icc τm τt,
        (2 * c_rpow + 32) * (8 * C₂ * d * Real.log T) / (r * (1 - r)) ≤ M := fun r hr ↦
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (tau_mul_one_sub_le_of_mem_Icc hT hC₀_pos hC₁ hStep4 ht₁
          ⟨hτp_lt_τm.le.trans hr.1, hr.2⟩)).trans_eq
        (by dsimp only [M, τt]; field_simp [hτt0.ne', h1τt.ne'])
    obtain ⟨hF_le, hTr_le⟩ := flow_perturbation_frobenius_trace P₀ hτm hτt hτm_lt_τt hM_nn hη_le w
      (fun r hr ↦ (frobenius_tildeJ_le_of_neg_log_density P₀ hd hT hc_rpow_nn
        (by linarith : 1 ≤ 8 * C₂) ⟨hτm_pos.trans_le hr.1, hr.2.trans_lt hτt.2⟩
        (hτm_lb.trans hr.1) (hflow_dens r hr)).trans (hdiv_M r hr))
      (fun r hr ↦ (abs_trace_tildeJ_matrix_le P₀ hd hT hc_rpow_nn
        (by linarith : 1 ≤ 8 * C₂) ⟨hτm_pos.trans_le hr.1, hr.2.trans_lt hτt.2⟩
        (hτm_lb.trans hr.1) (hflow_dens r hr)).trans (hdiv_M r hr)) hγ
    set Hw := (1 - γ) • ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
      ((τt - τm) / 2) • tildeJ P₀ τt (probFlow P₀ τm τt w)).comp
      (fderiv ℝ (probFlowHeat P₀ (heatTime τm) (heatTime τt)) ((√(1 - τm))⁻¹ • w)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    exact ⟨(hF_all w).2.2.symm ▸ (clm_norm_le_frobenius_norm Hw).trans hF_le,
      (hF_all w).2.1.symm ▸ abs_det_clm_ge_half_of_frobenius Hw hF_le hTr_le⟩
  refine ⟨?_, fun z hz ↦ (hball_pert z hz z (Metric.mem_closedBall_self hR_pos.le)).2, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hFeq
    have hz₂_mem : z₂ ∈ Metric.closedBall z₁ R_ball := by
      rw [Metric.mem_closedBall, dist_eq_norm, show z₂ - z₁ = (F z₁ - z₁) - (F z₂ - z₂) by
        rw [hFeq]; abel]
      linarith [norm_sub_le (F z₁ - z₁) (F z₂ - z₂), (hdisp_U z₁ hz₁).trans hdisp_half,
        (hdisp_U z₂ hz₂).trans hdisp_half]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun u ↦ F u - u)
      (s := Metric.closedBall z₁ R_ball) (C := 1 / 8)
      (fun w _ ↦ (hF_all w).1.sub differentiableAt_id)
      (fun w hw ↦ (hball_pert z₁ hz₁ w hw).1) (convex_closedBall z₁ R_ball)
      (Metric.mem_closedBall_self hR_pos.le) hz₂_mem
    rw [show (F z₂ - z₂) - (F z₁ - z₁) = -(z₂ - z₁) by rw [hFeq]; abel, norm_neg] at hmvt
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z₂ - z₁)]))).symm
  · intro z hz
    have hFz_mem : F z ∈ Metric.closedBall z R_ball := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hdisp_U z hz).trans (hdisp_half.trans (by linarith))
    have hpos4 : 0 < 1 + 8 * K * Cs * √(2 * C₂) := by positivity
    exact density_ratio_of_disp P₀ hτm hR_pos.le hCs_pos hK_pos (by linarith)
      (by positivity : 0 ≤ (d : ℝ) * Real.log T / τt) h1a_nn hFz_mem
      (fun w hw ↦ (norm_tildeScore_le_of_neg_log_density P₀ hd hT hc_rpow_nn
        (by linarith : 1 ≤ 4 * C₂) hτm hτm_lb (hball_dens z hz w hw)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          ((div_le_div_of_nonneg_left (by positivity) (by positivity) hτm_ge).trans_eq
            (by field_simp [hτt0.ne']; ring))) hCs_pos.le))
      (hdisp_U z hz)
      (show (1 - a) * ((d : ℝ) * Real.log T / τt) ≤ 1 by
        rw [show (1 - a) * ((d : ℝ) * Real.log T / τt) = ε by dsimp only [ε]; ring]
        exact (hε_le.trans hc_q).trans (by norm_num))
      (show (1 + 8 * K * Cs * √(2 * C₂)) * ((1 - a) * ((d : ℝ) * Real.log T / τt)) ≤ 1 by
        rw [show (1 - a) * ((d : ℝ) * Real.log T / τt) = ε by dsimp only [ε]; ring]
        exact (mul_le_mul_of_nonneg_left (hε_le.trans hc_le4) hpos4.le).trans_eq
          (mul_inv_cancel₀ hpos4.ne'))

end DisplacementAndDensityRatio

/-! ### 4. Fourth-moment bound for `tildeJ` under `tildeLaw` -/

section TildeJFourthMoment

private lemma norm_tildeJ_le_posterior {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (y : EuclideanSpace ℝ (Fin d)) :
    ‖tildeJ P₀ τ y‖ ≤ (τ * (1 - τ))⁻¹ +
      (τ ^ 2 * (1 - τ))⁻¹ * ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ y) := by
  have : IsProbabilityMeasure (posterior P₀ τ y) := isProbabilityMeasure_posterior P₀ hτ y
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  set μ : EuclideanSpace ℝ (Fin d) := ∫ y₀, (y - √(1 - τ) • y₀) ∂(posterior P₀ τ y)
  have hint_V := integrable_V_posterior P₀ hτ0 y
  have hvar : ∫ x₀, ‖(y - √(1 - τ) • x₀) - μ‖ ^ 2 ∂(posterior P₀ τ y) ≤
      ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ y) := by
    have hμ : ∫ x₀, ⟪y - √(1 - τ) • x₀, μ⟫ ∂(posterior P₀ τ y) = ‖μ‖ ^ 2 := by
      simp_rw [real_inner_comm μ]; rw [integral_inner (𝕜 := ℝ) hint_V, real_inner_self_eq_norm_sq]
    have hint_sub2 : Integrable (fun x₀ ↦ 2 * ⟪y - √(1 - τ) • x₀, μ⟫ - ‖μ‖ ^ 2)
        (posterior P₀ τ y) := ((hint_V.inner_const μ).const_mul 2).sub (integrable_const _)
    rw [show (fun x₀ ↦ ‖(y - √(1 - τ) • x₀) - μ‖ ^ 2) = fun x₀ ↦ ‖y - √(1 - τ) • x₀‖ ^ 2 -
        (2 * ⟪y - √(1 - τ) • x₀, μ⟫ - ‖μ‖ ^ 2) from funext fun x₀ ↦ by rw [norm_sub_sq_real]; ring,
      integral_sub (integrable_sub_smul_pow_posterior P₀ hτ0 y 2) hint_sub2,
      integral_sub ((hint_V.inner_const μ).const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hμ]
    linarith [sq_nonneg ‖μ‖]
  have hjac_op : ‖tildeJacobian P₀ τ y‖ ≤
      τ⁻¹ + τ⁻¹ ^ 2 * ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ y) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (inv_nonneg.mpr hτ0.le)
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))) fun v ↦ ?_
    set u := tildeJacobian P₀ τ y v
    by_cases hu : ‖u‖ = 0
    · rw [hu]; positivity
    · have hcov := tildeJacobian_eq_covariance P₀ hτ y u v
      change ⟪u, u⟫ = _ at hcov
      have hint_sub : Integrable (fun x₀ ↦ ‖(y - √(1 - τ) • x₀) - μ‖ ^ 2) (posterior P₀ τ y) :=
        (((integrable_sub_smul_pow_posterior P₀ hτ0 y 2).const_mul 2).add
          (integrable_const (2 * ‖μ‖ ^ 2))).mono'
          (by fun_prop : Continuous fun x₀ ↦ ‖(y - √(1 - τ) • x₀) - μ‖ ^ 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x₀ ↦ by
            change ‖‖(y - √(1 - τ) • x₀) - μ‖ ^ 2‖ ≤ 2 * ‖y - √(1 - τ) • x₀‖ ^ 2 + 2 * ‖μ‖ ^ 2
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h := norm_sub_le (y - √(1 - τ) • x₀) μ
            have hnn := norm_nonneg ((y - √(1 - τ) • x₀) - μ)
            nlinarith [sq_nonneg (‖y - √(1 - τ) • x₀‖ - ‖μ‖), norm_nonneg (y - √(1 - τ) • x₀),
              norm_nonneg μ])
      have h2 : |∫ x₀, ⟪u, (y - √(1 - τ) • x₀) - μ⟫ * ⟪v, (y - √(1 - τ) • x₀) - μ⟫
          ∂(posterior P₀ τ y)| ≤
          ‖u‖ * ‖v‖ * ∫ x₀, ‖(y - √(1 - τ) • x₀) - μ‖ ^ 2 ∂(posterior P₀ τ y) := by
        rw [← Real.norm_eq_abs, ← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hint_sub.const_mul _)
          (Filter.Eventually.of_forall fun x₀ ↦ ?_))
        dsimp only; rw [Real.norm_eq_abs, abs_mul, sq]
        exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hsq : ‖u‖ ^ 2 ≤ (τ⁻¹ + τ⁻¹ ^ 2 *
          ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ y)) * ‖u‖ * ‖v‖ := by
        rw [← real_inner_self_eq_norm_sq, hcov]
        have hneg : -τ⁻¹ * ⟪u, v⟫ ≤ τ⁻¹ * (‖u‖ * ‖v‖) := by
          nlinarith [(abs_le.mp (abs_real_inner_le_norm u v)).1, inv_nonneg.mpr hτ0.le]
        have hpos : τ⁻¹ ^ 2 * ∫ x₀, ⟪u, (y - √(1 - τ) • x₀) - μ⟫ *
            ⟪v, (y - √(1 - τ) • x₀) - μ⟫ ∂(posterior P₀ τ y) ≤
            τ⁻¹ ^ 2 * (‖u‖ * ‖v‖ * ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ y)) :=
          mul_le_mul_of_nonneg_left (((le_abs_self _).trans h2).trans
            (mul_le_mul_of_nonneg_left hvar (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
            (sq_nonneg _)
        linarith
      have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
      nlinarith
  rw [tildeJ_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1τ.le)]
  exact (mul_le_mul_of_nonneg_left hjac_op (inv_nonneg.mpr h1τ.le)).trans_eq
    (by field_simp [hτ0.ne', h1τ.ne'])

/-- Fourth-moment bound and integrability for `‖tildeJ P₀ τ y‖ ^ 4` under `tildeLaw P₀ τ`. -/
theorem moment_tildeJ_pow_four_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Integrable (fun y ↦ ‖tildeJ P₀ τ y‖ ^ 4) (tildeLaw P₀ τ) ∧
    ∫ y, ‖tildeJ P₀ τ y‖ ^ 4 ∂(tildeLaw P₀ τ) ≤
      16 * (1 + (16 : ℝ) ^ 4) * ((d : ℝ) / (τ * (1 - τ))) ^ 4 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ y : EuclideanSpace ℝ (Fin 0), ‖tildeJ P₀ τ y‖ ^ 4 = 0 := fun y ↦ by
      rw [Subsingleton.elim (tildeJ P₀ τ y) 0, norm_zero, zero_pow (by norm_num)]
    simp_rw [hzero]; exact ⟨integrable_zero _ _ _, by simp⟩
  · have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d), ‖tildeJ P₀ τ y‖ ^ 4 ≤
        16 * (τ * (1 - τ))⁻¹ ^ 4 + 16 * (τ ^ 2 * (1 - τ))⁻¹ ^ 4 *
          ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 8 ∂(posterior P₀ τ y) := fun y ↦ by
      have : IsProbabilityMeasure (posterior P₀ τ y) := isProbabilityMeasure_posterior P₀ hτ y
      set A := (τ * (1 - τ))⁻¹
      set B := (τ ^ 2 * (1 - τ))⁻¹ * ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ y)
      have hA : 0 ≤ A := inv_nonneg.mpr (mul_pos hτ0 h1τ).le
      have hB : 0 ≤ B := mul_nonneg (inv_nonneg.mpr (mul_pos (sq_pos_of_pos hτ0) h1τ).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
      have hint8 : Integrable (fun x₀ ↦ (‖y - √(1 - τ) • x₀‖ ^ 2) ^ 4) (posterior P₀ τ y) := by
        simpa [show ∀ r : ℝ, (r ^ 2) ^ 4 = r ^ 8 from fun r ↦ by ring] using
          integrable_sub_smul_pow_posterior P₀ hτ0 y 8
      have hjens : (∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ y)) ^ 4 ≤
          ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 8 ∂(posterior P₀ τ y) := by
        simpa [show ∀ r : ℝ, (r ^ 2) ^ 4 = r ^ 8 from fun r ↦ by ring] using
          (convexOn_pow (𝕜 := ℝ) 4).map_integral_le (continuous_pow 4).continuousOn isClosed_Ici
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_sub_smul_pow_posterior P₀ hτ0 y 2) hint8
      calc ‖tildeJ P₀ τ y‖ ^ 4 ≤ (A + B) ^ 4 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_tildeJ_le_posterior P₀ hτ y) 4
        _ ≤ 2 ^ 4 * (A ^ 4 + B ^ 4) := add_pow_le_two_pow hA hB 4
        _ = 16 * (τ * (1 - τ))⁻¹ ^ 4 + 16 * (τ ^ 2 * (1 - τ))⁻¹ ^ 4 *
              (∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ y)) ^ 4 := by dsimp only [A, B]; ring
        _ ≤ _ := by gcongr
    have hcont_J : Continuous (fun y ↦ ‖tildeJ P₀ τ y‖ ^ 4) := by
      have hJ : Continuous (tildeJ P₀ τ) := by
        rw [show tildeJ P₀ τ = fun y ↦ (1 - τ)⁻¹ • tildeJacobian P₀ τ y from
          funext (tildeJ_def P₀ τ)]
        exact (contDiff_tildeJacobian P₀ hτ).continuous.const_smul ((1 - τ)⁻¹ : ℝ)
      exact hJ.norm.pow 4
    have hint_post8 : Integrable
        (fun y ↦ ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 8 ∂(posterior P₀ τ y)) (tildeLaw P₀ τ) := by
      have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(√(1 - τ) • q.1 + √τ • q.2) - √(1 - τ) • q.1‖ ^ 8)
          (P₀.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
        simp_rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        exact ((integrable_norm_pow_stdGaussian d 8).const_mul _).comp_snd P₀
      exact (integral_tildeLaw_posterior P₀ hτ (g := fun q ↦ ‖q.2 - √(1 - τ) • q.1‖ ^ 8)
        (by fun_prop) (by simpa using hprod_int)).2.1
    have hint_rhs := (integrable_const (16 * (τ * (1 - τ))⁻¹ ^ 4)).add
      (hint_post8.const_mul (16 * (τ ^ 2 * (1 - τ))⁻¹ ^ 4))
    have hint_J : Integrable (fun y ↦ ‖tildeJ P₀ τ y‖ ^ 4) (tildeLaw P₀ τ) :=
      hint_rhs.mono' hcont_J.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt y)
    refine ⟨hint_J, ?_⟩
    have hmom8 : ∫ y, (∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 8 ∂(posterior P₀ τ y)) ∂(tildeLaw P₀ τ) ≤
        (16 : ℝ) ^ 4 * (d : ℝ) ^ 4 * τ ^ 4 := by
      have h := moment_tildeX_sub_le P₀ hτ (k := 8) (by norm_num)
      rw [show ((8 : ℕ) : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
        Real.rpow_natCast] at h
      have h16 : 2 * ((8 : ℕ) : ℝ) = 16 := by norm_num
      rwa [h16] at h
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hd)
    calc ∫ y, ‖tildeJ P₀ τ y‖ ^ 4 ∂(tildeLaw P₀ τ)
        ≤ ∫ y, (16 * (τ * (1 - τ))⁻¹ ^ 4 + 16 * (τ ^ 2 * (1 - τ))⁻¹ ^ 4 *
            ∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 8 ∂(posterior P₀ τ y)) ∂(tildeLaw P₀ τ) :=
          integral_mono hint_J hint_rhs hpt
      _ = 16 * (τ * (1 - τ))⁻¹ ^ 4 + 16 * (τ ^ 2 * (1 - τ))⁻¹ ^ 4 *
            ∫ y, (∫ x₀, ‖y - √(1 - τ) • x₀‖ ^ 8 ∂(posterior P₀ τ y)) ∂(tildeLaw P₀ τ) := by
          rw [integral_add (integrable_const _) (hint_post8.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ 16 * (τ * (1 - τ))⁻¹ ^ 4 * (d : ℝ) ^ 4 +
            16 * (τ ^ 2 * (1 - τ))⁻¹ ^ 4 * ((16 : ℝ) ^ 4 * (d : ℝ) ^ 4 * τ ^ 4) :=
          add_le_add (le_mul_of_one_le_right (by positivity) hd1)
            (mul_le_mul_of_nonneg_left hmom8 (by positivity))
      _ = _ := by field_simp [hτ0.ne', h1τ.ne']

end TildeJFourthMoment

/-! ### 5. Main theorem (`eq:J-l2norm-ub`) -/

section MainTheorem

/-- Combined integrability and fourth-moment bound on the rescaled score Jacobian along the
midpoint interpolation (`eq:J-l2norm-ub`). -/
theorem integrable_and_integral_tildeJ_interp_pow_four_le
    {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∃ c_small > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {t : ℕ},
      2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small →
      ∀ γ ∈ Set.Icc (0 : ℝ) 1,
        Integrable ((typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
          (fun x ↦ ‖tildeJ P₀ (tauMid T C₀ C₁ t)
            (γ • probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x +
              (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4))
          (tildeLaw P₀ (tau T C₀ C₁ t)) ∧
        ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
          (fun x ↦ ‖tildeJ P₀ (tauMid T C₀ C₁ t)
            (γ • probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x +
              (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) x
          ∂(tildeLaw P₀ (tau T C₀ C₁ t)) ≤
        C * ((d : ℝ) / (tau T C₀ C₁ t * (1 - tau T C₀ C₁ t))) ^ 4 := by
  obtain ⟨c_small, hc_pos, hgeom⟩ := interpMap_injOn_det_density (C₃ := C₃) (c_R := c_R)
    hC₀ hC₁ hC₂
  refine ⟨1024 * (1 + (16 : ℝ) ^ 4), by positivity, c_small, hc_pos,
    fun d T P₀ _ {t} hT ht₁ ht₂ hStep4 hSmall γ hγ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin 0),
        (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
          (fun x ↦ ‖tildeJ P₀ (tauMid T C₀ C₁ t)
            (γ • probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x +
              (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) x = 0 := fun x ↦ by
      by_cases hx : x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
      · rw [Set.indicator_of_mem hx, Subsingleton.elim (tildeJ P₀ _ _) 0, norm_zero,
          zero_pow (by norm_num)]
      · rw [Set.indicator_of_notMem hx]
    rw [show (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
        (fun x ↦ ‖tildeJ P₀ (tauMid T C₀ C₁ t)
          (γ • probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x +
            (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) = 0 from funext hzero]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · have hC₀_pos : 0 < C₀ := by linarith
    have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
    set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set τp := tauPrev T C₀ C₁ t
    set E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t; set U := (probFlow P₀ τm τt) ⁻¹' E
    set F := fun z ↦ γ • z + (1 - γ) • yStarMid P₀ T C₀ C₁ t (probFlow P₀ τm τt z)
    have hτt : τt ∈ Set.Ioo 0 1 :=
      ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
    have hτp_lt_τm := tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂
    have hτm_lt_τt := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
    have hτm : τm ∈ Set.Ioo 0 1 :=
      ⟨(tauPrev_pos hT hC₀_pos hC₁ hStep ht₁).trans hτp_lt_τm, hτm_lt_τt.trans hτt.2⟩
    obtain ⟨hInj, hDet, hDens⟩ := hgeom P₀ hd hT ht₁ ht₂ hStep4 hSmall γ hγ
    have hU_meas : MeasurableSet U := (measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).preimage
      (contDiff_probFlow P₀ hτm hτt).continuous.measurable
    have hF_diff : ∀ z, DifferentiableAt ℝ F z := fun z ↦
      (differentiableAt_id.const_smul γ).add ((DifferentiableAt.comp z
        (differentiableAt_yStarMid P₀ hτt _)
        ((contDiff_probFlow P₀ hτm hτt).differentiable (by simp) z)).const_smul (1 - γ))
    have hcont_J : Continuous (fun y ↦ ‖tildeJ P₀ τm y‖ ^ 4) := by
      have hJ : Continuous (tildeJ P₀ τm) := by
        rw [show tildeJ P₀ τm = fun y ↦ (1 - τm)⁻¹ • tildeJacobian P₀ τm y from
          funext (tildeJ_def P₀ τm)]
        exact (contDiff_tildeJacobian P₀ hτm).continuous.const_smul ((1 - τm)⁻¹ : ℝ)
      exact hJ.norm.pow 4
    have hcont_F : Continuous F := (continuous_id.const_smul γ).add
      (((continuous_yStarMid P₀ hτt).comp
        (contDiff_probFlow P₀ hτm hτt).continuous).const_smul (1 - γ))
    let f_x := E.indicator (fun x ↦
      ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x + (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4)
    let f_z := U.indicator (fun z ↦ ‖tildeJ P₀ τm (F z)‖ ^ 4)
    have hfx_eq : f_x = f_z ∘ probFlow P₀ τt τm := funext fun x ↦ by
      dsimp only [f_x, f_z, Function.comp_def, U, F]
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by simpa [probFlow_inv P₀ hτt hτm x]),
          probFlow_inv P₀ hτt hτm x]
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (by simpa [probFlow_inv P₀ hτt hτm x])]
    have hfz_meas : Measurable f_z := (hcont_J.comp hcont_F).measurable.indicator hU_meas
    have hfx_meas : Measurable f_x :=
      hfx_eq ▸ hfz_meas.comp (contDiff_probFlow P₀ hτt hτm).continuous.measurable
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun y ↦ ENNReal.ofReal (‖tildeJ P₀ τm y‖ ^ 4 * tildeDensity P₀ τm y)
    have hdens_meas : Measurable (fun x ↦ ENNReal.ofReal (tildeDensity P₀ τm x)) :=
      (contDiff_tildeDensity P₀ hτm).continuous.measurable.ennreal_ofReal
    have hpush_with : ∫⁻ x, ENNReal.ofReal (f_x x) ∂(tildeLaw P₀ τt) =
        ∫⁻ z in U, ENNReal.ofReal (‖tildeJ P₀ τm (F z)‖ ^ 4 * tildeDensity P₀ τm z) ∂volume := by
      calc ∫⁻ x, ENNReal.ofReal (f_x x) ∂(tildeLaw P₀ τt)
          = ∫⁻ x, ENNReal.ofReal (f_z (probFlow P₀ τt τm x)) ∂(tildeLaw P₀ τt) :=
            lintegral_congr fun x ↦ by rw [hfx_eq]; rfl
        _ = ∫⁻ z, ENNReal.ofReal (f_z z) ∂((tildeLaw P₀ τt).map (probFlow P₀ τt τm)) :=
            (lintegral_map hfz_meas.ennreal_ofReal
              (contDiff_probFlow P₀ hτt hτm).continuous.measurable).symm
        _ = ∫⁻ z, ENNReal.ofReal (f_z z) ∂(tildeLaw P₀ τm) := by
            rw [tildeLaw_map_probFlow P₀ hτt hτm]
        _ = ∫⁻ z, ENNReal.ofReal (tildeDensity P₀ τm z) * ENNReal.ofReal (f_z z) ∂volume := by
            rw [tildeLaw_eq_withDensity P₀ hτm,
              lintegral_withDensity_eq_lintegral_mul _ hdens_meas hfz_meas.ennreal_ofReal]
            simp only [Pi.mul_apply]
        _ = ∫⁻ z in U,
              ENNReal.ofReal (‖tildeJ P₀ τm (F z)‖ ^ 4 * tildeDensity P₀ τm z) ∂volume := by
            rw [← lintegral_indicator hU_meas]
            refine lintegral_congr fun z ↦ ?_
            by_cases hz : z ∈ U
            · simp only [f_z, Set.indicator_of_mem hz]
              rw [← ENNReal.ofReal_mul (tildeDensity_pos P₀ hτm z).le, mul_comm]
            · simp [f_z, Set.indicator_of_notMem hz]
    obtain ⟨hint_J4, hmom_J4⟩ := moment_tildeJ_pow_four_le P₀ hτm
    have hg_eq : ∫⁻ y, g y ∂volume =
        ENNReal.ofReal (∫ y, ‖tildeJ P₀ τm y‖ ^ 4 ∂(tildeLaw P₀ τm)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_J4
          (Filter.Eventually.of_forall fun _ ↦ by positivity),
        tildeLaw_eq_withDensity P₀ hτm,
        lintegral_withDensity_eq_lintegral_mul _ hdens_meas hcont_J.measurable.ennreal_ofReal]
      exact lintegral_congr fun y ↦ by
        simp only [g, Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (tildeDensity_pos P₀ hτm y).le, mul_comm]
    set B : ℝ := 1024 * (1 + (16 : ℝ) ^ 4) * ((d : ℝ) / (τt * (1 - τt))) ^ 4
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have h4mom_le : 4 * ∫ y, ‖tildeJ P₀ τm y‖ ^ 4 ∂(tildeLaw P₀ τm) ≤ B := by
      have hdiv_le : ((d : ℝ) / (τm * (1 - τm))) ^ 4 ≤ 16 * ((d : ℝ) / (τt * (1 - τt))) ^ 4 :=
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg d)
          (mul_pos hτm.1 (sub_pos.mpr hτm.2)).le)
          (div_le_div_of_nonneg_left (Nat.cast_nonneg d)
            (mul_pos (by norm_num) (mul_pos hτt.1 (sub_pos.mpr hτt.2)))
            (tau_mul_one_sub_le_of_mem_Icc hT hC₀_pos hC₁ hStep4 ht₁
              ⟨hτp_lt_τm.le, hτm_lt_τt.le⟩)) 4).trans_eq
          (by field_simp [hτt.1.ne', (sub_pos.mpr hτt.2).ne']; ring)
      calc 4 * ∫ y, ‖tildeJ P₀ τm y‖ ^ 4 ∂(tildeLaw P₀ τm)
          ≤ 4 * (16 * (1 + (16 : ℝ) ^ 4) * (16 * ((d : ℝ) / (τt * (1 - τt))) ^ 4)) :=
            mul_le_mul_of_nonneg_left (hmom_J4.trans
              (mul_le_mul_of_nonneg_left hdiv_le (by positivity))) (by norm_num)
        _ = B := by dsimp only [B]; ring
    have hlint_le : ∫⁻ x, ENNReal.ofReal (f_x x) ∂(tildeLaw P₀ τt) ≤ ENNReal.ofReal B := by
      calc ∫⁻ x, ENNReal.ofReal (f_x x) ∂(tildeLaw P₀ τt)
          = ∫⁻ z in U, ENNReal.ofReal (‖tildeJ P₀ τm (F z)‖ ^ 4 * tildeDensity P₀ τm z) ∂volume :=
            hpush_with
        _ ≤ ∫⁻ z in U, 4 * (ENNReal.ofReal |(fderiv ℝ F z).det| * g (F z)) ∂volume :=
            setLIntegral_mono' hU_meas fun z hz ↦
              (ENNReal.ofReal_le_ofReal (q := 4 * (|(fderiv ℝ F z).det| *
                (‖tildeJ P₀ τm (F z)‖ ^ 4 * tildeDensity P₀ τm (F z)))) (by
                  have h1 : (1 / 2 : ℝ) ≤ |(fderiv ℝ F z).det| := hDet z hz
                  have h2 : tildeDensity P₀ τm z ≤ 2 * tildeDensity P₀ τm (F z) := hDens z hz
                  have hnn : 0 ≤ ‖tildeJ P₀ τm (F z)‖ ^ 4 * tildeDensity P₀ τm (F z) :=
                    mul_nonneg (by positivity) (tildeDensity_pos P₀ hτm _).le
                  calc ‖tildeJ P₀ τm (F z)‖ ^ 4 * tildeDensity P₀ τm z
                      ≤ ‖tildeJ P₀ τm (F z)‖ ^ 4 * (2 * tildeDensity P₀ τm (F z)) :=
                        mul_le_mul_of_nonneg_left h2 (by positivity)
                    _ = 4 * ((1 / 2 : ℝ) *
                          (‖tildeJ P₀ τm (F z)‖ ^ 4 * tildeDensity P₀ τm (F z))) := by ring
                    _ ≤ 4 * (|(fderiv ℝ F z).det| *
                          (‖tildeJ P₀ τm (F z)‖ ^ 4 * tildeDensity P₀ τm (F z))) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hnn)
                          (by norm_num))).trans_eq (by
                  dsimp only [g]
                  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
                    ENNReal.ofReal_mul (abs_nonneg _), show ENNReal.ofReal 4 = 4 by norm_num])
        _ = 4 * ∫⁻ y in F '' U, g y ∂volume := by
            rw [lintegral_const_mul' _ _ (by simp),
              lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_meas
                (fun z _ ↦ (hF_diff z).hasFDerivAt.hasFDerivWithinAt) hInj g]
        _ ≤ 4 * ∫⁻ y, g y ∂volume := mul_le_mul_right (setLIntegral_le_lintegral _ _) 4
        _ ≤ ENNReal.ofReal B := by
            rw [hg_eq, ← show ENNReal.ofReal 4 = 4 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
            exact ENNReal.ofReal_le_ofReal h4mom_le
    have hfx_nn : ∀ x, 0 ≤ f_x x := fun x ↦ by
      dsimp only [f_x]; by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]; positivity
      · rw [Set.indicator_of_notMem hx]
    have hint_fx : Integrable f_x (tildeLaw P₀ τt) :=
      ⟨hfx_meas.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hfx_nn)]
        exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
    refine ⟨hint_fx, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfx_nn)
      hfx_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB_nn hlint_le

/-- Fourth-moment bound on the rescaled score Jacobian along the midpoint interpolation
(`eq:J-l2norm-ub`). -/
theorem sup_integral_tildeJ_interp_pow_four_le
    {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∃ c_small > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {t : ℕ},
      2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small →
      ∀ γ ∈ Set.Icc (0 : ℝ) 1,
        ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
          (fun x ↦ ‖tildeJ P₀ (tauMid T C₀ C₁ t)
            (γ • probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x +
              (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) x
          ∂(tildeLaw P₀ (tau T C₀ C₁ t)) ≤
        C * ((d : ℝ) / (tau T C₀ C₁ t * (1 - tau T C₀ C₁ t))) ^ 4 := by
  obtain ⟨C, hC, c_small, hc, h⟩ := integrable_and_integral_tildeJ_interp_pow_four_le
    (C₃ := C₃) (c_R := c_R) hC₀ hC₁ hC₂
  exact ⟨C, hC, c_small, hc, fun d T P₀ _ {t} hT ht₁ ht₂ hStep4 hSmall γ hγ ↦
    (h d T P₀ hT ht₁ ht₂ hStep4 hSmall γ hγ).2⟩

end MainTheorem

end

end Papers.arxiv_2410_23285
