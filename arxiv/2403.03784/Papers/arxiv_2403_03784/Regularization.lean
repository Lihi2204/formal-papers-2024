/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.RegularityPillars
public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity

import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Analysis.Viscosity.Semijet
import Papers.arxiv_2403_03784.Defs
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Maximum Principle and Boundary Barriers for Regularized Normalized $p(\cdot)$-Laplace Equations

Section 4 uniform $L^\infty$ and boundary equicontinuity estimates for classical solutions to the
regularized Dirichlet problem on concentric balls $B(z, R) \Subset U$:

* Uniform $L^\infty$ maximum principle for classical regularized solutions;
* Linear-plus-radial boundary barrier and interior gradient bound yielding equicontinuity on
  $\overline{B(z, R)}$.

## Main declarations

* `Papers.arxiv_2403_03784.abs_le_of_isClassicalRegNormalizedPLaplaceSolution`.
* `Papers.arxiv_2403_03784.equicontinuousOn_closedBall_of_regNormalizedPLaplace`.

## Source correspondence

* Section 4 (eq. (4.3), `main.tex` L1601–1604) of `arXiv:2403.03784v1`.

## Formalization notes

None in this module (see `README.md#formalization-notes` for paper-level notes).
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric NormalizedPLaplace PaperLib.NormalizedPLaplace
  Set TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

section MaximumPrincipleAndBarrier

private lemma gradient_eq_zero_and_hessianOperator_nonpos_of_isLocalMax {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 2 w x₀) (hmax : IsLocalMax w x₀) :
    ∇ w x₀ = 0 ∧ ∀ v : EuclideanSpace ℝ (Fin n), ⟪TauCeti.hessianOperator w x₀ v, v⟫_ℝ ≤ 0 := by
  have htouch : TouchesFromAboveOn Set.univ w (fun _ ↦ w x₀) x₀ := by
    refine touchesFromAboveOn_iff.mpr ⟨mem_univ _, rfl, nhdsWithin_le_nhds ?_⟩
    exact hmax
  have hjet := mem_upperSemijet_of_touchesFromAboveOn contDiffAt_const htouch
  have heq := eq_gradient_and_le_hessianOperator_of_mem_upperSemijet isOpen_univ hw hjet
  have h0_grad : ∇ (fun _ : EuclideanSpace ℝ (Fin n) ↦ w x₀) x₀ = 0 :=
    gradient_fun_const x₀ (w x₀)
  have h0_hess : TauCeti.hessianOperator (fun _ : EuclideanSpace ℝ (Fin n) ↦ w x₀) x₀ = 0 := by
    rw [← TauCeti.fderiv_gradient]
    have hfun : ∇ (fun _ : EuclideanSpace ℝ (Fin n) ↦ w x₀) = 0 :=
      funext fun y ↦ gradient_fun_const y (w x₀)
    rw [hfun]; simp
  rw [h0_grad] at heq
  refine ⟨heq.1.symm, fun v ↦ ?_⟩
  simpa [h0_hess] using heq.2 v

private lemma trace_add_weighted_inner_nonpos_of_isLocalMax {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ q : EuclideanSpace ℝ (Fin n)}
    {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (hw : ContDiffAt ℝ 2 w x₀) (hmax : IsLocalMax w x₀) :
    0 ≤ -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (TauCeti.hessianOperator w x₀).toLinearMap) -
      (p - 2) * (⟪TauCeti.hessianOperator w x₀ q, q⟫_ℝ / (‖q‖ ^ 2 + ε)) := by
  have hle : ∀ v : EuclideanSpace ℝ (Fin n), ⟪TauCeti.hessianOperator w x₀ v, v⟫_ℝ ≤ 0 :=
    (gradient_eq_zero_and_hessianOperator_nonpos_of_isLocalMax hw hmax).2
  let H := TauCeti.hessianOperator w x₀
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H.toLinearMap =
      ∑ i : Fin n, ⟪H (b i), b i⟫_ℝ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    simp [EuclideanSpace.inner_single_right]
  by_cases hp2 : 2 ≤ p
  · have hsum : ∑ i : Fin n, ⟪H (b i), b i⟫_ℝ ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hle (b i)
    have hq_nonpos : ⟪H q, q⟫_ℝ / (‖q‖ ^ 2 + ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hle q) (by positivity)
    have hprod : (p - 2) * (⟪H q, q⟫_ℝ / (‖q‖ ^ 2 + ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp2) hq_nonpos
    rw [htr]
    linarith
  · push Not at hp2
    by_cases hq0 : q = 0
    · simp only [hq0, map_zero, inner_zero_left, zero_div, mul_zero, sub_zero]
      rw [htr]
      exact neg_nonneg.mpr (Finset.sum_nonpos fun i _ ↦ hle (b i))
    · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      let q₀ : EuclideanSpace ℝ (Fin n) := (‖q‖⁻¹) • q
      have hq₀_norm : ‖q₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
      let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ b i - ⟪b i, q₀⟫_ℝ • q₀
      have hsym : H.IsSymmetric := fun x y ↦ hw.isSelfAdjoint_hessianOperator.isSymmetric x y
      have hsum_proj : ∑ i : Fin n, ⟪b i, q₀⟫_ℝ • b i = q₀ := b.sum_repr' q₀
      have hsum_sq : ∑ i : Fin n, ⟪b i, q₀⟫_ℝ ^ 2 = 1 := by
        have hq := b.sum_inner_mul_inner q₀ q₀
        simp only [real_inner_self_eq_norm_sq, hq₀_norm, one_pow] at hq
        have hterm_sq : ∀ i : Fin n, ⟪b i, q₀⟫_ℝ ^ 2 = ⟪q₀, b i⟫_ℝ * ⟪b i, q₀⟫_ℝ := fun i ↦ by
          rw [real_inner_comm (b i) q₀, sq]
        rw [← hq]
        exact Finset.sum_congr rfl fun i _ ↦ hterm_sq i
      have hid : ∑ i : Fin n, ⟪H (v i), v i⟫_ℝ =
          ∑ i : Fin n, ⟪H (b i), b i⟫_ℝ - ⟪H q₀, q₀⟫_ℝ := by
        have hterm : ∀ i : Fin n, ⟪H (v i), v i⟫_ℝ =
            ⟪H (b i), b i⟫_ℝ - 2 * ⟪b i, q₀⟫_ℝ * ⟪H (b i), q₀⟫_ℝ +
              ⟪b i, q₀⟫_ℝ ^ 2 * ⟪H q₀, q₀⟫_ℝ := fun i ↦ by
          simp only [v, map_sub, map_smul, inner_sub_left, inner_sub_right,
            real_inner_smul_left, real_inner_smul_right]
          have hsq := hsym (b i) q₀
          change ⟪H (b i), q₀⟫_ℝ = ⟪b i, H q₀⟫_ℝ at hsq
          rw [real_inner_comm (H q₀) (b i)] at *
          rw [hsq]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_sq,
          one_mul]
        have hcross : ∑ i : Fin n, 2 * ⟪b i, q₀⟫_ℝ * ⟪H (b i), q₀⟫_ℝ = 2 * ⟪H q₀, q₀⟫_ℝ := by
          have hlin : ∑ i : Fin n, ⟪b i, q₀⟫_ℝ * ⟪H (b i), q₀⟫_ℝ =
              ⟪H (∑ i : Fin n, ⟪b i, q₀⟫_ℝ • b i), q₀⟫_ℝ := by
            rw [map_sum, sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, real_inner_smul_left]
          calc
            ∑ i : Fin n, 2 * ⟪b i, q₀⟫_ℝ * ⟪H (b i), q₀⟫_ℝ =
                2 * ∑ i : Fin n, ⟪b i, q₀⟫_ℝ * ⟪H (b i), q₀⟫_ℝ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = 2 * ⟪H q₀, q₀⟫_ℝ := by rw [hlin, hsum_proj]
        rw [hcross]
        ring
      have hq_eq : ⟪H q, q⟫_ℝ = ‖q‖ ^ 2 * ⟪H q₀, q₀⟫_ℝ := by
        have hqq : q = ‖q‖ • q₀ := by simp [q₀, smul_smul, mul_inv_cancel₀ hqn.ne']
        conv_lhs => rw [hqq, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      have hcoeff : 0 < 1 + (p - 2) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) := by
        have hfrac : ‖q‖ ^ 2 / (‖q‖ ^ 2 + ε) < 1 :=
          (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hε)
        have hneg : -(2 - p) < (p - 2) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) := by
          nlinarith [mul_lt_mul_of_pos_left hfrac (sub_pos.mpr hp2)]
        linarith
      have hsum_v : ∑ i : Fin n, ⟪H (v i), v i⟫_ℝ ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle (v i)
      have hq₀_le : ⟪H q₀, q₀⟫_ℝ ≤ 0 := hle q₀
      rw [htr]
      have hdecomp : -(∑ i : Fin n, ⟪H (b i), b i⟫_ℝ) - (p - 2) * (⟪H q, q⟫_ℝ / (‖q‖ ^ 2 + ε)) =
          -(∑ i : Fin n, ⟪H (v i), v i⟫_ℝ) -
            (1 + (p - 2) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε))) * ⟪H q₀, q₀⟫_ℝ := by
        rw [hid, hq_eq]; ring
      rw [hdecomp]
      nlinarith

/-- Uniform $L^\infty$ maximum principle for classical solutions to
$-\Delta v - (p(x) - 2)\frac{\Delta_\infty v}{\|\nabla v\|^2 + \varepsilon} + v = g$ on $B(z, R)$:
if $|v| \le M_{\partial}$ on $\partial B(z, R)$ and $|g| \le M_g$ on $B(z, R)$, then
$|v| \le \max M_{\partial} M_g$ on $\overline{B(z, R)}$. -/
theorem abs_le_of_isClassicalRegNormalizedPLaplaceSolution {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {p g v : EuclideanSpace ℝ (Fin n) → ℝ} {ε t_minus Mbd Mg : ℝ}
    (hε : 0 < ε) (ht_minus : 1 < t_minus)
    (hp : ∀ x ∈ ball z R, t_minus ≤ p x)
    (hv_cont : ContinuousOn v (closedBall z R))
    (hv_sol : IsClassicalRegNormalizedPLaplaceSolution (ball z R) p g ε v)
    (hbd : ∀ x ∈ sphere z R, |v x| ≤ Mbd) (hg : ∀ x ∈ ball z R, |g x| ≤ Mg) :
    ∀ x ∈ closedBall z R, |v x| ≤ max Mbd Mg := by
  have hM_upper : ∀ (w g' : EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn w (closedBall z R) →
      (∀ x ∈ sphere z R, w x ≤ max Mbd Mg) →
      (∀ x ∈ ball z R, g' x ≤ Mg) →
      IsClassicalRegNormalizedPLaplaceSolution (ball z R) p g' ε w →
      ∀ x ∈ closedBall z R, w x ≤ max Mbd Mg := by
    intro w g' hw_cont hw_bd hg' hw_sol x hx
    obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
      (isCompact_closedBall z R).exists_isMaxOn ⟨z, mem_closedBall_self hR.le⟩ hw_cont
    have hx_le : w x ≤ w x₀ := hx₀_max hx
    rcases eq_or_lt_of_le (mem_closedBall.mp hx₀_cl) with hsph | hint
    · exact hx_le.trans (hw_bd x₀ (mem_sphere.mpr hsph))
    · have hx₀_ball : x₀ ∈ ball z R := mem_ball.mpr hint
      have hw_cd : ContDiffAt ℝ 2 w x₀ :=
        (isClassicalRegNormalizedPLaplaceSolution_iff.mp hw_sol).1.contDiffAt
          (isOpen_ball.mem_nhds hx₀_ball)
      have hmax : IsLocalMax w x₀ := by
        rw [IsLocalMax, IsMaxFilter]
        filter_upwards [isOpen_ball.mem_nhds hx₀_ball] with y hy
        exact hx₀_max (ball_subset_closedBall hy)
      have hgrad := (gradient_eq_zero_and_hessianOperator_nonpos_of_isLocalMax hw_cd hmax).1
      have hpde := (isClassicalRegNormalizedPLaplaceSolution_iff.mp hw_sol).2 x₀ hx₀_ball
      rw [regNormalizedPLaplaceOp_def, hgrad] at hpde
      simp only [map_zero, inner_zero_left, zero_div, mul_zero, sub_zero] at hpde
      have htr_nonpos :
          0 ≤ -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.hessianOperator w x₀).toLinearMap) := by
        simpa [hgrad] using trace_add_weighted_inner_nonpos_of_isLocalMax
          (ht_minus.trans_le (hp x₀ hx₀_ball)) hε hw_cd (q := 0) hmax
      have hw_le_g : w x₀ ≤ g' x₀ := by linarith
      exact hx_le.trans (hw_le_g.trans ((hg' x₀ hx₀_ball).trans (le_max_right _ _)))
  have hv_neg_sol : IsClassicalRegNormalizedPLaplaceSolution (ball z R) p (-g) ε (-v) := by
    rw [isClassicalRegNormalizedPLaplaceSolution_iff]
    refine ⟨(isClassicalRegNormalizedPLaplaceSolution_iff.mp hv_sol).1.neg, fun y hy ↦ ?_⟩
    have hgrad_neg : ∇ (-v) y = -∇ v y := TauCeti.gradient_neg
    have hhess_neg : TauCeti.hessianOperator (-v) y = -TauCeti.hessianOperator v y := by
      have hfun : ∇ (-v) = -∇ v := funext fun _ ↦ TauCeti.gradient_neg
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hfun, fderiv_neg]
    rw [hgrad_neg, hhess_neg, regNormalizedPLaplaceOp_neg]
    have heq := (isClassicalRegNormalizedPLaplaceSolution_iff.mp hv_sol).2 y hy
    change -regNormalizedPLaplaceOp (p y) ε (∇ v y) (TauCeti.hessianOperator v y) + (-v y) = -g y
    linarith
  have hv_upper : ∀ x ∈ closedBall z R, v x ≤ max Mbd Mg :=
    hM_upper v g hv_cont (fun y hy ↦ (abs_le.mp (hbd y hy)).2.trans (le_max_left _ _))
      (fun y hy ↦ (abs_le.mp (hg y hy)).2) hv_sol
  have hv_lower : ∀ x ∈ closedBall z R, -v x ≤ max Mbd Mg :=
    hM_upper (-v) (-g) hv_cont.neg
      (fun y hy ↦ by
        have h := (abs_le.mp (hbd y hy)).1
        dsimp only [Pi.neg_apply]
        linarith [le_max_left Mbd Mg])
      (fun y hy ↦ by
        have h := (abs_le.mp (hg y hy)).1
        dsimp only [Pi.neg_apply]
        linarith)
      hv_neg_sol
  intro x hx
  exact abs_le.mpr ⟨by have h := hv_lower x hx; linarith,
    hv_upper x hx⟩

private lemma one_le_trace_elliptic_matrix {n : ℕ} (hn : 2 ≤ n)
    {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (q : EuclideanSpace ℝ (Fin n)) :
    1 ≤ (n : ℝ) + (p - 2) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) := by
  have hfrac_nonneg : 0 ≤ ‖q‖ ^ 2 / (‖q‖ ^ 2 + ε) := by positivity
  have hfrac_lt : ‖q‖ ^ 2 / (‖q‖ ^ 2 + ε) < 1 :=
    (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hε)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hp2 : 2 ≤ p
  · have hmul : 0 ≤ (p - 2) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) :=
      mul_nonneg (sub_nonneg.mpr hp2) hfrac_nonneg
    linarith
  · push Not at hp2
    have hmul : -1 < (p - 2) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) := by
      have h1 : -(1 : ℝ) < p - 2 := by linarith
      have h2 : (p - 2) * 1 ≤ (p - 2) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) :=
        mul_le_mul_of_nonpos_left hfrac_lt.le (sub_nonpos.mpr hp2.le)
      linarith
    linarith

private lemma trace_id_euclideanSpace (n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap = n := by
  simp

private lemma boundary_barrier_estimate {n : ℕ} (hn : 2 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {p g v u : EuclideanSpace ℝ (Fin n) → ℝ} {ε t_minus Mv Mg : ℝ}
    (hε : 0 < ε) (ht_minus : 1 < t_minus)
    (hp : ∀ x ∈ ball z R, t_minus ≤ p x)
    (hv_cont : ContinuousOn v (closedBall z R))
    (hv_bd : Set.EqOn v u (sphere z R))
    (hv_sol : IsClassicalRegNormalizedPLaplaceSolution (ball z R) p g ε v)
    (hg_bnd : ∀ x ∈ ball z R, |g x| ≤ Mg)
    (hv_bnd : ∀ x ∈ closedBall z R, |v x| ≤ Mv)
    {η δu : ℝ} (hη : 0 < η) (hδu : 0 < δu)
    (hu_uc : ∀ x ∈ closedBall z R, ∀ y ∈ sphere z R, dist x y < δu → |u x - u y| ≤ η) :
    ∀ y₀ ∈ sphere z R, ∀ x ∈ closedBall z R,
      |v x - u y₀| ≤ η + ((4 * R * max Mv 0) / δu ^ 2) * (R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ) +
        ((max Mg 0 + max Mv 0 + 1) / 2) * (R ^ 2 - ‖x - z‖ ^ 2) := by
  intro y₀ hy₀
  let C₁ : ℝ := (4 * R * max Mv 0) / δu ^ 2
  let M₀ : ℝ := max Mg 0 + max Mv 0
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    η + C₁ * (R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ) + ((M₀ + 1) / 2) * (R ^ 2 - ‖x - z‖ ^ 2)
  have hinner_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪y₀ - z, x - z⟫_ℝ) :=
    (innerSL ℝ (y₀ - z)).contDiff.comp (contDiff_id.sub contDiff_const)
  have hnorm_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - z‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hW_cd : ContDiff ℝ 2 W :=
    (contDiff_const.add
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hinner_cd)))).add
      (contDiff_const.mul (contDiff_const.sub hnorm_cd))
  have hW_hess : ∀ x w, TauCeti.hessianOperator W x w = (-(M₀ + 1)) • w := fun x w ↦ by
    have hfun : W = fun t ↦
        (η + C₁ * R + ((M₀ + 1) / 2) * R ^ 2) +
          (-(C₁ / R)) * ⟪y₀ - z, t - z⟫_ℝ + (-(M₀ + 1) / 2) * ‖t - z‖ ^ 2 := by
      funext t; ring
    have hgrad : ∇ W = fun t ↦ (-(C₁ / R)) • (y₀ - z) + (-(M₀ + 1)) • (t - z) := by
      funext t
      have hgf : HasGradientAt W ((-(C₁ / R)) • (y₀ - z) + (-(M₀ + 1)) • (t - z)) t := by
        rw [hasGradientAt_iff_hasFDerivAt, hfun]
        have hf1 : HasFDerivAt (fun s ↦ ⟪y₀ - z, s - z⟫_ℝ) (innerSL ℝ (y₀ - z)) t := by
          have h := (innerSL ℝ (y₀ - z)).hasFDerivAt.comp t ((hasFDerivAt_id t).sub_const z)
          rwa [ContinuousLinearMap.comp_id] at h
        have hf2 := TauCeti.hasFDerivAt_norm_sq_sub z t
        refine (((hasFDerivAt_const (η + C₁ * R + ((M₀ + 1) / 2) * R ^ 2) t).add
          (hf1.const_mul (-(C₁ / R)))).add (hf2.const_mul (-(M₀ + 1) / 2))).congr_fderiv ?_
        ext k
        simp only [toDual_apply_apply, add_apply, zero_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          inner_add_left, real_inner_smul_left]
        ring
      exact hgf.gradient
    rw [← TauCeti.fderiv_gradient, hgrad]
    have hf2 : HasFDerivAt (fun t ↦ (-(C₁ / R)) • (y₀ - z) + (-(M₀ + 1)) • (t - z))
        ((-(M₀ + 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      ((hasFDerivAt_const (𝕜 := ℝ) ((-(C₁ / R)) • (y₀ - z)) x).add
        (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).const_smul (-(M₀ + 1)))).congr_fderiv
        (by rw [zero_add])
    rw [hf2.fderiv]
    simp
  have hℓ_nonneg : ∀ x ∈ closedBall z R, 0 ≤ R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ := by
    intro x hx
    have hy0_norm : ‖y₀ - z‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy₀
    have hcs : ⟪y₀ - z, x - z⟫_ℝ ≤ R ^ 2 := by
      calc
        ⟪y₀ - z, x - z⟫_ℝ ≤ ‖y₀ - z‖ * ‖x - z‖ := real_inner_le_norm _ _
        _ ≤ R * R := by rw [hy0_norm]; exact mul_le_mul_of_nonneg_left hx hR.le
        _ = R ^ 2 := (sq R).symm
    have hmul : (1 / R) * ⟪y₀ - z, x - z⟫_ℝ ≤ R := by
      calc
        (1 / R) * ⟪y₀ - z, x - z⟫_ℝ ≤ (1 / R) * R ^ 2 := by gcongr
        _ = R := by field_simp
    linarith
  have hφ₁_nonneg : ∀ x ∈ closedBall z R, 0 ≤ R ^ 2 - ‖x - z‖ ^ 2 := by
    intro x hx
    have hx' : ‖x - z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
    nlinarith [norm_nonneg (x - z)]
  have hW_bdry : ∀ x ∈ sphere z R, |v x - u y₀| ≤ W x := by
    intro x hx
    have hx_cl : x ∈ closedBall z R := sphere_subset_closedBall hx
    have hy0_cl : y₀ ∈ closedBall z R := sphere_subset_closedBall hy₀
    rw [hv_bd hx]
    by_cases hdist : dist x y₀ < δu
    · have h1 := hu_uc x hx_cl y₀ hy₀ hdist
      have h2 : 0 ≤ C₁ * (R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ) :=
        mul_nonneg (by positivity) (hℓ_nonneg x hx_cl)
      have h3 : 0 ≤ ((M₀ + 1) / 2) * (R ^ 2 - ‖x - z‖ ^ 2) :=
        mul_nonneg (by positivity) (hφ₁_nonneg x hx_cl)
      dsimp [W]; linarith
    · push Not at hdist
      have hy0_norm : ‖y₀ - z‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy₀
      have hx_norm : ‖x - z‖ = R := by simpa [mem_sphere, dist_eq_norm] using hx
      have hsq : δu ^ 2 ≤ 2 * R * (R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ) := by
        have hdist_sq : δu ^ 2 ≤ ‖x - y₀‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (x - y₀)])
            (by simpa [dist_eq_norm] using hdist)
        have hnorm_sq : ‖x - y₀‖ ^ 2 = 2 * R * (R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ) := by
          have heq : x - y₀ = (x - z) - (y₀ - z) := by abel
          rw [heq, norm_sub_sq_real, hx_norm, hy0_norm, real_inner_comm]
          field_simp
          ring
        linarith
      have hC_bound : 2 * max Mv 0 ≤ C₁ * (R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ) := by
        have hpos : 0 < δu ^ 2 := sq_pos_of_pos hδu
        calc
          2 * max Mv 0 = (4 * R * max Mv 0 / δu ^ 2) * (δu ^ 2 / (2 * R)) := by field_simp; ring
          _ ≤ C₁ * (R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            linarith
      have hdiff : |u x - u y₀| ≤ 2 * max Mv 0 := by
        have hx_u : |u x| ≤ Mv := by simpa [hv_bd hx] using hv_bnd x hx_cl
        have hy_u : |u y₀| ≤ Mv := by simpa [hv_bd hy₀] using hv_bnd y₀ hy0_cl
        have := abs_sub (u x) (u y₀)
        linarith [le_max_left Mv 0]
      have h3 : 0 ≤ ((M₀ + 1) / 2) * (R ^ 2 - ‖x - z‖ ^ 2) :=
        mul_nonneg (by positivity) (hφ₁_nonneg x hx_cl)
      dsimp [W]; linarith
  have hmax_check : ∀ s ∈ ({1, -1} : Set ℝ), ∀ x ∈ closedBall z R, s * (v x - u y₀) ≤ W x := by
    intro s hs
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    let d : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ s * (v x - u y₀) - W x
    have hd_cont : ContinuousOn d (closedBall z R) :=
      (continuousOn_const.mul (hv_cont.sub continuousOn_const)).sub hW_cd.continuous.continuousOn
    obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
      (isCompact_closedBall z R).exists_isMaxOn ⟨z, mem_closedBall_self hR.le⟩ hd_cont
    have hd_nonpos : d x₀ ≤ 0 := by
      rcases eq_or_lt_of_le (mem_closedBall.mp hx₀_cl) with hsph | hint
      · have hbd' := hW_bdry x₀ (mem_sphere.mpr hsph)
        rcases hs with rfl | rfl
        · dsimp [d]; linarith [(abs_le.mp hbd').2]
        · dsimp [d]; linarith [(abs_le.mp hbd').1]
      · exfalso
        have hx₀_ball : x₀ ∈ ball z R := mem_ball.mpr hint
        have hv_cd := (isClassicalRegNormalizedPLaplaceSolution_iff.mp hv_sol).1
        have hd_cd : ContDiffAt ℝ 2 d x₀ :=
          ((contDiffAt_const.mul ((hv_cd.contDiffAt (isOpen_ball.mem_nhds hx₀_ball)).sub
            contDiffAt_const)).sub hW_cd.contDiffAt)
        have hlocmax : IsLocalMax d x₀ := by
          rw [IsLocalMax, IsMaxFilter]
          filter_upwards [isOpen_ball.mem_nhds hx₀_ball] with y hy
          exact hx₀_max (ball_subset_closedBall hy)
        have hp_at : 1 < p x₀ := ht_minus.trans_le (hp x₀ hx₀_ball)
        have htr_nonneg := trace_add_weighted_inner_nonpos_of_isLocalMax hp_at hε hd_cd
          (q := ∇ v x₀) hlocmax
        have hd_hess : TauCeti.hessianOperator d x₀ =
            s • TauCeti.hessianOperator v x₀ - TauCeti.hessianOperator W x₀ := by
          have hgrad_ev : ∇ d =ᶠ[𝓝 x₀] fun t ↦ s • ∇ v t - ∇ W t := by
            filter_upwards [isOpen_ball.mem_nhds hx₀_ball] with t ht
            have hvt : DifferentiableAt ℝ v t :=
              (hv_cd.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_ball.mem_nhds ht)
            have hwt : DifferentiableAt ℝ W t := hW_cd.differentiable (by norm_num) t
            have h1 : ∇ d t = ∇ (fun x ↦ s * (v x - u y₀)) t - ∇ W t :=
              TauCeti.gradient_sub ((hvt.sub_const (u y₀)).const_mul s) hwt
            have h2 : ∇ (fun x ↦ s * (v x - u y₀)) t = s • ∇ (fun x ↦ v x - u y₀) t := by
              simpa [Pi.smul_def] using
                TauCeti.gradient_const_smul (f := fun x ↦ v x - u y₀) (x := t) s
            have h3 : ∇ (fun x ↦ v x - u y₀) t = ∇ v t := by
              simp [sub_eq_add_neg]
            rw [h1, h2, h3]
          have hfd_eq : fderiv ℝ (∇ d) x₀ =
              fderiv ℝ (fun t ↦ s • ∇ v t - ∇ W t) x₀ := hgrad_ev.fderiv_eq
          have hvd : DifferentiableAt ℝ (∇ v) x₀ :=
            ((hv_cd.contDiffAt (isOpen_ball.mem_nhds hx₀_ball)).gradient_right (m := 1)
              le_rfl).differentiableAt one_ne_zero
          have hwd : DifferentiableAt ℝ (∇ W) x₀ :=
            (hW_cd.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
          have h_fd : HasFDerivAt (fun t ↦ s • ∇ v t - ∇ W t)
              (s • fderiv ℝ (∇ v) x₀ - fderiv ℝ (∇ W) x₀) x₀ :=
            (hvd.hasFDerivAt.const_smul s).sub hwd.hasFDerivAt
          rw [← TauCeti.fderiv_gradient, hfd_eq, h_fd.fderiv,
            TauCeti.fderiv_gradient, TauCeti.fderiv_gradient]
        have hW_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.hessianOperator W x₀).toLinearMap = -(M₀ + 1) * (n : ℝ) := by
          have hfun : TauCeti.hessianOperator W x₀ =
              (-(M₀ + 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
            ContinuousLinearMap.ext fun w ↦ hW_hess x₀ w
          rw [hfun, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
            trace_id_euclideanSpace]
        have hW_inf : ⟪TauCeti.hessianOperator W x₀ (∇ v x₀), ∇ v x₀⟫_ℝ =
            -(M₀ + 1) * ‖∇ v x₀‖ ^ 2 := by
          rw [hW_hess, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hpde := (isClassicalRegNormalizedPLaplaceSolution_iff.mp hv_sol).2 x₀ hx₀_ball
        have hv_eq_tr :
            -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
              (TauCeti.hessianOperator d x₀).toLinearMap) -
              (p x₀ - 2) *
                (⟪TauCeti.hessianOperator d x₀ (∇ v x₀), ∇ v x₀⟫_ℝ / (‖∇ v x₀‖ ^ 2 + ε)) =
            s * (g x₀ - v x₀) -
              (M₀ + 1) * ((n : ℝ) + (p x₀ - 2) * (‖∇ v x₀‖ ^ 2 / (‖∇ v x₀‖ ^ 2 + ε))) := by
          rw [hd_hess]
          simp only [sub_apply, smul_apply, ContinuousLinearMap.toLinearMap_sub,
            ContinuousLinearMap.toLinearMap_smul, map_sub, map_smul, smul_eq_mul,
            inner_sub_left, real_inner_smul_left]
          rw [hW_tr, hW_inf]
          have hv_op :
              -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
                (TauCeti.hessianOperator v x₀).toLinearMap) -
                (p x₀ - 2) *
                  (⟪TauCeti.hessianOperator v x₀ (∇ v x₀), ∇ v x₀⟫_ℝ / (‖∇ v x₀‖ ^ 2 + ε)) =
              g x₀ - v x₀ := by
            rw [regNormalizedPLaplaceOp_def] at hpde
            linarith
          have hmul : s * (g x₀ - v x₀) =
              s * (-(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
                (TauCeti.hessianOperator v x₀).toLinearMap) -
                (p x₀ - 2) *
                  (⟪TauCeti.hessianOperator v x₀ (∇ v x₀), ∇ v x₀⟫_ℝ /
                    (‖∇ v x₀‖ ^ 2 + ε))) := by
            rw [hv_op]
          rw [hmul]
          ring
        have hbd_gv : s * (g x₀ - v x₀) ≤ M₀ := by
          have hg_abs : |g x₀| ≤ max Mg 0 := (hg_bnd x₀ hx₀_ball).trans (le_max_left _ _)
          have hv_abs : |v x₀| ≤ max Mv 0 :=
            (hv_bnd x₀ (ball_subset_closedBall hx₀_ball)).trans (le_max_left _ _)
          have hgv_abs : |g x₀ - v x₀| ≤ M₀ := by
            dsimp [M₀]
            exact (abs_sub _ _).trans (add_le_add hg_abs hv_abs)
          calc
            s * (g x₀ - v x₀) ≤ |s * (g x₀ - v x₀)| := le_abs_self _
            _ = |s| * |g x₀ - v x₀| := abs_mul _ _
            _ = |g x₀ - v x₀| := by rw [hs_abs, one_mul]
            _ ≤ M₀ := hgv_abs
        have htr_one := one_le_trace_elliptic_matrix hn hp_at hε (∇ v x₀)
        have hM1_pos : 0 < M₀ + 1 := by
          dsimp [M₀]; positivity
        have hW_lower : M₀ + 1 ≤
            (M₀ + 1) * ((n : ℝ) + (p x₀ - 2) * (‖∇ v x₀‖ ^ 2 / (‖∇ v x₀‖ ^ 2 + ε))) := by
          simpa using mul_le_mul_of_nonneg_left htr_one hM1_pos.le
        rw [hv_eq_tr] at htr_nonneg
        linarith
    intro x hx
    have hx_le : d x ≤ d x₀ := hx₀_max hx
    dsimp [d] at hx_le hd_nonpos
    linarith
  intro x hx
  have h1 := hmax_check 1 (Or.inl rfl) x hx
  have h2 := hmax_check (-1) (Or.inr rfl) x hx
  dsimp only [W, C₁, M₀] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform equicontinuity on $\overline{B(z, R)}$ for any family of classical regularized
solutions $\{v_k\}$ sharing continuous boundary data $u$ on $\partial B(z, R)$ and obeying uniform
$L^\infty$ bounds on $v_k, g_k$ and uniform ellipticity/Lipschitz bounds on $p_k$. -/
theorem equicontinuousOn_closedBall_of_regNormalizedPLaplace {n : ℕ} (hn : 2 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k ∧ ε k ≤ 1)
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedBall z R))
    {t_minus t_plus Mg Mv : ℝ} {Lp : ℝ≥0}
    (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus) (hMg : 0 ≤ Mg) (hMv : 0 ≤ Mv)
    (hp_bnd : ∀ k, ∀ x ∈ ball z R, t_minus ≤ p_k k x ∧ p_k k x ≤ t_plus)
    (hp_lip : ∀ k, LipschitzOnWith Lp (p_k k) (ball z R))
    (hg_bnd : ∀ k, ∀ x ∈ ball z R, |g_k k x| ≤ Mg)
    (hv_cont : ∀ k, ContinuousOn (v_k k) (closedBall z R))
    (hv_bd : ∀ k, Set.EqOn (v_k k) u (sphere z R))
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution (ball z R) (p_k k) (g_k k)
      (ε k) (v_k k))
    (hv_bnd : ∀ k, ∀ x ∈ closedBall z R, |v_k k x| ≤ Mv) :
    Equicontinuous (fun k (x : closedBall z R) ↦ v_k k x) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro η hη
  let η₁ : ℝ := η / 3
  have hη₁ : 0 < η₁ := by positivity
  obtain ⟨δu, hδu, hu_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall z R).uniformContinuousOn_of_continuous hu_cont)
    (η₁ / 2) (half_pos hη₁)
  let C₁ : ℝ := (4 * R * max Mv 0) / δu ^ 2
  let M₀ : ℝ := max Mg 0 + max Mv 0
  let K_bar : ℝ := C₁ + (M₀ + 1) * R
  have hK_bar : 0 ≤ K_bar := by dsimp [K_bar, C₁, M₀]; positivity
  let δ_bnd : ℝ := min (R / 4) ((η₁ / 4) / (K_bar + 1))
  have hδ_bnd : 0 < δ_bnd := lt_min (by linarith) (div_pos (by positivity) (by linarith))
  let r_in : ℝ := R - δ_bnd / 2
  have hr_in_pos : 0 < r_in := by
    have : δ_bnd ≤ R / 4 := min_le_left _ _
    dsimp [r_in]; linarith
  have hr_in_lt : r_in < R := by dsimp [r_in]; linarith
  obtain ⟨α, _, _, C_grad, hC_grad, hgrad_est⟩ :=
    siltakoski_regNormalizedPLaplace_holder_grad hn ht_minus ht_plus Lp hMg hMv
      hr_in_pos hr_in_lt
  have hbar : ∀ k, ∀ y₀ ∈ sphere z R, ∀ x ∈ closedBall z R,
      |v_k k x - u y₀| ≤ η₁ / 2 + K_bar * dist x y₀ := by
    intro k y₀ hy₀ x hx
    have hraw := boundary_barrier_estimate hn z hR (hε k).1 ht_minus
      (fun y hy ↦ (hp_bnd k y hy).1) (hv_cont k) (hv_bd k) (hv_sol k) (hg_bnd k) (hv_bnd k)
      (half_pos hη₁) hδu
      (fun x' hx' y' hy' hd ↦ (hu_uc x' hx' y' (sphere_subset_closedBall hy') hd).le)
      y₀ hy₀ x hx
    have hy0_norm : ‖y₀ - z‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy₀
    have hℓ_le : R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ ≤ dist x y₀ := by
      have hrewrite : R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ = (1 / R) * ⟪y₀ - z, y₀ - x⟫_ℝ := by
        have hsub : y₀ - x = (y₀ - z) - (x - z) := by abel
        conv_rhs => rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq, hy0_norm]
        field_simp
      rw [hrewrite]
      calc
        (1 / R) * ⟪y₀ - z, y₀ - x⟫_ℝ ≤ (1 / R) * (‖y₀ - z‖ * ‖y₀ - x‖) := by
          gcongr; exact real_inner_le_norm _ _
        _ = dist x y₀ := by
          rw [hy0_norm, dist_comm, dist_eq_norm]
          field_simp
    have hφ₁_le : R ^ 2 - ‖x - z‖ ^ 2 ≤ 2 * R * dist x y₀ := by
      have hx_le : ‖x - z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
      have htri : R - ‖x - z‖ ≤ dist x y₀ := by
        rw [← hy0_norm, dist_comm, dist_eq_norm]
        have := norm_sub_norm_le (y₀ - z) (x - z)
        simpa [sub_sub_sub_cancel_right] using this
      calc
        R ^ 2 - ‖x - z‖ ^ 2 = (R + ‖x - z‖) * (R - ‖x - z‖) := by ring
        _ ≤ (2 * R) * dist x y₀ := by
          refine mul_le_mul (by linarith) htri ?_ (by positivity)
          linarith [norm_nonneg (x - z)]
    have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hM0_nn : 0 ≤ (M₀ + 1) / 2 := by dsimp [M₀]; positivity
    calc
      |v_k k x - u y₀| ≤ η₁ / 2 + C₁ * (R - (1 / R) * ⟪y₀ - z, x - z⟫_ℝ) +
          ((M₀ + 1) / 2) * (R ^ 2 - ‖x - z‖ ^ 2) := hraw
      _ ≤ η₁ / 2 + C₁ * dist x y₀ + ((M₀ + 1) / 2) * (2 * R * dist x y₀) := by
        gcongr
      _ = η₁ / 2 + K_bar * dist x y₀ := by dsimp [K_bar]; ring
  let δ : ℝ := min (δ_bnd / 2) (η / (C_grad + 1))
  refine ⟨δ, lt_min (half_pos hδ_bnd) (div_pos hη (by linarith)), fun x hx k ↦ ?_⟩
  rw [Subtype.dist_eq] at hx
  rw [Real.dist_eq, abs_sub_comm]
  rcases le_or_gt (R - δ_bnd) ‖x₀.1 - z‖ with hout | hin
  · have hx0_pos : 0 < ‖x₀.1 - z‖ := by
      have : δ_bnd ≤ R / 4 := min_le_left _ _
      linarith
    let y₀ : EuclideanSpace ℝ (Fin n) := z + (R / ‖x₀.1 - z‖) • (x₀.1 - z)
    have hy₀ : y₀ ∈ sphere z R := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR.le hx0_pos.le), div_mul_cancel₀ _ hx0_pos.ne']
    have hx0_y0 : dist x₀.1 y₀ ≤ δ_bnd := by
      rw [dist_eq_norm]
      have hx0_le : ‖x₀.1 - z‖ ≤ R := by rw [← dist_eq_norm]; exact mem_closedBall.mp x₀.2
      have hdiff : x₀.1 - y₀ = (1 - R / ‖x₀.1 - z‖) • (x₀.1 - z) := by
        dsimp [y₀]; rw [sub_smul, one_smul]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonpos]
      · have heq : -(1 - R / ‖x₀.1 - z‖) * ‖x₀.1 - z‖ = R - ‖x₀.1 - z‖ := by
          field_simp; ring
        rw [heq]
        linarith
      · exact sub_nonpos.mpr ((one_le_div hx0_pos).mpr hx0_le)
    have hx_y0 : dist x.1 y₀ < 2 * δ_bnd := by
      calc
        dist x.1 y₀ ≤ dist x.1 x₀.1 + dist x₀.1 y₀ := dist_triangle _ _ _
        _ < δ_bnd / 2 + δ_bnd := add_lt_add_of_lt_of_le (hx.trans_le (min_le_left _ _)) hx0_y0
        _ < 2 * δ_bnd := by linarith
    have hb1 := hbar k y₀ hy₀ x.1 x.2
    have hb2 := hbar k y₀ hy₀ x₀.1 x₀.2
    have hKb : K_bar * (2 * δ_bnd) ≤ η₁ / 2 := by
      have hδ_le : δ_bnd ≤ (η₁ / 4) / (K_bar + 1) := min_le_right _ _
      calc
        K_bar * (2 * δ_bnd) ≤ K_bar * (2 * ((η₁ / 4) / (K_bar + 1))) := by gcongr
        _ = (K_bar / (K_bar + 1)) * (η₁ / 2) := by ring
        _ ≤ 1 * (η₁ / 2) := by gcongr; rw [div_le_one (by linarith)]; linarith
        _ = η₁ / 2 := one_mul _
    have hbx1 : |v_k k x.1 - u y₀| ≤ η₁ := by
      have : K_bar * dist x.1 y₀ ≤ K_bar * (2 * δ_bnd) := by gcongr
      linarith
    have hbx0 : |v_k k x₀.1 - u y₀| ≤ η₁ := by
      have : K_bar * dist x₀.1 y₀ ≤ K_bar * (2 * δ_bnd) := by
        gcongr; linarith
      linarith
    calc
      |v_k k x.1 - v_k k x₀.1| ≤ |v_k k x.1 - u y₀| + |v_k k x₀.1 - u y₀| := by
        simpa [abs_sub_comm] using abs_sub_le (v_k k x.1) (u y₀) (v_k k x₀.1)
      _ ≤ η₁ + η₁ := add_le_add hbx1 hbx0
      _ < η := by dsimp [η₁]; linarith
  · have hx0_ball : x₀.1 ∈ ball z r_in := by
      rw [mem_ball, dist_eq_norm]; dsimp [r_in]; linarith
    have hx_ball : x.1 ∈ ball z r_in := by
      rw [mem_ball]
      calc
        dist x.1 z ≤ dist x.1 x₀.1 + dist x₀.1 z := dist_triangle _ _ _
        _ < δ_bnd / 2 + (R - δ_bnd) := by
          refine add_lt_add (hx.trans_le (min_le_left _ _)) ?_
          simpa [dist_eq_norm] using hin
        _ = r_in := by dsimp [r_in]; ring
    have hgrad_k := (hgrad_est z (ε k) (p_k k) (g_k k) (v_k k) (hε k).1 (hε k).2
      (hp_bnd k) (hp_lip k) (hg_bnd k)
      (fun y hy ↦ hv_bnd k y (ball_subset_closedBall hy)) (hv_sol k)).1
    have hv_cd : ContDiffOn ℝ 2 (v_k k) (ball z R) :=
      (isClassicalRegNormalizedPLaplaceSolution_iff.mp (hv_sol k)).1
    have hmvt : ‖v_k k x.1 - v_k k x₀.1‖ ≤ C_grad * ‖x.1 - x₀.1‖ := by
      refine (convex_ball z r_in).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (hv_cd.differentiableOn (by norm_num) y
          (ball_subset_ball hr_in_lt.le hy)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hr_in_lt.le hy)))
        (fun y hy ↦ ?_) hx0_ball hx_ball
      have hnorm : ‖fderiv ℝ (v_k k) y‖ = ‖∇ (v_k k) y‖ :=
        (TauCeti.norm_gradient_eq_norm_fderiv (v_k k) y).symm
      rw [hnorm]
      exact hgrad_k y hy
    have hdist_le : C_grad * dist x.1 x₀.1 < η := by
      calc
        C_grad * dist x.1 x₀.1 ≤ C_grad * δ := by gcongr
        _ ≤ C_grad * (η / (C_grad + 1)) := by gcongr; exact min_le_right _ _
        _ < η := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
    simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt.trans_lt hdist_le

end MaximumPrincipleAndBarrier

end Papers.arxiv_2403_03784
