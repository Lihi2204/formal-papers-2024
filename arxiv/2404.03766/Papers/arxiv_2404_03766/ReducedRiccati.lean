module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.OptimalControl
public import PaperLib.Analysis.Semigroups.Duhamel

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reduced Riccati Operator and Standard Differential Riccati Equation on `X₁`

This module formalizes Lemma 4.3, Corollary 4.4, and Lemma 4.5 of
Ala' Alalabi and Kirsten Morris,
*Finite-time Linear-Quadratic optimal control of partial differential-algebraic equations*
(`arXiv:2404.03766v1`), proving every statement directly from the finite-time LQ optimality
established in `OptimalControl.lean` without external axioms.

## Main declarations

* `RadialPDAE.QuadraticWeights.Pi1` (Lemma 4.3, equation (4.12)): the bounded linear Riccati
  operator `Π₁(t) : X₁ →L[ℝ] X₁` defined on `[0, t_f]` by
  $$\Pi_1(t) x_1 = T^\dagger(t_f - t) G_1 x_1^{opt}(t_f; x_1, t, t_f)
    + \int_t^{t_f} T^\dagger(r - t) Q_1 x_1^{opt}(r; x_1, t, t_f)\,dr.$$
* `RadialPDAE.QuadraticWeights.optControl_eq_Pi1_feedback` (Lemma 4.3, equation (4.13)):
  feedback representation `u^{opt}(t; x_i, 0, t_f) = -R̃⁻¹ B̃₁† Π₁(t) x₁^{opt}(t)`.
* `RadialPDAE.QuadraticWeights.cost_optControl_eq_Pi1` (Lemma 4.3, equation (4.14)):
  exact minimum-cost identity `J(x_i, u^{opt}; t₀, t_f) = ⟨(x_i)₁, Π₁(t₀) (x_i)₁⟩_{X₁}`.
* `RadialPDAE.QuadraticWeights.isSelfAdjoint_Pi1` and `RadialPDAE.QuadraticWeights.Pi1_nonneg`:
  `Π₁(t)` is self-adjoint and nonnegative on `X₁` for every `t ∈ [0, t_f]`.
* `RadialPDAE.QuadraticWeights.closedLoopEvol`,
  `RadialPDAE.QuadraticWeights.optState1_isClosedLoopMild`, and
  `RadialPDAE.QuadraticWeights.closedLoopEvol_eq_duhamel` (Corollary 4.4, equations
  (4.15)–(4.16)): the optimal dynamical state `x₁^{opt}` satisfies the closed-loop Duhamel
  integral equation for `E₁⁻¹ A₁ - B̃₁ R̃⁻¹ B̃₁† Π₁(t)` and generates the mild evolution
  operator `U(t, s) x₁ := x₁^{opt}(t; x₁, s, t_f)`.
* `RadialPDAE.QuadraticWeights.Pi1_final`, `RadialPDAE.QuadraticWeights.isSelfAdjoint_Pi1`, and
  `RadialPDAE.QuadraticWeights.Pi1_nonneg`: terminal condition `Π₁(t_f) = G₁`, self-adjointness,
  and nonnegativity of `Π₁(t)` (strong continuity, the differential Riccati equation, and
  uniqueness from Lemma 4.5 appear in `RiccatiDRE.lean`).

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2404.03766v1`):
* `\label{projections}` (Lemma 4.3, equations (4.12)–(4.14)): `Pi1`, `optControl_eq_Pi1_feedback`,
  `cost_optControl_eq_Pi1`.
* `\label{mild evolution operator}` (Corollary 4.4, equations (4.15)–(4.16)): `closedLoopEvol`,
  `optState1_isClosedLoopMild`, `closedLoopEvol_eq_duhamel`, `closedLoopEvol_cocycle`,
  `closedLoopEvol_self`.
* `\label{lemma-self-adjoint-pi1}` (Lemma 4.5, parts): `isSelfAdjoint_Pi1`, `Pi1_nonneg`,
  `Pi1_final` (continued in `RiccatiDRE.lean`).

## Formalization Notes

None (formalizes `Π₁(t_f) = G₁` on `X₁`; the weak and strong DRE on `D(E₁⁻¹ A₁)` are formalized
in `Papers.arxiv_2404_03766.RiccatiDRE`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

namespace RadialPDAE

namespace QuadraticWeights

variable {X Z U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {sys : RadialPDAE X Z U}

/-! ### 1. Linearity and Operator Bounds of the Optimal Control & State in Initial State `x₁` -/

/-- Linearity of `optControl` on `[t, t_f]` in the initial dynamical state `x₁`. -/
theorem optControl_linear_in_state1 (w : QuadraticWeights sys) (c1 c2 : ℝ)
    (x1 y1 : sys.X1) {t tf : ℝ} (ht : t ≤ tf) :
    Set.EqOn (w.optControl (c1 • (x1 : X) + c2 • (y1 : X)) t tf)
      (fun s ↦ c1 • w.optControl (x1 : X) t tf s + c2 • w.optControl (y1 : X) t tf s)
      (Icc t tf) := by
  have hx_cont := w.continuousOn_optControl (x1 : X) ht
  have hy_cont := w.continuousOn_optControl (y1 : X) ht
  have hcomb_cont : ContinuousOn
      (fun s ↦ c1 • w.optControl (x1 : X) t tf s + c2 • w.optControl (y1 : X) t tf s)
      (Icc t tf) :=
    (hx_cont.const_smul c1).add (hy_cont.const_smul c2)
  refine (w.eqOn_optControl_of_costGrad_eq_zero (c1 • (x1 : X) + c2 • (y1 : X)) ht
    hcomb_cont fun s hs ↦ ?_).symm
  have hproj_comb : sys.projX1 (c1 • (x1 : X) + c2 • (y1 : X)) = c1 • x1 + c2 • y1 := by
    rw [map_add, map_smul, map_smul, sys.projX1_coe, sys.projX1_coe]
  have hproj_x : sys.projX1 (x1 : X) = x1 := sys.projX1_coe x1
  have hproj_y : sys.projX1 (y1 : X) = y1 := sys.projX1_coe y1
  have hstate_lin : ∀ r ∈ Icc t tf,
      sys.state1 (c1 • x1 + c2 • y1)
        (fun τ ↦ c1 • w.optControl (x1 : X) t tf τ + c2 • w.optControl (y1 : X) t tf τ) t r =
      c1 • sys.state1 x1 (w.optControl (x1 : X) t tf) t r +
        c2 • sys.state1 y1 (w.optControl (y1 : X) t tf) t r := fun r hr ↦ by
    rw [state1_def, state1_def, state1_def, map_add, map_smul, map_smul]
    have hix := sys.intervalIntegrable_semigroup_B1Tilde hr.1
      (hx_cont.mono (Icc_subset_Icc_right hr.2))
    have hiy := sys.intervalIntegrable_semigroup_B1Tilde hr.1
      (hy_cont.mono (Icc_subset_Icc_right hr.2))
    have hint :
        (∫ τ in t..r, sys.T.realOperator (r - τ) (sys.B1Tilde
          (c1 • w.optControl (x1 : X) t tf τ + c2 • w.optControl (y1 : X) t tf τ))) =
        c1 • (∫ τ in t..r,
            sys.T.realOperator (r - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))) +
        c2 • (∫ τ in t..r,
            sys.T.realOperator (r - τ) (sys.B1Tilde (w.optControl (y1 : X) t tf τ))) := by
      calc (∫ τ in t..r, sys.T.realOperator (r - τ) (sys.B1Tilde
              (c1 • w.optControl (x1 : X) t tf τ + c2 • w.optControl (y1 : X) t tf τ)))
          = ∫ τ in t..r,
              (c1 • sys.T.realOperator (r - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ)) +
               c2 • sys.T.realOperator (r - τ) (sys.B1Tilde (w.optControl (y1 : X) t tf τ))) := by
            refine intervalIntegral.integral_congr fun τ _ ↦ ?_
            simp only [map_add, map_smul]
        _ = (∫ τ in t..r,
                c1 • sys.T.realOperator (r - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))) +
            ∫ τ in t..r,
                c2 • sys.T.realOperator (r - τ) (sys.B1Tilde (w.optControl (y1 : X) t tf τ)) :=
            intervalIntegral.integral_add (hix.smul c1) (hiy.smul c2)
        _ = _ := by
            rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]
    rw [hint]
    module
  have hzx := w.costGrad_optControl_eq_zero (x1 : X) ht hs
  have hzy := w.costGrad_optControl_eq_zero (y1 : X) ht hs
  rw [costGrad_eq_reduced, smul_eq_zero] at hzx hzy
  have hzx' := hzx.resolve_left (by norm_num)
  have hzy' := hzy.resolve_left (by norm_num)
  rw [costGrad_eq_reduced, hproj_comb, hstate_lin tf ⟨ht, le_rfl⟩]
  rw [hproj_x] at hzx'
  rw [hproj_y] at hzy'
  have hint_comb :
      (∫ r in s..tf, sys.TAdj.realOperator (r - s)
        (w.Q1 (sys.state1 (c1 • x1 + c2 • y1)
          (fun τ ↦ c1 • w.optControl (x1 : X) t tf τ + c2 • w.optControl (y1 : X) t tf τ)
          t r))) =
      c1 • (∫ r in s..tf, sys.TAdj.realOperator (r - s)
          (w.Q1 (sys.state1 x1 (w.optControl (x1 : X) t tf) t r))) +
        c2 • (∫ r in s..tf, sys.TAdj.realOperator (r - s)
          (w.Q1 (sys.state1 y1 (w.optControl (y1 : X) t tf) t r))) := by
    have hcx : ContinuousOn (fun r ↦ sys.TAdj.realOperator (r - s)
        (w.Q1 (sys.state1 x1 (w.optControl (x1 : X) t tf) t r))) (Icc s tf) :=
      sys.TAdj.continuousOn_realOperator_apply
        (continuous_id.sub continuous_const).continuousOn
        (w.Q1.continuous.comp_continuousOn
          ((sys.continuousOn_state1 x1 ht hx_cont).mono (Icc_subset_Icc_left hs.1)))
    have hcy : ContinuousOn (fun r ↦ sys.TAdj.realOperator (r - s)
        (w.Q1 (sys.state1 y1 (w.optControl (y1 : X) t tf) t r))) (Icc s tf) :=
      sys.TAdj.continuousOn_realOperator_apply
        (continuous_id.sub continuous_const).continuousOn
        (w.Q1.continuous.comp_continuousOn
          ((sys.continuousOn_state1 y1 ht hy_cont).mono (Icc_subset_Icc_left hs.1)))
    calc (∫ r in s..tf, sys.TAdj.realOperator (r - s)
            (w.Q1 (sys.state1 (c1 • x1 + c2 • y1)
              (fun τ ↦ c1 • w.optControl (x1 : X) t tf τ + c2 • w.optControl (y1 : X) t tf τ)
              t r)))
        = ∫ r in s..tf,
            (c1 • sys.TAdj.realOperator (r - s)
                (w.Q1 (sys.state1 x1 (w.optControl (x1 : X) t tf) t r)) +
             c2 • sys.TAdj.realOperator (r - s)
                (w.Q1 (sys.state1 y1 (w.optControl (y1 : X) t tf) t r))) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le hs.2] at hr
          rw [hstate_lin r ⟨hs.1.trans hr.1, hr.2⟩, map_add, map_smul, map_smul,
            map_add, map_smul, map_smul]
      _ = (∫ r in s..tf, c1 • sys.TAdj.realOperator (r - s)
              (w.Q1 (sys.state1 x1 (w.optControl (x1 : X) t tf) t r))) +
          ∫ r in s..tf, c2 • sys.TAdj.realOperator (r - s)
              (w.Q1 (sys.state1 y1 (w.optControl (y1 : X) t tf) t r)) :=
          intervalIntegral.integral_add
            ((uIcc_of_le hs.2 ▸ hcx).intervalIntegrable.smul c1)
            ((uIcc_of_le hs.2 ▸ hcy).intervalIntegrable.smul c2)
      _ = _ := by
          rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  rw [hint_comb]
  simp only [map_add, map_smul]
  calc (2 : ℝ) •
      (c1 • sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s)
          (w.G1 (sys.state1 x1 (w.optControl (x1 : X) t tf) t tf))) +
        c2 • sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s)
          (w.G1 (sys.state1 y1 (w.optControl (y1 : X) t tf) t tf))) +
        (c1 • sys.B1Tilde.adjoint (∫ r in s..tf, sys.TAdj.realOperator (r - s)
          (w.Q1 (sys.state1 x1 (w.optControl (x1 : X) t tf) t r))) +
         c2 • sys.B1Tilde.adjoint (∫ r in s..tf, sys.TAdj.realOperator (r - s)
          (w.Q1 (sys.state1 y1 (w.optControl (y1 : X) t tf) t r)))) +
        (c1 • w.RTilde (w.optControl (x1 : X) t tf s) +
         c2 • w.RTilde (w.optControl (y1 : X) t tf s)))
      = (2 : ℝ) •
          (c1 • (sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s)
              (w.G1 (sys.state1 x1 (w.optControl (x1 : X) t tf) t tf))) +
            sys.B1Tilde.adjoint (∫ r in s..tf, sys.TAdj.realOperator (r - s)
              (w.Q1 (sys.state1 x1 (w.optControl (x1 : X) t tf) t r))) +
            w.RTilde (w.optControl (x1 : X) t tf s)) +
           c2 • (sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s)
              (w.G1 (sys.state1 y1 (w.optControl (y1 : X) t tf) t tf))) +
            sys.B1Tilde.adjoint (∫ r in s..tf, sys.TAdj.realOperator (r - s)
              (w.Q1 (sys.state1 y1 (w.optControl (y1 : X) t tf) t r))) +
            w.RTilde (w.optControl (y1 : X) t tf s))) := by
        congr 1; module
    _ = 0 := by rw [hzx', hzy', smul_zero, smul_zero, add_zero, smul_zero]

/-- Linearity of `optState1` in the initial dynamical state `x₁`. -/
theorem optState1_linear_in_state1 (w : QuadraticWeights sys) (c1 c2 : ℝ)
    (x1 y1 : sys.X1) {t tf s : ℝ} (ht : t ≤ tf) (hs : s ∈ Icc t tf) :
    w.optState1 (c1 • (x1 : X) + c2 • (y1 : X)) t tf s =
      c1 • w.optState1 (x1 : X) t tf s + c2 • w.optState1 (y1 : X) t tf s := by
  have hx_cont := w.continuousOn_optControl (x1 : X) ht
  have hy_cont := w.continuousOn_optControl (y1 : X) ht
  have hproj_comb : sys.projX1 (c1 • (x1 : X) + c2 • (y1 : X)) = c1 • x1 + c2 • y1 := by
    rw [map_add, map_smul, map_smul, sys.projX1_coe, sys.projX1_coe]
  rw [optState1_def, optState1_def, optState1_def, hproj_comb, sys.projX1_coe, sys.projX1_coe]
  rw [sys.state1_congr (c1 • x1 + c2 • y1) hs.1
    ((w.optControl_linear_in_state1 c1 c2 x1 y1 ht).mono (Icc_subset_Icc_right hs.2))]
  rw [state1_def, state1_def, state1_def, map_add, map_smul, map_smul]
  have hix := sys.intervalIntegrable_semigroup_B1Tilde hs.1
    (hx_cont.mono (Icc_subset_Icc_right hs.2))
  have hiy := sys.intervalIntegrable_semigroup_B1Tilde hs.1
    (hy_cont.mono (Icc_subset_Icc_right hs.2))
  have hint :
      (∫ τ in t..s, sys.T.realOperator (s - τ) (sys.B1Tilde
        (c1 • w.optControl (x1 : X) t tf τ + c2 • w.optControl (y1 : X) t tf τ))) =
      c1 • (∫ τ in t..s,
          sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))) +
      c2 • (∫ τ in t..s,
          sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (y1 : X) t tf τ))) := by
    calc (∫ τ in t..s, sys.T.realOperator (s - τ) (sys.B1Tilde
            (c1 • w.optControl (x1 : X) t tf τ + c2 • w.optControl (y1 : X) t tf τ)))
        = ∫ τ in t..s,
            (c1 • sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ)) +
             c2 • sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (y1 : X) t tf τ))) := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          simp only [map_add, map_smul]
      _ = (∫ τ in t..s,
              c1 • sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))) +
          ∫ τ in t..s,
              c2 • sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (y1 : X) t tf τ)) :=
          intervalIntegral.integral_add (hix.smul c1) (hiy.smul c2)
      _ = _ := by rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  rw [hint]
  module

private lemma exists_semigroup_bound (sys : RadialPDAE X Z U) {t0 tf : ℝ} (ht : t0 ≤ tf) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) (tf - t0), ‖sys.T.realOperator s‖ ≤ C := by
  obtain ⟨ω, M, hb⟩ := sys.T.existsGrowthBound
  refine ⟨M * Real.exp (max ω 0 * (tf - t0)), ?_, fun s hs ↦ ?_⟩
  · have hM : 1 ≤ M := hb.one_le
    have hexp : 1 ≤ Real.exp (max ω 0 * (tf - t0)) :=
      Real.one_le_exp (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr ht))
    nlinarith
  · exact (hb.bound s hs.1).trans <|
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1).trans
          (mul_le_mul_of_nonneg_left hs.2 (le_max_right _ _))))
        (by linarith [hb.one_le])

/-- Energy bound for the optimal control `u^{opt}`. -/
private lemma integral_norm_optControl_sq_le (w : QuadraticWeights sys) {t0 tf : ℝ}
    (ht0 : t0 ≤ tf) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc t0 tf, ∀ x1 : sys.X1,
      (∫ s in t..tf, ‖w.optControl (x1 : X) t tf s‖ ^ 2) ≤ K * ‖x1‖ ^ 2 := by
  obtain ⟨C, hC1, hT⟩ := exists_semigroup_bound sys ht0
  have hC0 : 0 ≤ C := by linarith
  have htf0 : 0 ≤ tf - t0 := sub_nonneg.mpr ht0
  have heps0 : 0 < w.eps := w.eps_pos
  let K : ℝ := (‖w.G1‖ + (tf - t0) * ‖w.Q1‖) * C ^ 2 / w.eps
  refine ⟨K, by positivity, fun t ht x1 ↦ ?_⟩
  have httf : t ≤ tf := ht.2
  have hcost_opt := w.cost_optControl_le (x1 : X) httf
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : U)) (Icc t tf))
  have h0_le : w.eps * (∫ s in t..tf, ‖w.optControl (x1 : X) t tf s‖ ^ 2) ≤
      w.cost (x1 : X) (w.optControl (x1 : X) t tf) t tf := by
    rw [w.cost_eq_reducedCost, reducedCost_def]
    have hG1 : 0 ≤ ⟪sys.state1 (sys.projX1 (x1 : X)) (w.optControl (x1 : X) t tf) t tf,
        w.G1 (sys.state1 (sys.projX1 (x1 : X)) (w.optControl (x1 : X) t tf) t tf)⟫ :=
      w.G1_nonneg _
    have hcont_l : ContinuousOn (fun s ↦ w.eps * ‖w.optControl (x1 : X) t tf s‖ ^ 2) (Icc t tf) :=
      ((w.continuousOn_optControl (x1 : X) httf).norm.pow 2).const_smul w.eps
    have hcont_r : ContinuousOn
        (fun s ↦ ⟪sys.state1 (sys.projX1 (x1 : X)) (w.optControl (x1 : X) t tf) t s,
            w.Q1 (sys.state1 (sys.projX1 (x1 : X)) (w.optControl (x1 : X) t tf) t s)⟫ +
          ⟪w.optControl (x1 : X) t tf s, w.RTilde (w.optControl (x1 : X) t tf s)⟫)
        (Icc t tf) := by
      have hx1c := sys.continuousOn_state1 (sys.projX1 (x1 : X)) httf
        (w.continuousOn_optControl (x1 : X) httf)
      exact (hx1c.inner (w.Q1.continuous.comp_continuousOn hx1c)).add
        ((w.continuousOn_optControl (x1 : X) httf).inner
          (w.RTilde.continuous.comp_continuousOn (w.continuousOn_optControl (x1 : X) httf)))
    have hint_le : (∫ s in t..tf, w.eps * ‖w.optControl (x1 : X) t tf s‖ ^ 2) ≤
        ∫ s in t..tf,
          (⟪sys.state1 (sys.projX1 (x1 : X)) (w.optControl (x1 : X) t tf) t s,
              w.Q1 (sys.state1 (sys.projX1 (x1 : X)) (w.optControl (x1 : X) t tf) t s)⟫ +
            ⟪w.optControl (x1 : X) t tf s, w.RTilde (w.optControl (x1 : X) t tf s)⟫) := by
      refine intervalIntegral.integral_mono_on httf
        ((uIcc_of_le httf ▸ hcont_l).intervalIntegrable)
        ((uIcc_of_le httf ▸ hcont_r).intervalIntegrable) fun s _ ↦ ?_
      linarith [w.Q1_nonneg (sys.state1 (sys.projX1 (x1 : X)) (w.optControl (x1 : X) t tf) t s),
        w.RTilde_coercive (w.optControl (x1 : X) t tf s)]
    rw [intervalIntegral.integral_const_mul] at hint_le
    linarith
  have hcost_0 : w.cost (x1 : X) 0 t tf ≤ (‖w.G1‖ + (tf - t0) * ‖w.Q1‖) * C ^ 2 * ‖x1‖ ^ 2 := by
    rw [w.cost_eq_reducedCost, reducedCost_def, sys.projX1_coe]
    have hx0 : ∀ s ∈ Icc t tf, sys.state1 x1 0 t s = sys.T.realOperator (s - t) x1 := fun s _ ↦ by
      simp [state1_def]
    have hnorm : ∀ s ∈ Icc t tf, ‖sys.state1 x1 0 t s‖ ≤ C * ‖x1‖ := fun s hs ↦ by
      rw [hx0 s hs]
      have h1 := (sys.T.realOperator (s - t)).le_opNorm x1
      have h2 := hT (s - t) ⟨sub_nonneg.mpr hs.1, by linarith [ht.1, hs.2]⟩
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hG_bd : ⟪sys.state1 x1 0 t tf, w.G1 (sys.state1 x1 0 t tf)⟫ ≤
        ‖w.G1‖ * C ^ 2 * ‖x1‖ ^ 2 := by
      have h1 := real_inner_le_norm (sys.state1 x1 0 t tf) (w.G1 (sys.state1 x1 0 t tf))
      have h2 := w.G1.le_opNorm (sys.state1 x1 0 t tf)
      have h3 := hnorm tf ⟨httf, le_rfl⟩
      calc ⟪sys.state1 x1 0 t tf, w.G1 (sys.state1 x1 0 t tf)⟫
          ≤ ‖sys.state1 x1 0 t tf‖ * (‖w.G1‖ * ‖sys.state1 x1 0 t tf‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ ≤ (C * ‖x1‖) * (‖w.G1‖ * (C * ‖x1‖)) :=
            mul_le_mul h3 (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
              (by positivity) (by positivity)
        _ = ‖w.G1‖ * C ^ 2 * ‖x1‖ ^ 2 := by ring
    have hQ_bd : (∫ s in t..tf,
        (⟪sys.state1 x1 0 t s, w.Q1 (sys.state1 x1 0 t s)⟫ + ⟪(0 : U), w.RTilde 0⟫)) ≤
        (tf - t0) * ‖w.Q1‖ * C ^ 2 * ‖x1‖ ^ 2 := by
      have hcont_r : ContinuousOn
          (fun s ↦ ⟪sys.state1 x1 0 t s, w.Q1 (sys.state1 x1 0 t s)⟫ +
            ⟪(0 : U), w.RTilde 0⟫) (Icc t tf) := by
        have h0c : ContinuousOn (0 : ℝ → U) (Icc t tf) := continuousOn_const
        have hx1c := sys.continuousOn_state1 x1 httf h0c
        exact (hx1c.inner (w.Q1.continuous.comp_continuousOn hx1c)).add continuousOn_const
      have hmono :
          (∫ s in t..tf, ⟪sys.state1 x1 0 t s, w.Q1 (sys.state1 x1 0 t s)⟫ +
            ⟪(0 : U), w.RTilde 0⟫) ≤
          ∫ _ in t..tf, ‖w.Q1‖ * C ^ 2 * ‖x1‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on httf
          ((uIcc_of_le httf ▸ hcont_r).intervalIntegrable) intervalIntegrable_const fun s hs ↦ ?_
        have h1 := real_inner_le_norm (sys.state1 x1 0 t s) (w.Q1 (sys.state1 x1 0 t s))
        have h2 := w.Q1.le_opNorm (sys.state1 x1 0 t s)
        have h3 := hnorm s hs
        simp only [map_zero, inner_zero_left, add_zero]
        calc ⟪sys.state1 x1 0 t s, w.Q1 (sys.state1 x1 0 t s)⟫
            ≤ ‖sys.state1 x1 0 t s‖ * (‖w.Q1‖ * ‖sys.state1 x1 0 t s‖) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          _ ≤ (C * ‖x1‖) * (‖w.Q1‖ * (C * ‖x1‖)) :=
              mul_le_mul h3 (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
                (by positivity) (by positivity)
          _ = ‖w.Q1‖ * C ^ 2 * ‖x1‖ ^ 2 := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : tf - t ≤ tf - t0 := by linarith [ht.1]
      have hprod : (tf - t) * (‖w.Q1‖ * C ^ 2 * ‖x1‖ ^ 2) ≤
          (tf - t0) * ‖w.Q1‖ * C ^ 2 * ‖x1‖ ^ 2 := by
        nlinarith [mul_nonneg (norm_nonneg w.Q1) (mul_nonneg (sq_nonneg C) (sq_nonneg ‖x1‖))]
      exact hmono.trans hprod
    have h0_fn : (fun s : ℝ ↦
        ⟪sys.state1 x1 (0 : ℝ → U) t s, w.Q1 (sys.state1 x1 0 t s)⟫ +
          ⟪(0 : ℝ → U) s, w.RTilde ((0 : ℝ → U) s)⟫) =
        fun s : ℝ ↦ ⟪sys.state1 x1 0 t s, w.Q1 (sys.state1 x1 0 t s)⟫ + ⟪(0 : U), w.RTilde 0⟫ := rfl
    rw [h0_fn]
    linarith
  have hfin : w.eps * (∫ s in t..tf, ‖w.optControl (x1 : X) t tf s‖ ^ 2) ≤
      (‖w.G1‖ + (tf - t0) * ‖w.Q1‖) * C ^ 2 * ‖x1‖ ^ 2 := by
    have h0' : (fun _ : ℝ ↦ (0 : U)) = 0 := rfl
    rw [h0'] at hcost_opt
    linarith
  calc (∫ s in t..tf, ‖w.optControl (x1 : X) t tf s‖ ^ 2)
      ≤ ((‖w.G1‖ + (tf - t0) * ‖w.Q1‖) * C ^ 2 * ‖x1‖ ^ 2) / w.eps :=
        (le_div_iff₀ w.eps_pos).mpr (by linarith)
    _ = K * ‖x1‖ ^ 2 := by simp only [K]; ring

/-- Uniform operator bound for `optState1 (x₁ : X) t tf s` over `t₀ ≤ t ≤ s ≤ tf`. -/
theorem exists_optState1_bound (w : QuadraticWeights sys) {t0 tf : ℝ} (ht0 : t0 ≤ tf) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc t0 tf, ∀ s ∈ Icc t tf, ∀ x1 : sys.X1,
      ‖w.optState1 (x1 : X) t tf s‖ ≤ M * ‖x1‖ := by
  obtain ⟨C, hC1, hT⟩ := exists_semigroup_bound sys ht0
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨Ku, hKu0, hKu⟩ := w.integral_norm_optControl_sq_le ht0
  have htf0 : 0 ≤ tf - t0 := sub_nonneg.mpr ht0
  let M : ℝ := C + C * ‖sys.B1Tilde‖ * Real.sqrt (tf - t0) * Real.sqrt Ku
  refine ⟨M, by positivity, fun t ht s hs x1 ↦ ?_⟩
  rw [optState1_def, sys.projX1_coe, state1_def]
  have hn1 : ‖sys.T.realOperator (s - t) x1‖ ≤ C * ‖x1‖ := by
    have h1 := (sys.T.realOperator (s - t)).le_opNorm x1
    have h2 := hT (s - t) ⟨sub_nonneg.mpr hs.1, by linarith [ht.1, hs.2]⟩
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hu_cont := w.continuousOn_optControl (x1 : X) ht.2
  have hint_B1 := sys.intervalIntegrable_semigroup_B1Tilde hs.1
    (hu_cont.mono (Icc_subset_Icc_right hs.2))
  have hcs_u : (∫ τ in t..s, ‖w.optControl (x1 : X) t tf τ‖) ≤
      Real.sqrt (tf - t0) * Real.sqrt Ku * ‖x1‖ := by
    have hu_sq_cont : ContinuousOn (fun τ ↦ ‖w.optControl (x1 : X) t tf τ‖ ^ 2) (Icc t tf) :=
      hu_cont.norm.pow 2
    have hu_mem : MemLp (fun τ ↦ ‖w.optControl (x1 : X) t tf τ‖) (ENNReal.ofReal 2)
        (volume.restrict (Ioc t tf)) := by
      have hsq_int : IntegrableOn (fun τ ↦ ‖w.optControl (x1 : X) t tf τ‖ ^ 2) (Ioc t tf) volume :=
        (hu_sq_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have haesm : AEStronglyMeasurable (fun τ ↦ ‖w.optControl (x1 : X) t tf τ‖)
          (volume.restrict (Ioc t tf)) :=
        ((hu_cont.norm).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have h2 := (MeasureTheory.memLp_two_iff_integrable_sq_norm haesm).mpr
        (by simpa [Real.norm_eq_abs, sq_abs] using hsq_int.integrable)
      simpa only [ENNReal.ofReal_ofNat] using h2
    have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
        (volume.restrict (Ioc t tf)) := by
      have : IsFiniteMeasure (volume.restrict (Ioc t tf)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact memLp_const 1
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := 2) (q := 2) (μ := volume.restrict (Ioc t tf))
      Real.HolderConjugate.two_two
      (Eventually.of_forall fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      (Eventually.of_forall fun τ ↦ norm_nonneg (w.optControl (x1 : X) t tf τ))
      h1_mem hu_mem
    have h1_eq : (∫ _ in Ioc t tf, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (tf - t) := by
      have h1 : (∫ _ in Ioc t tf, (1 : ℝ) ^ (2 : ℝ)) = tf - t := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), smul_eq_mul]
        simp
      rw [h1, ← Real.sqrt_eq_rpow]
    have h2_eq : (∫ τ in Ioc t tf, ‖w.optControl (x1 : X) t tf τ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        Real.sqrt Ku * ‖x1‖ := by
      have hle_k := hKu t ht x1
      rw [intervalIntegral.integral_of_le ht.2] at hle_k
      have hle_sqrt : Real.sqrt (∫ τ in Ioc t tf, ‖w.optControl (x1 : X) t tf τ‖ ^ 2) ≤
          Real.sqrt (Ku * ‖x1‖ ^ 2) := Real.sqrt_le_sqrt hle_k
      have hsq_k : Real.sqrt (Ku * ‖x1‖ ^ 2) = Real.sqrt Ku * ‖x1‖ := by
        rw [Real.sqrt_mul hKu0, Real.sqrt_sq (norm_nonneg _)]
      have hcast : (∫ τ in Ioc t tf, ‖w.optControl (x1 : X) t tf τ‖ ^ (2 : ℝ)) =
          ∫ τ in Ioc t tf, ‖w.optControl (x1 : X) t tf τ‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by norm_cast
      have hrpow : (∫ τ in Ioc t tf, ‖w.optControl (x1 : X) t tf τ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ τ in Ioc t tf, ‖w.optControl (x1 : X) t tf τ‖ ^ 2) := by
        rw [hcast, ← Real.sqrt_eq_rpow]
      rw [hrpow, ← hsq_k]
      exact hle_sqrt
    have hsub : (∫ τ in t..s, ‖w.optControl (x1 : X) t tf τ‖) ≤
        ∫ τ in Ioc t tf, ‖w.optControl (x1 : X) t tf τ‖ := by
      rw [intervalIntegral.integral_of_le hs.1]
      exact setIntegral_mono_set
        ((hu_cont.norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hs.2⟩)
    have h1_le : Real.sqrt (tf - t) ≤ Real.sqrt (tf - t0) :=
      Real.sqrt_le_sqrt (by linarith [ht.1])
    simp only [one_mul, h1_eq] at hcs
    calc (∫ τ in t..s, ‖w.optControl (x1 : X) t tf τ‖)
        ≤ ∫ τ in Ioc t tf, ‖w.optControl (x1 : X) t tf τ‖ := hsub
      _ ≤ Real.sqrt (tf - t) *
            (∫ τ in Ioc t tf, ‖w.optControl (x1 : X) t tf τ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
      _ ≤ Real.sqrt (tf - t0) * (Real.sqrt Ku * ‖x1‖) :=
            mul_le_mul h1_le h2_eq (by positivity) (by positivity)
      _ = Real.sqrt (tf - t0) * Real.sqrt Ku * ‖x1‖ := by ring
  have hn2 :
      ‖∫ τ in t..s, sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))‖ ≤
      C * ‖sys.B1Tilde‖ * Real.sqrt (tf - t0) * Real.sqrt Ku * ‖x1‖ := by
    calc ‖∫ τ in t..s,
            sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))‖
        ≤ ∫ τ in t..s,
            ‖sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ τ in t..s, C * ‖sys.B1Tilde‖ * ‖w.optControl (x1 : X) t tf τ‖ := by
          have hc_bd : ContinuousOn
              (fun τ ↦ C * ‖sys.B1Tilde‖ * ‖w.optControl (x1 : X) t tf τ‖) (Icc t s) :=
            ((hu_cont.mono (Icc_subset_Icc_right hs.2)).norm).const_mul _
          refine intervalIntegral.integral_mono_on hs.1 hint_B1.norm
            ((uIcc_of_le hs.1 ▸ hc_bd).intervalIntegrable) fun τ hτ ↦ ?_
          have hts : s - τ ∈ Icc (0 : ℝ) (tf - t0) :=
            ⟨sub_nonneg.mpr hτ.2, by linarith [ht.1, hτ.1, hs.2]⟩
          calc ‖sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))‖
              ≤ ‖sys.T.realOperator (s - τ)‖ * ‖sys.B1Tilde (w.optControl (x1 : X) t tf τ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ C * (‖sys.B1Tilde‖ * ‖w.optControl (x1 : X) t tf τ‖) :=
                mul_le_mul (hT _ hts) (sys.B1Tilde.le_opNorm _) (norm_nonneg _) hC0
            _ = C * ‖sys.B1Tilde‖ * ‖w.optControl (x1 : X) t tf τ‖ := by ring
      _ = C * ‖sys.B1Tilde‖ * ∫ τ in t..s, ‖w.optControl (x1 : X) t tf τ‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C * ‖sys.B1Tilde‖ * (Real.sqrt (tf - t0) * Real.sqrt Ku * ‖x1‖) :=
          mul_le_mul_of_nonneg_left hcs_u (by positivity)
      _ = C * ‖sys.B1Tilde‖ * Real.sqrt (tf - t0) * Real.sqrt Ku * ‖x1‖ := by ring
  calc ‖sys.T.realOperator (s - t) x1 +
          ∫ τ in t..s, sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))‖
      ≤ ‖sys.T.realOperator (s - t) x1‖ +
          ‖∫ τ in t..s,
            sys.T.realOperator (s - τ) (sys.B1Tilde (w.optControl (x1 : X) t tf τ))‖ :=
        norm_add_le _ _
    _ ≤ C * ‖x1‖ + C * ‖sys.B1Tilde‖ * Real.sqrt (tf - t0) * Real.sqrt Ku * ‖x1‖ := by linarith
    _ = M * ‖x1‖ := by simp only [M]; ring

private lemma continuousOn_TAdj_Q1_optState1 (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf)
    (x1 : sys.X1) :
    ContinuousOn (fun r ↦ sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r)))
      (Icc t tf) := by
  have hx_cont : ContinuousOn (fun r ↦ w.optState1 (x1 : X) t tf r) (Icc t tf) := by
    simpa only [optState1_def] using
      sys.continuousOn_state1 (sys.projX1 (x1 : X)) ht (w.continuousOn_optControl (x1 : X) ht)
  exact sys.TAdj.continuousOn_realOperator_apply (continuous_id.sub continuous_const).continuousOn
    (w.Q1.continuous.comp_continuousOn hx_cont)

/-! ### 2. Riccati Operator `Π₁(t)` and Lemma 4.3 -/

/-- The underlying linear action of `Π₁(t)` on `X₁` (equation (4.12)):
$$\Pi_1(t) x_1 = T^\dagger(t_f - t) G_1 x_1^{opt}(t_f; x_1, t, t_f)
  + \int_t^{t_f} T^\dagger(r - t) Q_1 x_1^{opt}(r; x_1, t, t_f)\,dr.$$ -/
def Pi1Fun (w : QuadraticWeights sys) (t tf : ℝ) (x1 : sys.X1) : sys.X1 :=
  sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf)) +
    ∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))

theorem Pi1Fun_add (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf) (x1 y1 : sys.X1) :
    w.Pi1Fun t tf (x1 + y1) = w.Pi1Fun t tf x1 + w.Pi1Fun t tf y1 := by
  have hcx := w.continuousOn_TAdj_Q1_optState1 ht x1
  have hcy := w.continuousOn_TAdj_Q1_optState1 ht y1
  have hadd_x : ((x1 + y1 : sys.X1) : X) = (1 : ℝ) • (x1 : X) + (1 : ℝ) • (y1 : X) := by
    simp only [Submodule.coe_add, one_smul]
  have hs1 : ∀ r ∈ Icc t tf,
      w.optState1 ((x1 + y1 : sys.X1) : X) t tf r =
        w.optState1 (x1 : X) t tf r + w.optState1 (y1 : X) t tf r := fun r hr ↦ by
    have hlin := w.optState1_linear_in_state1 (1 : ℝ) (1 : ℝ) x1 y1 ht hr
    rw [one_smul, one_smul] at hlin
    rw [hadd_x]
    simpa only [one_smul] using hlin
  rw [Pi1Fun, Pi1Fun, Pi1Fun, hs1 tf ⟨ht, le_rfl⟩, map_add, map_add]
  have hint :
      (∫ r in t..tf, sys.TAdj.realOperator (r - t)
        (w.Q1 (w.optState1 ((x1 + y1 : sys.X1) : X) t tf r))) =
      (∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))) +
        ∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (y1 : X) t tf r)) := by
    calc (∫ r in t..tf, sys.TAdj.realOperator (r - t)
            (w.Q1 (w.optState1 ((x1 + y1 : sys.X1) : X) t tf r)))
        = ∫ r in t..tf,
            (sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r)) +
             sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (y1 : X) t tf r))) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le ht] at hr
          rw [hs1 r hr, map_add, map_add]
      _ = _ := intervalIntegral.integral_add
            ((uIcc_of_le ht ▸ hcx).intervalIntegrable)
            ((uIcc_of_le ht ▸ hcy).intervalIntegrable)
  rw [hint]
  abel

theorem Pi1Fun_smul (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf) (c : ℝ)
    (x1 : sys.X1) :
    w.Pi1Fun t tf (c • x1) = c • w.Pi1Fun t tf x1 := by
  have hsm_x : ((c • x1 : sys.X1) : X) = c • (x1 : X) + (0 : ℝ) • ((0 : sys.X1) : X) := by
    simp
  have hs1 : ∀ r ∈ Icc t tf,
      w.optState1 ((c • x1 : sys.X1) : X) t tf r = c • w.optState1 (x1 : X) t tf r := fun r hr ↦ by
    rw [hsm_x, w.optState1_linear_in_state1 c 0 x1 0 ht hr, zero_smul, add_zero]
  rw [Pi1Fun, Pi1Fun, hs1 tf ⟨ht, le_rfl⟩, map_smul, map_smul]
  have hint :
      (∫ r in t..tf, sys.TAdj.realOperator (r - t)
        (w.Q1 (w.optState1 ((c • x1 : sys.X1) : X) t tf r))) =
      c • ∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r)) := by
    calc (∫ r in t..tf, sys.TAdj.realOperator (r - t)
            (w.Q1 (w.optState1 ((c • x1 : sys.X1) : X) t tf r)))
        = ∫ r in t..tf,
            c • sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r)) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le ht] at hr
          rw [hs1 r hr, map_smul, map_smul]
      _ = _ := intervalIntegral.integral_smul c _
  rw [hint, smul_add]

theorem exists_Pi1Fun_bound (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf) :
    ∃ B : ℝ, ∀ x1 : sys.X1, ‖w.Pi1Fun t tf x1‖ ≤ B * ‖x1‖ := by
  obtain ⟨C, hC1, hC⟩ := exists_semigroup_bound sys ht
  obtain ⟨M, hM0, hM⟩ := w.exists_optState1_bound ht
  refine ⟨C * (‖w.G1‖ + (tf - t) * ‖w.Q1‖) * M, fun x1 ↦ ?_⟩
  simp only [Pi1Fun]
  have hC0 : 0 ≤ C := by linarith
  have hcx := w.continuousOn_TAdj_Q1_optState1 ht x1
  have hTAdj : ∀ s ∈ Icc (0 : ℝ) (tf - t), ‖sys.TAdj.realOperator s‖ ≤ C := fun s hs ↦ by
    rw [TAdj_realOperator, LinearIsometryEquiv.norm_map]
    exact hC s hs
  have ht1 :
      ‖sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf))‖ ≤
      C * ‖w.G1‖ * M * ‖x1‖ := by
    have h1 := (sys.TAdj.realOperator (tf - t)).le_opNorm
      (w.G1 (w.optState1 (x1 : X) t tf tf))
    have h2 := hTAdj (tf - t) ⟨sub_nonneg.mpr ht, le_rfl⟩
    have h3 := w.G1.le_opNorm (w.optState1 (x1 : X) t tf tf)
    have h4 := hM t ⟨le_rfl, ht⟩ tf ⟨ht, le_rfl⟩ x1
    calc ‖sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf))‖
        ≤ C * (‖w.G1‖ * (M * ‖x1‖)) :=
          h1.trans (mul_le_mul h2 (h3.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
            (norm_nonneg _) hC0)
      _ = C * ‖w.G1‖ * M * ‖x1‖ := by ring
  have ht2 :
      ‖∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖ ≤
      C * (tf - t) * ‖w.Q1‖ * M * ‖x1‖ := by
    calc ‖∫ r in t..tf,
            sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖
        ≤ ∫ r in t..tf,
            ‖sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ _ in t..tf, C * ‖w.Q1‖ * M * ‖x1‖ := by
          refine intervalIntegral.integral_mono_on ht
            ((uIcc_of_le ht ▸ hcx).norm.intervalIntegrable)
            intervalIntegrable_const fun r hr ↦ ?_
          have h1 := (sys.TAdj.realOperator (r - t)).le_opNorm
            (w.Q1 (w.optState1 (x1 : X) t tf r))
          have h2 := hTAdj (r - t) ⟨sub_nonneg.mpr hr.1, sub_le_sub_right hr.2 t⟩
          have h3 := w.Q1.le_opNorm (w.optState1 (x1 : X) t tf r)
          have h4 := hM t ⟨le_rfl, ht⟩ r hr x1
          calc ‖sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖
              ≤ C * (‖w.Q1‖ * (M * ‖x1‖)) :=
                h1.trans (mul_le_mul h2
                  (h3.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
                  (norm_nonneg _) hC0)
            _ = C * ‖w.Q1‖ * M * ‖x1‖ := by ring
      _ = C * (tf - t) * ‖w.Q1‖ * M * ‖x1‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc ‖sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf)) +
          ∫ r in t..tf,
            sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖
      ≤ ‖sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf))‖ +
          ‖∫ r in t..tf,
            sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖ :=
        norm_add_le _ _
    _ ≤ C * ‖w.G1‖ * M * ‖x1‖ + C * (tf - t) * ‖w.Q1‖ * M * ‖x1‖ := add_le_add ht1 ht2
    _ = C * (‖w.G1‖ + (tf - t) * ‖w.Q1‖) * M * ‖x1‖ := by ring

/-- The bounded linear **Riccati operator** `Π₁(t) ∈ ℒ(X₁)` for `0 ≤ t ≤ t_f`
(Lemma 4.3, equation (4.12)). -/
def Pi1 (w : QuadraticWeights sys) (t tf : ℝ) : sys.X1 →L[ℝ] sys.X1 :=
  if h : t ≤ tf then
    LinearMap.mkContinuous
      { toFun := w.Pi1Fun t tf
        map_add' := w.Pi1Fun_add h
        map_smul' := w.Pi1Fun_smul h }
      (w.exists_Pi1Fun_bound h).choose
      (w.exists_Pi1Fun_bound h).choose_spec
  else 0

theorem Pi1_apply (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf) (x1 : sys.X1) :
    w.Pi1 t tf x1 =
      sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf)) +
        ∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r)) := by
  rw [Pi1, dite_eq_left ht]
  rfl

@[simp]
theorem Pi1_final (w : QuadraticWeights sys) (tf : ℝ) : w.Pi1 tf tf = w.G1 := by
  ext x1
  rw [w.Pi1_apply le_rfl x1]
  simp [optState1_def, state1_self, sys.projX1_coe]

/-- **Lemma 4.3 (Optimal control feedback via `Π₁(t)`, equation (4.13))**:
For `t_a ≤ t ≤ t_f`,
$$u^{opt}(t; x_i, t_a, t_f)
  = -\tilde{R}^{-1} \tilde{B}_1^\dagger \Pi_1(t) x_1^{opt}(t; x_i, t_a, t_f).$$ -/
theorem optControl_eq_Pi1_feedback (w : QuadraticWeights sys) (xi : X) {ta t tf : ℝ}
    (h0 : ta ≤ t) (hf : t ≤ tf) :
    w.optControl xi ta tf t =
      -(w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 t tf (w.optState1 xi ta tf t)))) := by
  have hpo_u := w.optControl_principle_of_optimality xi h0 hf ⟨le_rfl, hf⟩
  have hproj : sys.projX1 (w.optState xi ta tf t) = w.optState1 xi ta tf t := by
    apply Subtype.ext
    rw [coe_projX1_apply, optState_eq_add, map_add,
      sys.mem_X1_iff.mp (w.optState1 xi ta tf t).2]
    have h0' : sys.PX1 (w.optState0 xi ta tf t : X) = 0 := by
      rw [← sys.mem_X0_iff.mp (w.optState0 xi ta tf t).2]
      exact DFunLike.congr_fun sys.PX1_comp_PX0 _
    rw [h0', add_zero]
  have hu_eq : w.optControl xi ta tf t = w.optControl ((w.optState1 xi ta tf t : X)) t tf t :=
    hpo_u.trans
      ((w.optControl_eqOn_of_projX1_eq hf (by rw [hproj, sys.projX1_coe])) ⟨le_rfl, hf⟩)
  have hs_eq : ∀ r ∈ Icc t tf,
      w.optState1 ((w.optState1 xi ta tf t : X)) t tf r = w.optState1 xi ta tf r := by
    intro r hr
    have h1 := (w.optState1_principle_of_optimality xi h0 hf hr).symm
    have h2 : w.optState1 (w.optState xi ta tf t) t tf r =
        w.optState1 ((w.optState1 xi ta tf t : X)) t tf r := by
      rw [optState1_def, optState1_def, hproj, sys.projX1_coe]
      exact sys.state1_congr _ hr.1
        ((w.optControl_eqOn_of_projX1_eq hf (by rw [hproj, sys.projX1_coe])).mono
          (Icc_subset_Icc_right hr.2))
    exact h2.symm.trans h1
  rw [hu_eq, w.optControl_eq_dynamical_feedback ((w.optState1 xi ta tf t : X)) hf ⟨le_rfl, hf⟩,
    w.Pi1_apply hf, hs_eq tf ⟨hf, le_rfl⟩]

/-- **Bilinear cost form** `ℬ_{t, tf}(x₁, y₁)` associated with the optimal trajectories from
initial dynamical states `x₁, y₁ ∈ X₁`:
$$\mathcal{B}_{t, t_f}(x_1, y_1) =
  \langle x_1^{opt}(t_f; x_1, t, t_f), G_1 x_1^{opt}(t_f; y_1, t, t_f)\rangle
  + \int_t^{t_f} \bigl(\langle x_1^{opt}(r; x_1, t, t_f), Q_1 x_1^{opt}(r; y_1, t, t_f)\rangle
  + \langle u^{opt}(r; x_1, t, t_f), \tilde{R} u^{opt}(r; y_1, t, t_f)\rangle\bigr)\,dr.$$ -/
theorem inner_Pi1_eq_bilinear_cost (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf)
    (x1 y1 : sys.X1) :
    ⟪x1, w.Pi1 t tf y1⟫ =
      ⟪w.optState1 (x1 : X) t tf tf, w.G1 (w.optState1 (y1 : X) t tf tf)⟫ +
        ∫ r in t..tf,
          (⟪w.optState1 (x1 : X) t tf r, w.Q1 (w.optState1 (y1 : X) t tf r)⟫ +
            ⟪w.optControl (x1 : X) t tf r, w.RTilde (w.optControl (y1 : X) t tf r)⟫) := by
  have hy_cont : ContinuousOn (w.optControl (y1 : X) t tf) (Icc t tf) :=
    w.continuousOn_optControl (y1 : X) ht
  have hxy_state : ContinuousOn (fun r ↦ w.optState1 (y1 : X) t tf r) (Icc t tf) := by
    simpa only [optState1_def] using sys.continuousOn_state1 (sys.projX1 (y1 : X)) ht hy_cont
  have hx_cont : ContinuousOn (w.optControl (x1 : X) t tf) (Icc t tf) :=
    w.continuousOn_optControl (x1 : X) ht
  have hx_state : ContinuousOn (fun r ↦ w.optState1 (x1 : X) t tf r) (Icc t tf) := by
    simpa only [optState1_def] using sys.continuousOn_state1 (sys.projX1 (x1 : X)) ht hx_cont
  have hx_var : ∀ r ∈ Icc t tf,
      w.optState1 (x1 : X) t tf r =
        sys.T.realOperator (r - t) x1 + sys.stateVar1 (w.optControl (x1 : X) t tf) t r := by
    intro r _
    rw [optState1_def, sys.projX1_coe, state1_def, stateVar1_def]
  have hG1_split :
      ⟪w.optState1 (x1 : X) t tf tf, w.G1 (w.optState1 (y1 : X) t tf tf)⟫ =
      ⟪sys.T.realOperator (tf - t) x1, w.G1 (w.optState1 (y1 : X) t tf tf)⟫ +
        ⟪sys.stateVar1 (w.optControl (x1 : X) t tf) t tf,
          w.G1 (w.optState1 (y1 : X) t tf tf)⟫ := by
    rw [hx_var tf ⟨ht, le_rfl⟩, inner_add_left]
  have hG1_T :
      ⟪sys.T.realOperator (tf - t) x1, w.G1 (w.optState1 (y1 : X) t tf tf)⟫ =
      ⟪x1, sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (y1 : X) t tf tf))⟫ := by
    rw [TAdj_realOperator, ContinuousLinearMap.adjoint_inner_right]
  have hG1_var :
      ⟪sys.stateVar1 (w.optControl (x1 : X) t tf) t tf, w.G1 (w.optState1 (y1 : X) t tf tf)⟫ =
      ∫ r in t..tf,
        ⟪w.optControl (x1 : X) t tf r,
          sys.B1Tilde.adjoint
            (sys.TAdj.realOperator (tf - r) (w.G1 (w.optState1 (y1 : X) t tf tf)))⟫ := by
    rw [stateVar1_def, real_inner_comm]
    have hint := sys.intervalIntegrable_semigroup_B1Tilde ht hx_cont
    rw [← innerSL_apply_apply ℝ (w.G1 (w.optState1 (y1 : X) t tf tf)),
      ← (innerSL ℝ (w.G1 (w.optState1 (y1 : X) t tf tf))).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [innerSL_apply_apply, real_inner_comm, ContinuousLinearMap.adjoint_inner_right,
      TAdj_realOperator, ContinuousLinearMap.adjoint_inner_right]
  have hFubini :
      (∫ r in t..tf, ⟪sys.stateVar1 (w.optControl (x1 : X) t tf) t r,
        w.Q1 (w.optState1 (y1 : X) t tf r)⟫) =
      ∫ s in t..tf,
        ⟪w.optControl (x1 : X) t tf s,
          sys.B1Tilde.adjoint
            (∫ r in s..tf,
              sys.TAdj.realOperator (r - s) (w.Q1 (w.optState1 (y1 : X) t tf r)))⟫ := by
    let F : ℝ × ℝ → ℝ := fun p ↦
      ⟪w.Q1 (w.optState1 (y1 : X) t tf p.1),
        sys.T.realOperator (p.1 - p.2) (sys.B1Tilde (w.optControl (x1 : X) t tf p.2))⟫
    let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then F p else 0
    have hF_cont : ContinuousOn F (Icc t tf ×ˢ Icc t tf) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ w.Q1 (w.optState1 (y1 : X) t tf p.1))
          (Icc t tf ×ˢ Icc t tf) :=
        (w.Q1.continuous.comp_continuousOn hxy_state).comp continuous_fst.continuousOn
          (fun _ hp ↦ hp.1)
      have h2 : ContinuousOn
          (fun p : ℝ × ℝ ↦ sys.T.realOperator (p.1 - p.2)
            (sys.B1Tilde (w.optControl (x1 : X) t tf p.2)))
          (Icc t tf ×ˢ Icc t tf) :=
        sys.T.continuousOn_realOperator_apply
          (continuous_fst.sub continuous_snd).continuousOn
          ((sys.B1Tilde.continuous.comp_continuousOn hx_cont).comp continuous_snd.continuousOn
            (fun _ hp ↦ hp.2))
      exact h1.inner h2
    have hF_int :
        Integrable F ((volume.restrict (Ioc t tf)).prod (volume.restrict (Ioc t tf))) := by
      rw [Measure.prod_restrict]
      exact (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hK_int :
        Integrable K ((volume.restrict (Ioc t tf)).prod (volume.restrict (Ioc t tf))) := by
      have hK_eq : K = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} F := by
        ext p; simp [K, F, Set.indicator]
      rw [hK_eq]
      exact hF_int.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
    have hfub :
        (∫ s in Ioc t tf, ∫ r in Ioc t tf, K (s, r)) =
        ∫ r in Ioc t tf, ∫ s in Ioc t tf, K (s, r) :=
      MeasureTheory.integral_integral_swap (f := fun s r ↦ K (s, r)) hK_int
    have hlhs :
        (∫ r in t..tf, ⟪sys.stateVar1 (w.optControl (x1 : X) t tf) t r,
          w.Q1 (w.optState1 (y1 : X) t tf r)⟫) =
        ∫ r in Ioc t tf, ∫ s in Ioc t tf, K (r, s) := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hint := sys.intervalIntegrable_semigroup_B1Tilde hr.1.le
        (hx_cont.mono (Icc_subset_Icc_right hr.2))
      rw [real_inner_comm, stateVar1_def,
        ← innerSL_apply_apply ℝ (w.Q1 (w.optState1 (y1 : X) t tf r)),
        ← (innerSL ℝ (w.Q1 (w.optState1 (y1 : X) t tf r))).intervalIntegral_comp_comm hint,
        intervalIntegral.integral_of_le hr.1.le]
      have hsplit : Ioc t tf = Ioc t r ∪ Ioc r tf := (Ioc_union_Ioc_eq_Ioc hr.1.le hr.2).symm
      have hdisj : Disjoint (Ioc t r) (Ioc r tf) := Ioc_disjoint_Ioc_of_le le_rfl
      have hK_r : IntegrableOn (fun s ↦ K (r, s)) (Ioc t tf) volume := by
        have hFr : ContinuousOn (fun s ↦ F (r, s)) (Icc t tf) :=
          hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ ⟨⟨hr.1.le, hr.2⟩, hs⟩
        have hFri : IntegrableOn (fun s ↦ F (r, s)) (Ioc t tf) volume :=
          (hFr.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        have hKeq : (fun s ↦ K (r, s)) = Set.indicator (Iic r) (fun s ↦ F (r, s)) := by
          ext s; simp [K, F, Set.indicator]
        rw [hKeq]
        exact hFri.indicator measurableSet_Iic
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        (hK_r.mono_set (Ioc_subset_Ioc_right hr.2))
        (hK_r.mono_set (Ioc_subset_Ioc_left hr.1.le))]
      have hz : ∫ s in Ioc r tf, K (r, s) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [K, not_le.mpr hs.1]
      rw [hz, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp [K, F, hs.2, innerSL_apply_apply]
    have hrhs :
        (∫ s in t..tf,
          ⟪w.optControl (x1 : X) t tf s,
            sys.B1Tilde.adjoint
              (∫ r in s..tf,
                sys.TAdj.realOperator (r - s) (w.Q1 (w.optState1 (y1 : X) t tf r)))⟫) =
        ∫ s in Ioc t tf, ∫ r in Ioc t tf, K (r, s) := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs_le : s ≤ tf := hs.2
      have hcont_r : ContinuousOn
          (fun r ↦ sys.TAdj.realOperator (r - s) (w.Q1 (w.optState1 (y1 : X) t tf r)))
          (Icc s tf) :=
        sys.TAdj.continuousOn_realOperator_apply
          (continuous_id.sub continuous_const).continuousOn
          ((w.Q1.continuous.comp_continuousOn hxy_state).mono (Icc_subset_Icc_left hs.1.le))
      have hint_r : IntervalIntegrable
          (fun r ↦ sys.TAdj.realOperator (r - s) (w.Q1 (w.optState1 (y1 : X) t tf r)))
          volume s tf := by
        rw [← uIcc_of_le hs_le] at hcont_r
        exact hcont_r.intervalIntegrable
      rw [ContinuousLinearMap.adjoint_inner_right,
        ← innerSL_apply_apply ℝ (sys.B1Tilde (w.optControl (x1 : X) t tf s)),
        ← (innerSL ℝ (sys.B1Tilde (w.optControl (x1 : X) t tf s))).intervalIntegral_comp_comm
          hint_r,
        intervalIntegral.integral_of_le hs_le]
      have hsplit : Ioc t tf = Ioc t s ∪ Ioc s tf := (Ioc_union_Ioc_eq_Ioc hs.1.le hs_le).symm
      have hdisj : Disjoint (Ioc t s) (Ioc s tf) := Ioc_disjoint_Ioc_of_le le_rfl
      have hK_s : IntegrableOn (fun r ↦ K (r, s)) (Ioc t tf) volume := by
        have hFs : ContinuousOn (fun r ↦ F (r, s)) (Icc t tf) :=
          hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun r hr ↦ ⟨hr, ⟨hs.1.le, hs_le⟩⟩
        have hFsi : IntegrableOn (fun r ↦ F (r, s)) (Ioc t tf) volume :=
          (hFs.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        have hKeq : (fun r ↦ K (r, s)) = Set.indicator (Ici s) (fun r ↦ F (r, s)) := by
          ext r; simp [K, F, Set.indicator]
        rw [hKeq]
        exact hFsi.indicator measurableSet_Ici
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        (hK_s.mono_set (Ioc_subset_Ioc_right hs_le))
        (hK_s.mono_set (Ioc_subset_Ioc_left hs.1.le))]
      have hz : ∫ r in Ioc t s, K (r, s) = 0 := by
        have hIoo : ∫ r in Ioo t s, K (r, s) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [K, not_le.mpr hr.2]
        rwa [← integral_Ioc_eq_integral_Ioo] at hIoo
      rw [hz, zero_add]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      simp only [K, F, hr.1.le, ↓reduceIte, innerSL_apply_apply, TAdj_realOperator,
        ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [hlhs, hfub, ← hrhs]
  have hQ1_T :
      (∫ r in t..tf,
        ⟪sys.T.realOperator (r - t) x1, w.Q1 (w.optState1 (y1 : X) t tf r)⟫) =
      ⟪x1, ∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (y1 : X) t tf r))⟫ := by
    have hcont := w.continuousOn_TAdj_Q1_optState1 ht y1
    have hint : IntervalIntegrable
        (fun r ↦ sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (y1 : X) t tf r)))
        volume t tf := by
      rw [← uIcc_of_le ht] at hcont
      exact hcont.intervalIntegrable
    rw [← innerSL_apply_apply ℝ x1,
      ← (innerSL ℝ x1).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [innerSL_apply_apply, TAdj_realOperator, ContinuousLinearMap.adjoint_inner_right]
  have hint_Q1_split :
      (∫ r in t..tf, ⟪w.optState1 (x1 : X) t tf r, w.Q1 (w.optState1 (y1 : X) t tf r)⟫) =
      (∫ r in t..tf, ⟪sys.T.realOperator (r - t) x1, w.Q1 (w.optState1 (y1 : X) t tf r)⟫) +
        ∫ r in t..tf,
          ⟪sys.stateVar1 (w.optControl (x1 : X) t tf) t r, w.Q1 (w.optState1 (y1 : X) t tf r)⟫ := by
    have hc1 : IntervalIntegrable
        (fun r ↦ ⟪sys.T.realOperator (r - t) x1, w.Q1 (w.optState1 (y1 : X) t tf r)⟫)
        volume t tf := by
      have hcont : ContinuousOn
          (fun r ↦ ⟪sys.T.realOperator (r - t) x1, w.Q1 (w.optState1 (y1 : X) t tf r)⟫)
          (Icc t tf) :=
        (sys.T.continuousOn_realOperator_apply
          (continuous_id.sub continuous_const).continuousOn continuousOn_const).inner
          (w.Q1.continuous.comp_continuousOn hxy_state)
      rw [← uIcc_of_le ht] at hcont
      exact hcont.intervalIntegrable
    have hc2 : IntervalIntegrable
        (fun r ↦ ⟪sys.stateVar1 (w.optControl (x1 : X) t tf) t r,
          w.Q1 (w.optState1 (y1 : X) t tf r)⟫) volume t tf := by
      have hcont : ContinuousOn
          (fun r ↦ ⟪sys.stateVar1 (w.optControl (x1 : X) t tf) t r,
            w.Q1 (w.optState1 (y1 : X) t tf r)⟫) (Icc t tf) :=
        (sys.continuousOn_stateVar1 ht hx_cont).inner
          (w.Q1.continuous.comp_continuousOn hxy_state)
      rw [← uIcc_of_le ht] at hcont
      exact hcont.intervalIntegrable
    rw [← intervalIntegral.integral_add hc1 hc2]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht] at hr
    rw [hx_var r hr, inner_add_left]
  have hz_vanish :
      (∫ s in t..tf,
        ⟪w.optControl (x1 : X) t tf s,
          sys.B1Tilde.adjoint
            (sys.TAdj.realOperator (tf - s) (w.G1 (w.optState1 (y1 : X) t tf tf)))⟫) +
      (∫ s in t..tf,
        ⟪w.optControl (x1 : X) t tf s,
          sys.B1Tilde.adjoint
            (∫ r in s..tf, sys.TAdj.realOperator (r - s) (w.Q1 (w.optState1 (y1 : X) t tf r)))⟫) +
      (∫ s in t..tf,
        ⟪w.optControl (x1 : X) t tf s, w.RTilde (w.optControl (y1 : X) t tf s)⟫) = 0 := by
    have h1 : IntervalIntegrable
        (fun s ↦ ⟪w.optControl (x1 : X) t tf s,
          sys.B1Tilde.adjoint
            (sys.TAdj.realOperator (tf - s) (w.G1 (w.optState1 (y1 : X) t tf tf)))⟫)
        volume t tf := by
      have hcont : ContinuousOn
          (fun s ↦ ⟪w.optControl (x1 : X) t tf s,
            sys.B1Tilde.adjoint
              (sys.TAdj.realOperator (tf - s) (w.G1 (w.optState1 (y1 : X) t tf tf)))⟫)
          (Icc t tf) :=
        hx_cont.inner
          (sys.B1Tilde.adjoint.continuous.comp_continuousOn
            (sys.TAdj.continuousOn_realOperator_apply
              (continuous_const.sub continuous_id).continuousOn continuousOn_const))
      rw [← uIcc_of_le ht] at hcont
      exact hcont.intervalIntegrable
    have h2 : IntervalIntegrable
        (fun s ↦ ⟪w.optControl (x1 : X) t tf s,
          sys.B1Tilde.adjoint
            (∫ r in s..tf, sys.TAdj.realOperator (r - s) (w.Q1 (w.optState1 (y1 : X) t tf r)))⟫)
        volume t tf := by
      have hcont : ContinuousOn
          (fun s ↦ ⟪w.optControl (x1 : X) t tf s,
            sys.B1Tilde.adjoint
              (∫ r in s..tf,
                sys.TAdj.realOperator (r - s) (w.Q1 (w.optState1 (y1 : X) t tf r)))⟫)
          (Icc t tf) :=
        hx_cont.inner
          (sys.B1Tilde.adjoint.continuous.comp_continuousOn
            (sys.continuousOn_backward_duhamel ht (w.Q1.continuous.comp_continuousOn hxy_state)))
      rw [← uIcc_of_le ht] at hcont
      exact hcont.intervalIntegrable
    have h3 : IntervalIntegrable
        (fun s ↦ ⟪w.optControl (x1 : X) t tf s, w.RTilde (w.optControl (y1 : X) t tf s)⟫)
        volume t tf := by
      have hcont : ContinuousOn
          (fun s ↦ ⟪w.optControl (x1 : X) t tf s, w.RTilde (w.optControl (y1 : X) t tf s)⟫)
          (Icc t tf) :=
        hx_cont.inner (w.RTilde.continuous.comp_continuousOn hy_cont)
      rw [← uIcc_of_le ht] at hcont
      exact hcont.intervalIntegrable
    rw [← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_add (h1.add h2) h3]
    calc (∫ s in t..tf,
            (⟪w.optControl (x1 : X) t tf s,
                sys.B1Tilde.adjoint
                  (sys.TAdj.realOperator (tf - s) (w.G1 (w.optState1 (y1 : X) t tf tf)))⟫ +
              ⟪w.optControl (x1 : X) t tf s,
                sys.B1Tilde.adjoint
                  (∫ r in s..tf,
                    sys.TAdj.realOperator (r - s) (w.Q1 (w.optState1 (y1 : X) t tf r)))⟫ +
              ⟪w.optControl (x1 : X) t tf s, w.RTilde (w.optControl (y1 : X) t tf s)⟫))
        = ∫ s in t..tf, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht] at hs
          have hz := w.costGrad_optControl_eq_zero (y1 : X) ht hs
          rw [costGrad_eq_reduced, smul_eq_zero] at hz
          have hz' := hz.resolve_left (by norm_num)
          rw [← inner_add_right, ← inner_add_right]
          have hz'' :
              sys.B1Tilde.adjoint
                  (sys.TAdj.realOperator (tf - s) (w.G1 (w.optState1 (y1 : X) t tf tf))) +
                sys.B1Tilde.adjoint
                  (∫ r in s..tf,
                    sys.TAdj.realOperator (r - s) (w.Q1 (w.optState1 (y1 : X) t tf r))) +
                w.RTilde (w.optControl (y1 : X) t tf s) = 0 := by
            simpa only [optState1_def] using hz'
          rw [hz'', inner_zero_right]
      _ = 0 := intervalIntegral.integral_zero
  have hint_full_split :
      (∫ r in t..tf,
        (⟪w.optState1 (x1 : X) t tf r, w.Q1 (w.optState1 (y1 : X) t tf r)⟫ +
          ⟪w.optControl (x1 : X) t tf r, w.RTilde (w.optControl (y1 : X) t tf r)⟫)) =
      (∫ r in t..tf, ⟪w.optState1 (x1 : X) t tf r, w.Q1 (w.optState1 (y1 : X) t tf r)⟫) +
        ∫ r in t..tf, ⟪w.optControl (x1 : X) t tf r, w.RTilde (w.optControl (y1 : X) t tf r)⟫ := by
    have hq : IntervalIntegrable
        (fun r ↦ ⟪w.optState1 (x1 : X) t tf r, w.Q1 (w.optState1 (y1 : X) t tf r)⟫)
        volume t tf := by
      have hcont : ContinuousOn
          (fun r ↦ ⟪w.optState1 (x1 : X) t tf r, w.Q1 (w.optState1 (y1 : X) t tf r)⟫)
          (Icc t tf) :=
        hx_state.inner (w.Q1.continuous.comp_continuousOn hxy_state)
      rw [← uIcc_of_le ht] at hcont
      exact hcont.intervalIntegrable
    have hr : IntervalIntegrable
        (fun r ↦ ⟪w.optControl (x1 : X) t tf r, w.RTilde (w.optControl (y1 : X) t tf r)⟫)
        volume t tf := by
      have hcont : ContinuousOn
          (fun r ↦ ⟪w.optControl (x1 : X) t tf r, w.RTilde (w.optControl (y1 : X) t tf r)⟫)
          (Icc t tf) :=
        hx_cont.inner (w.RTilde.continuous.comp_continuousOn hy_cont)
      rw [← uIcc_of_le ht] at hcont
      exact hcont.intervalIntegrable
    exact intervalIntegral.integral_add hq hr
  rw [w.Pi1_apply ht y1, inner_add_right, ← hG1_T, ← hQ1_T]
  rw [hG1_split, hint_full_split, hint_Q1_split, hG1_var, hFubini]
  linarith

/-- **Lemma 4.3 (Minimum cost in terms of `Π₁`, equation (4.14))**:
$$J(x_i, u^{opt}(\cdot; x_i, t_0, t_f); t_0, t_f)
  = \langle (x_i)_1, \Pi_1(t_0) (x_i)_1 \rangle_{X_1}.$$ -/
theorem cost_optControl_eq_Pi1 (w : QuadraticWeights sys) (xi : X) {t0 tf : ℝ} (ht : t0 ≤ tf) :
    w.cost xi (w.optControl xi t0 tf) t0 tf =
      ⟪sys.projX1 xi, w.Pi1 t0 tf (sys.projX1 xi)⟫ := by
  have h1 := w.inner_Pi1_eq_bilinear_cost ht (sys.projX1 xi) (sys.projX1 xi)
  have hu : Set.EqOn (w.optControl (sys.projX1 xi : X) t0 tf) (w.optControl xi t0 tf) (Icc t0 tf) :=
    w.optControl_eqOn_of_projX1_eq ht (sys.projX1_coe (sys.projX1 xi))
  have hs : ∀ r ∈ Icc t0 tf,
      w.optState1 (sys.projX1 xi : X) t0 tf r = w.optState1 xi t0 tf r := fun r hr ↦ by
    rw [optState1_def, optState1_def, sys.projX1_coe]
    exact sys.state1_congr _ hr.1 (hu.mono (Icc_subset_Icc_right hr.2))
  rw [w.cost_eq_reducedCost, reducedCost_def]
  rw [h1, hs tf ⟨ht, le_rfl⟩]
  simp only [optState1_def]
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le ht] at hr
  have hsr : w.optState1 (sys.projX1 xi : X) t0 tf r = w.optState1 xi t0 tf r := hs r hr
  simp only [optState1_def] at hsr
  rw [hsr, hu hr]

/-- **Lemma 4.5 (Self-adjointness of `Π₁(t)`)**:
For every `t ≤ t_f`, `Π₁(t)` is self-adjoint on `X₁`. -/
theorem isSelfAdjoint_Pi1 (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf) :
    IsSelfAdjoint (w.Pi1 t tf) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x1 y1
  change ⟪w.Pi1 t tf x1, y1⟫ = ⟪x1, w.Pi1 t tf y1⟫
  rw [real_inner_comm]
  rw [w.inner_Pi1_eq_bilinear_cost ht y1 x1, w.inner_Pi1_eq_bilinear_cost ht x1 y1]
  have hG : ⟪w.optState1 (y1 : X) t tf tf, w.G1 (w.optState1 (x1 : X) t tf tf)⟫ =
      ⟪w.optState1 (x1 : X) t tf tf, w.G1 (w.optState1 (y1 : X) t tf tf)⟫ := by
    rw [← w.adjoint_G1, ContinuousLinearMap.adjoint_inner_right, w.adjoint_G1, real_inner_comm]
  have hint :
      (∫ r in t..tf,
        (⟪w.optState1 (y1 : X) t tf r, w.Q1 (w.optState1 (x1 : X) t tf r)⟫ +
          ⟪w.optControl (y1 : X) t tf r, w.RTilde (w.optControl (x1 : X) t tf r)⟫)) =
      ∫ r in t..tf,
        (⟪w.optState1 (x1 : X) t tf r, w.Q1 (w.optState1 (y1 : X) t tf r)⟫ +
          ⟪w.optControl (x1 : X) t tf r, w.RTilde (w.optControl (y1 : X) t tf r)⟫) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hQ : ⟪w.optState1 (y1 : X) t tf r, w.Q1 (w.optState1 (x1 : X) t tf r)⟫ =
        ⟪w.optState1 (x1 : X) t tf r, w.Q1 (w.optState1 (y1 : X) t tf r)⟫ := by
      rw [← w.adjoint_Q1, ContinuousLinearMap.adjoint_inner_right, w.adjoint_Q1, real_inner_comm]
    have hR : ⟪w.optControl (y1 : X) t tf r, w.RTilde (w.optControl (x1 : X) t tf r)⟫ =
        ⟪w.optControl (x1 : X) t tf r, w.RTilde (w.optControl (y1 : X) t tf r)⟫ := by
      rw [← w.adjoint_RTilde, ContinuousLinearMap.adjoint_inner_right, w.adjoint_RTilde,
        real_inner_comm]
    rw [hQ, hR]
  rw [hG, hint]

/-- Nonnegativity of `Π₁(t)` for every `t ≤ t_f`: `0 ≤ ⟨x₁, Π₁(t) x₁⟩_{X₁}`. -/
theorem Pi1_nonneg (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf) (x1 : sys.X1) :
    0 ≤ ⟪x1, w.Pi1 t tf x1⟫ := by
  rw [w.inner_Pi1_eq_bilinear_cost ht x1 x1]
  have hG : 0 ≤ ⟪w.optState1 (x1 : X) t tf tf, w.G1 (w.optState1 (x1 : X) t tf tf)⟫ :=
    w.G1_nonneg _
  have hint : 0 ≤ ∫ r in t..tf,
      (⟪w.optState1 (x1 : X) t tf r, w.Q1 (w.optState1 (x1 : X) t tf r)⟫ +
        ⟪w.optControl (x1 : X) t tf r, w.RTilde (w.optControl (x1 : X) t tf r)⟫) := by
    refine intervalIntegral.integral_nonneg ht fun r _ ↦ ?_
    have hq := w.Q1_nonneg (w.optState1 (x1 : X) t tf r)
    have hr := w.RTilde_coercive (w.optControl (x1 : X) t tf r)
    have hr0 : 0 ≤ w.eps * ‖w.optControl (x1 : X) t tf r‖ ^ 2 :=
      mul_nonneg w.eps_pos.le (sq_nonneg _)
    linarith
  linarith

/-- Joint bound on `‖Π₁(t)‖` over `t ∈ [t₀, t_f]`. -/
theorem exists_Pi1_bound (w : QuadraticWeights sys) {t0 tf : ℝ} (ht0 : t0 ≤ tf) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc t0 tf, ‖w.Pi1 t tf‖ ≤ C := by
  obtain ⟨C0, hC01, hC0⟩ := exists_semigroup_bound sys ht0
  have hC00 : 0 ≤ C0 := by linarith
  obtain ⟨M, hM0, hM⟩ := w.exists_optState1_bound ht0
  have htf0 : 0 ≤ tf - t0 := sub_nonneg.mpr ht0
  let B : ℝ := C0 * (‖w.G1‖ + (tf - t0) * ‖w.Q1‖) * M
  refine ⟨B, by positivity, fun t ht ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x1 ↦ ?_
  rw [w.Pi1_apply ht.2 x1]
  have hcx := w.continuousOn_TAdj_Q1_optState1 ht.2 x1
  have hTAdj : ∀ s ∈ Icc (0 : ℝ) (tf - t0), ‖sys.TAdj.realOperator s‖ ≤ C0 := fun s hs ↦ by
    rw [TAdj_realOperator, LinearIsometryEquiv.norm_map]
    exact hC0 s hs
  have ht1 :
      ‖sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf))‖ ≤
      C0 * ‖w.G1‖ * M * ‖x1‖ := by
    have h1 := (sys.TAdj.realOperator (tf - t)).le_opNorm
      (w.G1 (w.optState1 (x1 : X) t tf tf))
    have h2 := hTAdj (tf - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    have h3 := w.G1.le_opNorm (w.optState1 (x1 : X) t tf tf)
    have h4 := hM t ht tf ⟨ht.2, le_rfl⟩ x1
    calc ‖sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf))‖
        ≤ C0 * (‖w.G1‖ * (M * ‖x1‖)) :=
          h1.trans (mul_le_mul h2 (h3.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
            (norm_nonneg _) hC00)
      _ = C0 * ‖w.G1‖ * M * ‖x1‖ := by ring
  have ht2 :
      ‖∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖ ≤
      C0 * (tf - t0) * ‖w.Q1‖ * M * ‖x1‖ := by
    calc ‖∫ r in t..tf,
            sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖
        ≤ ∫ r in t..tf,
            ‖sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.2
      _ ≤ ∫ _ in t..tf, C0 * ‖w.Q1‖ * M * ‖x1‖ := by
          refine intervalIntegral.integral_mono_on ht.2
            ((uIcc_of_le ht.2 ▸ hcx).norm.intervalIntegrable)
            intervalIntegrable_const fun r hr ↦ ?_
          have h1 := (sys.TAdj.realOperator (r - t)).le_opNorm
            (w.Q1 (w.optState1 (x1 : X) t tf r))
          have h2 := hTAdj (r - t) ⟨sub_nonneg.mpr hr.1, by linarith [ht.1, hr.2]⟩
          have h3 := w.Q1.le_opNorm (w.optState1 (x1 : X) t tf r)
          have h4 := hM t ht r hr x1
          calc ‖sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖
              ≤ C0 * (‖w.Q1‖ * (M * ‖x1‖)) :=
                h1.trans (mul_le_mul h2
                  (h3.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
                  (norm_nonneg _) hC00)
            _ = C0 * ‖w.Q1‖ * M * ‖x1‖ := by ring
      _ = (tf - t) * (C0 * ‖w.Q1‖ * M * ‖x1‖) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (tf - t0) * (C0 * ‖w.Q1‖ * M * ‖x1‖) := by
          gcongr; exact ht.1
      _ = C0 * (tf - t0) * ‖w.Q1‖ * M * ‖x1‖ := by ring
  calc ‖sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf)) +
          ∫ r in t..tf,
            sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖
      ≤ ‖sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 (x1 : X) t tf tf))‖ +
          ‖∫ r in t..tf,
            sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 (x1 : X) t tf r))‖ :=
        norm_add_le _ _
    _ ≤ C0 * ‖w.G1‖ * M * ‖x1‖ + C0 * (tf - t0) * ‖w.Q1‖ * M * ‖x1‖ := add_le_add ht1 ht2
    _ = B * ‖x1‖ := by simp only [B]; ring

/-! ### 3. Closed-Loop Mild Evolution Operator `U(t, s)` and Corollary 4.4 -/

/-- The closed-loop mild evolution operator `U(t, s) : X₁ →L[ℝ] X₁` defined for `s ≤ t ≤ t_f`
by `U(t, s) x₁ = x₁^{opt}(t; x₁, s, t_f)` (Corollary 4.4, equation (4.16)). -/
def closedLoopEvol (w : QuadraticWeights sys) (t s tf : ℝ) : sys.X1 →L[ℝ] sys.X1 :=
  if h : s ≤ t ∧ t ≤ tf then
    let M := (w.exists_optState1_bound (h.1.trans h.2)).choose
    have hM := (w.exists_optState1_bound (h.1.trans h.2)).choose_spec
    LinearMap.mkContinuous
      { toFun := fun x1 ↦ w.optState1 (x1 : X) s tf t
        map_add' := fun x1 y1 ↦ by
          have hadd : ((x1 + y1 : sys.X1) : X) = (1 : ℝ) • (x1 : X) + (1 : ℝ) • (y1 : X) := by
            simp only [Submodule.coe_add, one_smul]
          have hlin := w.optState1_linear_in_state1 (1 : ℝ) (1 : ℝ) x1 y1
            (h.1.trans h.2) ⟨h.1, h.2⟩
          rw [hadd]
          simpa only [one_smul] using hlin
        map_smul' := fun c x1 ↦ by
          have hsm : ((c • x1 : sys.X1) : X) = c • (x1 : X) + (0 : ℝ) • ((0 : sys.X1) : X) := by
            simp
          rw [hsm, w.optState1_linear_in_state1 c 0 x1 0 (h.1.trans h.2) ⟨h.1, h.2⟩,
            zero_smul, add_zero]
          rfl }
      M
      (fun x1 ↦ hM.2 s ⟨le_rfl, h.1.trans h.2⟩ t ⟨h.1, h.2⟩ x1)
  else 0

theorem closedLoopEvol_apply (w : QuadraticWeights sys) {s t tf : ℝ} (hst : s ≤ t) (htf : t ≤ tf)
    (x1 : sys.X1) :
    w.closedLoopEvol t s tf x1 = w.optState1 (x1 : X) s tf t := by
  rw [closedLoopEvol, dite_eq_left ⟨hst, htf⟩]
  rfl

@[simp]
theorem closedLoopEvol_self (w : QuadraticWeights sys) {s tf : ℝ} (hsf : s ≤ tf) :
    w.closedLoopEvol s s tf = ContinuousLinearMap.id ℝ sys.X1 := by
  ext x1
  rw [w.closedLoopEvol_apply le_rfl hsf x1, optState1_def, state1_self, sys.projX1_coe]
  rfl

/-- Cocycle evolution property `U(t, s) = U(t, r) ∘ U(r, s)` for `s ≤ r ≤ t ≤ t_f`. -/
theorem closedLoopEvol_cocycle (w : QuadraticWeights sys) {s r t tf : ℝ}
    (hsr : s ≤ r) (hrt : r ≤ t) (htf : t ≤ tf) (x1 : sys.X1) :
    w.closedLoopEvol t r tf (w.closedLoopEvol r s tf x1) = w.closedLoopEvol t s tf x1 := by
  rw [w.closedLoopEvol_apply hsr (hrt.trans htf) x1,
    w.closedLoopEvol_apply hrt htf,
    w.closedLoopEvol_apply (hsr.trans hrt) htf]
  have hpo := (w.optState1_principle_of_optimality (x1 : X) hsr (hrt.trans htf) ⟨hrt, htf⟩).symm
  have hproj : sys.projX1 (w.optState (x1 : X) s tf r) = w.optState1 (x1 : X) s tf r := by
    apply Subtype.ext
    rw [coe_projX1_apply, optState_eq_add, map_add,
      sys.mem_X1_iff.mp (w.optState1 (x1 : X) s tf r).2]
    have h0' : sys.PX1 (w.optState0 (x1 : X) s tf r : X) = 0 := by
      rw [← sys.mem_X0_iff.mp (w.optState0 (x1 : X) s tf r).2]
      exact DFunLike.congr_fun sys.PX1_comp_PX0 _
    rw [h0', add_zero]
  have heq : w.optState1 (w.optState (x1 : X) s tf r) r tf t =
      w.optState1 (w.optState1 (x1 : X) s tf r : X) r tf t := by
    rw [optState1_def, optState1_def, hproj, sys.projX1_coe]
    exact sys.state1_congr _ hrt
      ((w.optControl_eqOn_of_projX1_eq (hrt.trans htf) (by rw [hproj, sys.projX1_coe])).mono
        (Icc_subset_Icc_right htf))
  exact heq.symm.trans hpo

/-- Continuity of `t ↦ U(t, s) x₁` on `[s, t_f]`. -/
theorem continuousOn_closedLoopEvol_fst (w : QuadraticWeights sys) {s tf : ℝ} (hsf : s ≤ tf)
    (x1 : sys.X1) :
    ContinuousOn (fun t ↦ w.closedLoopEvol t s tf x1) (Icc s tf) := by
  have hcont : ContinuousOn (fun t ↦ w.optState1 (x1 : X) s tf t) (Icc s tf) := by
    simpa only [optState1_def] using
      sys.continuousOn_state1 (sys.projX1 (x1 : X)) hsf (w.continuousOn_optControl (x1 : X) hsf)
  exact hcont.congr fun t ht ↦ w.closedLoopEvol_apply ht.1 ht.2 x1

/-- **Corollary 4.4 (Closed-loop Duhamel mild evolution equation, equations (4.15)–(4.16))**:
For `s ≤ t ≤ t_f` and `x₁ ∈ X₁`, `U(t, s) x₁ = x₁^{opt}(t; x₁, s, t_f)` solves the closed-loop
Duhamel integral equation
$$U(t, s) x_1 = T(t - s) x_1
  - \int_s^t T(t - \tau) \tilde{B}_1 \tilde{R}^{-1} \tilde{B}_1^\dagger \Pi_1(\tau)
    U(\tau, s) x_1\,d\tau.$$ -/
theorem optState1_isClosedLoopMild (w : QuadraticWeights sys) (xi : X) {ta t tf : ℝ}
    (hta : ta ≤ t) (htf : t ≤ tf) :
    w.optState1 xi ta tf t =
      sys.T.realOperator (t - ta) (sys.projX1 xi) -
        ∫ τ in ta..t,
          sys.T.realOperator (t - τ)
            (sys.B1Tilde
              (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.optState1 xi ta tf τ))))) := by
  rw [optState1_def, state1_def]
  have hint_neg :
      (∫ τ in ta..t, sys.T.realOperator (t - τ) (sys.B1Tilde (w.optControl xi ta tf τ))) =
      -∫ τ in ta..t,
        sys.T.realOperator (t - τ)
          (sys.B1Tilde
            (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.optState1 xi ta tf τ))))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hta] at hτ
    rw [w.optControl_eq_Pi1_feedback xi hτ.1 (hτ.2.trans htf), map_neg, map_neg]
  rw [hint_neg, ← sub_eq_add_neg]

theorem closedLoopEvol_eq_duhamel (w : QuadraticWeights sys) {s t tf : ℝ}
    (hst : s ≤ t) (htf : t ≤ tf) (x1 : sys.X1) :
    w.closedLoopEvol t s tf x1 =
      sys.T.realOperator (t - s) x1 -
        ∫ τ in s..t,
          sys.T.realOperator (t - τ)
            (sys.B1Tilde
              (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))))) := by
  rw [w.closedLoopEvol_apply hst htf x1]
  have hm := w.optState1_isClosedLoopMild (x1 : X) hst htf
  rw [sys.projX1_coe] at hm
  rw [hm]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hst] at hτ
  rw [w.closedLoopEvol_apply hτ.1 (hτ.2.trans htf) x1]

end QuadraticWeights

end RadialPDAE

end Papers.arxiv_2404_03766
