module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18182.StateAdjoint.Trajectories

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# State and Adjoint Regularity, Directional Differentiability, and Carathéodory Measurability

Control-Lipschitz perturbation estimates for state, adjoint, reduced cost, and reduced gradient,
relative Gâteaux directional differentiability via adjoint pairing, time-derivative bounds on the
reduced gradient, and parameter measurability in $\xi \in \Xi$ for the uncertain affine-control
dynamical system of Melnikov and Milz (`arXiv:2407.18182v2`, Section 4), formalized under standard
Lean axioms. Publicly re-exports `Papers.arxiv_2407_18182.StateAdjoint.Trajectories`.

## Main declarations

- Lipschitz sensitivity & directional derivative (`\label{lem:ReducedObjectiveLipschitzGateaux}`(a),
  (b)): `norm_stateTraj_sub_le`, `abs_reducedCost_sub_le`, `lipschitzOnWith_reducedCost`,
  `norm_adjointTraj_sub_le`, `norm_reducedGradCurve_sub_le`, `norm_reducedGradL2_sub_le`,
  `lipschitzOnWith_reducedGradL2`, `tendsto_slope_reducedCost`.
- Reduced gradient regularity (`\label{lem:stateadjointestimates}`(c),(d)):
  `absolutelyContinuousOnInterval_reducedGradCurve`,
  `norm_reducedGradCurve_le`, `ae_norm_deriv_reducedGradCurve_le`.
- Carathéodory measurability (`\label{lem:ReducedObjectiveLipschitzGateaux}`(c)):
  `measurable_stateTraj`, `measurable_reducedCost`, `measurable_adjointTraj`,
  `measurable_reducedGradCurve`, `measurable_inner_reducedGradL2`,
  `stronglyMeasurable_reducedGradL2`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`),
Section 4: `\label{eq:TimeDerivativeGradientT}`,
`\label{lem:ReducedObjectiveLipschitzGateaux}`(a)–(c), `\label{lem:stateadjointestimates}`(c)–(d)
(together with `Papers.arxiv_2407_18182.StateAdjoint.Trajectories` for
`\label{lem:stateadjointestimates}`(a)–(b)).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### Private Measure, Norm, and Calculus Helpers -/

section PrivateHelpers

private lemma volume_restrict_Ioo_univ_one : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num

private instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨volume_restrict_Ioo_univ_one⟩

private lemma restrict_Ioo_eq_restrict_Icc :
    volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

private lemma restrict_Ioc_eq_restrict_Ioo :
    volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
  (Measure.restrict_congr_set Ioc_ae_eq_Icc).trans restrict_Ioo_eq_restrict_Icc.symm

private lemma sqrt_sq_add_sq_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [← Real.sqrt_sq (add_nonneg ha hb)]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma ae_Icc_coeFn_sub {m : ℕ} (u₁ u₂ : ControlSpace m) :
    ∀ᵐ s, s ∈ Icc (0 : ℝ) 1 → (u₁ - u₂ : ControlSpace m) s = u₁ s - u₂ s := by
  have h : (fun s ↦ (u₁ - u₂ : ControlSpace m) s) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun s ↦ u₁ s - u₂ s := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.coeFn_sub u₁ u₂
  exact (ae_restrict_iff' measurableSet_Icc).mp h

private lemma intervalIntegral_norm_control_le {m : ℕ} (w : ControlSpace m)
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (∫ s in a..b, ‖w s‖) ≤ ‖w‖ := by
  have h01 : (∫ s in (0 : ℝ)..1, ‖w s‖) = ∫ s in Ioo (0 : ℝ) 1, ‖w s‖ := by
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Ioo]
  calc (∫ s in a..b, ‖w s‖)
    _ ≤ ∫ s in (0 : ℝ)..1, ‖w s‖ := intervalIntegral.integral_mono_interval ha.1 hab hb.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (integrableOn_Icc_of_control w).1.norm)
    _ = ∫ s in Ioo (0 : ℝ) 1, ‖w s‖ := h01
    _ ≤ ‖w‖ := (integrableOn_Icc_of_control w).2

private lemma norm_sub_fderiv_le_mul_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {X₀ : Set E} {L : ℝ}
    (hconv : Convex ℝ X₀) (hdiff : Differentiable ℝ g) (hL : 0 ≤ L)
    (hlip : ∀ z₁ ∈ X₀, ∀ z₂ ∈ X₀, ‖fderiv ℝ g z₁ - fderiv ℝ g z₂‖ ≤ L * ‖z₁ - z₂‖)
    {x y : E} (hx : x ∈ X₀) (hy : y ∈ X₀) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  let φ : E → F := fun z ↦ g z - fderiv ℝ g x z
  have hφ_bnd : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ φ z‖ ≤ L * ‖y - x‖ := by
    intro z hz
    have hzx : ‖z - x‖ ≤ ‖y - x‖ := by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hsub : a • x + b • y - x = b • (y - x) := by
        calc a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
          _ = b • (y - x) := by rw [add_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hfφ : fderiv ℝ φ z = fderiv ℝ g z - fderiv ℝ g x :=
      ((hdiff z).hasFDerivAt.sub (fderiv ℝ g x).hasFDerivAt).fderiv
    rw [hfφ]
    exact (hlip z (hconv.segment_subset hx hy hz) x hx).trans (mul_le_mul_of_nonneg_left hzx hL)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := φ)
    (fun z _ ↦ (hdiff z).sub (fderiv ℝ g x).differentiableAt) hφ_bnd (convex_segment x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have heq : φ y - φ x = g y - g x - fderiv ℝ g x (y - x) := by simp only [φ, map_sub]; abel
  rw [heq] at hmvt; exact hmvt.trans_eq (by ring)

end PrivateHelpers

/-! ### 1. Perturbation Sensitivity, Lipschitz Bounds, and Directional Derivative -/

section SensitivityAndGradient

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

/-- **State $u$-perturbation bound**: for `u₁, u₂ ∈ lInftyOpenBall m (2 * rψ)` and `t ∈ [0, 1]`,
`‖stateTraj ... u₁ ξ t - stateTraj ... u₂ ξ t‖ ≤ Lf' * Real.exp Lf' * ‖u₁ - u₂‖`. -/
theorem norm_stateTraj_sub_le (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u₁ u₂ : ControlSpace m} (hu₁ : u₁ ∈ lInftyOpenBall m (2 * rψ))
    (hu₂ : u₂ ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖stateTraj f₀ f₁ x₀ u₁ ξ t - stateTraj f₀ f₁ x₀ u₂ ξ t‖ ≤
        rhsLipschitzConst Lf rψ * Real.exp (rhsLipschitzConst Lf rψ) * ‖u₁ - u₂‖ := by
  set Lf' := rhsLipschitzConst Lf rψ
  have hLf' : 0 < Lf' := rhsLipschitzConst_pos hR.lf_pos rψ
  set hf₁ := isCaratheodoryLipschitzOn_projectedRHS hX hR hu₁ ξ
  set hf₂ := isCaratheodoryLipschitzOn_projectedRHS hX hR hu₂ ξ
  have hsol : ∀ {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)),
      ∀ r ∈ Icc (0 : ℝ) 1, stateTraj f₀ f₁ x₀ u ξ r = stateTraj f₀ f₁ x₀ u ξ 0 +
        ∫ s in (0 : ℝ)..r, projectedRHS f₀ f₁ X₀ (stateTraj f₀ f₁ x₀ u ξ s) (u s) ξ := by
    intro u hu r hr
    rw [stateTraj_initial hX hR hu ξ, stateTraj_eq_add_intervalIntegral hX hR hu ξ r hr]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs1 : s ∈ Icc (0 : ℝ) 1 := (uIcc_of_le hr.1 ▸ hs) |> fun h ↦ ⟨h.1, h.2.trans hr.2⟩
    simp [projectedRHS_apply, Optimization.metricProj_eq_self (stateTraj_mem_tube hX hR hu ξ s hs1)]
  intro t ht
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun t x ↦ projectedRHS f₀ f₁ X₀ x (u₂ t) ξ) hf₁
    (continuousOn_stateTraj hX hR hu₁ ξ) (continuousOn_stateTraj hX hR hu₂ ξ)
    (hf₂.integrableOn_comp (continuousOn_stateTraj hX hR hu₂ ξ)) (hsol hu₁) (hsol hu₂) t ht
  rw [stateTraj_initial hX hR hu₁ ξ, stateTraj_initial hX hR hu₂ ξ, sub_self, norm_zero, zero_add,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbnd
  have hint_le : (∫ s in (0 : ℝ)..t,
      ‖projectedRHS f₀ f₁ X₀ (stateTraj f₀ f₁ x₀ u₂ ξ s) (u₁ s) ξ -
        projectedRHS f₀ f₁ X₀ (stateTraj f₀ f₁ x₀ u₂ ξ s) (u₂ s) ξ‖) ≤ Lf' * ‖u₁ - u₂‖ := by
    have hctrl_int : IntegrableOn (fun s ↦ Lf' * ‖(u₁ - u₂ : ControlSpace m) s‖) (Icc 0 1) :=
      (integrableOn_Icc_of_control (u₁ - u₂)).1.norm.const_mul Lf'
    have hdom_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hctrl_int.mono_set (Icc_subset_Icc_right ht.2))
    have hpt : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t),
        ‖projectedRHS f₀ f₁ X₀ (stateTraj f₀ f₁ x₀ u₂ ξ s) (u₁ s) ξ -
          projectedRHS f₀ f₁ X₀ (stateTraj f₀ f₁ x₀ u₂ ξ s) (u₂ s) ξ‖ ≤
          Lf' * ‖(u₁ - u₂ : ControlSpace m) s‖ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_Icc_coeFn_sub u₁ u₂] with s hs_sub hst
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hst.1, hst.2.trans ht.2⟩
      have hx₂_mem := stateTraj_mem_tube hX hR hu₂ ξ s hs1
      simp only [projectedRHS_apply, Optimization.metricProj_eq_self hx₂_mem,
        affineControlRHS_apply, add_sub_add_left_eq_sub, ← map_sub, ← hs_sub hs1]
      exact ((f₁ _ ξ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hR.norm_f₁_le hx₂_mem ξ).trans (le_rhsLipschitzConst hR.lf_pos.le rψ)) (norm_nonneg _))
    have hlhs_int : IntegrableOn
        (fun s ↦ ‖projectedRHS f₀ f₁ X₀ (stateTraj f₀ f₁ x₀ u₂ ξ s) (u₁ s) ξ -
          projectedRHS f₀ f₁ X₀ (stateTraj f₀ f₁ x₀ u₂ ξ s) (u₂ s) ξ‖) (Icc 0 1) :=
      ((hf₁.integrableOn_comp (continuousOn_stateTraj hX hR hu₂ ξ)).sub
        (hf₂.integrableOn_comp (continuousOn_stateTraj hX hR hu₂ ξ))).norm
    calc (∫ s in (0 : ℝ)..t, _)
      _ ≤ ∫ s in (0 : ℝ)..t, Lf' * ‖(u₁ - u₂ : ControlSpace m) s‖ :=
          intervalIntegral.integral_mono_ae_restrict ht.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (hlhs_int.mono_set (Icc_subset_Icc_right ht.2))) hdom_i hpt
      _ = Lf' * ∫ s in (0 : ℝ)..t, ‖(u₁ - u₂ : ControlSpace m) s‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Lf' * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_left
          (intervalIntegral_norm_control_le (u₁ - u₂) ht.1 (left_mem_Icc.mpr zero_le_one) ht)
          hLf'.le
  exact hbnd.trans ((mul_le_mul hint_le
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left hLf'.le ht.2))
    (Real.exp_nonneg _) (mul_nonneg hLf'.le (norm_nonneg _))).trans_eq (by ring))

/-- **Reduced cost $u$-Lipschitz bound** on `lInftyOpenBall m (2 * rψ)`. -/
theorem abs_reducedCost_sub_le (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u₁ u₂ : ControlSpace m} (hu₁ : u₁ ∈ lInftyOpenBall m (2 * rψ))
    (hu₂ : u₂ ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    |reducedCost f₀ f₁ F x₀ u₁ ξ - reducedCost f₀ f₁ F x₀ u₂ ξ| ≤
      reducedCostLipschitzConst Lf LF' rψ * ‖u₁ - u₂‖ := by
  set Lf' := rhsLipschitzConst Lf rψ
  have hLf' : 0 < Lf' := rhsLipschitzConst_pos hR.lf_pos rψ
  have hLF' : 0 < LF' := hR.lf'_pos
  have hF_lip : |F (stateTraj f₀ f₁ x₀ u₁ ξ 1) ξ - F (stateTraj f₀ f₁ x₀ u₂ ξ 1) ξ| ≤
      LF' * ‖stateTraj f₀ f₁ x₀ u₁ ξ 1 - stateTraj f₀ f₁ x₀ u₂ ξ 1‖ := by
    simpa only [Real.norm_eq_abs, Real.coe_toNNReal _ hLF'.le] using
      (hR.lipschitzOnWith_cost ξ).norm_sub_le
        (stateTraj_mem_tube_all hX hR hu₁ ξ 1) (stateTraj_mem_tube_all hX hR hu₂ ξ 1)
  have hconst_le : LF' * (Lf' * Real.exp Lf') ≤ reducedCostLipschitzConst Lf LF' rψ := by
    rw [reducedCostLipschitzConst_def]
    calc LF' * (Lf' * Real.exp Lf')
      _ = (1 * LF') * Lf' * Real.exp Lf' := by ring
      _ ≤ (Real.sqrt 2 * LF') * (Lf' + 1) * Real.exp (Lf' + 1) :=
          mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr (by norm_num)) hLF'.le)
            (by linarith) hLf'.le (by positivity))
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
      _ = Real.sqrt 2 * LF' * (Lf' + 1) * Real.exp (Lf' + 1) := by ring
  exact (hF_lip.trans (mul_le_mul_of_nonneg_left
    (norm_stateTraj_sub_le hX hR hu₁ hu₂ ξ 1 (right_mem_Icc.mpr zero_le_one)) hLF'.le)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hconst_le (norm_nonneg _))

/-- `LipschitzOnWith` of `u ↦ reducedCost f₀ f₁ F x₀ u ξ` on `lInftyOpenBall m (2 * rψ)`. -/
theorem lipschitzOnWith_reducedCost (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal (reducedCostLipschitzConst Lf LF' rψ))
      (fun u ↦ reducedCost f₀ f₁ F x₀ u ξ) (lInftyOpenBall m (2 * rψ)) :=
  LipschitzOnWith.of_dist_le_mul fun _ hu₁ _ hu₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm,
      Real.coe_toNNReal _ (reducedCostLipschitzConst_pos hR.lf_pos hR.lf'_pos rψ).le]
    exact abs_reducedCost_sub_le hX hR hu₁ hu₂ ξ

/-- **Adjoint $u$-perturbation bound** on `[0, 1]`. -/
theorem norm_adjointTraj_sub_le (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u₁ u₂ : ControlSpace m} (hu₁ : u₁ ∈ lInftyOpenBall m (2 * rψ))
    (hu₂ : u₂ ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖adjointTraj f₀ f₁ F x₀ u₁ ξ t - adjointTraj f₀ f₁ F x₀ u₂ ξ t‖ ≤
        (let Lf' := rhsLipschitzConst Lf rψ
         let Cx := Lf' * Real.exp Lf'
         (LF' * Cx + Lf' * (1 + LF') * Real.exp Lf' * (Cx + 1)) * Real.exp Lf') * ‖u₁ - u₂‖ := by
  have hrψ : 0 < rψ := by linarith [pos_of_mem_lInftyOpenBall hu₁]
  set Lf' := rhsLipschitzConst Lf rψ
  have hLf' : 0 < Lf' := rhsLipschitzConst_pos hR.lf_pos rψ
  have hLF' : 0 < LF' := hR.lf'_pos
  set Cx := Lf' * Real.exp Lf'
  set hf₁ := isCaratheodoryLipschitzOn_adjoint_const hX hR hu₁ ξ
  set hf₂ := isCaratheodoryLipschitzOn_adjoint_const hX hR hu₂ ξ
  have hp₁_sol := isAdjointSolution_adjointTraj hX hR hu₁ ξ
  have hp₂_sol := isAdjointSolution_adjointTraj hX hR hu₂ ξ
  intro t ht
  have hbnd := ODE.norm_sub_le_of_eq_sub_intervalIntegral
    (f₂ := fun t p ↦ -(stateLinearOp f₀ f₁ x₀ u₂ ξ t).adjoint p) hf₁
    hp₁_sol.continuousOn hp₂_sol.continuousOn (hf₂.integrableOn_comp hp₂_sol.continuousOn)
    (fun r hr ↦ by
      rw [hp₁_sol.terminal, intervalIntegral.integral_neg, sub_neg_eq_add]; exact hp₁_sol.2 r hr)
    (fun r hr ↦ by
      rw [hp₂_sol.terminal, intervalIntegral.integral_neg, sub_neg_eq_add]; exact hp₂_sol.2 r hr)
    t ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbnd
  have hp1_diff : ‖adjointTraj f₀ f₁ F x₀ u₁ ξ 1 - adjointTraj f₀ f₁ F x₀ u₂ ξ 1‖ ≤
      LF' * Cx * ‖u₁ - u₂‖ := by
    rw [hp₁_sol.terminal, hp₂_sol.terminal, mul_assoc]
    exact (norm_gradXF_sub_le hR (stateTraj_mem_tube_all hX hR hu₁ ξ 1)
      (stateTraj_mem_tube_all hX hR hu₂ ξ 1) ξ).trans
      (mul_le_mul_of_nonneg_left
        (norm_stateTraj_sub_le hX hR hu₁ hu₂ ξ 1 (right_mem_Icc.mpr zero_le_one)) hLF'.le)
  set Pmax := (1 + LF') * Real.exp Lf'
  have hint_diff : (∫ s in t..(1 : ℝ),
      ‖-(stateLinearOp f₀ f₁ x₀ u₁ ξ s).adjoint (adjointTraj f₀ f₁ F x₀ u₂ ξ s) -
        -(stateLinearOp f₀ f₁ x₀ u₂ ξ s).adjoint (adjointTraj f₀ f₁ F x₀ u₂ ξ s)‖) ≤
      Lf' * Pmax * (Cx + 1) * ‖u₁ - u₂‖ := by
    let maj : ℝ → ℝ := fun s ↦ Lf' * Pmax * (Cx * ‖u₁ - u₂‖ + ‖(u₁ - u₂ : ControlSpace m) s‖)
    have hmaj_on : IntegrableOn maj (Icc 0 1) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (integrableOn_Icc_of_control (u₁ - u₂)).1.norm).const_mul (Lf' * Pmax)
    have hpt : ∀ᵐ s ∂volume.restrict (Icc t (1 : ℝ)),
        ‖-(stateLinearOp f₀ f₁ x₀ u₁ ξ s).adjoint (adjointTraj f₀ f₁ F x₀ u₂ ξ s) -
          -(stateLinearOp f₀ f₁ x₀ u₂ ξ s).adjoint (adjointTraj f₀ f₁ F x₀ u₂ ξ s)‖ ≤ maj s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_Icc_norm_le_of_mem_lInftyOpenBall hu₁), ae_Icc_coeFn_sub u₁ u₂] with s hsu₁ hs_sub hst
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hst.1, hst.2⟩
      have hA_diff : ‖stateLinearOp f₀ f₁ x₀ u₁ ξ s - stateLinearOp f₀ f₁ x₀ u₂ ξ s‖ ≤
          Lf' * (Cx * ‖u₁ - u₂‖ + ‖(u₁ - u₂ : ControlSpace m) s‖) := by
        have hsqrt := sqrt_sq_add_sq_le_add
          (norm_nonneg (stateTraj f₀ f₁ x₀ u₁ ξ s - stateTraj f₀ f₁ x₀ u₂ ξ s))
          (norm_nonneg (u₁ s - u₂ s))
        have hstep := (norm_fderiv_affineControlRHS_sub_le hR hrψ.le
          (stateTraj_mem_tube hX hR hu₁ ξ s hs1) (stateTraj_mem_tube hX hR hu₂ ξ s hs1)
          (hsu₁ hs1) (u₂ := u₂ s) ξ).trans (mul_le_mul_of_nonneg_left hsqrt hLf'.le)
        rw [← hs_sub hs1] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left
          (add_le_add (norm_stateTraj_sub_le hX hR hu₁ hu₂ ξ s hs1) le_rfl) hLf'.le)
      calc ‖-(stateLinearOp f₀ f₁ x₀ u₁ ξ s).adjoint (adjointTraj f₀ f₁ F x₀ u₂ ξ s) -
            -(stateLinearOp f₀ f₁ x₀ u₂ ξ s).adjoint (adjointTraj f₀ f₁ F x₀ u₂ ξ s)‖
        _ = ‖((stateLinearOp f₀ f₁ x₀ u₁ ξ s - stateLinearOp f₀ f₁ x₀ u₂ ξ s).adjoint)
              (adjointTraj f₀ f₁ F x₀ u₂ ξ s)‖ := by
            rw [neg_sub_neg, norm_sub_rev, ← sub_apply, ← map_sub]
        _ ≤ ‖stateLinearOp f₀ f₁ x₀ u₁ ξ s - stateLinearOp f₀ f₁ x₀ u₂ ξ s‖ *
              ‖adjointTraj f₀ f₁ F x₀ u₂ ξ s‖ := by
            simpa only [LinearIsometryEquiv.norm_map] using
              ((stateLinearOp f₀ f₁ x₀ u₁ ξ s - stateLinearOp f₀ f₁ x₀ u₂ ξ s).adjoint).le_opNorm _
        _ ≤ (Lf' * (Cx * ‖u₁ - u₂‖ + ‖(u₁ - u₂ : ControlSpace m) s‖)) * Pmax :=
            mul_le_mul hA_diff (norm_adjointTraj_le hX hR hu₂ ξ s hs1) (norm_nonneg _)
              (by positivity)
        _ = maj s := by dsimp only [maj]; ring
    have hlhs_on : IntegrableOn
        (fun s ↦ ‖-(stateLinearOp f₀ f₁ x₀ u₁ ξ s).adjoint (adjointTraj f₀ f₁ F x₀ u₂ ξ s) -
          -(stateLinearOp f₀ f₁ x₀ u₂ ξ s).adjoint (adjointTraj f₀ f₁ F x₀ u₂ ξ s)‖) (Icc 0 1) :=
      ((hf₁.integrableOn_comp hp₂_sol.continuousOn).sub
        (hf₂.integrableOn_comp hp₂_sol.continuousOn)).norm
    have hctrl_on : IntegrableOn (fun s ↦ ‖(u₁ - u₂ : ControlSpace m) s‖) (Icc 0 1) :=
      (integrableOn_Icc_of_control (u₁ - u₂)).1.norm
    calc (∫ s in t..(1 : ℝ), _)
      _ ≤ ∫ s in t..(1 : ℝ), maj s :=
          intervalIntegral.integral_mono_ae_restrict ht.2
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
              (hlhs_on.mono_set (Icc_subset_Icc_left ht.1)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
              (hmaj_on.mono_set (Icc_subset_Icc_left ht.1))) hpt
      _ = Lf' * Pmax * ((1 - t) * (Cx * ‖u₁ - u₂‖) +
            ∫ s in t..(1 : ℝ), ‖(u₁ - u₂ : ControlSpace m) s‖) := by
          dsimp only [maj]
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const
              ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
                (hctrl_on.mono_set (Icc_subset_Icc_left ht.1))),
            intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ Lf' * Pmax * (1 * (Cx * ‖u₁ - u₂‖) + ‖u₁ - u₂‖) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by positivity))
            (intervalIntegral_norm_control_le (u₁ - u₂) ht.2 ht (right_mem_Icc.mpr zero_le_one)))
            (by positivity)
      _ = Lf' * Pmax * (Cx + 1) * ‖u₁ - u₂‖ := by ring
  exact hbnd.trans ((mul_le_mul (add_le_add hp1_diff hint_diff)
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left hLf'.le (by linarith [ht.1])))
    (Real.exp_nonneg _) (by positivity)).trans_eq (by ring))

/-- Pointwise $u$-Lipschitz bound for `reducedGradCurve` on `[0, 1]`. -/
theorem norm_reducedGradCurve_sub_le (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u₁ u₂ : ControlSpace m} (hu₁ : u₁ ∈ lInftyOpenBall m (2 * rψ))
    (hu₂ : u₂ ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖reducedGradCurve f₀ f₁ F x₀ u₁ ξ t - reducedGradCurve f₀ f₁ F x₀ u₂ ξ t‖ ≤
        reducedGradLipschitzConst Lf LF' rψ * ‖u₁ - u₂‖ := by
  have hLf := hR.lf_pos; have hLF' := hR.lf'_pos
  intro t ht
  set x₁ := stateTraj f₀ f₁ x₀ u₁ ξ t; set x₂ := stateTraj f₀ f₁ x₀ u₂ ξ t
  set p₁ := adjointTraj f₀ f₁ F x₀ u₁ ξ t; set p₂ := adjointTraj f₀ f₁ F x₀ u₂ ξ t
  have hx₁_mem := stateTraj_mem_tube hX hR hu₁ ξ t ht
  have hx₂_mem := stateTraj_mem_tube hX hR hu₂ ξ t ht
  have hdecomp : (f₁ x₁ ξ).adjoint p₁ - (f₁ x₂ ξ).adjoint p₂ =
      (f₁ x₁ ξ - f₁ x₂ ξ).adjoint p₁ + (f₁ x₂ ξ).adjoint (p₁ - p₂) := by
    rw [map_sub, sub_apply, map_sub]; abel
  have hf₁_diff : ‖f₁ x₁ ξ - f₁ x₂ ξ‖ ≤ Lf * ‖x₁ - x₂‖ := by
    simpa only [Real.coe_toNNReal _ hLf.le] using
      (hR.lipschitzOnWith_f₁ ξ).norm_sub_le hx₁_mem hx₂_mem
  have ht1 : ‖(f₁ x₁ ξ - f₁ x₂ ξ).adjoint p₁‖ ≤
      Lf * ((1 + LF') * Real.exp (rhsLipschitzConst Lf rψ)) * ‖x₁ - x₂‖ :=
    (by simpa only [LinearIsometryEquiv.norm_map] using (f₁ x₁ ξ - f₁ x₂ ξ).adjoint.le_opNorm p₁
      : _ ≤ _).trans ((mul_le_mul hf₁_diff (norm_adjointTraj_le hX hR hu₁ ξ t ht) (norm_nonneg _)
        (mul_nonneg hLf.le (norm_nonneg _))).trans_eq (by ring))
  have ht2 : ‖(f₁ x₂ ξ).adjoint (p₁ - p₂)‖ ≤ Lf * ‖p₁ - p₂‖ :=
    (by simpa only [LinearIsometryEquiv.norm_map] using (f₁ x₂ ξ).adjoint.le_opNorm (p₁ - p₂)
      : _ ≤ _).trans (mul_le_mul_of_nonneg_right (hR.norm_f₁_le hx₂_mem ξ) (norm_nonneg _))
  rw [reducedGradCurve_apply, reducedGradCurve_apply, hdecomp, reducedGradLipschitzConst_def]
  dsimp only
  exact ((norm_add_le _ _).trans (add_le_add
    (ht1.trans (mul_le_mul_of_nonneg_left (norm_stateTraj_sub_le hX hR hu₁ hu₂ ξ t ht)
      (by positivity)))
    (ht2.trans (mul_le_mul_of_nonneg_left (norm_adjointTraj_sub_le hX hR hu₁ hu₂ ξ t ht)
      hLf.le)))).trans_eq (by ring)

/-- **$L^2$ gradient $u$-Lipschitz bound** on `lInftyOpenBall m (2 * rψ)`. -/
theorem norm_reducedGradL2_sub_le_of_mem_openBall (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u₁ u₂ : ControlSpace m} (hu₁ : u₁ ∈ lInftyOpenBall m (2 * rψ))
    (hu₂ : u₂ ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ‖reducedGradL2 f₀ f₁ F x₀ u₁ ξ - reducedGradL2 f₀ f₁ F x₀ u₂ ξ‖ ≤
      reducedGradLipschitzConst Lf LF' rψ * ‖u₁ - u₂‖ := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  set C := reducedGradLipschitzConst Lf LF' rψ * ‖u₁ - u₂‖
  set w := reducedGradL2 f₀ f₁ F x₀ u₁ ξ - reducedGradL2 f₀ f₁ F x₀ u₂ ξ
  have htop : eLpNorm w ⊤ μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable w)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [(Lp.coeFn_sub _ _).trans
      ((reducedGradL2_coeFn_ae hX hR hu₁ ξ).sub (reducedGradL2_coeFn_ae hX hR hu₂ ξ)),
      ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal
      (norm_reducedGradCurve_sub_le hX hR hu₁ hu₂ ξ t (Ioo_subset_Icc_self htIoo))
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (reducedGradLipschitzConst_pos hR.lf_pos hR.lf'_pos rψ).le (norm_nonneg _))
    ((eLpNorm_le_eLpNorm_of_exponent_le (f := w) (μ := μ) le_top).trans htop)

/-- **$L^2$ gradient $u$-Lipschitz bound** on `lInftyClosedBall m rψ` (`0 < rψ`). -/
theorem norm_reducedGradL2_sub_le (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 < rψ)
    {u₁ u₂ : ControlSpace m} (hu₁ : u₁ ∈ lInftyClosedBall m rψ)
    (hu₂ : u₂ ∈ lInftyClosedBall m rψ) (ξ : Ξ) :
    ‖reducedGradL2 f₀ f₁ F x₀ u₁ ξ - reducedGradL2 f₀ f₁ F x₀ u₂ ξ‖ ≤
      reducedGradLipschitzConst Lf LF' rψ * ‖u₁ - u₂‖ :=
  norm_reducedGradL2_sub_le_of_mem_openBall hX hR
    (lInftyClosedBall_subset_lInftyOpenBall (by linarith) hu₁)
    (lInftyClosedBall_subset_lInftyOpenBall (by linarith) hu₂) ξ

/-- `LipschitzOnWith` of `u ↦ reducedGradL2 f₀ f₁ F x₀ u ξ` on `lInftyClosedBall m rψ` (`0 < rψ`).
-/
theorem lipschitzOnWith_reducedGradL2 (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 < rψ) (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal (reducedGradLipschitzConst Lf LF' rψ))
      (fun u ↦ reducedGradL2 f₀ f₁ F x₀ u ξ) (lInftyClosedBall m rψ) :=
  LipschitzOnWith.of_dist_le_mul fun _ hu₁ _ hu₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (reducedGradLipschitzConst_pos hR.lf_pos hR.lf'_pos rψ).le]
    exact norm_reducedGradL2_sub_le hX hR hrψ hu₁ hu₂ ξ

/-- **Relative Gâteaux Directional Derivative Formula**: for `u ∈ lInftyClosedBall m rψ` (`0 < rψ`)
and any radial direction `h` with `u + lam₀ • h ∈ lInftyOpenBall m (2 * rψ)` (`lam₀ > 0`), the
one-sided directional derivative of `reducedCost` at `u` along `h` equals
`⟪reducedGradL2 f₀ f₁ F x₀ u ξ, h⟫_ℝ`. -/
theorem tendsto_slope_reducedCost (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 < rψ)
    {u h : ControlSpace m} (hu : u ∈ lInftyClosedBall m rψ)
    (hh : ∃ lam₀ > (0 : ℝ), u + lam₀ • h ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    Tendsto (fun t : ℝ ↦
      t⁻¹ * (reducedCost f₀ f₁ F x₀ (u + t • h) ξ - reducedCost f₀ f₁ F x₀ u ξ))
      (𝓝[>] 0) (𝓝 ⟪reducedGradL2 f₀ f₁ F x₀ u ξ, h⟫_ℝ) := by
  obtain ⟨lam₀, hlam₀, hu_lam₀⟩ := hh
  have hu_open : u ∈ lInftyOpenBall m (2 * rψ) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith) hu
  have hut_open : ∀ {t : ℝ}, t ∈ Ioo 0 lam₀ → u + t • h ∈ lInftyOpenBall m (2 * rψ) := by
    intro t ht
    have hcomb : (1 - t / lam₀) • u + (t / lam₀) • (u + lam₀ • h) = u + t • h := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hlam₀.ne', sub_smul, one_smul]; abel
    rw [← hcomb]
    exact convex_lInftyOpenBall m (2 * rψ) hu_open hu_lam₀
      (sub_nonneg.mpr ((div_le_one hlam₀).mpr ht.2.le)) (div_nonneg ht.1.le hlam₀.le) (by ring)
  have hLf_pos := hR.lf_pos; have hLF'_pos := hR.lf'_pos
  set Lf' := rhsLipschitzConst Lf rψ
  have hLf' : 0 < Lf' := rhsLipschitzConst_pos hLf_pos rψ
  set Cx := Lf' * Real.exp Lf'
  let v : ℝ → StateSpace n := fun s ↦ f₁ (stateTraj f₀ f₁ x₀ u ξ s) ξ (h s)
  have hv_int : IntegrableOn v (Icc 0 1) := by
    have hf₁_cont := (hR.contDiff_f₁ ξ).continuous.comp_continuousOn
      (continuousOn_stateTraj hX hR hu_open ξ)
    have hh_asm : AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) := by
      rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.aestronglyMeasurable h
    refine ((integrableOn_Icc_of_control h).1.norm.const_mul Lf).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hf₁_cont.aestronglyMeasurable measurableSet_Icc).prodMk hh_asm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((f₁ _ ξ).le_opNorm (h s)).trans (mul_le_mul_of_nonneg_right
      (hR.norm_f₁_le (stateTraj_mem_tube hX hR hu_open ξ s hs) ξ) (norm_nonneg _))
  have hf_lin := ODE.isCaratheodoryLipschitzOn_linear zero_le_one
    (aestronglyMeasurable_stateLinearOp hX hR hu_open ξ)
    (integrableOn_norm_stateLinearOp hX hR hu_open ξ) hv_int
  have hp_sol := isAdjointSolution_adjointTraj hX hR hu_open ξ
  have hadj_pair : ⟪gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ, hf_lin.forwardSol 0 1⟫_ℝ =
      ⟪reducedGradL2 f₀ f₁ F x₀ u ξ, h⟫_ℝ := by
    have hduality := ODE.inner_adjoint_sub_eq_integral (g := 0) zero_le_one
      (aestronglyMeasurable_stateLinearOp hX hR hu_open ξ)
      (integrableOn_norm_stateLinearOp hX hR hu_open ξ) hv_int (integrableOn_zero (μ := volume))
      (hf_lin.continuousOn_forwardSol 0) hp_sol.continuousOn
      (fun r hr ↦ by
        rw [hf_lin.forwardSol_initial]; exact hf_lin.forwardSol_eq_add_intervalIntegral 0 r hr)
      (fun r hr ↦ by simp only [Pi.zero_apply, add_zero, hp_sol.terminal]; exact hp_sol.2 r hr)
    rw [hp_sol.terminal, hf_lin.forwardSol_initial, inner_zero_right, sub_zero] at hduality
    rw [hduality, inner_reducedGradL2 hX hR hu_open ξ h,
      intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp only [Pi.zero_apply, inner_zero_left, sub_zero, v, reducedGradCurve_apply,
      ContinuousLinearMap.adjoint_inner_left]
  set Cr := (Lf' * (Cx * ‖h‖) ^ 2 + Lf * Cx * ‖h‖ ^ 2) * Real.exp Lf'
  set Ctot := LF' * (Cx * ‖h‖) ^ 2 + LF' * Cr
  have hslope_bnd : ∀ t ∈ Ioo (0 : ℝ) lam₀,
      ‖t⁻¹ * (reducedCost f₀ f₁ F x₀ (u + t • h) ξ - reducedCost f₀ f₁ F x₀ u ξ) -
        ⟪reducedGradL2 f₀ f₁ F x₀ u ξ, h⟫_ℝ‖ ≤ Ctot * t := by
    intro t ht
    have hut := hut_open ht
    have hxt_diff : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖stateTraj f₀ f₁ x₀ (u + t • h) ξ s - stateTraj f₀ f₁ x₀ u ξ s‖ ≤ Cx * ‖h‖ * t :=
      fun s hs ↦ by
        have hb := norm_stateTraj_sub_le hX hR hut hu_open ξ s hs
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hb
        exact hb.trans_eq (by ring)
    let rt : ℝ → StateSpace n :=
      fun τ ↦ stateTraj f₀ f₁ x₀ (u + t • h) ξ τ - stateTraj f₀ f₁ x₀ u ξ τ -
        t • hf_lin.forwardSol 0 τ
    have hrt_cont : ContinuousOn rt (Icc 0 1) :=
      ((continuousOn_stateTraj hX hR hut ξ).sub (continuousOn_stateTraj hX hR hu_open ξ)).sub
        ((hf_lin.continuousOn_forwardSol 0).const_smul t)
    have hu_add_ae : ∀ᵐ s, s ∈ Icc (0 : ℝ) 1 → (u + t • h : ControlSpace m) s = u s + t • h s := by
      have hae : (fun s ↦ (u + t • h : ControlSpace m) s) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun s ↦ u s + t • h s := by
        rw [← restrict_Ioo_eq_restrict_Icc]
        exact (Lp.coeFn_add u (t • h)).trans (Filter.EventuallyEq.add .rfl (Lp.coeFn_smul t h))
      exact (ae_restrict_iff' measurableSet_Icc).mp hae
    have hrt_gr : ∀ τ ∈ Icc (0 : ℝ) 1, ‖rt τ‖ ≤
        (Lf' * (Cx * ‖h‖) ^ 2 + Lf * Cx * ‖h‖ ^ 2) * t ^ 2 +
          ∫ s in (0 : ℝ)..τ, Lf' * ‖rt s‖ := by
      intro τ hτ
      have hxt_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        ((integrableOn_rhs_of_continuousOn hR (continuousOn_stateTraj hX hR hut ξ)
          (u + t • h) ξ).mono_set (Icc_subset_Icc_right hτ.2))
      have hx_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        ((integrableOn_rhs_of_continuousOn hR (continuousOn_stateTraj hX hR hu_open ξ)
          u ξ).mono_set (Icc_subset_Icc_right hτ.2))
      have hlin_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        ((hf_lin.integrableOn_comp (hf_lin.continuousOn_forwardSol 0)).mono_set
          (Icc_subset_Icc_right hτ.2))
      have hrt_eq : rt τ = ∫ s in (0 : ℝ)..τ,
          (affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ (u + t • h) ξ s)
              ((u + t • h : ControlSpace m) s) ξ -
            affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ u ξ s) (u s) ξ -
            t • (stateLinearOp f₀ f₁ x₀ u ξ s (hf_lin.forwardSol 0 s) + v s)) := by
        dsimp only [rt]
        rw [stateTraj_eq_add_intervalIntegral hX hR hut ξ τ hτ,
          stateTraj_eq_add_intervalIntegral hX hR hu_open ξ τ hτ,
          hf_lin.forwardSol_eq_add_intervalIntegral 0 τ hτ, zero_add,
          ← intervalIntegral.integral_smul, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hxt_i hx_i]
        exact (intervalIntegral.integral_sub (hxt_i.sub hx_i) (hlin_i.smul t)).symm
      let dom : ℝ → ℝ := fun s ↦ Lf' * ‖rt s‖ +
        (Lf' * (Cx * ‖h‖) ^ 2 * t ^ 2 + (Lf * Cx * ‖h‖ * t ^ 2) * ‖h s‖)
      have hrt_dom_i : IntervalIntegrable (fun s ↦ Lf' * ‖rt s‖) volume 0 τ :=
        ((hrt_cont.norm.const_mul Lf').mono
          (uIcc_of_le hτ.1 ▸ Icc_subset_Icc_right hτ.2)).intervalIntegrable
      have hrem1_i : IntervalIntegrable (fun _ : ℝ ↦ Lf' * (Cx * ‖h‖) ^ 2 * t ^ 2) volume 0 τ :=
        intervalIntegrable_const
      have hrem2_on : IntegrableOn (fun s ↦ (Lf * Cx * ‖h‖ * t ^ 2) * ‖h s‖) (Icc 0 1) :=
        (integrableOn_Icc_of_control h).1.norm.const_mul (Lf * Cx * ‖h‖ * t ^ 2)
      have hrem2_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hrem2_on.mono_set (Icc_subset_Icc_right hτ.2))
      have hpt : ∀ᵐ s, s ∈ Ioc (0 : ℝ) τ →
          ‖affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ (u + t • h) ξ s)
              ((u + t • h : ControlSpace m) s) ξ -
            affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ u ξ s) (u s) ξ -
            t • (stateLinearOp f₀ f₁ x₀ u ξ s (hf_lin.forwardSol 0 s) + v s)‖ ≤ dom s := by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
          (ae_Icc_norm_le_of_mem_lInftyOpenBall hu_open), hu_add_ae] with s hsu hs_add hsτ
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hsτ.1.le, hsτ.2.trans hτ.2⟩
        have hxt_mem := stateTraj_mem_tube hX hR hut ξ s hs1
        have hx_mem := stateTraj_mem_tube hX hR hu_open ξ s hs1
        have hsplit : affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ (u + t • h) ξ s)
              ((u + t • h : ControlSpace m) s) ξ -
            affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ u ξ s) (u s) ξ -
            t • (stateLinearOp f₀ f₁ x₀ u ξ s (hf_lin.forwardSol 0 s) + v s) =
            stateLinearOp f₀ f₁ x₀ u ξ s (rt s) +
              (affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ (u + t • h) ξ s) (u s) ξ -
                affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ u ξ s) (u s) ξ -
                stateLinearOp f₀ f₁ x₀ u ξ s
                  (stateTraj f₀ f₁ x₀ (u + t • h) ξ s - stateTraj f₀ f₁ x₀ u ξ s)) +
              t • ((f₁ (stateTraj f₀ f₁ x₀ (u + t • h) ξ s) ξ -
                f₁ (stateTraj f₀ f₁ x₀ u ξ s) ξ) (h s)) := by
          rw [hs_add hs1]
          simp only [affineControlRHS_apply, rt, v, map_add, map_smul, map_sub, smul_add,
            smul_sub, sub_apply]
          abel
        have hAr : ‖stateLinearOp f₀ f₁ x₀ u ξ s (rt s)‖ ≤ Lf' * ‖rt s‖ :=
          ((stateLinearOp f₀ f₁ x₀ u ξ s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
            (norm_fderiv_affineControlRHS_le hR hx_mem (hsu hs1) ξ) (norm_nonneg _))
        have hrem1 : ‖affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ (u + t • h) ξ s) (u s) ξ -
            affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ u ξ s) (u s) ξ -
            stateLinearOp f₀ f₁ x₀ u ξ s
              (stateTraj f₀ f₁ x₀ (u + t • h) ξ s - stateTraj f₀ f₁ x₀ u ξ s)‖ ≤
            Lf' * (Cx * ‖h‖) ^ 2 * t ^ 2 := by
          have hg_diff : Differentiable ℝ (fun y ↦ affineControlRHS f₀ f₁ y (u s) ξ) :=
            fun y ↦ (hasFDerivAt_affineControlRHS ((hR.contDiff_f₀ ξ).differentiable one_ne_zero y)
              ((hR.contDiff_f₁ ξ).differentiable one_ne_zero y) (u s)).differentiableAt
          have hquad := norm_sub_fderiv_le_mul_sq hX.convex hg_diff hLf'.le
            (fun z₁ hz₁ z₂ hz₂ ↦ by
              have hl := norm_fderiv_affineControlRHS_sub_le hR hrψ.le hz₁ hz₂ (hsu hs1)
                (u₂ := u s) ξ
              simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, add_zero, Real.sqrt_sq (norm_nonneg _)] using hl)
            hx_mem hxt_mem
          exact hquad.trans ((mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hxt_diff s hs1) 2) hLf'.le).trans_eq (by ring))
        have hrem2 : ‖t • ((f₁ (stateTraj f₀ f₁ x₀ (u + t • h) ξ s) ξ -
            f₁ (stateTraj f₀ f₁ x₀ u ξ s) ξ) (h s))‖ ≤ (Lf * Cx * ‖h‖ * t ^ 2) * ‖h s‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]
          have hf1 : ‖f₁ (stateTraj f₀ f₁ x₀ (u + t • h) ξ s) ξ -
              f₁ (stateTraj f₀ f₁ x₀ u ξ s) ξ‖ ≤ Lf * (Cx * ‖h‖ * t) :=
            (by simpa only [Real.coe_toNNReal _ hLf_pos.le] using
              (hR.lipschitzOnWith_f₁ ξ).norm_sub_le hxt_mem hx_mem : _ ≤ _).trans
              (mul_le_mul_of_nonneg_left (hxt_diff s hs1) hLf_pos.le)
          exact (mul_le_mul_of_nonneg_left (((f₁ _ ξ - f₁ _ ξ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hf1 (norm_nonneg _))) ht.1.le).trans_eq (by ring)
        rw [hsplit]
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (by dsimp only [dom]; linarith)
      rw [hrt_eq]
      calc ‖∫ s in (0 : ℝ)..τ, _‖
        _ ≤ ∫ s in (0 : ℝ)..τ, dom s :=
            intervalIntegral.norm_integral_le_of_norm_le hτ.1 hpt
              (hrt_dom_i.add (hrem1_i.add hrem2_i))
        _ = (∫ s in (0 : ℝ)..τ, Lf' * ‖rt s‖) +
              (τ * (Lf' * (Cx * ‖h‖) ^ 2 * t ^ 2) +
                (Lf * Cx * ‖h‖ * t ^ 2) * ∫ s in (0 : ℝ)..τ, ‖h s‖) := by
            dsimp only [dom]
            rw [intervalIntegral.integral_add hrt_dom_i (hrem1_i.add hrem2_i),
              intervalIntegral.integral_add hrem1_i hrem2_i,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul,
              intervalIntegral.integral_const_mul (Lf * Cx * ‖h‖ * t ^ 2)]
        _ ≤ (∫ s in (0 : ℝ)..τ, Lf' * ‖rt s‖) +
              (1 * (Lf' * (Cx * ‖h‖) ^ 2 * t ^ 2) + (Lf * Cx * ‖h‖ * t ^ 2) * ‖h‖) :=
            add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right hτ.2 (by positivity))
              (mul_le_mul_of_nonneg_left
                (intervalIntegral_norm_control_le h hτ.1 (left_mem_Icc.mpr zero_le_one) hτ)
                (by positivity)))
        _ = (Lf' * (Cx * ‖h‖) ^ 2 + Lf * Cx * ‖h‖ ^ 2) * t ^ 2 +
              ∫ s in (0 : ℝ)..τ, Lf' * ‖rt s‖ := by ring
    have hrt_res := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hrt_cont.norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hLf'.le) hrt_gr 1 (right_mem_Icc.mpr zero_le_one)
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hrt_res
    have hrt1_le : ‖rt 1‖ ≤ Cr * t ^ 2 := by dsimp only [Cr]; nlinarith
    have hF_quad : ‖F (stateTraj f₀ f₁ x₀ (u + t • h) ξ 1) ξ - F (stateTraj f₀ f₁ x₀ u ξ 1) ξ -
        ⟪gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ,
          stateTraj f₀ f₁ x₀ (u + t • h) ξ 1 - stateTraj f₀ f₁ x₀ u ξ 1⟫_ℝ‖ ≤
        LF' * (Cx * ‖h‖) ^ 2 * t ^ 2 := by
      rw [inner_gradXF_left]
      exact (norm_sub_fderiv_le_mul_sq hX.convex
        ((hR.contDiff_cost ξ).differentiable one_ne_zero) hLF'_pos.le
        (fun z₁ hz₁ z₂ hz₂ ↦ by
          simpa only [Real.coe_toNNReal _ hLF'_pos.le] using
            (hR.lipschitzOnWith_fderiv_cost ξ).norm_sub_le hz₁ hz₂)
        (stateTraj_mem_tube_all hX hR hu_open ξ 1) (stateTraj_mem_tube_all hX hR hut ξ 1)).trans
        ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hxt_diff 1 (right_mem_Icc.mpr zero_le_one)) 2)
          hLF'_pos.le).trans_eq (by ring))
    have hinner_rt : ‖⟪gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ, rt 1⟫_ℝ‖ ≤ LF' * Cr * t ^ 2 :=
      (norm_inner_le_norm _ _).trans ((mul_le_mul
        (norm_gradXF_le hR (stateTraj_mem_tube_all hX hR hu_open ξ 1) ξ)
        hrt1_le (norm_nonneg _) hLF'_pos.le).trans_eq (by ring))
    have halg : t⁻¹ * (reducedCost f₀ f₁ F x₀ (u + t • h) ξ - reducedCost f₀ f₁ F x₀ u ξ) -
        ⟪reducedGradL2 f₀ f₁ F x₀ u ξ, h⟫_ℝ =
        t⁻¹ * ((F (stateTraj f₀ f₁ x₀ (u + t • h) ξ 1) ξ - F (stateTraj f₀ f₁ x₀ u ξ 1) ξ -
          ⟪gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ,
            stateTraj f₀ f₁ x₀ (u + t • h) ξ 1 - stateTraj f₀ f₁ x₀ u ξ 1⟫_ℝ) +
          ⟪gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ, rt 1⟫_ℝ) := by
      rw [reducedCost_apply, reducedCost_apply, ← hadj_pair]
      have hdec : stateTraj f₀ f₁ x₀ (u + t • h) ξ 1 - stateTraj f₀ f₁ x₀ u ξ 1 =
          t • hf_lin.forwardSol 0 1 + rt 1 := by dsimp only [rt]; abel
      rw [hdec, inner_add_right, inner_smul_right]; field_simp [ht.1.ne']; ring
    rw [halg, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hF_quad hinner_rt))
      (inv_nonneg.mpr ht.1.le)).trans_eq (by dsimp only [Ctot]; field_simp [ht.1.ne'])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (mem_of_superset (Ioo_mem_nhdsGT hlam₀) hslope_bnd) ?_
  have hlim : Tendsto (fun t : ℝ ↦ Ctot * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ ↦ Ctot * t) (𝓝 0) (𝓝 (Ctot * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rw [mul_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  exact hlim

/-! ### 2. Reduced Gradient Regularity & Time-Derivative Bounds -/

/-- Absolute continuity on `[0, 1]` of `reducedGradCurve` for `u ∈ lInftyOpenBall m (2 * rψ)`. -/
theorem absolutelyContinuousOnInterval_reducedGradCurve_of_mem_openBall
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    AbsolutelyContinuousOnInterval (reducedGradCurve f₀ f₁ F x₀ u ξ) 0 1 := by
  let adjCLM : ControlMatrix n m →L[ℝ] (StateSpace n →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
      (F := StateSpace n)).toContinuousLinearEquiv.toContinuousLinearMap
  have hΦ : ContDiff ℝ 1 (fun q : StateSpace n × StateSpace n ↦ (adjCLM (f₁ q.1 ξ)) q.2) :=
    isBoundedBilinearMap_apply.contDiff.comp
      ((adjCLM.contDiff.comp ((hR.contDiff_f₁ ξ).comp contDiff_fst)).prodMk contDiff_snd)
  exact ((absolutelyContinuousOnInterval_stateTraj hX hR hu ξ).prodMk
    (absolutelyContinuousOnInterval_adjointTraj hX hR hu ξ)).comp_of_contDiffAt
    fun _ _ ↦ hΦ.contDiffAt

/-- Absolute continuity on `[0, 1]` of `reducedGradCurve` for `u ∈ lInftyClosedBall m rψ`
(`0 < rψ`). -/
theorem absolutelyContinuousOnInterval_reducedGradCurve
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 < rψ)
    {u : ControlSpace m} (hu : u ∈ lInftyClosedBall m rψ) (ξ : Ξ) :
    AbsolutelyContinuousOnInterval (reducedGradCurve f₀ f₁ F x₀ u ξ) 0 1 :=
  absolutelyContinuousOnInterval_reducedGradCurve_of_mem_openBall hX hR
    (lInftyClosedBall_subset_lInftyOpenBall (by linarith) hu) ξ

/-- Pointwise bound on `reducedGradCurve` on `[0, 1]` for `u ∈ lInftyOpenBall m (2 * rψ)`. -/
theorem norm_reducedGradCurve_le_of_mem_openBall
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖reducedGradCurve f₀ f₁ F x₀ u ξ t‖ ≤
        rhsLipschitzConst Lf rψ * (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ) := by
  have hLF' := hR.lf'_pos
  intro t ht; rw [reducedGradCurve_apply]
  exact ((by simpa only [LinearIsometryEquiv.norm_map] using
      (f₁ (stateTraj f₀ f₁ x₀ u ξ t) ξ).adjoint.le_opNorm _ : _ ≤ _).trans
    ((mul_le_mul (hR.norm_f₁_le (stateTraj_mem_tube hX hR hu ξ t ht) ξ)
      (norm_adjointTraj_le hX hR hu ξ t ht) (norm_nonneg _) hR.lf_pos.le).trans
      (mul_le_mul_of_nonneg_right (le_rhsLipschitzConst hR.lf_pos.le rψ) (by positivity)))
    ).trans_eq (by ring)

/-- **Uniform gradient bound**: for `u ∈ lInftyClosedBall m rψ` (`0 < rψ`) and `t ∈ [0, 1]`,
`‖reducedGradCurve ... u ξ t‖ ≤ Lf' * (1 + LF') * Real.exp Lf'`. -/
theorem norm_reducedGradCurve_le
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 < rψ)
    {u : ControlSpace m} (hu : u ∈ lInftyClosedBall m rψ) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖reducedGradCurve f₀ f₁ F x₀ u ξ t‖ ≤
        rhsLipschitzConst Lf rψ * (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ) :=
  norm_reducedGradCurve_le_of_mem_openBall hX hR
    (lInftyClosedBall_subset_lInftyOpenBall (by linarith) hu) ξ

/-- Almost-everywhere time-derivative bound on `reducedGradCurve` for `u ∈ lInftyOpenBall m (2*rψ)`.
-/
theorem ae_norm_deriv_reducedGradCurve_le_of_mem_openBall
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv (reducedGradCurve f₀ f₁ F x₀ u ξ) t‖ ≤
        (rhsLipschitzConst Lf rψ) ^ 2 * (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ) *
          ((1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ) + 2 * rψ + 2) := by
  have hrψ : 0 < rψ := by linarith [pos_of_mem_lInftyOpenBall hu]
  have hV₀_nn : 0 ≤ V₀ := (norm_nonneg (x₀ ξ)).trans (hV₀ ξ)
  have hLF' := hR.lf'_pos
  set Lf' := rhsLipschitzConst Lf rψ
  have hLf' : 0 < Lf' := rhsLipschitzConst_pos hR.lf_pos rψ
  have hLf_le : Lf ≤ Lf' := le_rhsLipschitzConst hR.lf_pos.le rψ
  let adjCLM : ControlMatrix n m →L[ℝ] (StateSpace n →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
      (F := StateSpace n)).toContinuousLinearEquiv.toContinuousLinearMap
  have hdf₁ := (hR.contDiff_f₁ ξ).differentiable one_ne_zero
  filter_upwards [ae_hasDerivAt_stateTraj hX hR hu ξ, ae_hasDerivAt_adjointTraj hX hR hu ξ,
    ae_norm_le_of_mem_lInftyOpenBall hu, ae_restrict_mem measurableSet_Ioo] with
    t hx_d hp_d hut htIoo
  have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htIoo
  set x' := affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ u ξ t) (u t) ξ
  set p' := -(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (adjointTraj f₀ f₁ F x₀ u ξ t)
  have hc_d : HasDerivAt (fun s ↦ (f₁ (stateTraj f₀ f₁ x₀ u ξ s) ξ).adjoint)
      ((fderiv ℝ (fun y ↦ f₁ y ξ) (stateTraj f₀ f₁ x₀ u ξ t) x').adjoint) t :=
    (adjCLM.hasFDerivAt.comp _ (hdf₁ _).hasFDerivAt).comp_hasDerivAt t hx_d
  have hg_d : HasDerivAt (reducedGradCurve f₀ f₁ F x₀ u ξ)
      (((fderiv ℝ (fun y ↦ f₁ y ξ) (stateTraj f₀ f₁ x₀ u ξ t) x').adjoint)
        (adjointTraj f₀ f₁ F x₀ u ξ t) + (f₁ (stateTraj f₀ f₁ x₀ u ξ t) ξ).adjoint p') t :=
    hc_d.clm_apply hp_d
  rw [hg_d.deriv]
  have hx_mem := stateTraj_mem_tube hX hR hu ξ t htIcc
  have hx_bnd := norm_stateTraj_le hX hR hV₀ hu ξ t htIcc
  have hp_bnd := norm_adjointTraj_le hX hR hu ξ t htIcc
  have hx'_bnd : ‖x'‖ ≤ Lf' * ((1 + 2 * rψ + V₀) * Real.exp Lf' + 2 * rψ + 1) :=
    (norm_affineControlRHS_le hR hX.zero_mem hrψ.le hx_mem hut ξ).trans
      (mul_le_mul_of_nonneg_left (by linarith) hLf'.le)
  have hp'_bnd : ‖p'‖ ≤ Lf' * ((1 + LF') * Real.exp Lf') := by
    dsimp only [p']; rw [norm_neg]
    have hstep : ‖(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (adjointTraj f₀ f₁ F x₀ u ξ t)‖ ≤
        ‖stateLinearOp f₀ f₁ x₀ u ξ t‖ * ‖adjointTraj f₀ f₁ F x₀ u ξ t‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using
        (stateLinearOp f₀ f₁ x₀ u ξ t).adjoint.le_opNorm _
    exact hstep.trans (mul_le_mul (norm_fderiv_affineControlRHS_le hR hx_mem hut ξ) hp_bnd
      (norm_nonneg _) hLf'.le)
  have ht1 : ‖(f₁ (stateTraj f₀ f₁ x₀ u ξ t) ξ).adjoint p'‖ ≤
      Lf' * (Lf' * ((1 + LF') * Real.exp Lf')) :=
    (by simpa only [LinearIsometryEquiv.norm_map] using (f₁ _ ξ).adjoint.le_opNorm _ : _ ≤ _).trans
      (mul_le_mul ((hR.norm_f₁_le hx_mem ξ).trans hLf_le) hp'_bnd (norm_nonneg _) hLf'.le)
  have ht2 : ‖((fderiv ℝ (fun y ↦ f₁ y ξ) (stateTraj f₀ f₁ x₀ u ξ t) x').adjoint)
      (adjointTraj f₀ f₁ F x₀ u ξ t)‖ ≤
      Lf' * (Lf' * ((1 + 2 * rψ + V₀) * Real.exp Lf' + 2 * rψ + 1)) *
        ((1 + LF') * Real.exp Lf') :=
    (by simpa only [LinearIsometryEquiv.norm_map] using
        (fderiv ℝ (fun y ↦ f₁ y ξ) _ x').adjoint.le_opNorm _ : _ ≤ _).trans
      ((mul_le_mul_of_nonneg_right ((fderiv ℝ (fun y ↦ f₁ y ξ) _).le_opNorm x')
        (norm_nonneg _)).trans (mul_le_mul (mul_le_mul
          ((hR.norm_fderiv_f₁_le hx_mem ξ).trans hLf_le) hx'_bnd (norm_nonneg _) hLf'.le)
          hp_bnd (norm_nonneg _) (by positivity)))
  exact ((norm_add_le _ _).trans (add_le_add ht2 ht1)).trans_eq (by ring)

/-- **Uniform gradient time-derivative bound**: for `u ∈ lInftyClosedBall m rψ` (`0 < rψ`) and
`‖x₀ ξ‖ ≤ V₀`, almost every `t ∈ (0, 1)` satisfies the uniform $W_1^\infty$ derivative bound. -/
theorem ae_norm_deriv_reducedGradCurve_le
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 < rψ)
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀)
    {u : ControlSpace m} (hu : u ∈ lInftyClosedBall m rψ) (ξ : Ξ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv (reducedGradCurve f₀ f₁ F x₀ u ξ) t‖ ≤
        (rhsLipschitzConst Lf rψ) ^ 2 * (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ) *
          ((1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ) + 2 * rψ + 2) :=
  ae_norm_deriv_reducedGradCurve_le_of_mem_openBall hX hR hV₀
    (lInftyClosedBall_subset_lInftyOpenBall (by linarith) hu) ξ

end SensitivityAndGradient

/-! ### 3. Carathéodory Measurability in the Parameter $\xi \in \Xi$ -/

section CaratheodoryMeasurability

private lemma integral_const_mul_exp_two_mul {L t : ℝ} :
    (∫ s in (0 : ℝ)..t, L * Real.exp (2 * L * s)) = (Real.exp (2 * L * t) - 1) / 2 := by
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r : ℝ ↦ Real.exp (2 * L * r) / 2) (L * Real.exp (2 * L * s)) s := fun s _ ↦
    (((hasDerivAt_id s).const_mul (2 * L)).exp.div_const 2).congr_deriv (by dsimp only [id]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]; ring

private noncomputable def picardIter {n : ℕ} {Ξ : Type*}
    (G : ℝ → StateSpace n → Ξ → StateSpace n) (z₀ : Ξ → StateSpace n) :
    ℕ → ℝ → Ξ → StateSpace n
  | 0, _, ξ => z₀ ξ
  | k + 1, t, ξ =>
      z₀ ξ + ∫ s in Ioc 0 (Set.projIcc 0 1 zero_le_one t : ℝ), G s (picardIter G z₀ k s ξ) ξ

private lemma measurable_sol_param {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {G : ℝ → StateSpace n → Ξ → StateSpace n} {z₀ : Ξ → StateSpace n}
    {sol : Ξ → ℝ → StateSpace n} {L : ℝ} (hL : 0 < L)
    (hG_meas : Measurable (fun q : ℝ × (StateSpace n × Ξ) ↦ G q.1 q.2.1 q.2.2))
    (hz₀_meas : Measurable z₀)
    (hG_lip : ∀ ξ, ODE.IsCaratheodoryLipschitzOn (fun s x ↦ G s x ξ) 0 1 (fun _ ↦ L))
    (hsol_cont : ∀ ξ, ContinuousOn (sol ξ) (Set.Icc 0 1))
    (hsol_int : ∀ ξ, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      sol ξ r = z₀ ξ + ∫ s in (0 : ℝ)..r, G s (sol ξ s) ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (fun ξ ↦ sol ξ t) := by
  have hpicard : ∀ k : ℕ, (∀ ξ, Continuous (fun t ↦ picardIter G z₀ k t ξ)) ∧
      (∀ t, Measurable (fun ξ ↦ picardIter G z₀ k t ξ)) := by
    intro k; induction k with
    | zero => exact ⟨fun _ ↦ continuous_const, fun _ ↦ hz₀_meas⟩
    | succ k ih =>
      refine ⟨fun ξ ↦ ?_, fun t ↦ ?_⟩
      · have hprim := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1)
          (by rw [uIcc_of_le zero_le_one]; exact (hG_lip ξ).integrableOn_comp (ih.1 ξ).continuousOn)
        rw [uIcc_of_le zero_le_one] at hprim
        have heq : (fun t ↦ picardIter G z₀ (k + 1) t ξ) =
            fun t ↦ z₀ ξ + ∫ s in (0 : ℝ)..(Set.projIcc 0 1 zero_le_one t : ℝ),
              G s (picardIter G z₀ k s ξ) ξ := by
          ext t; simp only [picardIter, intervalIntegral.integral_of_le
            (Set.projIcc 0 1 zero_le_one t).2.1]
        rw [heq]
        exact continuous_const.add (hprim.comp_continuous
          (continuous_subtype_val.comp continuous_projIcc)
          fun t ↦ (Set.projIcc 0 1 zero_le_one t).2)
      · have hjoint_G : StronglyMeasurable
            (fun p : ℝ × Ξ ↦ G p.1 (picardIter G z₀ k p.1 p.2) p.2) :=
          (hG_meas.comp (measurable_fst.prodMk
            ((measurable_uncurry_of_continuous_of_measurable ih.1 ih.2).prodMk
              measurable_snd))).stronglyMeasurable
        exact hz₀_meas.add (StronglyMeasurable.integral_prod_left
          (μ := volume.restrict (Ioc 0 (Set.projIcc 0 1 zero_le_one t : ℝ)))
          (f := fun s ξ ↦ G s (picardIter G z₀ k s ξ) ξ) hjoint_G).measurable
  intro t ht
  refine measurable_of_tendsto_metrizable (fun k ↦ (hpicard k).2 t) (tendsto_pi_nhds.mpr fun ξ ↦ ?_)
  set xstar := sol ξ
  have hxstar_cont : ContinuousOn xstar (Icc 0 1) := hsol_cont ξ
  let bnorm : ℕ → ℝ := fun k ↦
    sSup ((fun r : ℝ ↦ Real.exp (-2 * L * r) * ‖picardIter G z₀ k r ξ - xstar r‖) '' Icc 0 1)
  have hbnorm_spec : ∀ k : ℕ, 0 ≤ bnorm k ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-2 * L * r) * ‖picardIter G z₀ k r ξ - xstar r‖ ≤ bnorm k := fun k ↦ by
    have hcont_k : ContinuousOn
        (fun r : ℝ ↦ Real.exp (-2 * L * r) * ‖picardIter G z₀ k r ξ - xstar r‖) (Icc 0 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((hpicard k).1 ξ).continuousOn.sub hxstar_cont).norm
    have hbdd_k := (isCompact_Icc.image_of_continuousOn hcont_k).bddAbove
    have hle : ∀ r ∈ Icc (0 : ℝ) 1,
        Real.exp (-2 * L * r) * ‖picardIter G z₀ k r ξ - xstar r‖ ≤ bnorm k :=
      fun r hr ↦ le_csSup hbdd_k (mem_image_of_mem _ hr)
    exact ⟨(mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans
      (hle 0 (left_mem_Icc.mpr zero_le_one)), hle⟩
  have hbnorm_step : ∀ k : ℕ, bnorm (k + 1) ≤ (1 / 2 : ℝ) * bnorm k := fun k ↦ by
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hp_eq : picardIter G z₀ (k + 1) r ξ =
        z₀ ξ + ∫ s in (0 : ℝ)..r, G s (picardIter G z₀ k s ξ) ξ := by
      simp only [picardIter, Set.projIcc_of_mem zero_le_one hr,
        intervalIntegral.integral_of_le hr.1]
    have hx_eq : xstar r = z₀ ξ + ∫ s in (0 : ℝ)..r, G s (xstar s) ξ := hsol_int ξ r hr
    have h1_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (((hG_lip ξ).integrableOn_comp ((hpicard k).1 ξ).continuousOn).mono_set
        (Icc_subset_Icc_right hr.2))
    have h2_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (((hG_lip ξ).integrableOn_comp hxstar_cont).mono_set (Icc_subset_Icc_right hr.2))
    have hdom_i : IntervalIntegrable (fun s ↦ L * Real.exp (2 * L * s) * bnorm k) volume 0 r :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable 0 r
    have hpt : ∀ᵐ s, s ∈ Ioc (0 : ℝ) r →
        ‖G s (picardIter G z₀ k s ξ) ξ - G s (xstar s) ξ‖ ≤
          L * Real.exp (2 * L * s) * bnorm k := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hG_lip ξ).ae_lipschitz] with
        s hslip hsr
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hsr.1.le, hsr.2.trans hr.2⟩
      have hscale : ‖picardIter G z₀ k s ξ - xstar s‖ ≤ Real.exp (2 * L * s) * bnorm k := by
        have hm := mul_le_mul_of_nonneg_left ((hbnorm_spec k).2 s hs1) (Real.exp_nonneg (2 * L * s))
        rwa [← mul_assoc, ← Real.exp_add, show 2 * L * s + -2 * L * s = 0 by ring,
          Real.exp_zero, one_mul] at hm
      exact (hslip hs1 _ _).trans ((mul_le_mul_of_nonneg_left hscale hL.le).trans_eq (by ring))
    have hdiff_le : ‖picardIter G z₀ (k + 1) r ξ - xstar r‖ ≤
        (Real.exp (2 * L * r) / 2) * bnorm k := by
      rw [hp_eq, hx_eq, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1_i h2_i]
      calc ‖∫ s in (0 : ℝ)..r, (G s (picardIter G z₀ k s ξ) ξ - G s (xstar s) ξ)‖
        _ ≤ ∫ s in (0 : ℝ)..r, L * Real.exp (2 * L * s) * bnorm k :=
            intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt hdom_i
        _ = ((Real.exp (2 * L * r) - 1) / 2) * bnorm k := by
            rw [intervalIntegral.integral_mul_const, integral_const_mul_exp_two_mul]
        _ ≤ (Real.exp (2 * L * r) / 2) * bnorm k :=
            mul_le_mul_of_nonneg_right (by linarith) (hbnorm_spec k).1
    exact (mul_le_mul_of_nonneg_left hdiff_le (Real.exp_nonneg _)).trans_eq (by
      calc Real.exp (-2 * L * r) * (Real.exp (2 * L * r) / 2 * bnorm k)
        _ = (Real.exp (-2 * L * r) * Real.exp (2 * L * r)) * ((1 / 2) * bnorm k) := by ring
        _ = (1 / 2) * bnorm k := by
            rw [← Real.exp_add, show -2 * L * r + 2 * L * r = 0 by ring, Real.exp_zero, one_mul])
  have hbnorm_pow : ∀ k : ℕ, bnorm k ≤ (1 / 2 : ℝ) ^ k * bnorm 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (hbnorm_step k).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmaj_tend : Tendsto (fun k : ℕ ↦ Real.exp (2 * L * t) * ((1 / 2 : ℝ) ^ k * bnorm 0))
      atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      (hpow0.mul_const (bnorm 0)).const_mul (Real.exp (2 * L * t))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj_tend
  have hm := mul_le_mul_of_nonneg_left (((hbnorm_spec k).2 t ht).trans (hbnorm_pow k))
    (Real.exp_nonneg (2 * L * t))
  rwa [← mul_assoc, ← Real.exp_add, show 2 * L * t + -2 * L * t = 0 by ring,
    Real.exp_zero, one_mul] at hm

private lemma stronglyMeasurable_of_forall_measurable_inner {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] {g : Ξ → H}
    (hg : ∀ v : H, Measurable (fun ξ ↦ ⟪v, g ξ⟫_ℝ)) :
    StronglyMeasurable g := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  set U : ℕ → Submodule ℝ H := fun k ↦ Submodule.span ℝ (d '' Iic k)
  have hU_mono : Monotone U :=
    fun _ _ hmn ↦ Submodule.span_mono (image_mono (Iic_subset_Iic.mpr hmn))
  have : ∀ k, FiniteDimensional ℝ (U k) :=
    fun k ↦ FiniteDimensional.span_of_finite ℝ ((finite_Iic k).image d)
  have hdense : ⊤ ≤ (⨆ k, U k).topologicalClosure := fun x _ ↦ by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono ?_ (hd x)
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem k (Submodule.subset_span ⟨k, self_mem_Iic, rfl⟩)
  refine stronglyMeasurable_of_tendsto atTop (fun k ↦ ?_)
    (tendsto_pi_nhds.mpr fun ξ ↦ Submodule.starProjection_tendsto_self U hU_mono (g ξ) hdense)
  set b := stdOrthonormalBasis ℝ (U k)
  have hsum : (fun ξ ↦ (U k).starProjection (g ξ)) =
      ∑ i, fun ξ ↦ ⟪(b i : H), g ξ⟫_ℝ • (b i : H) := by
    ext ξ; rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum,
      Submodule.coe_sum, Finset.sum_apply]; simp only [Submodule.coe_smul]
  rw [hsum]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    (hg (b i : H)).stronglyMeasurable.smul_const (b i : H)

section ParamMeasurability

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

/-- **Parameter measurability of `stateTraj`**: for every `u ∈ lInftyOpenBall m (2 * rψ)` and
`t ∈ [0, 1]`, `ξ ↦ stateTraj f₀ f₁ x₀ u ξ t` is Borel measurable whenever `x₀` is measurable. -/
theorem measurable_stateTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (fun ξ ↦ stateTraj f₀ f₁ x₀ u ξ t) := by
  have hproj_mem := Optimization.metricProj_mem hX.nonempty hX.isClosed hX.convex
  have hproj_cont := Optimization.continuous_metricProj X₀
  have hf₀_joint : Measurable (uncurry fun x : StateSpace n ↦ fun ξ : Ξ ↦
      f₀ (Optimization.metricProj X₀ x) ξ) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ξ ↦ (hR.contDiff_f₀ ξ).continuous.comp hproj_cont)
      (fun x ↦ hR.measurable_f₀ (hproj_mem x))
  have hf₁_joint : Measurable (uncurry fun x : StateSpace n ↦ fun ξ : Ξ ↦
      f₁ (Optimization.metricProj X₀ x) ξ) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ξ ↦ (hR.contDiff_f₁ ξ).continuous.comp hproj_cont)
      (fun x ↦ hR.measurable_f₁ (hproj_mem x))
  have hG_meas : Measurable (fun q : ℝ × (StateSpace n × Ξ) ↦
      projectedRHS f₀ f₁ X₀ q.2.1 (u q.1) q.2.2) := by
    change Measurable (fun q : ℝ × (StateSpace n × Ξ) ↦
      f₀ (Optimization.metricProj X₀ q.2.1) q.2.2 +
        f₁ (Optimization.metricProj X₀ q.2.1) q.2.2 (u q.1))
    exact (hf₀_joint.comp measurable_snd).add
      (isBoundedBilinearMap_apply.continuous.measurable.comp
        ((hf₁_joint.comp measurable_snd).prodMk
          ((Lp.stronglyMeasurable u).measurable.comp measurable_fst)))
  exact measurable_sol_param (rhsLipschitzConst_pos hR.lf_pos rψ) hG_meas hx₀
    (isCaratheodoryLipschitzOn_projectedRHS hX hR hu)
    (fun ξ ↦ continuousOn_stateTraj hX hR hu ξ)
    (fun ξ r hr ↦ by
      rw [stateTraj_eq_add_intervalIntegral hX hR hu ξ r hr]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs1 : s ∈ Icc (0 : ℝ) 1 := (uIcc_of_le hr.1 ▸ hs) |> fun h ↦ ⟨h.1, h.2.trans hr.2⟩
      rw [projectedRHS_apply,
        Optimization.metricProj_eq_self (stateTraj_mem_tube hX hR hu ξ s hs1)])

/-- **Parameter measurability of `reducedCost`**: for `u ∈ lInftyOpenBall m (2 * rψ)`,
`ξ ↦ reducedCost f₀ f₁ F x₀ u ξ` is Borel measurable whenever `x₀` is measurable. -/
theorem measurable_reducedCost (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) :
    Measurable (fun ξ ↦ reducedCost f₀ f₁ F x₀ u ξ) := by
  have hproj_mem := Optimization.metricProj_mem hX.nonempty hX.isClosed hX.convex
  have hproj_cont := Optimization.continuous_metricProj X₀
  have hF_joint : Measurable (uncurry fun x : StateSpace n ↦ fun ξ : Ξ ↦
      F (Optimization.metricProj X₀ x) ξ) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ξ ↦ (hR.contDiff_cost ξ).continuous.comp hproj_cont)
      (fun x ↦ hR.measurable_cost (hproj_mem x))
  have hx1 : Measurable (fun ξ ↦ stateTraj f₀ f₁ x₀ u ξ 1) :=
    measurable_stateTraj hX hR hx₀ hu 1 (right_mem_Icc.mpr zero_le_one)
  have hcomp : (fun ξ ↦ reducedCost f₀ f₁ F x₀ u ξ) =
      fun ξ ↦ (uncurry fun x : StateSpace n ↦ fun ξ : Ξ ↦
        F (Optimization.metricProj X₀ x) ξ) (stateTraj f₀ f₁ x₀ u ξ 1, ξ) :=
    funext fun ξ ↦ by
      simp only [uncurry_apply_pair, reducedCost_apply,
        Optimization.metricProj_eq_self (stateTraj_mem_tube_all hX hR hu ξ 1)]
  rw [hcomp]
  exact hF_joint.comp (hx1.prodMk measurable_id)

/-- **Parameter measurability of `adjointTraj`**: for every `u ∈ lInftyOpenBall m (2 * rψ)` and
`t ∈ [0, 1]`, `ξ ↦ adjointTraj f₀ f₁ F x₀ u ξ t` is Borel measurable whenever `x₀` is measurable.
-/
theorem measurable_adjointTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (fun ξ ↦ adjointTraj f₀ f₁ F x₀ u ξ t) := by
  have hproj_mem := Optimization.metricProj_mem hX.nonempty hX.isClosed hX.convex
  have hproj_cont := Optimization.continuous_metricProj X₀
  have hx_all_meas : ∀ t : ℝ, Measurable (fun ξ ↦ stateTraj f₀ f₁ x₀ u ξ t) := fun t ↦ by
    rw [show (fun ξ ↦ stateTraj f₀ f₁ x₀ u ξ t) =
        fun ξ ↦ stateTraj f₀ f₁ x₀ u ξ (Set.projIcc 0 1 zero_le_one t) from
      funext fun ξ ↦ stateTraj_eq_projIcc hX hu ξ t]
    exact measurable_stateTraj hX hR hx₀ hu _ (Set.projIcc 0 1 zero_le_one t).2
  have hx_all_cont : ∀ ξ : Ξ, Continuous (stateTraj f₀ f₁ x₀ u ξ) := fun ξ ↦ by
    rw [show stateTraj f₀ f₁ x₀ u ξ =
        fun s ↦ stateTraj f₀ f₁ x₀ u ξ (Set.projIcc 0 1 zero_le_one s) from
      funext (stateTraj_eq_projIcc hX hu ξ)]
    exact (continuousOn_stateTraj hX hR hu ξ).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (Set.projIcc 0 1 zero_le_one s).2
  have hx_joint := measurable_uncurry_of_continuous_of_measurable hx_all_cont hx_all_meas
  have hD0_joint : Measurable (uncurry fun x : StateSpace n ↦ fun ξ : Ξ ↦
      fderiv ℝ (fun y ↦ f₀ y ξ) (Optimization.metricProj X₀ x)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ξ ↦ ((hR.contDiff_f₀ ξ).continuous_fderiv one_ne_zero).comp hproj_cont)
      (fun x ↦ hR.measurable_fderiv_f₀ (hproj_mem x))
  have hD1_joint : Measurable (uncurry fun x : StateSpace n ↦ fun ξ : Ξ ↦
      fderiv ℝ (fun y ↦ f₁ y ξ) (Optimization.metricProj X₀ x)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ξ ↦ ((hR.contDiff_f₁ ξ).continuous_fderiv one_ne_zero).comp hproj_cont)
      (fun x ↦ hR.measurable_fderiv_f₁ (hproj_mem x))
  let flipCLM := (ContinuousLinearMap.flipₗᵢ ℝ (StateSpace n) (EuclideanSpace ℝ (Fin m))
    (StateSpace n)).toContinuousLinearEquiv.toContinuousLinearMap
  have hA_joint : Measurable (fun p : ℝ × Ξ ↦ stateLinearOp f₀ f₁ x₀ u p.2 p.1) := by
    have heq : (fun p : ℝ × Ξ ↦ stateLinearOp f₀ f₁ x₀ u p.2 p.1) = fun p : ℝ × Ξ ↦
        fderiv ℝ (fun y ↦ f₀ y p.2)
          (Optimization.metricProj X₀ (stateTraj f₀ f₁ x₀ u p.2 p.1)) +
        (flipCLM (fderiv ℝ (fun y ↦ f₁ y p.2)
          (Optimization.metricProj X₀ (stateTraj f₀ f₁ x₀ u p.2 p.1)))) (u p.1) := by
      ext ⟨s, ξ⟩ v
      rw [Optimization.metricProj_eq_self (stateTraj_mem_tube_all hX hR hu ξ s),
        stateLinearOp_def, fderiv_affineControlRHS
          (((hR.contDiff_f₀ ξ).differentiable one_ne_zero) _)
          (((hR.contDiff_f₁ ξ).differentiable one_ne_zero) _) (u s)]; rfl
    rw [heq]
    exact (hD0_joint.comp (hx_joint.prodMk measurable_snd)).add
      (isBoundedBilinearMap_apply.continuous.measurable.comp
        ((flipCLM.continuous.measurable.comp
          (hD1_joint.comp (hx_joint.prodMk measurable_snd))).prodMk
          ((Lp.stronglyMeasurable u).measurable.comp measurable_fst)))
  have hG_rev_meas : Measurable (fun q : ℝ × (StateSpace n × Ξ) ↦
      -(-(stateLinearOp f₀ f₁ x₀ u q.2.2 (0 + 1 - q.1)).adjoint q.2.1)) :=
    ((isBoundedBilinearMap_apply.continuous.measurable.comp
      ((ContinuousLinearMap.adjoint.continuous.measurable.comp
        (hA_joint.comp ((measurable_const.sub measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_fst.comp measurable_snd))).neg).neg
  have hz₀_meas : Measurable (fun ξ ↦ gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ) := by
    have hDF_joint : Measurable (uncurry fun x : StateSpace n ↦ fun ξ : Ξ ↦
        gradXF F (Optimization.metricProj X₀ x) ξ) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ξ ↦ by
          change Continuous ((InnerProductSpace.toDual ℝ (StateSpace n)).symm ∘
            (fderiv ℝ fun y ↦ F y ξ) ∘ Optimization.metricProj X₀)
          exact (InnerProductSpace.toDual ℝ (StateSpace n)).symm.continuous.comp
            (((hR.contDiff_cost ξ).continuous_fderiv one_ne_zero).comp hproj_cont))
        (fun x ↦ by
          change Measurable ((InnerProductSpace.toDual ℝ (StateSpace n)).symm ∘
            fun ξ ↦ fderiv ℝ (fun y ↦ F y ξ) (Optimization.metricProj X₀ x))
          exact (InnerProductSpace.toDual ℝ (StateSpace n)).symm.continuous.measurable.comp
            (hR.measurable_fderiv_cost (hproj_mem x)))
    rw [show (fun ξ ↦ gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ) =
        fun ξ ↦ gradXF F (Optimization.metricProj X₀ (stateTraj f₀ f₁ x₀ u ξ 1)) ξ from
      funext fun ξ ↦ by
        rw [Optimization.metricProj_eq_self (stateTraj_mem_tube_all hX hR hu ξ 1)]]
    exact hDF_joint.comp
      ((measurable_stateTraj hX hR hx₀ hu 1 (right_mem_Icc.mpr zero_le_one)).prodMk measurable_id)
  have hrev_lip : ∀ ξ, ODE.IsCaratheodoryLipschitzOn
      (fun s p ↦ -(-(stateLinearOp f₀ f₁ x₀ u ξ (0 + 1 - s)).adjoint p)) 0 1
      (fun _ ↦ rhsLipschitzConst Lf rψ) :=
    fun ξ ↦ (isCaratheodoryLipschitzOn_adjoint_const hX hR hu ξ).reverse
  have hrev_meas := measurable_sol_param
    (sol := fun ξ s ↦ adjointTraj f₀ f₁ F x₀ u ξ (1 - s))
    (rhsLipschitzConst_pos hR.lf_pos rψ) hG_rev_meas hz₀_meas hrev_lip
    (fun ξ ↦ (continuousOn_adjointTraj hX hR hu ξ).comp
      (continuous_const.sub continuous_id).continuousOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (fun ξ r hr ↦ by
      have hp_sol := (isAdjointSolution_adjointTraj hX hR hu ξ).2 (1 - r)
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [hp_sol]; congr 1
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun τ ↦ (stateLinearOp f₀ f₁ x₀ u ξ τ).adjoint (adjointTraj f₀ f₁ F x₀ u ξ τ))
        (a := (0 : ℝ)) (b := r) (1 : ℝ)
      simp only [sub_zero, zero_add, neg_neg] at hsub ⊢
      exact hsub.symm)
  intro t ht
  have h1t : (1 : ℝ) - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [sub_sub_cancel] using hrev_meas (1 - t) h1t

/-- **Parameter measurability of `reducedGradCurve`** on `[0, 1]`. -/
theorem measurable_reducedGradCurve (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (fun ξ ↦ reducedGradCurve f₀ f₁ F x₀ u ξ t) := by
  have hf₁_joint : Measurable (uncurry fun x : StateSpace n ↦ fun ξ : Ξ ↦
      f₁ (Optimization.metricProj X₀ x) ξ) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ξ ↦ (hR.contDiff_f₁ ξ).continuous.comp (Optimization.continuous_metricProj X₀))
      (fun x ↦ hR.measurable_f₁ (Optimization.metricProj_mem hX.nonempty hX.isClosed hX.convex x))
  intro t ht
  rw [show (fun ξ ↦ reducedGradCurve f₀ f₁ F x₀ u ξ t) =
      fun ξ ↦ (f₁ (Optimization.metricProj X₀ (stateTraj f₀ f₁ x₀ u ξ t)) ξ).adjoint
        (adjointTraj f₀ f₁ F x₀ u ξ t) from
    funext fun ξ ↦ by
      rw [reducedGradCurve_apply,
        Optimization.metricProj_eq_self (stateTraj_mem_tube hX hR hu ξ t ht)]]
  exact isBoundedBilinearMap_apply.continuous.measurable.comp
    ((ContinuousLinearMap.adjoint.continuous.measurable.comp
      (hf₁_joint.comp ((measurable_stateTraj hX hR hx₀ hu t ht).prodMk measurable_id))).prodMk
      (measurable_adjointTraj hX hR hx₀ hu t ht))

/-- Weak (scalar inner-product) measurability of `ξ ↦ reducedGradL2 f₀ f₁ F x₀ u ξ` against every
test control `w : ControlSpace m`. -/
theorem measurable_inner_reducedGradL2 (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (w : ControlSpace m) :
    Measurable (fun ξ ↦ ⟪w, reducedGradL2 f₀ f₁ F x₀ u ξ⟫_ℝ) := by
  let gExt : ℝ → Ξ → EuclideanSpace ℝ (Fin m) :=
    fun t ξ ↦ reducedGradCurve f₀ f₁ F x₀ u ξ (Set.projIcc 0 1 zero_le_one t)
  have hg_joint := measurable_uncurry_of_continuous_of_measurable
    (fun ξ ↦ (continuousOn_reducedGradCurve hX hR hu ξ).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (Set.projIcc 0 1 zero_le_one t).2)
    (fun t ↦ measurable_reducedGradCurve hX hR hx₀ hu _ (Set.projIcc 0 1 zero_le_one t).2)
  have hinner_sm : StronglyMeasurable (fun p : ℝ × Ξ ↦ ⟪w p.1, gExt p.1 p.2⟫_ℝ) :=
    (continuous_inner.measurable.comp
      (((Lp.stronglyMeasurable w).measurable.comp measurable_fst).prodMk
        hg_joint)).stronglyMeasurable
  rw [show (fun ξ ↦ ⟪w, reducedGradL2 f₀ f₁ F x₀ u ξ⟫_ℝ) =
      fun ξ ↦ ∫ t in Ioo (0 : ℝ) 1, ⟪w t, gExt t ξ⟫_ℝ from
    funext fun ξ ↦ by
      rw [real_inner_comm, inner_reducedGradL2 hX hR hu ξ w]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [real_inner_comm]
      simp only [gExt, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]]
  exact (StronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (f := fun t ξ ↦ ⟪w t, gExt t ξ⟫_ℝ) hinner_sm).measurable

/-- **Strong Bochner measurability of `ξ ↦ reducedGradL2 f₀ f₁ F x₀ u ξ`** in `ControlSpace m` via
separability of $L^2(0, 1; \mathbb{R}^m)$ and Pettis's theorem. -/
theorem stronglyMeasurable_reducedGradL2 (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) :
    StronglyMeasurable (fun ξ ↦ reducedGradL2 f₀ f₁ F x₀ u ξ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (ControlSpace m) := Lp.SecondCountableTopology
  exact stronglyMeasurable_of_forall_measurable_inner
    (measurable_inner_reducedGradL2 hX hR hx₀ hu)

end ParamMeasurability
end CaratheodoryMeasurability

end Papers.arxiv_2407_18182
