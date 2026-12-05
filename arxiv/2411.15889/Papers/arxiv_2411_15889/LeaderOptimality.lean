module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "Further extensions
   on the successive approximation method for hierarchical optimal control problems and its
   application to learning", arXiv:2411.15889 (v1), https://arxiv.org/abs/2411.15889. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15889.FollowerOptimality

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Leader Optimality, Lagrange-Multiplier Transversality, and Terminal-Constraint Counterexample

This module formalizes under standard Lean axioms the leader optimality theory, terminal-costate
Lagrange-multiplier rule, and transversality counterexample for Section 2 of Getachew K. Befekadu,
*"Further extensions on the successive approximation method for hierarchical optimal control
problems and its application to learning"*, `arXiv:2411.15889v1`:

* A terminal-constraint counterexample (`errata_leader_transversality_counterexample`) showing that
  fixing the leader terminal costate with unit multiplier `-1` (either with dataset
  $\mathcal{Z}^{(1)}$ or dataset $\mathcal{Z}^{(2)}$) fails to satisfy interior Hamiltonian
  stationarity without a Lagrange multiplier $\nu$.
* Exact nonlinear Gateaux differentiation of the augmented leader objective along variations in
  $L^2([0, T])$ when the follower response operator has strict Fréchet derivative `DF`
  (`hasDerivAt_leaderAugmentedObjective`).
* Repaired Lagrange-multiplier optimality theorems for the Stackelberg coupled leader problem
  (`leader_lagrange_multiplier_optimality`) and its fixed-follower Gauss–Seidel / open-loop
  specialization (`leader_lagrange_multiplier_gauss_seidel`).

## Main declarations

* `Papers.«arxiv-2411.15889».errata_leader_transversality_counterexample`,
  `Papers.«arxiv-2411.15889».hasDerivAt_leaderAugmentedObjective`,
  `Papers.«arxiv-2411.15889».leader_lagrange_multiplier_optimality`,
  `Papers.«arxiv-2411.15889».leader_lagrange_multiplier_gauss_seidel`.

## Source correspondence

* Section 2 (`\label{S2}`): Leader optimality (`\label{Eq2.14}`–`\label{Eq2.20}`).
-/

public section
open Asymptotics Bornology Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
namespace Papers.arxiv_2411_15889
local notation "Euc[" p "]" => EuclideanSpace ℝ (Fin p)

section LeaderOptimality

variable {p : ℕ}

private lemma integrableOn_lp_two {a b : ℝ} (w : Lp Euc[p] 2 (volume.restrict (Icc a b))) :
    IntegrableOn w (Icc a b) volume := by
  let _ : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact (Lp.memLp w).integrable one_le_two

private lemma intervalIntegral_eq_integral_restrict_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    (∫ t in a..b, f t) = ∫ t, f t ∂volume.restrict (Icc a b) := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma continuous_fderiv_gradient_of_contDiff_two {J₀ : Euc[p] → ℝ} (hJ₀ : ContDiff ℝ 2 J₀) :
    Continuous (fderiv ℝ (gradient J₀)) := by
  have hgrad_eq : gradient J₀ = (toDual ℝ Euc[p]).symm ∘ fderiv ℝ J₀ :=
    funext fun x ↦ by simp [← toDual_gradient]
  have hcd : ContDiff ℝ 1 (gradient J₀) := by
    rw [hgrad_eq]; exact (toDual ℝ Euc[p]).symm.contDiff.comp (hJ₀.fderiv_right (by norm_num))
  exact hcd.continuous_fderiv one_ne_zero

private lemma acOn_of_hasDerivAt_Icc {d : ℕ} {f f' : ℝ → Euc[d]} {a b : ℝ} (hab : a ≤ b)
    (hf' : ContinuousOn f' (Icc a b)) (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  have hlip := (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (C := ⟨max M 0, le_max_right _ _⟩) (fun t ht ↦ (hd t ht).hasDerivWithinAt)
    (fun t ht ↦ NNReal.coe_le_coe.mp ((hM t ht).trans (le_max_left M 0)))
  exact (uIcc_of_le hab ▸ hlip).absolutelyContinuousOnInterval

private noncomputable def indLpCLM (T : ℝ) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    Lp Euc[p] 2 (volume.restrict (Icc 0 T)) →L[ℝ] Lp Euc[p] 2 (volume.restrict (Icc 0 T)) := by
  let μ := volume.restrict (Icc 0 T)
  have hm (w : Lp Euc[p] 2 μ) : MemLp (Ω.indicator (w : ℝ → Euc[p])) 2 μ :=
    (Lp.memLp w).indicator hΩ.nullMeasurableSet
  refine LinearMap.mkContinuous
    { toFun := fun w ↦ (hm w).toLp (Ω.indicator w)
      map_add' := fun w₁ w₂ ↦
        (MemLp.toLp_congr (hm (w₁ + w₂)) ((hm w₁).add (hm w₂)) (by
          filter_upwards [Lp.coeFn_add w₁ w₂] with t ht
          by_cases htΩ : t ∈ Ω
          · rw [indicator_of_mem htΩ, Pi.add_apply, indicator_of_mem htΩ, indicator_of_mem htΩ,
              ht, Pi.add_apply]
          · simp [htΩ])).trans ((hm w₁).toLp_add (hm w₂))
      map_smul' := fun r w ↦ by
        rw [RingHom.id_apply]
        exact (MemLp.toLp_congr (hm (r • w)) ((hm w).const_smul r) (by
          filter_upwards [Lp.coeFn_smul r w] with t ht
          by_cases htΩ : t ∈ Ω
          · rw [indicator_of_mem htΩ, Pi.smul_apply, indicator_of_mem htΩ, ht, Pi.smul_apply]
          · simp [htΩ])).trans ((hm w).toLp_const_smul r) }
    1 fun w ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp w).eLpNorm_lt_top.ne ?_
      exact (eLpNorm_congr_ae (hm w).coeFn_toLp).trans_le
        (eLpNorm_indicator_le (w : ℝ → Euc[p]) hΩ.nullMeasurableSet)

private lemma indLpCLM_coeFn (T : ℝ) {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (w : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), indLpCLM T hΩ w t = Ω.indicator w t :=
  ((Lp.memLp w).indicator hΩ.nullMeasurableSet).coeFn_toLp

/-- Terminal-constraint counterexample showing that fixing the leader terminal costate with unit
multiplier `-1` (either with dataset `Z₁` or dataset `Z₂`) fails without a Lagrange multiplier:
on `p = 1`, `T = 1`, `Ω₁ = Icc 0 1`, `Ω₂ = ∅`, and `U = Metric.closedBall 0 2`, the interior
control `u₁ = e₀` keeps `θ = 0` on `[0, 1]`, satisfies the regular terminal constraint `Φ(θ 1) = z`,
and globally minimizes `leaderReducedCost`, yet both `p_T = -gradient J₀ (θ 1)` and
`p_T = -gradient Φ (θ 1)` yield nonzero control gradient of `leaderHamiltonian` everywhere on
`[0, 1]`. -/
theorem errata_leader_transversality_counterexample :
    let e₀ : Euc[1] := EuclideanSpace.single 0 1
    let Z₁ : Fin 1 → Euc[1] × ℝ := fun _ ↦ (e₀, -1)
    let Z₂ : Fin 1 → Euc[1] × ℝ := fun _ ↦ ((2 : ℝ) • e₀, -1)
    let J₀ : Euc[1] → ℝ := empiricalLoss linearHypothesis sqErrorLoss Z₁
    let Φ : Euc[1] → ℝ := empiricalLoss linearHypothesis sqErrorLoss Z₂
    let U : Set Euc[1] := Metric.closedBall 0 2
    let u₁ : ℝ → Euc[1] := fun _ ↦ e₀
    let θ : ℝ → Euc[1] := controlledTrajectory J₀ 0 1 0 (splitControl (Icc 0 1) ∅ u₁ 0)
    IsCompact U ∧ U.Nonempty ∧ (∀ x : Euc[1], Convex ℝ (velocitySet J₀ U x)) ∧
      IsAdmissibleControl 1 U u₁ ∧ (∀ t, Metric.ball (u₁ t) 1 ⊆ U) ∧
      Φ (θ 1) = 1 / 2 ∧
      (∃ η₀ : Lp Euc[1] 2 (volume.restrict (Icc 0 1)),
        MemLp η₀ ⊤ (volume.restrict (Icc 0 1)) ∧
        inner ℝ (gradient Φ (θ 1))
          (linearizedTrajectory J₀ 0 1 θ (splitControl (Icc 0 1) ∅ η₀ 0) 1) ≠ 0) ∧
      (∀ v₁, IsAdmissibleControl 1 U v₁ →
        Φ (controlledTrajectory J₀ 0 1 0 (splitControl (Icc 0 1) ∅ v₁ 0) 1) = 1 / 2 →
        leaderReducedCost J₀ 1 (Icc 0 1) ∅ 0 u₁ 0 ≤
          leaderReducedCost J₀ 1 (Icc 0 1) ∅ 0 v₁ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        gradient (fun w ↦ leaderHamiltonian J₀ (Icc 0 1) ∅ 0 t (θ t)
          (leaderAdjoint J₀ 0 1 (-gradient J₀ (θ 1)) θ t) w) (u₁ t) ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        gradient (fun w ↦ leaderHamiltonian J₀ (Icc 0 1) ∅ 0 t (θ t)
          (leaderAdjoint J₀ 0 1 (-gradient Φ (θ 1)) θ t) w) (u₁ t) ≠ 0) := by
  intro e₀ Z₁ Z₂ J₀ Φ U u₁ θ
  have hnorm_e₀ : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_single_left]; simp [e₀]
  have hL := lipschitzWith_gradient_empiricalLoss_linearSq Z₁
  have hJ₀_cd2 : ContDiff ℝ 2 J₀ := contDiff_empiricalLoss_linearSq Z₁
  have hgrad_J₀_0 : gradient J₀ 0 = e₀ := by
    rw [gradient_empiricalLoss_linearSq, map_zero, zero_add, empiricalGradOffset_def]
    simp [Z₁]
  have hgrad_Φ_0 : gradient Φ 0 = (2 : ℝ) • e₀ := by
    rw [gradient_empiricalLoss_linearSq, map_zero, zero_add, empiricalGradOffset_def]
    simp [Z₂]
  have hhess_J₀ : empiricalHessianCLM Z₁ = ContinuousLinearMap.id ℝ Euc[1] := by
    ext v i; fin_cases i
    simp [empiricalHessianCLM_apply, Z₁, e₀, EuclideanSpace.inner_single_left]
  have hu₁_adm : IsAdmissibleControl 1 U u₁ :=
    isAdmissibleControl_const 1 (by rw [Metric.mem_closedBall, dist_zero_right, hnorm_e₀]; norm_num)
  have hθ_zero : EqOn (fun _ ↦ (0 : Euc[1])) θ (Icc 0 1) := by
    refine eqOn_controlledTrajectory_of_isControlledTrajectoryOn zero_le_one hL
      ((hu₁_adm.integrableOn.indicator measurableSet_Icc).add
        (integrableOn_zero.indicator MeasurableSet.empty))
      ⟨(LipschitzWith.const (0 : Euc[1])).lipschitzOnWith.absolutelyContinuousOnInterval, rfl, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hgrad_J₀_0, splitControl_apply, indicator_of_mem ht, indicator_empty, add_zero,
      neg_add_cancel]
    exact hasDerivAt_const t 0
  have hθ1 : θ 1 = 0 := (hθ_zero (right_mem_Icc.mpr zero_le_one)).symm
  have hadj_exp (p_T : Euc[1]) :
       EqOn (fun t ↦ Real.exp (t - 1) • p_T) (leaderAdjoint J₀ 0 1 p_T θ) (Icc 0 1) := by
    have hd_q : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.exp (s - 1) • p_T)
        (Real.exp (t - 1) • p_T) t := fun t ↦ by
      simpa using (((Real.hasDerivAt_exp (t - 1)).comp t
        ((hasDerivAt_id t).sub_const 1)).smul_const p_T)
    have hq_ac := acOn_of_hasDerivAt_Icc zero_le_one
      (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).smul
        continuous_const).continuousOn) (fun t _ ↦ hd_q t)
    refine eqOn_leaderAdjoint_of_isLeaderAdjointOn zero_le_one
      ((continuous_fderiv_gradient_of_contDiff_two hJ₀_cd2).comp_continuousOn
        (continuousOn_controlledTrajectory _ _ _ _ _))
      (continuousOn_controlledTrajectory _ _ _ _ _)
      ((isLeaderAdjointOn_iff _ _ _ _ _ _).mpr ⟨hq_ac, by simp, ?_⟩)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← hθ_zero ht, fderiv_gradient_empiricalLoss_linearSq, hhess_J₀,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, sub_zero]
    exact hd_q t
  refine ⟨isCompact_closedBall 0 2, ⟨0, Metric.mem_closedBall_self zero_le_two⟩,
    fun x ↦ (convex_velocitySet_iff J₀ U x).mpr (convex_closedBall 0 2), hu₁_adm,
    fun t z hz ↦ ?_, ?_, ?_, fun v₁ _ _ ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hz; rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖z‖ ≤ ‖e₀‖ + ‖z - e₀‖ := by simpa using norm_add_le e₀ (z - e₀)
    dsimp only [u₁] at hz; linarith
  · rw [hθ1]; simp [Φ, Z₂, empiricalLoss_apply, linearHypothesis_apply, sqErrorLoss_apply]
  · let μ := volume.restrict (Icc (0 : ℝ) 1)
    let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    set η₀ : Lp Euc[1] 2 μ := (memLp_const e₀).toLp (fun _ ↦ e₀)
    have hη₀_top : MemLp η₀ ⊤ μ :=
      memLp_top_of_bound (Lp.aestronglyMeasurable η₀) 1
        (by filter_upwards [(memLp_const e₀).coeFn_toLp] with t ht; rw [ht, hnorm_e₀])
    set y_ex : ℝ → Euc[1] := fun t ↦ (1 - Real.exp (-t)) • e₀
    have hd_y : ∀ t, HasDerivAt y_ex (Real.exp (-t) • e₀) t := fun t ↦ by
      simpa using (((hasDerivAt_const t (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)).smul_const e₀)
    have hy_ac := acOn_of_hasDerivAt_Icc zero_le_one
      (((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn)
      (fun t _ ↦ hd_y t)
    have hy_eq : EqOn y_ex (linearizedTrajectory J₀ 0 1 θ (splitControl (Icc 0 1) ∅ η₀ 0))
        (Icc 0 1) := by
      refine eqOn_linearizedTrajectory_of_isLinearizedTrajectoryOn zero_le_one
        ((continuous_fderiv_gradient_of_contDiff_two hJ₀_cd2).comp_continuousOn
          (continuousOn_controlledTrajectory _ _ _ _ _))
        (((integrableOn_lp_two η₀).indicator measurableSet_Icc).add
          (integrableOn_zero.indicator MeasurableSet.empty))
        ((isLinearizedTrajectoryOn_iff _ _ _ _ _ _).mpr ⟨hy_ac, by simp [y_ex], ?_⟩)
      filter_upwards [ae_restrict_mem measurableSet_Icc, (memLp_const e₀).coeFn_toLp] with t ht hηt
      refine (hd_y t).congr_deriv ?_
      rw [fderiv_gradient_empiricalLoss_linearSq, hhess_J₀, ContinuousLinearMap.id_apply,
        splitControl_apply, indicator_of_mem ht, indicator_empty, add_zero, hηt]
      dsimp only [y_ex]; module
    refine ⟨η₀, hη₀_top, ?_⟩
    rw [hθ1, hgrad_Φ_0, ← hy_eq (right_mem_Icc.mpr zero_le_one)]
    dsimp only [y_ex]
    rw [real_inner_smul_left, real_inner_smul_right,
      show inner ℝ e₀ e₀ = 1 by dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; simp]
    have hexp_lt : Real.exp (-1 : ℝ) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  · have h0_cost : leaderReducedCost J₀ 1 (Icc 0 1) ∅ 0 u₁ 0 = 0 := by
      rw [leaderReducedCost_apply]
      have hcongr : EqOn (fun t ↦ (2⁻¹ : ℝ) * ‖θ t‖ ^ 2) (fun _ ↦ 0) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only; rw [← hθ_zero ht]; simp
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [h0_cost, leaderReducedCost_def]; exact leaderCost_nonneg _ zero_le_one
  · rw [gradient_leaderHamiltonian_control, indicator_of_mem ht,
      ← hadj_exp (-gradient J₀ (θ 1)) ht, hθ1, hgrad_J₀_0]
    refine smul_ne_zero (Real.exp_ne_zero _) (neg_ne_zero.mpr ?_)
    intro h0; have := congrArg (fun v : Euc[1] ↦ v 0) h0; simp [e₀] at this
  · rw [gradient_leaderHamiltonian_control, indicator_of_mem ht,
      ← hadj_exp (-gradient Φ (θ 1)) ht, hθ1, hgrad_Φ_0]
    refine smul_ne_zero (Real.exp_ne_zero _) (neg_ne_zero.mpr (smul_ne_zero two_ne_zero ?_))
    intro h0; have := congrArg (fun v : Euc[1] ↦ v 0) h0; simp [e₀] at this

private lemma hasStrictFDerivAt_leaderPair {J₀ Φ : Euc[p] → ℝ} {T : ℝ} {L : ℝ≥0}
    {Ω₁ Ω₂ : Set ℝ} {θ₀ : Euc[p]}
    {F : Lp Euc[p] 2 (volume.restrict (Icc 0 T)) → Lp Euc[p] 2 (volume.restrict (Icc 0 T))}
    {DF : Lp Euc[p] 2 (volume.restrict (Icc 0 T)) →L[ℝ] Lp Euc[p] 2 (volume.restrict (Icc 0 T))}
    {u₁ : Lp Euc[p] 2 (volume.restrict (Icc 0 T))} (hT : 0 ≤ T)
    (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀)) (hΦ : ContDiff ℝ 1 Φ)
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hDF : HasStrictFDerivAt F DF u₁) :
    let μ := volume.restrict (Icc 0 T)
    let splitLp : Lp Euc[p] 2 μ → Lp Euc[p] 2 μ :=
      fun v ↦ indLpCLM T hΩ₁ v + indLpCLM T hΩ₂ (F v)
    let traj_F : Lp Euc[p] 2 μ → C(Icc 0 T, Euc[p]) :=
      fun v ↦ controlledTrajectoryCMap J₀ hT θ₀ 0 (splitLp v)
    let θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ (F u₁))
    ∃ (L_J L_Φ : Lp Euc[p] 2 μ →L[ℝ] ℝ),
      HasStrictFDerivAt (fun v ↦ (1 / 2 : ℝ) * ‖continuousMapToLp2 hT (traj_F v)‖ ^ 2) L_J u₁ ∧
      HasStrictFDerivAt (fun v ↦ Φ ((traj_F v) ⟨T, right_mem_Icc.mpr hT⟩)) L_Φ u₁ ∧
      (∀ v : Lp Euc[p] 2 μ,
        (1 / 2 : ℝ) * ‖continuousMapToLp2 hT (traj_F v)‖ ^ 2 =
          leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ v (F v) ∧
        (traj_F v) ⟨T, right_mem_Icc.mpr hT⟩ =
          controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ v (F v)) T) ∧
      (∀ η : Lp Euc[p] 2 μ,
        let y_η := linearizedTrajectory J₀ 0 T θ (splitControl Ω₁ Ω₂ η (DF η))
        L_J η = (∫ t in 0..T, inner ℝ (θ t) (y_η t)) ∧
        L_Φ η = inner ℝ (gradient Φ (θ T)) (y_η T)) := by
  intro μ splitLp traj_F θ
  set D_sp : Lp Euc[p] 2 μ →L[ℝ] Lp Euc[p] 2 μ :=
    indLpCLM T hΩ₁ + (indLpCLM T hΩ₂).comp DF
  have hsp_fd : HasStrictFDerivAt splitLp D_sp u₁ :=
    (indLpCLM T hΩ₁).hasStrictFDerivAt.add ((indLpCLM T hΩ₂).hasStrictFDerivAt.comp u₁ hDF)
  have htr_fd : HasStrictFDerivAt traj_F
      ((linearizedTrajectoryCLM J₀ hT hJ₀ hL
        (continuousOn_controlledTrajectory J₀ 0 T θ₀ (0 + ↑(splitLp u₁)))).comp D_sp) u₁ :=
    (hasStrictFDerivAt_controlledTrajectoryCMap hT hJ₀ hL θ₀ integrableOn_zero (splitLp u₁)).comp
      u₁ hsp_fd
  have hlp_fd := (continuousMapToLp2 hT).hasStrictFDerivAt.comp u₁ htr_fd
  have hJ_fd := ((hasStrictFDerivAt_norm_sq (continuousMapToLp2 hT (traj_F u₁))).const_mul
    (1 / 2 : ℝ)).comp u₁ hlp_fd
  set evT : C(Icc 0 T, Euc[p]) →L[ℝ] Euc[p] := ContinuousMap.evalCLM ℝ ⟨T, right_mem_Icc.mpr hT⟩
  have hΦ_pt : HasStrictFDerivAt Φ (toDual ℝ Euc[p] (gradient Φ (evT (traj_F u₁))))
      (evT (traj_F u₁)) := by
    have h1 := hΦ.hasStrictFDerivAt (x := evT (traj_F u₁)) one_ne_zero
    rwa [← toDual_gradient] at h1
  have hΦ_fd := hΦ_pt.comp u₁ (evT.hasStrictFDerivAt.comp u₁ htr_fd)
  have htraj_eq (v : Lp Euc[p] 2 μ) :
      EqOn (controlledTrajectory J₀ 0 T θ₀ (0 + ↑(splitLp v)))
        (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ v (F v))) (Icc 0 T) := by
    refine eqOn_controlledTrajectory_of_ae_eq θ₀ hT hL
      (integrableOn_zero.add (integrableOn_lp_two (splitLp v)))
      (((integrableOn_lp_two v).indicator hΩ₁).add ((integrableOn_lp_two (F v)).indicator hΩ₂)) ?_
    filter_upwards [Lp.coeFn_add (indLpCLM T hΩ₁ v) (indLpCLM T hΩ₂ (F v)),
      indLpCLM_coeFn T hΩ₁ v, indLpCLM_coeFn T hΩ₂ (F v)] with t hadd h1 h2
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, splitLp, hadd, h1, h2, splitControl_apply]
  refine ⟨_, _, hJ_fd, hΦ_fd, fun v ↦ ⟨?_, by
      dsimp only [traj_F]; rw [controlledTrajectoryCMap_apply]
      exact htraj_eq v (right_mem_Icc.mpr hT)⟩, fun η ↦ ?_⟩
  · rw [leaderReducedCost_apply, intervalIntegral.integral_const_mul,
      ← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_eq_integral_restrict_Icc hT]
    congr 1
    · norm_num
    · refine integral_congr_ae ?_
      filter_upwards [continuousMapToLp2_coeFn hT (traj_F v),
        ae_restrict_mem measurableSet_Icc] with t hc ht
      dsimp only [traj_F] at hc ⊢
      rw [hc, IccExtend_of_mem hT _ ht, controlledTrajectoryCMap_apply, real_inner_self_eq_norm_sq]
      exact congrArg (fun z ↦ ‖z‖ ^ 2) (htraj_eq v ht)
  · intro y_η
    have hθ_eq := htraj_eq u₁
    have hy_eq : EqOn (linearizedTrajectory J₀ 0 T
        (controlledTrajectory J₀ 0 T θ₀ (0 + ↑(splitLp u₁))) (D_sp η)) y_η (Icc 0 T) := by
      have hH_sp := (continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn
        (continuousOn_controlledTrajectory J₀ 0 T θ₀ (0 + ↑(splitLp u₁)))
      rcases (isLinearizedTrajectoryOn_iff _ _ _ _ _ _).mp
        (isLinearizedTrajectoryOn_linearizedTrajectory hT hH_sp
          (integrableOn_lp_two (D_sp η))) with ⟨hac, h0, hd⟩
      refine eqOn_linearizedTrajectory_of_isLinearizedTrajectoryOn hT
        ((continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn
          (continuousOn_controlledTrajectory J₀ 0 T θ₀ _))
        (((integrableOn_lp_two η).indicator hΩ₁).add
          ((integrableOn_lp_two (DF η)).indicator hΩ₂))
        ((isLinearizedTrajectoryOn_iff _ _ _ _ _ _).mpr ⟨hac, h0, ?_⟩)
      filter_upwards [hd, ae_restrict_mem measurableSet_Icc,
        Lp.coeFn_add (indLpCLM T hΩ₁ η) (indLpCLM T hΩ₂ (DF η)),
        indLpCLM_coeFn T hΩ₁ η, indLpCLM_coeFn T hΩ₂ (DF η)] with t hdt ht hadd h1 h2
      refine hdt.congr_deriv ?_
      rw [hθ_eq ht]
      have hDsp : D_sp η = indLpCLM T hΩ₁ η + indLpCLM T hΩ₂ (DF η) := rfl
      congr 1
      rw [hDsp, hadd, Pi.add_apply, h1, h2, splitControl_apply]
    refine ⟨?_, ?_⟩
    · simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
      rw [show (1 / 2 : ℝ) * (2 * inner ℝ (continuousMapToLp2 hT (traj_F u₁))
          (continuousMapToLp2 hT ((linearizedTrajectoryCLM J₀ hT hJ₀ hL _ (D_sp η))))) =
          inner ℝ (continuousMapToLp2 hT (traj_F u₁))
            (continuousMapToLp2 hT (linearizedTrajectoryCLM J₀ hT hJ₀ hL _ (D_sp η))) by ring,
        L2.inner_def, intervalIntegral_eq_integral_restrict_Icc hT]
      refine integral_congr_ae ?_
      filter_upwards [continuousMapToLp2_coeFn hT (traj_F u₁),
        continuousMapToLp2_coeFn hT (linearizedTrajectoryCLM J₀ hT hJ₀ hL _ (D_sp η)),
        ae_restrict_mem measurableSet_Icc] with t hc1 hc2 ht
      dsimp only [traj_F] at hc1 ⊢
      rw [hc1, hc2, IccExtend_of_mem hT _ ht, IccExtend_of_mem hT _ ht,
        controlledTrajectoryCMap_apply, linearizedTrajectoryCLM_apply]
      exact congrArg₂ (inner ℝ) (hθ_eq ht) (hy_eq ht)
    · simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply, evT,
        ContinuousMap.evalCLM_apply, traj_F, controlledTrajectoryCMap_apply,
        linearizedTrajectoryCLM_apply]
      exact congrArg₂ (fun x y ↦ inner ℝ (gradient Φ x) y)
        (hθ_eq (right_mem_Icc.mpr hT)) (hy_eq (right_mem_Icc.mpr hT))

/-- Exact nonlinear Gateaux derivative of the augmented leader objective
`leaderReducedCost + ν * (Φ (θ T) - z)` along a variation `u₁ + ε • η` in `Lp`, when the follower
response map `F` has strict Fréchet derivative `DF` at `u₁`. -/
theorem hasDerivAt_leaderAugmentedObjective {J₀ Φ : Euc[p] → ℝ} {T ν z : ℝ} {L : ℝ≥0}
    {Ω₁ Ω₂ : Set ℝ} {θ₀ : Euc[p]}
    {F : Lp Euc[p] 2 (volume.restrict (Icc 0 T)) → Lp Euc[p] 2 (volume.restrict (Icc 0 T))}
    {DF : Lp Euc[p] 2 (volume.restrict (Icc 0 T)) →L[ℝ] Lp Euc[p] 2 (volume.restrict (Icc 0 T))}
    {u₁ η : Lp Euc[p] 2 (volume.restrict (Icc 0 T))} (hT : 0 ≤ T)
    (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀)) (hΦ : ContDiff ℝ 1 Φ)
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hDF : HasStrictFDerivAt F DF u₁) :
    let θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ (F u₁))
    let p₁ := leaderAdjoint J₀ 0 T (ν • gradient Φ (θ T)) θ
    HasDerivAt (fun ε : ℝ ↦
        leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ (u₁ + ε • η : Lp Euc[p] 2 _) (F (u₁ + ε • η)) +
          ν * (Φ (controlledTrajectory J₀ 0 T θ₀
            (splitControl Ω₁ Ω₂ (u₁ + ε • η : Lp Euc[p] 2 _) (F (u₁ + ε • η))) T) - z))
      (∫ t in 0..T, inner ℝ (p₁ t) (splitControl Ω₁ Ω₂ η (DF η) t)) 0 := by
  intro θ p₁
  obtain ⟨L_J, L_Φ, hJ_fd, hΦ_fd, hval, hlin⟩ :=
    hasStrictFDerivAt_leaderPair (θ₀ := θ₀) hT hJ₀ hL hΦ hΩ₁ hΩ₂ hDF
  set γ : ℝ → Lp Euc[p] 2 (volume.restrict (Icc 0 T)) := fun ε ↦ u₁ + ε • η
  have hγ0 : γ 0 = u₁ := by simp [γ]
  have hline : HasDerivAt γ η 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h0 : (fun h : ℝ ↦ γ (0 + h) - γ 0 - h • η) = 0 := by ext h; simp [γ]
    rw [h0]; exact isLittleO_zero _ _
  have hd_J : HasDerivAt (fun ε ↦ leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ (γ ε) (F (γ ε))) (L_J η) 0 :=
    ((hγ0 ▸ hJ_fd.hasFDerivAt).comp_hasDerivAt 0 hline).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ (hval (γ ε)).1.symm)
  have hd_Φ : HasDerivAt (fun ε ↦ ν * (Φ (controlledTrajectory J₀ 0 T θ₀
      (splitControl Ω₁ Ω₂ (γ ε) (F (γ ε))) T) - z)) (ν * L_Φ η) 0 :=
    ((((hγ0 ▸ hΦ_fd.hasFDerivAt).comp_hasDerivAt 0 hline).sub_const z).const_mul
      ν).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ by
        change _ = ν * (Φ ((controlledTrajectoryCMap J₀ hT θ₀ 0
          (indLpCLM T hΩ₁ (γ ε) + indLpCLM T hΩ₂ (F (γ ε)))) ⟨T, right_mem_Icc.mpr hT⟩) - z)
        rw [(hval (γ ε)).2])
  refine (hd_J.add hd_Φ).congr_deriv ?_
  rw [(hlin η).1, (hlin η).2, ← real_inner_smul_left]
  exact leaderAdjoint_duality_integral hT hJ₀ hL θ₀ (ν • gradient Φ (θ T))
    (((integrableOn_lp_two u₁).indicator hΩ₁).add ((integrableOn_lp_two (F u₁)).indicator hΩ₂))
    (((integrableOn_lp_two η).indicator hΩ₁).add ((integrableOn_lp_two (DF η)).indicator hΩ₂))

/-- Repaired Lagrange-multiplier optimality theorem for the leader problem: if `u₁` stays uniformly
in the interior of compact `U` almost everywhere on `[0, T]`, `F` and `Φ` are `C¹`, the linearized
terminal constraint is regular at `u₁`, and `u₁` minimizes `leaderReducedCost` among admissible
controls satisfying `Φ(θ T) = z`, then there exists a Lagrange multiplier `ν : ℝ` such that
`p₁ := leaderAdjoint J₀ 0 T (ν • gradient Φ (θ T)) θ` satisfies `IsLeaderAdjointOn` with terminal
condition `p₁ T = ν • gradient Φ (θ T)` and total coupled variational stationarity for all `η`. -/
theorem leader_lagrange_multiplier_optimality {J₀ Φ : Euc[p] → ℝ} {T z : ℝ} {L : ℝ≥0}
    {U : Set Euc[p]} {Ω₁ Ω₂ : Set ℝ} {θ₀ : Euc[p]}
    {F : Lp Euc[p] 2 (volume.restrict (Icc 0 T)) → Lp Euc[p] 2 (volume.restrict (Icc 0 T))}
    {u₁ : Lp Euc[p] 2 (volume.restrict (Icc 0 T))}
    (hT : 0 ≤ T) (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀))
    (hΦ : ContDiff ℝ 1 Φ) (hF : ContDiff ℝ 1 F)
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hU : IsCompact U)
    (hint : ∃ r > 0, ∀ᵐ t ∂volume.restrict (Icc 0 T), Metric.ball (u₁ t) r ⊆ U)
    (hfeas : Φ (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ (F u₁)) T) = z)
    (hreg : ∃ η₀ : Lp Euc[p] 2 (volume.restrict (Icc 0 T)),
      MemLp η₀ ⊤ (volume.restrict (Icc 0 T)) ∧
      inner ℝ (gradient Φ (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ (F u₁)) T))
        (linearizedTrajectory J₀ 0 T
          (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ (F u₁)))
          (splitControl Ω₁ Ω₂ η₀ (fderiv ℝ F u₁ η₀)) T) ≠ 0)
    (hopt : ∀ v₁ : Lp Euc[p] 2 (volume.restrict (Icc 0 T)),
      IsAdmissibleControl T U v₁ →
      Φ (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ v₁ (F v₁)) T) = z →
      leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ u₁ (F u₁) ≤ leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ v₁ (F v₁)) :
    let θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ (F u₁))
    ∃ ν : ℝ,
      let p₁ := leaderAdjoint J₀ 0 T (ν • gradient Φ (θ T)) θ
      IsControlledTrajectoryOn J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ (F u₁)) θ ∧
      IsLeaderAdjointOn J₀ 0 T (ν • gradient Φ (θ T)) θ p₁ ∧
      (∀ η : Lp Euc[p] 2 (volume.restrict (Icc 0 T)),
        (∫ t in 0..T, inner ℝ (p₁ t) (splitControl Ω₁ Ω₂ η (fderiv ℝ F u₁ η) t)) = 0) := by
  intro θ
  let μ := volume.restrict (Icc 0 T)
  let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  set DF := fderiv ℝ F u₁
  obtain ⟨L_J, L_Φ, hJ_fd, hΦ_fd, hval, hlin⟩ :=
    hasStrictFDerivAt_leaderPair (θ₀ := θ₀) hT hJ₀ hL hΦ hΩ₁ hΩ₂
      (hF.hasStrictFDerivAt one_ne_zero)
  obtain ⟨r, hr_pos, hr_ball⟩ := hint
  obtain ⟨η₀, hη₀_top, hη₀_ne⟩ := hreg
  have hLΦ_η₀_ne : L_Φ η₀ ≠ 0 := by rw [(hlin η₀).2]; exact hη₀_ne
  set ν : ℝ := -L_J η₀ / L_Φ η₀
  have h_top_zero (η : Lp Euc[p] 2 μ) (hη_top : MemLp η ⊤ μ) : L_J η + ν * L_Φ η = 0 := by
    set M : ℝ := (eLpNorm η ⊤ μ).toReal + (eLpNorm η₀ ⊤ μ).toReal + 1
    have hM_pos : 0 < M := by positivity
    set Ψ : ℝ × ℝ → Lp Euc[p] 2 μ := fun x ↦ u₁ + x.1 • η + x.2 • η₀
    set Ψ' : ℝ × ℝ →L[ℝ] Lp Euc[p] 2 μ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight η + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight η₀
    have hΨ0 : Ψ (0, 0) = u₁ := by simp [Ψ]
    have hΨ_fd : HasStrictFDerivAt Ψ Ψ' (0, 0) :=
      (((hasStrictFDerivAt_const u₁ (0, 0)).add
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.smul_const η)).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.smul_const η₀)).congr_fderiv
        (ContinuousLinearMap.ext fun x ↦ by simp [Ψ'])
    have hloc : IsLocalExtrOn (fun x ↦ (1 / 2 : ℝ) *
        ‖continuousMapToLp2 hT (controlledTrajectoryCMap J₀ hT θ₀ 0
          (indLpCLM T hΩ₁ (Ψ x) + indLpCLM T hΩ₂ (F (Ψ x))))‖ ^ 2)
        {x | Φ ((controlledTrajectoryCMap J₀ hT θ₀ 0
          (indLpCLM T hΩ₁ (Ψ x) + indLpCLM T hΩ₂ (F (Ψ x)))) ⟨T, right_mem_Icc.mpr hT⟩) =
          Φ ((controlledTrajectoryCMap J₀ hT θ₀ 0
            (indLpCLM T hΩ₁ (Ψ (0, 0)) + indLpCLM T hΩ₂ (F (Ψ (0, 0)))))
              ⟨T, right_mem_Icc.mpr hT⟩)} (0, 0) := by
      refine Or.inl (Filter.eventually_inf_principal.mpr ?_)
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) (div_pos hr_pos hM_pos)] with x hx hfx
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, Real.dist_0_eq_abs] at hx
      have hadm_x : IsAdmissibleControl T U (Ψ x) := by
        refine isAdmissibleControl_of_isCompact hU (Lp.aestronglyMeasurable (Ψ x)) ?_
        filter_upwards [hr_ball, Lp.coeFn_add (u₁ + x.1 • η) (x.2 • η₀),
          Lp.coeFn_add u₁ (x.1 • η), Lp.coeFn_smul x.1 η, Lp.coeFn_smul x.2 η₀,
          eNorm_ae_le_eLpNormEssSup (η : ℝ → Euc[p]) μ,
          eNorm_ae_le_eLpNormEssSup (η₀ : ℝ → Euc[p]) μ] with t ht_sub ha1 ha2 hs1 hs2 hb1 hb2
        refine ht_sub ?_
        rw [Metric.mem_ball, dist_eq_norm]
        have hval_t : (Ψ x : Lp Euc[p] 2 μ) t = u₁ t + x.1 • η t + x.2 • η₀ t := by
          dsimp only [Ψ]; rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, hs2,
            Pi.smul_apply, Pi.smul_apply]
        rw [hval_t, show u₁ t + x.1 • η t + x.2 • η₀ t - u₁ t = x.1 • η t + x.2 • η₀ t by abel]
        have hn1 : ‖η t‖ ≤ (eLpNorm η ⊤ μ).toReal := by
          have hne : eLpNormEssSup (η : ℝ → Euc[p]) μ ≠ ⊤ := by
            rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable η)]
            exact hη_top.eLpNorm_lt_top.ne
          rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable η)]
          simpa [eNorm] using ENNReal.toReal_mono hne hb1
        have hn2 : ‖η₀ t‖ ≤ (eLpNorm η₀ ⊤ μ).toReal := by
          have hne : eLpNormEssSup (η₀ : ℝ → Euc[p]) μ ≠ ⊤ := by
            rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable η₀)]
            exact hη₀_top.eLpNorm_lt_top.ne
          rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable η₀)]
          simpa [eNorm] using ENNReal.toReal_mono hne hb2
        calc ‖x.1 • η t + x.2 • η₀ t‖
          _ ≤ |x.1| * ‖η t‖ + |x.2| * ‖η₀ t‖ := by
              simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (x.1 • η t) (x.2 • η₀ t)
          _ ≤ (r / M) * (‖η t‖ + ‖η₀ t‖) := by
              nlinarith [hx.1, hx.2, norm_nonneg (η t), norm_nonneg (η₀ t)]
          _ < (r / M) * M :=
              mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) (div_pos hr_pos hM_pos)
          _ = r := div_mul_cancel₀ r hM_pos.ne'
      simp only [(hval (Ψ x)).2, hΨ0, (hval u₁).2, hfeas] at hfx
      change _ ≤ _
      rw [(hval (Ψ x)).1, hΨ0, (hval u₁).1]
      exact hopt (Ψ x) hadm_x hfx
    have hΦ_Ψ : HasStrictFDerivAt (fun x ↦ Φ ((controlledTrajectoryCMap J₀ hT θ₀ 0
        (indLpCLM T hΩ₁ (Ψ x) + indLpCLM T hΩ₂ (F (Ψ x)))) ⟨T, right_mem_Icc.mpr hT⟩))
        (L_Φ.comp Ψ') (0, 0) := by
      have h1 := hΦ_fd; rw [← hΨ0] at h1; exact h1.comp (0, 0) hΨ_fd
    have hJ_Ψ : HasStrictFDerivAt (fun x ↦ (1 / 2 : ℝ) *
        ‖continuousMapToLp2 hT (controlledTrajectoryCMap J₀ hT θ₀ 0
          (indLpCLM T hΩ₁ (Ψ x) + indLpCLM T hΩ₂ (F (Ψ x))))‖ ^ 2)
        (L_J.comp Ψ') (0, 0) := by
      have h1 := hJ_fd; rw [← hΨ0] at h1; exact h1.comp (0, 0) hΨ_fd
    obtain ⟨a, b, hab_ne, hab_eq⟩ := hloc.exists_multipliers_of_hasStrictFDerivAt_1d hΦ_Ψ hJ_Ψ
    have heval01 : a * L_Φ η₀ + b * L_J η₀ = 0 := by
      simpa [Ψ'] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hab_eq
    have heval10 : a * L_Φ η + b * L_J η = 0 := by
      simpa [Ψ'] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hab_eq
    have hb_ne : b ≠ 0 := by
      intro hb0; rw [hb0, zero_mul, add_zero, mul_eq_zero] at heval01
      rcases heval01 with ha0 | h0
      · exact hab_ne (Prod.ext ha0 hb0)
      · exact hLΦ_η₀_ne h0
    have hdet : L_J η * L_Φ η₀ - L_J η₀ * L_Φ η = 0 :=
      (mul_eq_zero.mp (show b * (L_J η * L_Φ η₀ - L_J η₀ * L_Φ η) = 0 by
        linear_combination L_Φ η₀ * heval10 - L_Φ η * heval01)).resolve_left hb_ne
    dsimp only [ν]; field_simp [hLΦ_η₀_ne]; linarith
  have h_all_zero (η : Lp Euc[p] 2 μ) : L_J η + ν * L_Φ η = 0 := by
    have hae_nm := (Lp.aestronglyMeasurable η).norm.aemeasurable
    set n_η : ℝ → ℝ := hae_nm.mk (fun t ↦ ‖(η : ℝ → Euc[p]) t‖)
    have hn_ae : (fun t ↦ ‖(η : ℝ → Euc[p]) t‖) =ᵐ[μ] n_η := hae_nm.ae_eq_mk
    set S_n : ℕ → Set ℝ := fun n ↦ {t | n_η t ≤ (n : ℝ)}
    have hS_meas (n : ℕ) : MeasurableSet (S_n n) :=
      measurableSet_le hae_nm.measurable_mk measurable_const
    have hηn_l2 (n : ℕ) : MemLp ((S_n n).indicator (η : ℝ → Euc[p])) 2 μ :=
      (Lp.memLp η).indicator (hS_meas n).nullMeasurableSet
    set η_n : ℕ → Lp Euc[p] 2 μ := fun n ↦ (hηn_l2 n).toLp ((S_n n).indicator η)
    have hηn_top (n : ℕ) : MemLp (η_n n) ⊤ μ := by
      refine memLp_top_of_bound (Lp.aestronglyMeasurable (η_n n)) n ?_
      filter_upwards [(hηn_l2 n).coeFn_toLp, hn_ae] with t ht hnt
      rw [ht]; by_cases htS : t ∈ S_n n
      · rw [indicator_of_mem htS]; exact hnt.trans_le htS
      · rw [indicator_of_notMem htS, norm_zero]; exact Nat.cast_nonneg n
    have htend_sq : Tendsto (fun n ↦ ‖η_n n - η‖ ^ 2) atTop (𝓝 0) := by
      have hnorm_eq (n : ℕ) :
          ‖η_n n - η‖ ^ 2 = ∫ t, ‖(S_n n).indicator (η : ℝ → Euc[p]) t - η t‖ ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (η_n n) η, (hηn_l2 n).coeFn_toLp] with t hsub hn
        rw [hsub, Pi.sub_apply, hn, real_inner_self_eq_norm_sq]
      simp_rw [hnorm_eq]
      have hdom : Integrable (fun t ↦ ‖(η : ℝ → Euc[p]) t‖ ^ 2) μ :=
        (Lp.memLp η).integrable_norm_pow two_ne_zero
      have hfn_meas (n : ℕ) :
          AEStronglyMeasurable (fun t ↦ ‖(S_n n).indicator (η : ℝ → Euc[p]) t - η t‖ ^ 2) μ :=
        (((hηn_l2 n).sub (Lp.memLp η)).integrable_norm_pow two_ne_zero).aestronglyMeasurable
      have hlim0 := tendsto_integral_of_dominated_convergence
        (fun t ↦ ‖(η : ℝ → Euc[p]) t‖ ^ 2) hfn_meas hdom
        (fun n ↦ Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases htS : t ∈ S_n n <;> simp [htS])
        (by
          filter_upwards [hn_ae] with t hnt
          refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_ge (n_η t)
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          have htS : t ∈ S_n n := hN.trans (Nat.cast_le.mpr hn)
          simp [htS])
      rwa [MeasureTheory.integral_zero] at hlim0
    have htend_lp : Tendsto η_n atTop (𝓝 η) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm] using hsqrt
    set Λ : Lp Euc[p] 2 μ →L[ℝ] ℝ := L_J + ν • L_Φ
    have hΛ_lim : Tendsto (fun n ↦ Λ (η_n n)) atTop (𝓝 (Λ η)) :=
      (Λ.continuous.tendsto η).comp htend_lp
    have hΛ_zero : (fun n ↦ Λ (η_n n)) = fun _ ↦ 0 :=
      funext fun n ↦ h_top_zero (η_n n) (hηn_top n)
    exact tendsto_nhds_unique hΛ_lim (hΛ_zero ▸ tendsto_const_nhds)
  have hu_int : IntegrableOn (splitControl Ω₁ Ω₂ u₁ (F u₁)) (Icc 0 T) volume :=
    ((integrableOn_lp_two u₁).indicator hΩ₁).add ((integrableOn_lp_two (F u₁)).indicator hΩ₂)
  refine ⟨ν, isControlledTrajectoryOn_controlledTrajectory θ₀ hT hL hu_int,
    isLeaderAdjointOn_leaderAdjoint_of_contDiff _ hT hJ₀
      (continuousOn_controlledTrajectory _ _ _ _ _), fun η ↦ ?_⟩
  have hv_int : IntegrableOn (splitControl Ω₁ Ω₂ η (DF η)) (Icc 0 T) volume :=
    ((integrableOn_lp_two η).indicator hΩ₁).add ((integrableOn_lp_two (DF η)).indicator hΩ₂)
  have hdual := leaderAdjoint_duality_integral hT hJ₀ hL θ₀ (ν • gradient Φ (θ T)) hu_int hv_int
  rw [← hdual, ← (hlin η).1, real_inner_smul_left, ← (hlin η).2]
  exact h_all_zero η

/-- Repaired Gauss-Seidel / open-loop leader optimality theorem: for fixed follower control `u₂`,
any regular interior optimal leader control `u₁` admits a Lagrange multiplier `ν : ℝ` such that
`p₁ := leaderAdjoint J₀ 0 T (ν • gradient Φ (θ T)) θ` satisfies `IsLeaderAdjointOn` and the
leader Hamiltonian control gradient vanishes almost everywhere on `[0, T]`. -/
theorem leader_lagrange_multiplier_gauss_seidel {J₀ Φ : Euc[p] → ℝ} {T z : ℝ} {L : ℝ≥0}
    {U : Set Euc[p]} {Ω₁ Ω₂ : Set ℝ} {θ₀ : Euc[p]}
    {u₁ u₂ : Lp Euc[p] 2 (volume.restrict (Icc 0 T))}
    (hT : 0 ≤ T) (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀))
    (hΦ : ContDiff ℝ 1 Φ) (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hU : IsCompact U)
    (hint : ∃ r > 0, ∀ᵐ t ∂volume.restrict (Icc 0 T), Metric.ball (u₁ t) r ⊆ U)
    (hfeas : Φ (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂) T) = z)
    (hreg : ∃ η₀ : Lp Euc[p] 2 (volume.restrict (Icc 0 T)),
      MemLp η₀ ⊤ (volume.restrict (Icc 0 T)) ∧
      inner ℝ (gradient Φ (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂) T))
        (linearizedTrajectory J₀ 0 T
          (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂))
          (splitControl Ω₁ Ω₂ η₀ 0) T) ≠ 0)
    (hopt : ∀ v₁ : Lp Euc[p] 2 (volume.restrict (Icc 0 T)),
      IsAdmissibleControl T U v₁ →
      Φ (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ v₁ u₂) T) = z →
      leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ u₁ u₂ ≤ leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ v₁ u₂) :
    let θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)
    ∃ ν : ℝ,
      let p₁ := leaderAdjoint J₀ 0 T (ν • gradient Φ (θ T)) θ
      IsControlledTrajectoryOn J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂) θ ∧
      IsLeaderAdjointOn J₀ 0 T (ν • gradient Φ (θ T)) θ p₁ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        gradient (fun w ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t (θ t) (p₁ t) w) (u₁ t) = 0 := by
  intro θ
  let μ := volume.restrict (Icc 0 T)
  let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hfderiv_const : fderiv ℝ (fun _ : Lp Euc[p] 2 μ ↦ u₂) u₁ = 0 := by simp
  obtain ⟨ν, htr, hadj, hstat⟩ := leader_lagrange_multiplier_optimality
    (F := fun _ ↦ u₂) hT hJ₀ hL hΦ contDiff_const hΩ₁ hΩ₂ hU hint hfeas
    (by
      rcases hreg with ⟨η₀, hη₀_top, hne⟩
      refine ⟨η₀, hη₀_top, ?_⟩
      rw [hfderiv_const, zero_apply]
      have hsp_ae : splitControl Ω₁ Ω₂ η₀ (0 : Lp Euc[p] 2 μ) =ᵐ[μ] splitControl Ω₁ Ω₂ η₀ 0 := by
        filter_upwards [Lp.coeFn_zero Euc[p] 2 μ] with t ht
        rw [splitControl_apply, splitControl_apply]
        by_cases htΩ : t ∈ Ω₂
        · rw [indicator_of_mem htΩ, indicator_of_mem htΩ, ht]
        · simp [htΩ]
      have hlin_eq := eqOn_linearizedTrajectory_of_ae_eq (θ := θ)
        (v₁ := splitControl Ω₁ Ω₂ η₀ (0 : Lp Euc[p] 2 μ)) (v₂ := splitControl Ω₁ Ω₂ η₀ 0) hT
        ((continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn
          (continuousOn_controlledTrajectory _ _ _ _ _))
        (((integrableOn_lp_two η₀).indicator hΩ₁).add
          ((integrableOn_lp_two (0 : Lp Euc[p] 2 μ)).indicator hΩ₂))
        (((integrableOn_lp_two η₀).indicator hΩ₁).add (integrableOn_zero.indicator hΩ₂))
        hsp_ae (right_mem_Icc.mpr hT)
      exact fun h0 ↦ hne (hlin_eq ▸ h0))
    hopt
  set p₁ := leaderAdjoint J₀ 0 T (ν • gradient Φ (θ T)) θ
  refine ⟨ν, htr, hadj, ?_⟩
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_leaderAdjoint J₀ 0 T (ν • gradient Φ (θ T)) θ)
  have hp₁_l2 : MemLp (Ω₁.indicator p₁) 2 μ :=
    (MemLp.of_bound
      ((continuousOn_leaderAdjoint J₀ 0 T _ θ).aestronglyMeasurable measurableSet_Icc) Mp
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact hMp t ht)).indicator hΩ₁.nullMeasurableSet
  have h0_int := hstat (hp₁_l2.toLp (Ω₁.indicator p₁))
  rw [hfderiv_const, zero_apply, intervalIntegral_eq_integral_restrict_Icc hT] at h0_int
  have hcongr : (fun t ↦ inner ℝ (p₁ t)
      (splitControl Ω₁ Ω₂ (hp₁_l2.toLp (Ω₁.indicator p₁)) (0 : Lp Euc[p] 2 μ) t)) =ᵐ[μ]
      fun t ↦ ‖Ω₁.indicator p₁ t‖ ^ 2 := by
    filter_upwards [hp₁_l2.coeFn_toLp, Lp.coeFn_zero Euc[p] 2 μ] with t hp ht0
    rw [splitControl_apply]
    have h0_ind : Ω₂.indicator (0 : Lp Euc[p] 2 μ) t = 0 := by
      by_cases htΩ₂ : t ∈ Ω₂
      · rw [indicator_of_mem htΩ₂, ht0, Pi.zero_apply]
      · exact indicator_of_notMem htΩ₂ _
    rw [h0_ind, add_zero]
    by_cases htΩ : t ∈ Ω₁
    · rw [indicator_of_mem htΩ, hp, indicator_of_mem htΩ, real_inner_self_eq_norm_sq]
    · rw [indicator_of_notMem htΩ, indicator_of_notMem htΩ, inner_zero_right, norm_zero, sq,
        mul_zero]
  rw [integral_congr_ae hcongr] at h0_int
  have hzero_ae : (fun t ↦ ‖Ω₁.indicator p₁ t‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hp₁_l2.integrable_norm_pow two_ne_zero)).mp h0_int
  filter_upwards [hzero_ae] with t ht
  rw [gradient_leaderHamiltonian_control]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)

end LeaderOptimality

end Papers.arxiv_2411_15889
