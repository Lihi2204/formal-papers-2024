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

import PaperLib.Optimization.Control.VariationalDiscretization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Follower Best-Response Uniqueness and Non-Convex Stationarity Counterexample

This module formalizes under standard Lean axioms the follower best-response analysis for
Section 2 (Remark 1) of Getachew K. Befekadu, *"Further extensions on the successive approximation
method for hierarchical optimal control problems and its application to learning"*,
`arXiv:2411.15889v1`:

* Global existence and almost-everywhere uniqueness on `[0, T] ∩ Ω₂` of the optimal follower
  response control in the linear-regression squared-error setting
  (`J₀ = empiricalLoss linearHypothesis sqErrorLoss Z₁`) via strict Hilbert-space convexity on
  $L^2([0, T])$ (`existsUnique_followerBestResponse_linearSq`).
* A smooth two-dimensional empirical-risk counterexample
  (`errata_remark1_follower_nonunique_counterexample`) showing that without convexity of $J_0$,
  the interior follower state-adjoint-stationarity system admits multiple distinct interior
  admissible control trajectories satisfying all standing assumptions.

## Main declarations

* `Papers.«arxiv-2411.15889».existsUnique_followerBestResponse_linearSq`,
  `Papers.«arxiv-2411.15889».errata_remark1_follower_nonunique_counterexample`.

## Source correspondence

* Section 2 (`\label{S2}`): Remark 1 (`\label{R1}`) and follower best-response mapping
  (`\label{Eq2.13}`).
-/

public section
open Bornology Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
namespace Papers.arxiv_2411_15889
local notation "Euc[" p "]" => EuclideanSpace ℝ (Fin p)

section FollowerBestResponse

variable {p m₁ : ℕ}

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

/-- Global existence and almost-everywhere uniqueness on `Icc 0 T ∩ Ω₂` of the follower best
response in the linear-regression squared-error setting (`J₀ = empiricalLoss linearHypothesis
sqErrorLoss Z₁`), when `T > 0`, `α > 0`, `β > 0`, and `U` is compact, nonempty, and convex. -/
theorem existsUnique_followerBestResponse_linearSq (Z₁ : Fin m₁ → Euc[p] × ℝ)
    {T α β : ℝ} {U : Set Euc[p]} {Ω₁ Ω₂ : Set ℝ} (θ₀ : Euc[p]) {u₁ : ℝ → Euc[p]}
    (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β) (hU : IsCompact U) (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hu₁ : IntegrableOn u₁ (Icc 0 T) volume) :
    let J₀ := empiricalLoss linearHypothesis sqErrorLoss Z₁
    ∃ u₂ : ℝ → Euc[p], IsAdmissibleControl T U u₂ ∧
      (∀ v₂, IsAdmissibleControl T U v₂ →
        followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ u₂ ≤
          followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ v₂) ∧
      (∀ u₂', IsAdmissibleControl T U u₂' →
        (∀ v₂, IsAdmissibleControl T U v₂ →
          followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ u₂' ≤
            followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ v₂) →
        ∀ᵐ t ∂volume.restrict (Icc 0 T ∩ Ω₂), u₂' t = u₂ t) := by
  intro J₀
  let μ := volume.restrict (Icc 0 T)
  let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hJ₀ : ContDiff ℝ 2 J₀ := contDiff_empiricalLoss_linearSq Z₁
  have hL := lipschitzWith_gradient_empiricalLoss_linearSq Z₁
  set f₀ : ℝ → Euc[p] := Ω₁.indicator u₁
  have hf₀ : IntegrableOn f₀ (Icc 0 T) volume := hu₁.indicator hΩ₁
  have h0_cont := continuousOn_controlledTrajectory J₀ 0 T θ₀ 0
  set y_init : Lp Euc[p] 2 μ :=
    Real.sqrt α • continuousMapToLp2 hT.le (controlledTrajectoryCMap J₀ hT.le θ₀ f₀ 0)
  set S : Lp Euc[p] 2 μ →L[ℝ] Lp Euc[p] 2 μ :=
    Real.sqrt α •
      ((continuousMapToLp2 hT.le).comp (linearizedTrajectoryCLM J₀ hT.le hJ₀ hL h0_cont))
  have hcost_eq (v₂ : ℝ → Euc[p]) (hv₂ : IsAdmissibleControl T U v₂) :
      let hm : MemLp (Ω₂.indicator v₂) 2 μ :=
        (hv₂.memLp_top.mono_exponent le_top).indicator hΩ₂.nullMeasurableSet
      OptimalControl.reducedTrackingCost S y_init 0 β (hm.toLp (Ω₂.indicator v₂)) =
        followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ v₂ := by
    intro hm
    set w : Lp Euc[p] 2 μ := hm.toLp (Ω₂.indicator v₂)
    have hsup : EqOn (fun t ↦ controlledTrajectory J₀ 0 T θ₀ (f₀ + ↑(0 : Lp Euc[p] 2 μ)) t +
        linearizedTrajectory J₀ 0 T (controlledTrajectory J₀ 0 T θ₀ 0) w t)
        (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ v₂)) (Icc 0 T) := by
      rcases isControlledTrajectoryOn_controlledTrajectory θ₀ hT.le hL
        (hf₀.add (integrableOn_lp_two (0 : Lp Euc[p] 2 μ))) with ⟨hac_b, _, hdb⟩
      rcases (isLinearizedTrajectoryOn_iff _ _ _ _ _ _).mp
        (isLinearizedTrajectoryOn_linearizedTrajectory hT.le
          ((continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn h0_cont)
          (integrableOn_lp_two w)) with ⟨hac_z, _, hdz⟩
      refine eqOn_controlledTrajectory_of_isControlledTrajectoryOn hT.le hL
        (hf₀.add (hv₂.integrableOn.indicator hΩ₂)) ⟨hac_b.add hac_z, by simp, ?_⟩
      filter_upwards [hdb, hdz, Lp.coeFn_zero Euc[p] 2 μ, hm.coeFn_toLp] with t hbt hzt h0t hwt
      refine (hbt.add hzt).congr_deriv ?_
      change -gradient J₀ (controlledTrajectory J₀ 0 T θ₀ (f₀ + ↑(0 : Lp Euc[p] 2 μ)) t) +
          (f₀ t + (0 : Lp Euc[p] 2 μ) t) +
          (-(fderiv ℝ (gradient J₀) (controlledTrajectory J₀ 0 T θ₀ 0 t))
            (linearizedTrajectory J₀ 0 T (controlledTrajectory J₀ 0 T θ₀ 0) w t) + w t) =
        -gradient J₀ (controlledTrajectory J₀ 0 T θ₀ (f₀ + ↑(0 : Lp Euc[p] 2 μ)) t +
            linearizedTrajectory J₀ 0 T (controlledTrajectory J₀ 0 T θ₀ 0) w t) +
          splitControl Ω₁ Ω₂ u₁ v₂ t
      rw [h0t, Pi.zero_apply, add_zero, hwt]
      simp only [J₀, gradient_empiricalLoss_linearSq, fderiv_gradient_empiricalLoss_linearSq,
        splitControl_apply, f₀, map_add]; abel
    have hy_ae : ((y_init + S w : Lp Euc[p] 2 μ) : ℝ → Euc[p]) =ᵐ[μ]
        fun t ↦ Real.sqrt α • controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ v₂) t := by
      have hSw : S w =
        Real.sqrt α • continuousMapToLp2 hT.le
          (linearizedTrajectoryCLM J₀ hT.le hJ₀ hL h0_cont w) := rfl
      rw [hSw]
      filter_upwards [Lp.coeFn_add y_init
          (Real.sqrt α • continuousMapToLp2 hT.le
            (linearizedTrajectoryCLM J₀ hT.le hJ₀ hL h0_cont w)),
        Lp.coeFn_smul (Real.sqrt α)
          (continuousMapToLp2 hT.le (controlledTrajectoryCMap J₀ hT.le θ₀ f₀ 0)),
        Lp.coeFn_smul (Real.sqrt α)
          (continuousMapToLp2 hT.le (linearizedTrajectoryCLM J₀ hT.le hJ₀ hL h0_cont w)),
        continuousMapToLp2_coeFn hT.le (controlledTrajectoryCMap J₀ hT.le θ₀ f₀ 0),
        continuousMapToLp2_coeFn hT.le (linearizedTrajectoryCLM J₀ hT.le hJ₀ hL h0_cont w),
        ae_restrict_mem measurableSet_Icc] with t hadd hs1 hs2 hc1 hc2 ht
      dsimp only [y_init] at hadd ⊢
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hc1, hc2,
        IccExtend_of_mem hT.le _ ht, IccExtend_of_mem hT.le _ ht,
        controlledTrajectoryCMap_apply, linearizedTrajectoryCLM_apply, ← smul_add, ← hsup ht]
    have hi_s : IntervalIntegrable (fun t ↦ (α / 2) *
        ‖controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ v₂) t‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (((continuousOn_controlledTrajectory J₀ 0 T θ₀ _).norm.pow 2).const_smul
          (α / 2)).integrableOn_Icc
    have hi_c : IntervalIntegrable (fun t ↦ (β / 2) * ‖Ω₂.indicator v₂ t‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        ((hm.integrable_norm_pow two_ne_zero).const_mul (β / 2))
    rw [OptimalControl.reducedTrackingCost_apply, sub_zero, followerReducedCost_apply,
      intervalIntegral.integral_add hi_s hi_c, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    congr 1
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul,
        intervalIntegral_eq_integral_restrict_Icc hT.le, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hy_ae] with t ht
      rw [ht, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α),
        mul_pow, Real.sq_sqrt hα.le]; ring
    · congr 1
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        intervalIntegral_eq_integral_restrict_Icc hT.le]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with t ht; rw [ht, real_inner_self_eq_norm_sq]
  set U_ad : Set (Lp Euc[p] 2 μ) :=
    {w | (∀ᵐ t ∂μ, t ∈ Ω₂ → w t ∈ U) ∧ (∀ᵐ t ∂μ, t ∉ Ω₂ → w t = 0)}
  obtain ⟨u₀, hu₀⟩ := hU_ne
  have hU_ad_ne : U_ad.Nonempty := by
    have hm0 : MemLp (Ω₂.indicator (fun _ ↦ u₀)) 2 μ :=
      (memLp_const u₀).indicator hΩ₂.nullMeasurableSet
    refine ⟨hm0.toLp _, ?_, ?_⟩
    · filter_upwards [hm0.coeFn_toLp] with t ht htΩ; rw [ht, indicator_of_mem htΩ]; exact hu₀
    · filter_upwards [hm0.coeFn_toLp] with t ht htΩ; rw [ht, indicator_of_notMem htΩ]
  have hU_ad_conv : Convex ℝ U_ad := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂,
        hw₁.1, hw₂.1] with t hadd hsa hsb h1 h2 htΩ
      rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply]
      exact hU_conv (h1 htΩ) (h2 htΩ) ha hb hab
    · filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂,
        hw₁.2, hw₂.2] with t hadd hsa hsb h1 h2 htΩ
      rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, h1 htΩ, h2 htΩ,
        smul_zero, smul_zero, add_zero]
  have hU_ad_closed : IsClosed U_ad := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq w hseq hlim
    obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hall1 : ∀ᵐ t ∂μ, ∀ n, t ∈ Ω₂ → seq (φ n) t ∈ U := ae_all_iff.mpr fun n ↦ (hseq (φ n)).1
    have hall2 : ∀ᵐ t ∂μ, ∀ n, t ∉ Ω₂ → seq (φ n) t = 0 := ae_all_iff.mpr fun n ↦ (hseq (φ n)).2
    refine ⟨?_, ?_⟩
    · filter_upwards [hφ_ae, hall1] with t ht_lim ht_m htΩ
      exact hU.isClosed.mem_of_tendsto ht_lim (Eventually.of_forall fun n ↦ ht_m n htΩ)
    · filter_upwards [hφ_ae, hall2] with t ht_lim ht_z htΩ
      exact tendsto_nhds_unique ht_lim
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (ht_z n htΩ).symm))
  obtain ⟨w_star, ⟨hw_mem, hw_opt⟩, hw_uniq⟩ :=
    OptimalControl.existsUnique_isReducedOptimalControl S y_init 0 hβ hU_ad_ne hU_ad_closed
      hU_ad_conv
  classical
  set u₂ : ℝ → Euc[p] := fun t ↦ if t ∈ Ω₂ ∧ (w_star : ℝ → Euc[p]) t ∈ U then w_star t else u₀
  have hu₂_ae_eq : Ω₂.indicator (w_star : ℝ → Euc[p]) + Ω₂ᶜ.indicator (fun _ ↦ u₀) =ᵐ[μ] u₂ := by
    filter_upwards [hw_mem.1] with t ht1
    by_cases htΩ : t ∈ Ω₂ <;> simp [u₂, htΩ, ht1]
  have hu₂_adm : IsAdmissibleControl T U u₂ :=
    isAdmissibleControl_of_isCompact hU
      ((((Lp.aestronglyMeasurable w_star).indicator hΩ₂).add
        (aestronglyMeasurable_const.indicator hΩ₂.compl)).congr hu₂_ae_eq)
      (Eventually.of_forall fun t ↦ by dsimp only [u₂]; split_ifs with h; exacts [h.2, hu₀])
  have hind_u₂ : ((hu₂_adm.memLp_top.mono_exponent le_top).indicator
      hΩ₂.nullMeasurableSet).toLp (Ω₂.indicator u₂) = w_star := by
    refine ((MemLp.toLp_eq_toLp_iff _ (Lp.memLp w_star)).mpr ?_).trans
      (Lp.toLp_coeFn w_star (Lp.memLp w_star))
    filter_upwards [hw_mem.1, hw_mem.2] with t ht1 ht2
    by_cases htΩ : t ∈ Ω₂
    · simp [u₂, htΩ, ht1 htΩ]
    · simp [htΩ, ht2 htΩ]
  have h_adm_in_Uad (v₂ : ℝ → Euc[p]) (hv₂ : IsAdmissibleControl T U v₂) :
      ((hv₂.memLp_top.mono_exponent le_top).indicator hΩ₂.nullMeasurableSet).toLp
        (Ω₂.indicator v₂) ∈ U_ad := by
    set hm := (hv₂.memLp_top.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).indicator
      hΩ₂.nullMeasurableSet
    refine ⟨?_, ?_⟩
    · filter_upwards [hm.coeFn_toLp, hv₂.ae_mem] with t ht htv htΩ
      rw [ht, indicator_of_mem htΩ]; exact htv
    · filter_upwards [hm.coeFn_toLp] with t ht htΩ; rw [ht, indicator_of_notMem htΩ]
  refine ⟨u₂, hu₂_adm, fun v₂ hv₂ ↦ ?_, fun u₂' hu₂' hopt' ↦ ?_⟩
  · rw [← hcost_eq u₂ hu₂_adm, ← hcost_eq v₂ hv₂, hind_u₂]
    exact hw_opt _ (h_adm_in_Uad v₂ hv₂)
  · set hm' := (hu₂'.memLp_top.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).indicator
      hΩ₂.nullMeasurableSet
    have hw'_eq : hm'.toLp (Ω₂.indicator u₂') = w_star := by
      refine hw_uniq (hm'.toLp (Ω₂.indicator u₂')) ⟨h_adm_in_Uad u₂' hu₂', ?_⟩
      intro w hw
      set v_w : ℝ → Euc[p] := fun t ↦ if t ∈ Ω₂ ∧ (w : ℝ → Euc[p]) t ∈ U then w t else u₀
      have hv_w_ae : Ω₂.indicator (w : ℝ → Euc[p]) + Ω₂ᶜ.indicator (fun _ ↦ u₀) =ᵐ[μ] v_w := by
        filter_upwards [hw.1] with t ht1; by_cases htΩ : t ∈ Ω₂ <;> simp [v_w, htΩ, ht1]
      have hv_w_adm : IsAdmissibleControl T U v_w :=
        isAdmissibleControl_of_isCompact hU
          ((((Lp.aestronglyMeasurable w).indicator hΩ₂).add
            (aestronglyMeasurable_const.indicator hΩ₂.compl)).congr hv_w_ae)
          (Eventually.of_forall fun t ↦ by dsimp only [v_w]; split_ifs with h; exacts [h.2, hu₀])
      have hind_vw : ((hv_w_adm.memLp_top.mono_exponent le_top).indicator
          hΩ₂.nullMeasurableSet).toLp (Ω₂.indicator v_w) = w := by
        refine ((MemLp.toLp_eq_toLp_iff _ (Lp.memLp w)).mpr ?_).trans
          (Lp.toLp_coeFn w (Lp.memLp w))
        filter_upwards [hw.1, hw.2] with t ht1 ht2
        by_cases htΩ : t ∈ Ω₂ <;> simp [v_w, htΩ, ht1, ht2]
      have hle := hopt' v_w hv_w_adm
      rwa [← hcost_eq u₂' hu₂', ← hcost_eq v_w hv_w_adm, hind_vw] at hle
    have hae_ind : Ω₂.indicator u₂' =ᵐ[μ] Ω₂.indicator u₂ := by
      have hm := (hu₂_adm.memLp_top.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).indicator
        hΩ₂.nullMeasurableSet
      exact (MemLp.toLp_eq_toLp_iff hm' hm).mp (hw'_eq.trans hind_u₂.symm)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_ind,
      ae_restrict_mem (measurableSet_Icc.inter hΩ₂)] with t ht hmem
    simpa [indicator_of_mem hmem.2] using ht

private lemma acOn_of_hasDerivAt_Icc {d : ℕ} {f f' : ℝ → Euc[d]} {a b : ℝ} (hab : a ≤ b)
    (hf' : ContinuousOn f' (Icc a b)) (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  have hlip := (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (C := ⟨max M 0, le_max_right _ _⟩) (fun t ht ↦ (hd t ht).hasDerivWithinAt)
    (fun t ht ↦ NNReal.coe_le_coe.mp ((hM t ht).trans (le_max_left M 0)))
  exact (uIcc_of_le hab ▸ hlip).absolutelyContinuousOnInterval

private noncomputable def r1Bump0 : ContDiffBump (2 * Real.sqrt 2 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def r1Bump1 : ContDiffBump (0 : ℝ) :=
  ⟨21 / 20, 22 / 20, by norm_num, by norm_num⟩

private noncomputable def r1Bump2 : ContDiffBump (0 : ℝ) :=
  ⟨21 / 20, 2, by norm_num, by norm_num⟩

private noncomputable def r1Clamp (s : ℝ) : ℝ := r1Bump1 s * s

private lemma abs_r1Clamp_le (s : ℝ) : |r1Clamp s| ≤ 11 / 10 := by
  dsimp only [r1Clamp]
  by_cases hs : |s| ≤ 11 / 10
  · rw [abs_mul, abs_of_nonneg r1Bump1.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg s) r1Bump1.le_one).trans hs
  · push Not at hs
    have h0 : r1Bump1 s = 0 := r1Bump1.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; change (22 / 20 : ℝ) ≤ |s|; linarith)
    rw [h0, zero_mul, abs_zero]; norm_num

private noncomputable def r1Q (s : ℝ) : ℝ := 3 - 2 * (r1Clamp s) ^ 2

private lemma r1Q_pos (s : ℝ) : 29 / 50 ≤ r1Q s := by
  have hsq : (r1Clamp s) ^ 2 ≤ (11 / 10) ^ 2 :=
    sq_le_sq.mpr ((abs_r1Clamp_le s).trans_eq (abs_of_pos (by norm_num)).symm)
  dsimp only [r1Q]; linarith

private noncomputable def r1Psi (s : ℝ) : ℝ :=
  2 * (1 - (r1Clamp s) ^ 2) * (2 * (r1Clamp s) ^ 2 + 1) *
    (1 + (r1Clamp s) ^ 2 * Real.sqrt (r1Q s))⁻¹

private lemma contDiff_r1Psi (n : ℕ∞) : ContDiff ℝ n r1Psi := by
  have hcl : ContDiff ℝ n r1Clamp := (r1Bump1.contDiff (n := n)).mul contDiff_id
  have hq : ContDiff ℝ n r1Q := contDiff_const.sub (contDiff_const.mul (hcl.pow 2))
  have hsq : ContDiff ℝ n (fun s ↦ Real.sqrt (r1Q s)) :=
    hq.sqrt fun s ↦ by linarith [r1Q_pos s]
  refine ((contDiff_const.mul (contDiff_const.sub (hcl.pow 2))).mul
    ((contDiff_const.mul (hcl.pow 2)).add contDiff_const)).mul ?_
  exact (contDiff_const.add ((hcl.pow 2).mul hsq)).inv fun s ↦ by
    have : 0 ≤ (r1Clamp s) ^ 2 * Real.sqrt (r1Q s) := by positivity
    linarith

private noncomputable def r1Raw (x : Euc[2]) : ℝ :=
  r1Bump0 (x 0) * r1Bump2 (x 1) *
    (-Real.sqrt 2 * (x 0 - 2 * Real.sqrt 2) * (1 - (r1Clamp (x 1)) ^ 2) +
      (1 / 6) * r1Q (x 1) * Real.sqrt (r1Q (x 1)) +
      (1 / 2) * (x 0 - 2 * Real.sqrt 2) ^ 2 * r1Psi (x 1))

private lemma contDiff_r1Raw (n : ℕ∞) : ContDiff ℝ n r1Raw := by
  have hp0 : ContDiff ℝ n (fun x : Euc[2] ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ n (fun x : Euc[2] ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hcl : ContDiff ℝ n (fun x : Euc[2] ↦ r1Clamp (x 1)) :=
    ((r1Bump1.contDiff (n := n)).mul contDiff_id).comp hp1
  have hq : ContDiff ℝ n (fun x : Euc[2] ↦ r1Q (x 1)) :=
    contDiff_const.sub (contDiff_const.mul (hcl.pow 2))
  exact (((r1Bump0.contDiff (n := n)).comp hp0).mul ((r1Bump2.contDiff (n := n)).comp hp1)).mul
    ((((contDiff_const.mul (hp0.sub contDiff_const)).mul
      (contDiff_const.sub (hcl.pow 2))).add
      ((contDiff_const.mul hq).mul (hq.sqrt fun x ↦ by linarith [r1Q_pos (x 1)]))).add
      ((contDiff_const.mul ((hp0.sub contDiff_const).pow 2)).mul ((contDiff_r1Psi n).comp hp1)))

private lemma r1Raw_zero_of_eight_lt_norm {z : Euc[2]} (hz : 8 < ‖z‖) : r1Raw z = 0 := by
  dsimp only [r1Raw]
  have hnorm_sq : 64 < (z 0) ^ 2 + (z 1) ^ 2 := by
    have h1 : (64 : ℝ) < ‖z‖ ^ 2 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num]
      exact sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num), abs_of_nonneg (norm_nonneg _)]; exact hz)
    rwa [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← sq, ← sq] at h1
  by_cases hz1 : 2 ≤ |z 1|
  · rw [r1Bump2.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hz1)]; ring
  · push Not at hz1
    have hz1_sq : (z 1) ^ 2 < 4 := by
      have := sq_lt_sq.mpr (hz1.trans_eq (abs_of_pos zero_lt_two).symm); linarith
    have hz0_abs : 5 < |z 0| := by
      by_contra hle; push Not at hle
      have := sq_le_sq.mpr (hle.trans_eq (abs_of_pos (by norm_num)).symm); nlinarith
    have hrt2 : 2 * Real.sqrt 2 < 3 := by
      have : Real.sqrt 2 < 3 / 2 := by
        rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
          rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      linarith
    have hb0 : r1Bump0 (z 0) = 0 := r1Bump0.zero_of_le_dist (by
      rw [Real.dist_eq]; change 2 ≤ |z 0 - 2 * Real.sqrt 2|
      have htri := abs_sub_abs_le_abs_sub (z 0) (2 * Real.sqrt 2)
      have habs2 : |2 * Real.sqrt 2| = 2 * Real.sqrt 2 :=
        abs_of_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two))
      linarith)
    rw [hb0]; ring

/-- Smooth two-dimensional empirical-risk counterexample showing that the follower interior
Euler–Lagrange system can admit multiple distinct solutions without convexity of `J₀`: there exist
a `C²` empirical loss `J₀ = empiricalLoss h_hyp sqErrorLoss Z₁` on `Euc[2]` with globally Lipschitz
gradient, compact nonempty convex `U = Metric.closedBall 0 3`, initial state `θ₀`, and two smooth
interior controls `u₂⁺` and `u₂⁻` (`u₂⁺ t ≠ u₂⁻ t` on `[0, 1/2)`, hence distinct almost everywhere
on `[0, 1]`) that both satisfy the full follower state-adjoint-stationarity system on `[0, 1]` for
`u₁ = 0`. -/
theorem errata_remark1_follower_nonunique_counterexample :
    ∃ (h_hyp : Euc[2] → Unit → ℝ) (Z₁ : Fin 1 → Unit × ℝ) (θ₀ : Euc[2])
      (u₂_pos u₂_neg : ℝ → Euc[2]),
      let J₀ : Euc[2] → ℝ := empiricalLoss h_hyp sqErrorLoss Z₁
      let U : Set Euc[2] := Metric.closedBall 0 3
      let θ_pos := controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u₂_pos)
      let θ_neg := controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u₂_neg)
      let p₂_pos := followerAdjoint J₀ 1 0 1 θ_pos
      let p₂_neg := followerAdjoint J₀ 1 0 1 θ_neg
      ContDiff ℝ 2 J₀ ∧ (∃ L : ℝ≥0, LipschitzWith L (gradient J₀)) ∧
        IsCompact U ∧ U.Nonempty ∧ (∀ x : Euc[2], Convex ℝ (velocitySet J₀ U x)) ∧
        IsAdmissibleControl 1 U u₂_pos ∧ IsAdmissibleControl 1 U u₂_neg ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (u₂_pos t) (1 / 2) ⊆ U ∧
          Metric.ball (u₂_neg t) (1 / 2) ⊆ U) ∧
        (∀ t ∈ Ico (0 : ℝ) (1 / 2), u₂_pos t ≠ u₂_neg t) ∧
        ¬ (u₂_pos =ᵐ[volume.restrict (Icc 0 1)] u₂_neg) ∧
        (IsControlledTrajectoryOn J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u₂_pos) θ_pos ∧
          IsFollowerAdjointOn J₀ 1 0 1 θ_pos p₂_pos ∧
          ∀ t ∈ Icc (0 : ℝ) 1, gradient
            (fun w ↦ followerHamiltonian J₀ 1 1 ∅ (Icc 0 1) 0 t (θ_pos t) (p₂_pos t) w)
            (u₂_pos t) = 0) ∧
        (IsControlledTrajectoryOn J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u₂_neg) θ_neg ∧
          IsFollowerAdjointOn J₀ 1 0 1 θ_neg p₂_neg ∧
          ∀ t ∈ Icc (0 : ℝ) 1, gradient
            (fun w ↦ followerHamiltonian J₀ 1 1 ∅ (Icc 0 1) 0 t (θ_neg t) (p₂_neg t) w)
            (u₂_neg t) = 0) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Euc[2]) 8).exists_bound_of_continuousOn
    (contDiff_r1Raw ⊤).continuous.continuousOn
  set C₀ : ℝ := max M₀ 0 + 2
  set r1Pot : Euc[2] → ℝ := fun x ↦ C₀ + r1Raw x
  have hr1Pot_ge1 (x : Euc[2]) : 1 ≤ r1Pot x := by
    dsimp only [r1Pot]
    by_cases hx : x ∈ Metric.closedBall (0 : Euc[2]) 8
    · have hb := abs_le.mp (Real.norm_eq_abs _ ▸ hM₀ x hx)
      dsimp only [C₀]; linarith [le_max_left M₀ 0]
    · have hx8 : 8 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [r1Raw_zero_of_eight_lt_norm hx8, add_zero]; dsimp only [C₀]; linarith [le_max_right M₀ 0]
  set h_hyp : Euc[2] → Unit → ℝ := fun x _ ↦ Real.sqrt (2 * r1Pot x)
  set Z₁ : Fin 1 → Unit × ℝ := fun _ ↦ ((), 0)
  set θ₀ : Euc[2] := WithLp.toLp 2 ![2 * Real.sqrt 2, 0]
  set u₂_pos : ℝ → Euc[2] := fun t ↦
    WithLp.toLp 2 ![-Real.sqrt 2 * (1 - t ^ 2), -(t * Real.sqrt (3 - 2 * t ^ 2) - 1)]
  set u₂_neg : ℝ → Euc[2] := fun t ↦
    WithLp.toLp 2 ![-Real.sqrt 2 * (1 - t ^ 2), t * Real.sqrt (3 - 2 * t ^ 2) - 1]
  refine ⟨h_hyp, Z₁, θ₀, u₂_pos, u₂_neg, ?_⟩
  set J₀ : Euc[2] → ℝ := empiricalLoss h_hyp sqErrorLoss Z₁
  set U : Set Euc[2] := Metric.closedBall 0 3
  set θ_pos := controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u₂_pos)
  set θ_neg := controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u₂_neg)
  set p₂_pos := followerAdjoint J₀ 1 0 1 θ_pos
  set p₂_neg := followerAdjoint J₀ 1 0 1 θ_neg
  have hJ₀_eq : J₀ = r1Pot := by
    ext x
    simp only [J₀, Z₁, h_hyp, empiricalLoss_apply, Fin.sum_univ_one, Nat.cast_one,
      sqErrorLoss_apply, sub_zero]
    rw [Real.sq_sqrt (by linarith [hr1Pot_ge1 x])]; ring
  have hJ₀_cd : ContDiff ℝ (⊤ : ℕ∞) J₀ := hJ₀_eq ▸ contDiff_const.add (contDiff_r1Raw ⊤)
  have hJ₀_cd2 : ContDiff ℝ 2 J₀ := hJ₀_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hJ₀_cd3 : ContDiff ℝ 3 J₀ := hJ₀_cd.of_le (by decide : (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hgrad_cd : ContDiff ℝ 2 (gradient J₀) := by
    have hgrad_eq : gradient J₀ = (toDual ℝ Euc[2]).symm ∘ fderiv ℝ J₀ :=
      funext fun x ↦ by simp [← toDual_gradient]
    rw [hgrad_eq]
    exact (toDual ℝ Euc[2]).symm.contDiff.comp
      (hJ₀_cd3.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3))
  have hL_ex : ∃ L : ℝ≥0, LipschitzWith L (gradient J₀) := by
    have hH_cont : Continuous (fun x ↦ ‖fderiv ℝ (gradient J₀) x‖₊) :=
      (hgrad_cd.continuous_fderiv two_ne_zero).nnNorm
    obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall (0 : Euc[2]) 8).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hH_cont.continuousOn
    refine ⟨max (‖fderiv ℝ (gradient J₀) x_max‖₊) 1,
      lipschitzWith_of_nnNorm_fderiv_le (hgrad_cd.differentiable two_ne_zero) fun x ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : Euc[2]) 8
    · exact (hx_max hx).trans (le_max_left _ _)
    · have hout : IsOpen {z : Euc[2] | 8 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hx_gt : 8 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hconst : EqOn J₀ (fun _ ↦ C₀) {z : Euc[2] | 8 < ‖z‖} := fun z hz ↦ by
        rw [hJ₀_eq]; dsimp only [r1Pot]; rw [r1Raw_zero_of_eight_lt_norm hz, add_zero]
      have hgrad_zero_nhds : gradient J₀ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hout.mem_nhds hx_gt] with z hz
        have hnhds : J₀ =ᶠ[𝓝 z] fun _ ↦ C₀ :=
          Filter.eventuallyEq_of_mem (hout.mem_nhds hz) hconst
        simpa using ((hasGradientAt_const z C₀).congr_of_eventuallyEq hnhds).gradient
      rw [(hgrad_zero_nhds.fderiv_eq).trans (by simp : fderiv ℝ (0 : Euc[2] → Euc[2]) x = 0),
        nnNorm_zero]; exact zero_le
  obtain ⟨L, hL⟩ := hL_ex
  set π₀ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  set π₁ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  set U_box : Set Euc[2] := {x | |x 0 - 2 * Real.sqrt 2| < 1 ∧ |x 1| < 21 / 20}
  have hU_box_open : IsOpen U_box :=
    (isOpen_lt (continuous_abs.comp (π₀.continuous.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp π₁.continuous) continuous_const)
  set f_loc : Euc[2] → ℝ := fun x ↦
    C₀ - Real.sqrt 2 * (x 0 - 2 * Real.sqrt 2) * (1 - (x 1) ^ 2) +
      (1 / 6) * (3 - 2 * (x 1) ^ 2) * Real.sqrt (3 - 2 * (x 1) ^ 2) +
      (1 / 2) * (x 0 - 2 * Real.sqrt 2) ^ 2 * r1Psi (x 1)
  have hJ₀_eq_floc : EqOn J₀ f_loc U_box := by
    intro x ⟨hx0, hx1⟩; rw [hJ₀_eq]; dsimp only [r1Pot, r1Raw, f_loc, r1Q, r1Clamp]
    have hb0 : r1Bump0 (x 0) = 1 := r1Bump0.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact hx0.le)
    have hb1 : r1Bump1 (x 1) = 1 := r1Bump1.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx1.le)
    have hb2 : r1Bump2 (x 1) = 1 := r1Bump2.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx1.le)
    rw [hb0, hb1, hb2, one_mul, one_mul, one_mul]; ring
  set G_loc : Euc[2] → Euc[2] := fun x ↦ WithLp.toLp 2
    ![-Real.sqrt 2 * (1 - (x 1) ^ 2) + (x 0 - 2 * Real.sqrt 2) * r1Psi (x 1),
      2 * Real.sqrt 2 * (x 0 - 2 * Real.sqrt 2) * x 1 -
        x 1 * Real.sqrt (3 - 2 * (x 1) ^ 2) +
        (1 / 2) * (x 0 - 2 * Real.sqrt 2) ^ 2 * deriv r1Psi (x 1)]
  have hgrad_eq_Gloc : EqOn (gradient J₀) G_loc U_box := by
    intro x hx
    have hq_pos : 0 < 3 - 2 * (x 1) ^ 2 := by
      have : (x 1) ^ 2 < (21 / 20) ^ 2 :=
        sq_lt_sq.mpr (hx.2.trans_eq (abs_of_pos (by norm_num)).symm)
      linarith
    have hd_x0 : HasFDerivAt (fun y : Euc[2] ↦ y 0 - 2 * Real.sqrt 2) π₀ x :=
      π₀.hasFDerivAt.sub_const _
    have hd_1s : HasFDerivAt (fun y : Euc[2] ↦ 1 - (y 1) ^ 2) ((-2 * x 1) • π₁) x := by
      have h1 := ((hasDerivAt_pow 2 (x 1)).const_sub 1).comp_hasFDerivAt x π₁.hasFDerivAt
      exact h1.congr_fderiv (by ext v; simp)
    have hd_q : HasDerivAt (fun s : ℝ ↦ 3 - 2 * s ^ 2) (-4 * x 1) (x 1) :=
      (((hasDerivAt_pow 2 (x 1)).const_mul 2).const_sub 3).congr_deriv (by ring)
    have hd_k1d : HasDerivAt (fun s : ℝ ↦ (1 / 6) * (3 - 2 * s ^ 2) * Real.sqrt (3 - 2 * s ^ 2))
        (-x 1 * Real.sqrt (3 - 2 * (x 1) ^ 2)) (x 1) := by
      refine (((hd_q.const_mul (1 / 6)).mul (hd_q.sqrt hq_pos.ne'))).congr_deriv ?_
      have hsq_ne : Real.sqrt (3 - 2 * (x 1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      have hsq_id : (Real.sqrt (3 - 2 * (x 1) ^ 2)) ^ 2 = 3 - 2 * (x 1) ^ 2 :=
        Real.sq_sqrt hq_pos.le
      apply mul_right_cancel₀ hsq_ne
      calc ((1 / 6) * (-4 * x 1) * Real.sqrt (3 - 2 * (x 1) ^ 2) +
            (1 / 6) * (3 - 2 * (x 1) ^ 2) * (-4 * x 1 / (2 * Real.sqrt (3 - 2 * (x 1) ^ 2)))) *
              Real.sqrt (3 - 2 * (x 1) ^ 2)
        _ = (1 / 6) * (-4 * x 1) * (Real.sqrt (3 - 2 * (x 1) ^ 2)) ^ 2 +
              (1 / 6) * (3 - 2 * (x 1) ^ 2) *
                ((-2 * x 1 / Real.sqrt (3 - 2 * (x 1) ^ 2)) *
                  Real.sqrt (3 - 2 * (x 1) ^ 2)) := by ring
        _ = -x 1 * (Real.sqrt (3 - 2 * (x 1) ^ 2)) ^ 2 := by
            rw [div_mul_cancel₀ _ hsq_ne, hsq_id]; ring
        _ = (-x 1 * Real.sqrt (3 - 2 * (x 1) ^ 2)) * Real.sqrt (3 - 2 * (x 1) ^ 2) := by ring
    have hd_psi : HasDerivAt r1Psi (deriv r1Psi (x 1)) (x 1) :=
      ((contDiff_r1Psi 1).differentiable one_ne_zero (x 1)).hasDerivAt
    have hd_floc : HasFDerivAt f_loc (toDual ℝ Euc[2] (G_loc x)) x := by
      refine ((((hasFDerivAt_const C₀ x).sub
        ((hd_x0.const_mul (Real.sqrt 2)).mul hd_1s)).add
        (hd_k1d.comp_hasFDerivAt x π₁.hasFDerivAt)).add
        (((hd_x0.pow 2).const_mul (1 / 2 : ℝ)).mul
          (hd_psi.comp_hasFDerivAt x π₁.hasFDerivAt))).congr_fderiv ?_
      ext v
      simp only [add_apply, sub_apply, zero_apply, smul_apply, Function.comp_apply, π₀, π₁,
        PiLp.proj_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, toDual_apply_apply, G_loc,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hnhds : J₀ =ᶠ[𝓝 x] f_loc :=
      Filter.eventuallyEq_of_mem (hU_box_open.mem_nhds hx) hJ₀_eq_floc
    exact ((hasGradientAt_iff_hasFDerivAt.mpr hd_floc).congr_of_eventuallyEq hnhds).gradient
  have hcurve_eval (s : ℝ) (hs : |s| ≤ 1) :
      let x : Euc[2] := WithLp.toLp 2 ![2 * Real.sqrt 2, s]
      gradient J₀ x = WithLp.toLp 2 ![-Real.sqrt 2 * (1 - s ^ 2), -s * Real.sqrt (3 - 2 * s ^ 2)] ∧
      ∀ p : Euc[2], ((fderiv ℝ (gradient J₀) x).adjoint p) 0 =
          r1Psi s * p 0 + 2 * Real.sqrt 2 * s * p 1 ∧
        ((fderiv ℝ (gradient J₀) x).adjoint p) 1 =
          2 * Real.sqrt 2 * s * p 0 + ((4 * s ^ 2 - 3) / Real.sqrt (3 - 2 * s ^ 2)) * p 1 := by
    intro x
    have hx_box : x ∈ U_box := by
      refine ⟨by simp [x], ?_⟩
      simp only [x, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    have hq_pos : 0 < 3 - 2 * s ^ 2 := by
      have := sq_le_sq.mpr (hs.trans_eq (abs_of_pos zero_lt_one).symm); linarith
    have hg_val : gradient J₀ x =
        WithLp.toLp 2 ![-Real.sqrt 2 * (1 - s ^ 2), -s * Real.sqrt (3 - 2 * s ^ 2)] := by
      rw [hgrad_eq_Gloc hx_box]; ext i; fin_cases i <;> simp [G_loc, x]
    refine ⟨hg_val, fun p ↦ ?_⟩
    set e₀ : Euc[2] := EuclideanSpace.single 0 1
    set e₁ : Euc[2] := EuclideanSpace.single 1 1
    have hG_decomp : G_loc = fun y ↦
        (-Real.sqrt 2 * (1 - (y 1) ^ 2) + (y 0 - 2 * Real.sqrt 2) * r1Psi (y 1)) • e₀ +
        (2 * Real.sqrt 2 * (y 0 - 2 * Real.sqrt 2) * y 1 -
          y 1 * Real.sqrt (3 - 2 * (y 1) ^ 2) +
          (1 / 2) * (y 0 - 2 * Real.sqrt 2) ^ 2 * deriv r1Psi (y 1)) • e₁ := by
      ext y i; fin_cases i <;> simp [G_loc, e₀, e₁]
    set m₀₀ := r1Psi s
    set m₀₁ := 2 * Real.sqrt 2 * s
    set m₁₁ := (4 * s ^ 2 - 3) / Real.sqrt (3 - 2 * s ^ 2)
    set L₀ : Euc[2] →L[ℝ] ℝ := m₀₀ • π₀ + m₀₁ • π₁
    set L₁ : Euc[2] →L[ℝ] ℝ := m₀₁ • π₀ + m₁₁ • π₁
    have hd_x0 : HasFDerivAt (fun y : Euc[2] ↦ y 0 - 2 * Real.sqrt 2) π₀ x :=
      π₀.hasFDerivAt.sub_const _
    have hd_G0 : HasFDerivAt
        (fun y : Euc[2] ↦ -Real.sqrt 2 * (1 - (y 1) ^ 2) + (y 0 - 2 * Real.sqrt 2) * r1Psi (y 1))
        L₀ x := by
      have hd1 : HasDerivAt (fun r : ℝ ↦ -Real.sqrt 2 * (1 - r ^ 2)) m₀₁ s :=
        (((hasDerivAt_pow 2 s).const_sub 1).const_mul (-Real.sqrt 2)).congr_deriv
          (by dsimp only [m₀₁]; ring)
      have hd2 : HasFDerivAt (fun y : Euc[2] ↦ r1Psi (y 1)) (deriv r1Psi s • π₁) x := by
        have hx1 : π₁ x = s := by simp [π₁, x]
        have h1 := (((contDiff_r1Psi 1).differentiable one_ne_zero (π₁ x)).hasDerivAt
          ).comp_hasFDerivAt x π₁.hasFDerivAt
        rwa [hx1] at h1
      refine ((hd1.comp_hasFDerivAt x π₁.hasFDerivAt).add (hd_x0.mul hd2)).congr_fderiv ?_
      ext v; simp [L₀, m₀₀, m₀₁, x, π₀, π₁]; ring
    have hd_G1 : HasFDerivAt
        (fun y : Euc[2] ↦ 2 * Real.sqrt 2 * (y 0 - 2 * Real.sqrt 2) * y 1 -
          y 1 * Real.sqrt (3 - 2 * (y 1) ^ 2) +
          (1 / 2) * (y 0 - 2 * Real.sqrt 2) ^ 2 * deriv r1Psi (y 1)) L₁ x := by
      have hd_sub : HasDerivAt (fun r : ℝ ↦ r * Real.sqrt (3 - 2 * r ^ 2)) (-m₁₁) s := by
        have hdq : HasDerivAt (fun r : ℝ ↦ 3 - 2 * r ^ 2) (-4 * s) s :=
          (((hasDerivAt_pow 2 s).const_mul 2).const_sub 3).congr_deriv (by ring)
        refine ((hasDerivAt_id s).mul (hdq.sqrt hq_pos.ne')).congr_deriv ?_
        have hsq_ne : Real.sqrt (3 - 2 * s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        have hsq_id : (Real.sqrt (3 - 2 * s ^ 2)) ^ 2 = 3 - 2 * s ^ 2 := Real.sq_sqrt hq_pos.le
        dsimp only [m₁₁, id_eq]
        apply mul_right_cancel₀ hsq_ne
        calc (1 * Real.sqrt (3 - 2 * s ^ 2) + s * (-4 * s / (2 * Real.sqrt (3 - 2 * s ^ 2)))) *
              Real.sqrt (3 - 2 * s ^ 2)
          _ = (Real.sqrt (3 - 2 * s ^ 2)) ^ 2 +
                s * ((-2 * s / Real.sqrt (3 - 2 * s ^ 2)) * Real.sqrt (3 - 2 * s ^ 2)) := by ring
          _ = 3 - 4 * s ^ 2 := by rw [div_mul_cancel₀ _ hsq_ne, hsq_id]; ring
          _ = -((4 * s ^ 2 - 3) / Real.sqrt (3 - 2 * s ^ 2)) * Real.sqrt (3 - 2 * s ^ 2) := by
              rw [neg_mul, div_mul_cancel₀ _ hsq_ne]; ring
      have hd_dpsi : DifferentiableAt ℝ (deriv r1Psi) s :=
        ((contDiff_succ_iff_deriv.mp (contDiff_r1Psi 2)).2.2.differentiable one_ne_zero) s
      have hd_dpsi_comp : HasFDerivAt (fun y : Euc[2] ↦ deriv r1Psi (y 1))
          (deriv (deriv r1Psi) s • π₁) x := by
        have hx1 : π₁ x = s := by simp [π₁, x]
        have h1 := (hd_dpsi.hasDerivAt).comp_hasFDerivAt x π₁.hasFDerivAt
        rw [← hx1] at h1
        exact (hx1 ▸ h1)
      refine ((((hd_x0.const_mul (2 * Real.sqrt 2)).mul π₁.hasFDerivAt).sub
        (hd_sub.comp_hasFDerivAt x π₁.hasFDerivAt)).add
        (((hd_x0.pow 2).const_mul (1 / 2 : ℝ)).mul hd_dpsi_comp)).congr_fderiv ?_
      ext v; simp [L₁, m₀₁, m₁₁, x, π₀, π₁]; ring
    have hd_G : HasFDerivAt G_loc (L₀.smulRight e₀ + L₁.smulRight e₁) x := by
      rw [hG_decomp]; exact (hd_G0.smul_const e₀).add (hd_G1.smul_const e₁)
    have hfderiv_eq : fderiv ℝ (gradient J₀) x = L₀.smulRight e₀ + L₁.smulRight e₁ :=
      (hd_G.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_box_open.mem_nhds hx_box) hgrad_eq_Gloc)).fderiv
    have hadj_eq : (fderiv ℝ (gradient J₀) x).adjoint p =
        (L₀.smulRight e₀ + L₁.smulRight e₁) p := by
      refine ext_inner_left ℝ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hfderiv_eq]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, L₀, L₁,
        e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      simp [π₀, π₁]; ring
    rw [hadj_eq]; simp [L₀, L₁, e₀, e₁, π₀, π₁, m₀₀, m₀₁, m₁₁]
  have hbranch (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      let u_br : ℝ → Euc[2] := fun t ↦
        WithLp.toLp 2 ![-Real.sqrt 2 * (1 - t ^ 2), -sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)]
      let θ_br : ℝ → Euc[2] := fun t ↦ WithLp.toLp 2 ![2 * Real.sqrt 2, sgn * t]
      let p_br : ℝ → Euc[2] := fun t ↦
        WithLp.toLp 2 ![Real.sqrt 2 * (1 - t ^ 2), sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)]
      IsAdmissibleControl 1 U u_br ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (u_br t) (1 / 2) ⊆ U) ∧
        EqOn θ_br (controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u_br)) (Icc 0 1) ∧
        EqOn p_br (followerAdjoint J₀ 1 0 1
          (controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u_br))) (Icc 0 1) := by
    intro u_br θ_br p_br
    have hsgn_abs : |sgn| = 1 := by
      have := congrArg Real.sqrt hsgn; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
    have hu_cont : ContinuousOn u_br (Icc 0 1) := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn
      · exact (continuous_const.mul ((continuous_id.mul
          ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).sqrt)).sub
          continuous_const)).continuousOn
    have hu_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖u_br t‖ ≤ 2 := by
      intro t ht
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_two, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp only [u_br, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hqt : 1 ≤ 3 - 2 * t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsq_t : Real.sqrt (3 - 2 * t ^ 2) ≤ 2 :=
        calc Real.sqrt (3 - 2 * t ^ 2)
          _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hprod_in : 0 ≤ t * Real.sqrt (3 - 2 * t ^ 2) ∧ t * Real.sqrt (3 - 2 * t ^ 2) ≤ 2 :=
        ⟨mul_nonneg ht.1 (Real.sqrt_nonneg _),
          by nlinarith [ht.1, ht.2, Real.sqrt_nonneg (3 - 2 * t ^ 2)]⟩
      have hsq2 : (-sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) ^ 2 ≤ 1 := by
        calc (-sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) ^ 2
          _ = sgn ^ 2 * (t * Real.sqrt (3 - 2 * t ^ 2) - 1) ^ 2 := by ring
          _ ≤ 1 := by rw [hsgn, one_mul]; nlinarith
      have hsq1 : (-Real.sqrt 2 * (1 - t ^ 2)) ^ 2 ≤ 2 := by
        have h01 : 0 ≤ 1 - t ^ 2 ∧ 1 - t ^ 2 ≤ 1 := ⟨by nlinarith [ht.1, ht.2], by nlinarith⟩
        calc (-Real.sqrt 2 * (1 - t ^ 2)) ^ 2
          _ = (Real.sqrt 2) ^ 2 * (1 - t ^ 2) ^ 2 := by ring
          _ ≤ 2 * 1 := by rw [Real.sq_sqrt zero_le_two]; nlinarith
          _ = 2 := by ring
      linarith [show (-Real.sqrt 2 * (1 - t ^ 2)) * (-Real.sqrt 2 * (1 - t ^ 2)) =
        (-Real.sqrt 2 * (1 - t ^ 2)) ^ 2 by ring,
        show (-sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) *
          (-sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) =
          (-sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) ^ 2 by ring]
    have hu_adm : IsAdmissibleControl 1 U u_br := by
      refine isAdmissibleControl_of_isCompact (isCompact_closedBall 0 3)
        (hu_cont.aestronglyMeasurable measurableSet_Icc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hu_norm t ht]
    have hu_ball : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (u_br t) (1 / 2) ⊆ U := by
      intro t ht z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz; rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖z‖ ≤ ‖u_br t‖ + ‖z - u_br t‖ := by simpa using norm_add_le (u_br t) (z - u_br t)
      linarith [hu_norm t ht]
    have hθ_lip : LipschitzWith (NNReal.mk (|sgn| + 1) (by positivity)) θ_br :=
      LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
        rw [dist_eq_norm, NNReal.coe_mk, Real.dist_eq, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
          ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [θ_br, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, mul_zero,
          zero_add]
        rw [show sgn * t₁ - sgn * t₂ = sgn * (t₁ - t₂) by ring, ← sq, mul_pow, hsgn, one_mul,
          mul_pow, sq_abs]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (by nlinarith [abs_nonneg sgn] : 1 ≤ (|sgn| + 1) ^ 2) (sq_nonneg (t₁ - t₂))
    have hθ_eq : EqOn θ_br
        (controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u_br)) (Icc 0 1) := by
      refine eqOn_controlledTrajectory_of_isControlledTrajectoryOn zero_le_one hL
        ((integrableOn_zero.indicator MeasurableSet.empty).add
          (hu_adm.integrableOn.indicator measurableSet_Icc))
        ⟨hθ_lip.lipschitzOnWith.absolutelyContinuousOnInterval,
          by ext i; fin_cases i <;> simp [θ_br, θ₀], ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hs_le : |sgn * t| ≤ 1 := by
        rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg ht.1]; exact ht.2
      have hce := (hcurve_eval (sgn * t) hs_le).1
      have hd_θ : HasDerivAt θ_br (WithLp.toLp 2 ![0, sgn]) t := by
        have hdecomp : θ_br = fun r ↦ (2 * Real.sqrt 2 : ℝ) • EuclideanSpace.single 0 1 +
            (sgn * r) • EuclideanSpace.single 1 1 := by ext r i; fin_cases i <;> simp [θ_br]
        rw [hdecomp]
        refine ((hasDerivAt_const t _).add
          (((hasDerivAt_id t).const_mul sgn).smul_const _)).congr_deriv ?_
        ext i; fin_cases i <;> simp
      refine hd_θ.congr_deriv ?_
      rw [hce, splitControl_apply, indicator_empty, zero_add, indicator_of_mem ht]
      ext i; fin_cases i
      · simp only [u_br, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, neg_mul, PiLp.add_apply,
          PiLp.neg_apply, neg_neg]
        rw [mul_pow, hsgn, one_mul]; ring
      · simp only [u_br, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          neg_mul, PiLp.add_apply, PiLp.neg_apply, neg_neg]
        rw [mul_pow, hsgn, one_mul]; ring
    set p_deriv : ℝ → Euc[2] := fun t ↦
      WithLp.toLp 2 ![-2 * Real.sqrt 2 * t, sgn * ((3 - 4 * t ^ 2) / Real.sqrt (3 - 2 * t ^ 2))]
    have hd_p_all : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p_br (p_deriv t) t := by
      intro t ht
      have hqt : 0 < 3 - 2 * t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsq_ne : Real.sqrt (3 - 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hqt).ne'
      have hdecomp : p_br = fun r ↦
          (Real.sqrt 2 * (1 - r ^ 2)) • EuclideanSpace.single 0 1 +
          (sgn * (r * Real.sqrt (3 - 2 * r ^ 2) - 1)) • EuclideanSpace.single 1 1 := by
        ext r i; fin_cases i <;> simp [p_br]
      have hd0 : HasDerivAt (fun r : ℝ ↦ Real.sqrt 2 * (1 - r ^ 2)) (-2 * Real.sqrt 2 * t) t :=
        (((hasDerivAt_pow 2 t).const_sub 1).const_mul (Real.sqrt 2)).congr_deriv (by ring)
      have hdq : HasDerivAt (fun r : ℝ ↦ 3 - 2 * r ^ 2) (-4 * t) t :=
        (((hasDerivAt_pow 2 t).const_mul 2).const_sub 3).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun r : ℝ ↦ sgn * (r * Real.sqrt (3 - 2 * r ^ 2) - 1))
          (sgn * ((3 - 4 * t ^ 2) / Real.sqrt (3 - 2 * t ^ 2))) t := by
        refine ((((hasDerivAt_id t).mul (hdq.sqrt hqt.ne')).sub_const 1).const_mul
          sgn).congr_deriv ?_
        have hsq_id : (Real.sqrt (3 - 2 * t ^ 2)) ^ 2 = 3 - 2 * t ^ 2 := Real.sq_sqrt hqt.le
        dsimp only [id_eq]
        apply mul_right_cancel₀ hsq_ne
        calc sgn * (1 * Real.sqrt (3 - 2 * t ^ 2) +
              t * (-4 * t / (2 * Real.sqrt (3 - 2 * t ^ 2)))) * Real.sqrt (3 - 2 * t ^ 2)
          _ = sgn * ((Real.sqrt (3 - 2 * t ^ 2)) ^ 2 +
                t * ((-2 * t / Real.sqrt (3 - 2 * t ^ 2)) * Real.sqrt (3 - 2 * t ^ 2))) := by ring
          _ = sgn * (3 - 4 * t ^ 2) := by rw [div_mul_cancel₀ _ hsq_ne, hsq_id]; ring
          _ = sgn * ((3 - 4 * t ^ 2) / Real.sqrt (3 - 2 * t ^ 2)) * Real.sqrt (3 - 2 * t ^ 2) := by
              rw [mul_assoc, div_mul_cancel₀ _ hsq_ne]
      rw [hdecomp]
      refine ((hd0.smul_const _).add (hd1.smul_const _)).congr_deriv ?_
      ext i; fin_cases i <;> simp [p_deriv]
    have hp_deriv_cont : ContinuousOn p_deriv (Icc 0 1) := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact (continuous_const.mul continuous_id).continuousOn
      · refine continuousOn_const.mul ((continuousOn_const.sub
          (continuousOn_const.mul (continuousOn_pow 2))).div
          ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).sqrt.continuousOn) ?_)
        intro t ht; exact (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])).ne'
    have hp_ac := acOn_of_hasDerivAt_Icc zero_le_one hp_deriv_cont hd_p_all
    have hp_eq : EqOn p_br (followerAdjoint J₀ 1 0 1
        (controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u_br))) (Icc 0 1) := by
      refine eqOn_followerAdjoint_of_isFollowerAdjointOn zero_le_one
        ((continuous_fderiv_gradient_of_contDiff_two hJ₀_cd2).comp_continuousOn
          (continuousOn_controlledTrajectory _ _ _ _ _))
        (continuousOn_controlledTrajectory _ _ _ _ _)
        ((isFollowerAdjointOn_iff _ _ _ _ _ _).mpr ⟨hp_ac, ?_, ?_⟩)
      · ext i; fin_cases i <;> simp [p_br]; norm_num
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hs_le : |sgn * t| ≤ 1 := by
          rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg ht.1]; exact ht.2
        have hqt : 0 < 3 - 2 * t ^ 2 := by nlinarith [ht.1, ht.2]
        have hsq_ne : Real.sqrt (3 - 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hqt).ne'
        refine (hd_p_all t ht).congr_deriv ?_
        rw [← hθ_eq ht]
        rcases (hcurve_eval (sgn * t) hs_le).2 (p_br t) with ⟨ha0, ha1⟩
        have hpsi_t : r1Psi (sgn * t) = 2 * (1 - t ^ 2) * (2 * t ^ 2 + 1) *
            (1 + t ^ 2 * Real.sqrt (3 - 2 * t ^ 2))⁻¹ := by
          have hb1 : r1Bump1 (sgn * t) = 1 := r1Bump1.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
            change |sgn * t| ≤ 21 / 20; linarith)
          dsimp only [r1Psi, r1Q, r1Clamp]; rw [hb1, one_mul, mul_pow, hsgn, one_mul]
        have hden_ne : 1 + t ^ 2 * Real.sqrt (3 - 2 * t ^ 2) ≠ 0 := by positivity
        ext i; fin_cases i
        · simp only [p_deriv, one_smul]
          change -2 * Real.sqrt 2 * t =
            ((fderiv ℝ (gradient J₀) (θ_br t)).adjoint (p_br t)) 0 - 2 * Real.sqrt 2
          rw [ha0, hpsi_t]
          simp only [p_br, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hmul_sgn : 2 * Real.sqrt 2 * (sgn * t) *
              (sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) =
              2 * Real.sqrt 2 * t * (t * Real.sqrt (3 - 2 * t ^ 2) - 1) := by
            calc _ = sgn ^ 2 * (2 * Real.sqrt 2 * t *
                (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) := by ring
              _ = _ := by rw [hsgn, one_mul]
          rw [hmul_sgn]
          have hsq_id : (Real.sqrt (3 - 2 * t ^ 2)) ^ 2 = 3 - 2 * t ^ 2 := Real.sq_sqrt hqt.le
          apply mul_right_cancel₀ hden_ne
          have hinv_cancel : 2 * (1 - t ^ 2) * (2 * t ^ 2 + 1) *
              (1 + t ^ 2 * Real.sqrt (3 - 2 * t ^ 2))⁻¹ * (Real.sqrt 2 * (1 - t ^ 2)) *
              (1 + t ^ 2 * Real.sqrt (3 - 2 * t ^ 2)) =
              2 * (1 - t ^ 2) * (2 * t ^ 2 + 1) * (Real.sqrt 2 * (1 - t ^ 2)) := by
            calc _ = 2 * (1 - t ^ 2) * (2 * t ^ 2 + 1) * (Real.sqrt 2 * (1 - t ^ 2)) *
                  ((1 + t ^ 2 * Real.sqrt (3 - 2 * t ^ 2))⁻¹ *
                    (1 + t ^ 2 * Real.sqrt (3 - 2 * t ^ 2))) := by ring
              _ = _ := by rw [inv_mul_cancel₀ hden_ne, mul_one]
          calc -2 * Real.sqrt 2 * t * (1 + t ^ 2 * Real.sqrt (3 - 2 * t ^ 2))
            _ = 2 * (1 - t ^ 2) * (2 * t ^ 2 + 1) * (Real.sqrt 2 * (1 - t ^ 2)) +
                (2 * Real.sqrt 2 * t * (t * Real.sqrt (3 - 2 * t ^ 2) - 1) - 2 * Real.sqrt 2) *
                  (1 + t ^ 2 * Real.sqrt (3 - 2 * t ^ 2)) := by
                linear_combination -2 * Real.sqrt 2 * t ^ 4 * hsq_id
            _ = _ := by rw [← hinv_cancel]; ring
        · simp only [p_deriv, one_smul]
          change sgn * ((3 - 4 * t ^ 2) / Real.sqrt (3 - 2 * t ^ 2)) =
            ((fderiv ℝ (gradient J₀) (θ_br t)).adjoint (p_br t)) 1 - sgn * t
          rw [ha1]
          simp only [p_br, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            mul_pow, hsgn, one_mul]
          have hrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
          apply mul_right_cancel₀ hsq_ne
          have hdiv1 : sgn * ((3 - 4 * t ^ 2) / Real.sqrt (3 - 2 * t ^ 2)) *
              Real.sqrt (3 - 2 * t ^ 2) = sgn * (3 - 4 * t ^ 2) := by
            rw [mul_assoc, div_mul_cancel₀ _ hsq_ne]
          have hdiv2 : ((4 * t ^ 2 - 3) / Real.sqrt (3 - 2 * t ^ 2)) *
              (sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) * Real.sqrt (3 - 2 * t ^ 2) =
              (4 * t ^ 2 - 3) * (sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) := by
            calc _ = (sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) *
                  (((4 * t ^ 2 - 3) / Real.sqrt (3 - 2 * t ^ 2)) *
                    Real.sqrt (3 - 2 * t ^ 2)) := by ring
              _ = _ := by rw [div_mul_cancel₀ _ hsq_ne]; ring
          rw [hdiv1]
          calc sgn * (3 - 4 * t ^ 2)
            _ = (2 * Real.sqrt 2 * (sgn * t) * (Real.sqrt 2 * (1 - t ^ 2)) - sgn * t) *
                  Real.sqrt (3 - 2 * t ^ 2) +
                (4 * t ^ 2 - 3) * (sgn * (t * Real.sqrt (3 - 2 * t ^ 2) - 1)) := by
                linear_combination -2 * sgn * t * (1 - t ^ 2) * Real.sqrt (3 - 2 * t ^ 2) * hrt2_sq
            _ = _ := by rw [← hdiv2]; ring
    exact ⟨hu_adm, hu_ball, hθ_eq, hp_eq⟩
  rcases hbranch 1 (by norm_num) with ⟨hpos_adm, hpos_ball, hθ_pos_eq, hp_pos_eq⟩
  rcases hbranch (-1) (by norm_num) with ⟨hneg_adm, hneg_ball, hθ_neg_eq, hp_neg_eq⟩
  have hpos_adm' : IsAdmissibleControl 1 U u₂_pos := by simpa [u₂_pos] using hpos_adm
  have hneg_adm' : IsAdmissibleControl 1 U u₂_neg := by simpa [u₂_neg] using hneg_adm
  have hneq_Ico : ∀ t ∈ Ico (0 : ℝ) (1 / 2), u₂_pos t ≠ u₂_neg t := by
    intro t ht h_eq
    have h1 := congrArg (fun v : Euc[2] ↦ v 1) h_eq
    simp only [u₂_pos, u₂_neg, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have hex_zero : t * Real.sqrt (3 - 2 * t ^ 2) = 1 := by linarith
    have hsq1 : t ^ 2 * (3 - 2 * t ^ 2) = 1 := by
      have := congrArg (· ^ 2) hex_zero
      rw [mul_pow, Real.sq_sqrt (by nlinarith [ht.1, ht.2] : 0 ≤ 3 - 2 * t ^ 2)] at this
      linarith
    nlinarith [ht.1, ht.2, sq_nonneg t]
  refine ⟨hJ₀_cd2, ⟨L, hL⟩, isCompact_closedBall 0 3, ⟨0, Metric.mem_closedBall_self (by norm_num)⟩,
    fun x ↦ (convex_velocitySet_iff J₀ U x).mpr (convex_closedBall 0 3),
    hpos_adm', hneg_adm', fun t ht ↦ ⟨by simpa [u₂_pos] using hpos_ball t ht,
      by simpa [u₂_neg] using hneg_ball t ht⟩, hneq_Ico, ?_, ?_, ?_⟩
  · intro hae
    have hmeas0 : (volume.restrict (Icc (0 : ℝ) 1)) {t | u₂_pos t ≠ u₂_neg t} = 0 := ae_iff.mp hae
    have hsub : Ico (0 : ℝ) (1 / 2) ⊆ {t | u₂_pos t ≠ u₂_neg t} := fun t ht ↦ hneq_Ico t ht
    have hle0 := measure_mono_null hsub hmeas0
    have hinter : Ico (0 : ℝ) (1 / 2) ∩ Icc 0 1 = Ico 0 (1 / 2) :=
      inter_eq_self_of_subset_left (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num)))
    rw [Measure.restrict_apply measurableSet_Ico, hinter, Real.volume_Ico] at hle0
    norm_num at hle0
  · refine ⟨isControlledTrajectoryOn_controlledTrajectory θ₀ zero_le_one hL
      ((integrableOn_zero.indicator MeasurableSet.empty).add
        (hpos_adm'.integrableOn.indicator measurableSet_Icc)),
      isFollowerAdjointOn_followerAdjoint_of_contDiff zero_le_one hJ₀_cd2
        (continuousOn_controlledTrajectory _ _ _ _ _), fun t ht ↦ ?_⟩
    have hp_t : followerAdjoint J₀ 1 0 1 θ_pos t =
        WithLp.toLp 2 ![Real.sqrt 2 * (1 - t ^ 2), t * Real.sqrt (3 - 2 * t ^ 2) - 1] := by
      have := (hp_pos_eq ht).symm; simpa [θ_pos, u₂_pos, one_mul] using this
    rw [gradient_followerHamiltonian_control, indicator_of_mem ht, one_smul]
    change p₂_pos t + u₂_pos t = 0
    rw [show p₂_pos t = followerAdjoint J₀ 1 0 1 θ_pos t from rfl, hp_t]
    ext i; fin_cases i <;> simp [u₂_pos]
  · refine ⟨isControlledTrajectoryOn_controlledTrajectory θ₀ zero_le_one hL
      ((integrableOn_zero.indicator MeasurableSet.empty).add
        (hneg_adm'.integrableOn.indicator measurableSet_Icc)),
      isFollowerAdjointOn_followerAdjoint_of_contDiff zero_le_one hJ₀_cd2
        (continuousOn_controlledTrajectory _ _ _ _ _), fun t ht ↦ ?_⟩
    have hp_t : followerAdjoint J₀ 1 0 1 θ_neg t =
        WithLp.toLp 2 ![Real.sqrt 2 * (1 - t ^ 2), -(t * Real.sqrt (3 - 2 * t ^ 2) - 1)] := by
      have := (hp_neg_eq ht).symm; simpa [θ_neg, u₂_neg] using this
    rw [gradient_followerHamiltonian_control, indicator_of_mem ht, one_smul]
    change p₂_neg t + u₂_neg t = 0
    rw [show p₂_neg t = followerAdjoint J₀ 1 0 1 θ_neg t from rfl, hp_t]
    ext i; fin_cases i <;> simp [u₂_neg]

end FollowerBestResponse

end Papers.arxiv_2411_15889
