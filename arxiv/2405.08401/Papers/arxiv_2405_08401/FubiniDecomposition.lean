module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Duerr, J. Ziehn, R. Kohlhaas, M.
   Roschani, M. Ruf, J. Beyerer, "Realtime Global Optimization of a Fail-Safe Emergency Stop
   Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving",
   arXiv:2405.08401 (v1), https://arxiv.org/abs/2405.08401v1, DOI:
   https://doi.org/10.1109/ITSC45102.2020.9294578. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_08401.Kinematics

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini Interchange and Domain Decomposition (`Papers/arxiv_2405_08401/FubiniDecomposition`)

Formalization of the Fubini integration interchange, the five-region domain decomposition
$(\mathbf{A}, \mathbf{B}_1, \mathbf{B}_2, \mathbf{C}_1, \mathbf{C}_2)$, $\mathbf{A}$-invariance,
and the short-horizon simplification from Section IV and Section V-A of F. Duerr, J. Ziehn,
R. Kohlhaas, M. Roschani, M. Ruf, and J. Beyerer, *"Realtime Global Optimization of a Fail-Safe
Emergency Stop Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving"*,
`arXiv:2405.08401v1` (2020 IEEE 23rd International Conference on Intelligent Transportation
Systems).

All results are proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Sub-trajectory families**:
  `sigmaA`, `sigmaA_def`, `familyTiming_eq_sigmaA`,
  `sigmaC`, `sigmaC_def`, `familyTiming_eq_sigmaC`.
* **Fubini interchange & space--time range bounds**:
  `familyTiming_mem_spaceTimeBox`, `expectedPenalty_fubini_swap`,
  `expectedPenalty_fubini_swap_of_nonneg`.
* **Five-region domain partition $(\mathbf{A}, \mathbf{B}_1, \mathbf{B}_2, \mathbf{C}_1,
  \mathbf{C}_2)$**:
  `penaltyA`, `penaltyA_def`, `penaltyB₁`, `penaltyB₁_def`, `penaltyB₂`, `penaltyB₂_def`,
  `penaltyB`, `penaltyB_def`, `penaltyC₁`, `penaltyC₁_def`, `penaltyC₂`, `penaltyC₂_def`,
  `penaltyC`, `penaltyC_def`, `integral_regionA_eq`,
  `expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC`.
* **Invariance and degeneracy**:
  `isMinOn_expectedPenalty_iff_penaltyB_add_penaltyC`,
  `isOptimalDeceleration_iff_isMinOn_penaltyB_add_penaltyC`,
  `penaltyB_eq_zero_of_eq`.
* **Short-horizon decomposition**:
  `penaltyBShort`, `penaltyBShort_def`, `penaltyCShort`, `penaltyCShort_def`,
  `penaltyB_add_penaltyC_sub_short`, `benchmark_fubini_decomposition`.

## Source correspondence

* Section IV ("Problem Simplification"), Fubini interchange:
  `expectedPenalty_fubini_swap`.
* Section IV, sub-trajectory families $\sigma^{\mathbf{A}}$ and
  $\sigma^{\mathbf{C}}$: `sigmaA`, `familyTiming_eq_sigmaA`, `sigmaC`,
  `familyTiming_eq_sigmaC`.
* Section IV, domain partition (`\label{eq:area-p-a}`--`\label{eq:area-p-c}`, Fig. 5
  `\label{fig:trajseparation-integration}`): `penaltyA`, `penaltyB₁`, `penaltyB₂`, `penaltyB`,
  `penaltyC₁`, `penaltyC₂`, `penaltyC`, `integral_regionA_eq`,
  `expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC`.
* Section IV, invariance of $\langle P \rangle^{\mathbf{A}}$ with respect to $a_{\mathrm{next}}$:
  `isMinOn_expectedPenalty_iff_penaltyB_add_penaltyC`,
  `isOptimalDeceleration_iff_isMinOn_penaltyB_add_penaltyC`.
* Section VI / Fig. 7(a) (`aNext = aPrev` degeneracy): `penaltyB_eq_zero_of_eq`.
* Section V-A ("Discretization"), short-horizon simplification for
  $t_{\mathrm{valve}} \le t_{\mathrm{now}} + \hat{\Delta} t \le t_{\mathrm{plan}}$:
  `penaltyBShort`, `penaltyCShort`, `penaltyB_add_penaltyC_sub_short`.

## Formalization Notes

None beyond those documented in `Papers/arxiv_2405_08401/Kinematics.lean` (the kinematically
consistent `stoppingTiming` and positive-speed `valveTransitionTime` / `effectiveAccel` from
Section III are used throughout; in Section V-A, the short-horizon condition written as
$\hat{\Delta} t > t_{\mathrm{valve}}$ under $t_{\mathrm{now}} = 0$ is stated for general
$t_{\mathrm{now}}$ as $t_{\mathrm{valve}} \le t_{\mathrm{now}} + \hat{\Delta} t$).
-/

@[expose] public section

namespace Papers.arxiv_2405_08401

open MeasureTheory Set Filter
open scoped Topology

/-! ### Section IV: Sub-Trajectory Families `σ^A` and `σ^C` -/

/-- Sub-trajectory family `σ^A(t) = v₀ * t` prior to failure (`t ≤ tFail`), moving along the
regular trajectory at constant speed `v₀`. -/
noncomputable def sigmaA (v₀ t : ℝ) : ℝ :=
  v₀ * t

/-- Definitional unfolding of `sigmaA`. -/
theorem sigmaA_def (v₀ t : ℝ) :
    sigmaA v₀ t = v₀ * t :=
  rfl

/-- Before or at failure (`t ≤ tFail`), `familyTiming` coincides with `sigmaA v₀ t`. -/
@[simp, grind =]
theorem familyTiming_eq_sigmaA {v₀ tNow κ aPrev aNext t tFail : ℝ} (ht : t ≤ tFail) :
    familyTiming v₀ tNow κ aPrev aNext t tFail = sigmaA v₀ t := by
  rw [familyTiming_def, stoppingTiming_of_le ht, sigmaA_def]

/-- Sub-trajectory family `σ^C(t, tFail) = stoppingTiming v₀ tFail aNext t` for failures occurring
after the valve has reached `aNext` (`valveTransitionTime tNow κ aPrev aNext ≤ tFail`). -/
noncomputable def sigmaC (v₀ aNext tFail t : ℝ) : ℝ :=
  stoppingTiming v₀ tFail aNext t

/-- Definitional unfolding of `sigmaC`. -/
theorem sigmaC_def (v₀ aNext tFail t : ℝ) :
    sigmaC v₀ aNext tFail t = stoppingTiming v₀ tFail aNext t :=
  rfl

/-- Once the valve transition has completed (`valveTransitionTime tNow κ aPrev aNext ≤ tFail`)
with positive valve speed `0 < κ`, `familyTiming` coincides with `sigmaC v₀ aNext tFail t`. -/
@[simp, grind =]
theorem familyTiming_eq_sigmaC {v₀ tNow κ aPrev aNext t tFail : ℝ}
    (hκ : 0 < κ) (htValve : valveTransitionTime tNow κ aPrev aNext ≤ tFail) :
    familyTiming v₀ tNow κ aPrev aNext t tFail = sigmaC v₀ aNext tFail t := by
  rw [familyTiming_def, effectiveAccel_of_valve_le hκ htValve, sigmaC_def]

/-! ### Section IV: Space--Time Enclosure and Fubini Interchange -/

private theorem stoppingDist_mono_accel {v₀ tFail a₁ a₂ : ℝ}
    (hv : 0 ≤ v₀) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) (ha : a₁ ≤ a₂) :
    stoppingDist v₀ tFail a₁ ≤ stoppingDist v₀ tFail a₂ := by
  rcases eq_or_lt_of_le hv with rfl | hvPos
  · simp [stoppingDist_def]
  · exact (stoppingDist_strictMonoOn_accel hvPos).monotoneOn
      (mem_Iio.mpr ha₁) (mem_Iio.mpr ha₂) ha

/-- Space--time enclosure: for `t ∈ [tNow, tHzn]` and `tFail ∈ [tNow, tPlan]` with `0 ≤ v₀`,
`aPrev < 0`, and `aNext < 0`, the trajectory position `familyTiming v₀ tNow κ aPrev aNext t tFail`
lies in `[min 0 (v₀ * tNow), stoppingDist v₀ tPlan (max aPrev aNext)]`. -/
theorem familyTiming_mem_spaceTimeBox {v₀ tNow tPlan tHzn κ aPrev aNext t tFail : ℝ}
    (ht : t ∈ Icc tNow tHzn) (htFail : tFail ∈ Icc tNow tPlan)
    (hv : 0 ≤ v₀) (haPrev : aPrev < 0) (haNext : aNext < 0) :
    familyTiming v₀ tNow κ aPrev aNext t tFail ∈
      Icc (min 0 (v₀ * tNow)) (stoppingDist v₀ tPlan (max aPrev aNext)) := by
  set a := effectiveAccel tNow κ aPrev aNext tFail
  have haLe : a ≤ max aPrev aNext := (effectiveAccel_mem_Icc tNow κ aPrev aNext tFail).2
  have haMaxNeg : max aPrev aNext < 0 := max_lt haPrev haNext
  have haNeg : a < 0 := lt_of_le_of_lt haLe haMaxNeg
  rw [familyTiming_def]
  constructor
  · calc
      min 0 (v₀ * tNow) ≤ v₀ * tNow := min_le_right _ _
      _ = stoppingTiming v₀ tFail a tNow := (stoppingTiming_of_le htFail.1).symm
      _ ≤ stoppingTiming v₀ tFail a t := monotone_stoppingTiming hv haNeg ht.1
  · calc
      stoppingTiming v₀ tFail a t ≤ stoppingDist v₀ tFail a :=
        stoppingTiming_le_stoppingDist hv haNeg t
      _ ≤ stoppingDist v₀ tPlan a := stoppingDist_mono_tFail hv htFail.2
      _ ≤ stoppingDist v₀ tPlan (max aPrev aNext) :=
        stoppingDist_mono_accel hv haNeg haMaxNeg haLe

private theorem continuousOn_familyTiming_comp (W : ℝ → ℝ → ℝ)
    {tNow tPlan tHzn v₀ κ aPrev aNext : ℝ}
    (hv : 0 ≤ v₀) (hκ : 0 < κ) (haPrev : aPrev < 0) (haNext : aNext < 0)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ
        Icc (min 0 (v₀ * tNow)) (stoppingDist v₀ tPlan (max aPrev aNext)))) :
    ContinuousOn (fun p : ℝ × ℝ => W p.1 (familyTiming v₀ tNow κ aPrev aNext p.1 p.2))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan) := by
  have hfam : ContinuousOn (Function.uncurry (familyTiming v₀ tNow κ aPrev aNext))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan) :=
    continuousOn_familyTiming_uncurry hv hκ haPrev haNext
  have hpair : ContinuousOn
      (fun p : ℝ × ℝ => (p.1, familyTiming v₀ tNow κ aPrev aNext p.1 p.2))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan) :=
    continuous_fst.continuousOn.prodMk hfam
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, familyTiming v₀ tNow κ aPrev aNext p.1 p.2))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan)
      (Icc tNow tHzn ×ˢ
        Icc (min 0 (v₀ * tNow)) (stoppingDist v₀ tPlan (max aPrev aNext))) := by
    intro p hp
    exact ⟨hp.1, familyTiming_mem_spaceTimeBox hp.1 hp.2 hv haPrev haNext⟩
  exact hW.comp hpair hmaps

private theorem continuousOn_familyTiming_comp_nonneg (W : ℝ → ℝ → ℝ)
    {tNow tPlan tHzn v₀ κ aPrev aNext : ℝ}
    (htNow : 0 ≤ tNow) (hv : 0 ≤ v₀) (hκ : 0 < κ) (haPrev : aPrev < 0) (haNext : aNext < 0)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ Icc 0 (stoppingDist v₀ tPlan (max aPrev aNext)))) :
    ContinuousOn (fun p : ℝ × ℝ => W p.1 (familyTiming v₀ tNow κ aPrev aNext p.1 p.2))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan) := by
  have hmin : min 0 (v₀ * tNow) = 0 := min_eq_left (mul_nonneg hv htNow)
  have hW' : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ
        Icc (min 0 (v₀ * tNow)) (stoppingDist v₀ tPlan (max aPrev aNext))) := by
    simpa only [hmin] using hW
  exact continuousOn_familyTiming_comp W hv hκ haPrev haNext hW'

private theorem integrableOn_familyTiming_comp (W : ℝ → ℝ → ℝ)
    {tNow tPlan tHzn v₀ κ aPrev aNext : ℝ}
    (hv : 0 ≤ v₀) (hκ : 0 < κ) (haPrev : aPrev < 0) (haNext : aNext < 0)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ
        Icc (min 0 (v₀ * tNow)) (stoppingDist v₀ tPlan (max aPrev aNext)))) :
    IntegrableOn (fun p : ℝ × ℝ => W p.1 (familyTiming v₀ tNow κ aPrev aNext p.1 p.2))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan) :=
  (continuousOn_familyTiming_comp W hv hκ haPrev haNext hW).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- Fubini interchange for the expected emergency stop penalty: when `tNow ≤ tPlan`,
`tNow ≤ tHzn`, `0 ≤ v₀`, `0 < κ`, `aPrev < 0`, `aNext < 0`, and `W` is continuous on the
compact space--time enclosure, the outer integral over failure time `tFail ∈ [tNow, tPlan]` and the
inner integral over trajectory time `t ∈ [tNow, tHzn]` commute. -/
theorem expectedPenalty_fubini_swap (W : ℝ → ℝ → ℝ)
    {tNow tPlan tHzn v₀ κ aPrev aNext : ℝ}
    (htPlan : tNow ≤ tPlan) (htHzn : tNow ≤ tHzn) (hv : 0 ≤ v₀) (hκ : 0 < κ)
    (haPrev : aPrev < 0) (haNext : aNext < 0)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ
        Icc (min 0 (v₀ * tNow)) (stoppingDist v₀ tPlan (max aPrev aNext)))) :
    expectedPenalty W tNow tPlan tHzn v₀ κ aPrev aNext =
      ∫ t in tNow..tHzn, ∫ tFail in tNow..tPlan,
        W t (familyTiming v₀ tNow κ aPrev aNext t tFail) := by
  have hint : IntegrableOn
      (fun p : ℝ × ℝ => W p.1 (familyTiming v₀ tNow κ aPrev aNext p.1 p.2))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan) :=
    integrableOn_familyTiming_comp W hv hκ haPrev haNext hW
  have hintIoc : IntegrableOn
      (fun p : ℝ × ℝ => W p.1 (familyTiming v₀ tNow κ aPrev aNext p.1 p.2))
      (Ioc tNow tHzn ×ˢ Ioc tNow tPlan) :=
    hint.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hintSwap : Integrable
      (Function.uncurry fun tFail t => W t (familyTiming v₀ tNow κ aPrev aNext t tFail))
      ((volume.restrict (Ioc tNow tPlan)).prod (volume.restrict (Ioc tNow tHzn))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
    exact hintIoc.swap
  rw [expectedPenalty_def]
  simp_rw [singleTrajectoryPenalty_def, ← familyTiming_def]
  rw [intervalIntegral.integral_of_le htPlan]
  simp_rw [intervalIntegral.integral_of_le htHzn]
  rw [MeasureTheory.integral_integral_swap hintSwap]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [intervalIntegral.integral_of_le htPlan]

/-- Non-negative-start specialization of `expectedPenalty_fubini_swap`: when `0 ≤ tNow`, the
space--time enclosure has lower spatial bound `0`. -/
theorem expectedPenalty_fubini_swap_of_nonneg (W : ℝ → ℝ → ℝ)
    {tNow tPlan tHzn v₀ κ aPrev aNext : ℝ}
    (htNow : 0 ≤ tNow) (htPlan : tNow ≤ tPlan) (htHzn : tNow ≤ tHzn)
    (hv : 0 ≤ v₀) (hκ : 0 < κ) (haPrev : aPrev < 0) (haNext : aNext < 0)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ Icc 0 (stoppingDist v₀ tPlan (max aPrev aNext)))) :
    expectedPenalty W tNow tPlan tHzn v₀ κ aPrev aNext =
      ∫ t in tNow..tHzn, ∫ tFail in tNow..tPlan,
        W t (familyTiming v₀ tNow κ aPrev aNext t tFail) := by
  have hmin : min 0 (v₀ * tNow) = 0 := min_eq_left (mul_nonneg hv htNow)
  exact expectedPenalty_fubini_swap W htPlan htHzn hv hκ haPrev haNext
    (by simpa only [hmin] using hW)

/-! ### Section IV: Five-Region Domain Decomposition `(A, B₁, B₂, C₁, C₂)` -/

/-- Sub-region `A` expected penalty contribution (`tNow ≤ t ≤ tFail ≤ tPlan`), where the
vehicle has not yet failed and travels at constant speed `v₀`. -/
noncomputable def penaltyA (W : ℝ → ℝ → ℝ) (tNow tPlan v₀ : ℝ) : ℝ :=
  ∫ t in tNow..tPlan, (tPlan - t) * W t (v₀ * t)

/-- Definitional unfolding of `penaltyA`. -/
theorem penaltyA_def (W : ℝ → ℝ → ℝ) (tNow tPlan v₀ : ℝ) :
    penaltyA W tNow tPlan v₀ = ∫ t in tNow..tPlan, (tPlan - t) * W t (v₀ * t) :=
  rfl

/-- Sub-region `B₁` expected penalty contribution (`tNow ≤ tFail ≤ t ≤ tValve`), where failure
occurs during valve transition and `t` precedes `tValve`. -/
noncomputable def penaltyB₁ (W : ℝ → ℝ → ℝ) (tNow κ v₀ aPrev aNext : ℝ) : ℝ :=
  ∫ t in tNow..(valveTransitionTime tNow κ aPrev aNext),
    ∫ tFail in tNow..t, W t (familyTiming v₀ tNow κ aPrev aNext t tFail)

/-- Definitional unfolding of `penaltyB₁`. -/
theorem penaltyB₁_def (W : ℝ → ℝ → ℝ) (tNow κ v₀ aPrev aNext : ℝ) :
    penaltyB₁ W tNow κ v₀ aPrev aNext =
      ∫ t in tNow..(valveTransitionTime tNow κ aPrev aNext),
        ∫ tFail in tNow..t, W t (familyTiming v₀ tNow κ aPrev aNext t tFail) :=
  rfl

/-- Sub-region `B₂` expected penalty contribution (`tNow ≤ tFail ≤ tValve ≤ t ≤ tHzn`), where
failure occurs during valve transition and `t` follows `tValve`. -/
noncomputable def penaltyB₂ (W : ℝ → ℝ → ℝ) (tNow tHzn κ v₀ aPrev aNext : ℝ) : ℝ :=
  ∫ t in (valveTransitionTime tNow κ aPrev aNext)..tHzn,
    ∫ tFail in tNow..(valveTransitionTime tNow κ aPrev aNext),
      W t (familyTiming v₀ tNow κ aPrev aNext t tFail)

/-- Definitional unfolding of `penaltyB₂`. -/
theorem penaltyB₂_def (W : ℝ → ℝ → ℝ) (tNow tHzn κ v₀ aPrev aNext : ℝ) :
    penaltyB₂ W tNow tHzn κ v₀ aPrev aNext =
      ∫ t in (valveTransitionTime tNow κ aPrev aNext)..tHzn,
        ∫ tFail in tNow..(valveTransitionTime tNow κ aPrev aNext),
          W t (familyTiming v₀ tNow κ aPrev aNext t tFail) :=
  rfl

/-- Total sub-region `B` expected penalty contribution (`penaltyB₁ + penaltyB₂`), aggregating
all failures during the valve transition `[tNow, tValve]`. -/
noncomputable def penaltyB (W : ℝ → ℝ → ℝ) (tNow tHzn κ v₀ aPrev aNext : ℝ) : ℝ :=
  penaltyB₁ W tNow κ v₀ aPrev aNext + penaltyB₂ W tNow tHzn κ v₀ aPrev aNext

/-- Definitional unfolding of `penaltyB`. -/
theorem penaltyB_def (W : ℝ → ℝ → ℝ) (tNow tHzn κ v₀ aPrev aNext : ℝ) :
    penaltyB W tNow tHzn κ v₀ aPrev aNext =
      penaltyB₁ W tNow κ v₀ aPrev aNext + penaltyB₂ W tNow tHzn κ v₀ aPrev aNext :=
  rfl

/-- Sub-region `C₁` expected penalty contribution (`tValve ≤ tFail ≤ t ≤ tPlan`), where the
valve has reached `aNext` before failure and `t` precedes `tPlan`. -/
noncomputable def penaltyC₁ (W : ℝ → ℝ → ℝ) (tNow tPlan κ v₀ aPrev aNext : ℝ) : ℝ :=
  ∫ t in (valveTransitionTime tNow κ aPrev aNext)..tPlan,
    ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..t,
      W t (sigmaC v₀ aNext tFail t)

/-- Definitional unfolding of `penaltyC₁`. -/
theorem penaltyC₁_def (W : ℝ → ℝ → ℝ) (tNow tPlan κ v₀ aPrev aNext : ℝ) :
    penaltyC₁ W tNow tPlan κ v₀ aPrev aNext =
      ∫ t in (valveTransitionTime tNow κ aPrev aNext)..tPlan,
        ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..t,
          W t (sigmaC v₀ aNext tFail t) :=
  rfl

/-- Sub-region `C₂` expected penalty contribution (`tValve ≤ tFail ≤ tPlan ≤ t ≤ tHzn`), where
the valve has reached `aNext` before failure and `t` follows `tPlan`. -/
noncomputable def penaltyC₂ (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn κ v₀ aPrev aNext : ℝ) : ℝ :=
  ∫ t in tPlan..tHzn,
    ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..tPlan,
      W t (sigmaC v₀ aNext tFail t)

/-- Definitional unfolding of `penaltyC₂`. -/
theorem penaltyC₂_def (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn κ v₀ aPrev aNext : ℝ) :
    penaltyC₂ W tNow tPlan tHzn κ v₀ aPrev aNext =
      ∫ t in tPlan..tHzn,
        ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..tPlan,
          W t (sigmaC v₀ aNext tFail t) :=
  rfl

/-- Total sub-region `C` expected penalty contribution (`penaltyC₁ + penaltyC₂`), aggregating
all failures after the valve transition `[tValve, tPlan]`. -/
noncomputable def penaltyC (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn κ v₀ aPrev aNext : ℝ) : ℝ :=
  penaltyC₁ W tNow tPlan κ v₀ aPrev aNext + penaltyC₂ W tNow tPlan tHzn κ v₀ aPrev aNext

/-- Definitional unfolding of `penaltyC`. -/
theorem penaltyC_def (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn κ v₀ aPrev aNext : ℝ) :
    penaltyC W tNow tPlan tHzn κ v₀ aPrev aNext =
      penaltyC₁ W tNow tPlan κ v₀ aPrev aNext + penaltyC₂ W tNow tPlan tHzn κ v₀ aPrev aNext :=
  rfl

/-- Inner integral over the pre-failure interval `tFail ∈ [t, tPlan]`: since `familyTiming` equals
`v₀ * t` whenever `t ≤ tFail`, the integral reduces to `(tPlan - t) * W t (v₀ * t)`. -/
theorem integral_regionA_eq (W : ℝ → ℝ → ℝ) (v₀ tNow κ aPrev aNext : ℝ)
    {t tPlan : ℝ} (ht : t ≤ tPlan) :
    ∫ tFail in t..tPlan, W t (familyTiming v₀ tNow κ aPrev aNext t tFail) =
      (tPlan - t) * W t (v₀ * t) := by
  have hcongr : ∫ tFail in t..tPlan, W t (familyTiming v₀ tNow κ aPrev aNext t tFail) =
      ∫ _ in t..tPlan, W t (v₀ * t) := by
    refine intervalIntegral.integral_congr fun tFail htFail => ?_
    rw [uIcc_of_le ht] at htFail
    rw [familyTiming_eq_sigmaA htFail.1, sigmaA_def]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]

private theorem tNow_le_valveTransitionTime {tNow κ aPrev aNext : ℝ} (hκ : 0 < κ) :
    tNow ≤ valveTransitionTime tNow κ aPrev aNext := by
  rw [valveTransitionTime_def]
  exact le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hκ.le)

private theorem intervalIntegrable_inner_slice {Φ : ℝ → ℝ → ℝ}
    {tNow tPlan tHzn a b : ℝ} (hab : a ≤ b)
    (hΦ : IntegrableOn (Function.uncurry Φ) (Icc tNow tHzn ×ˢ Icc tNow tPlan))
    (S : Set (ℝ × ℝ)) (hSm : MeasurableSet S)
    (hSK : S ⊆ Icc tNow tHzn ×ˢ Icc tNow tPlan)
    {g : ℝ → ℝ}
    (hg : ∀ t ∈ Ioc a b, g t = ∫ tFail, S.indicator (Function.uncurry Φ) (t, tFail)) :
    IntervalIntegrable g volume a b := by
  have hLeft : Integrable (fun t => ∫ tFail, S.indicator (Function.uncurry Φ) (t, tFail)) :=
    (hΦ.mono_set hSK).integrable_indicator hSm |>.integral_prod_left
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hLeft.integrableOn.congr_fun (fun t ht => (hg t ht).symm) measurableSet_Ioc)

private theorem intervalIntegrable_inner_const
    {Φ : ℝ → ℝ → ℝ} {tNow tPlan tHzn a b c d : ℝ}
    (hΦ : IntegrableOn (Function.uncurry Φ) (Icc tNow tHzn ×ˢ Icc tNow tPlan))
    (hab : a ≤ b) (hcd : c ≤ d)
    (hab_sub : Icc a b ⊆ Icc tNow tHzn) (hcd_sub : Icc c d ⊆ Icc tNow tPlan) :
    IntervalIntegrable (fun t => ∫ tFail in c..d, Φ t tFail) volume a b := by
  refine intervalIntegrable_inner_slice hab hΦ (Ioc a b ×ˢ Ioc c d)
    (measurableSet_Ioc.prod measurableSet_Ioc)
    (prod_mono (Ioc_subset_Icc_self.trans hab_sub) (Ioc_subset_Icc_self.trans hcd_sub))
    fun t ht => ?_
  rw [intervalIntegral.integral_of_le hcd, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext tFail
  by_cases htFail : tFail ∈ Ioc c d
  · simp [Set.indicator, ht, htFail]
  · simp [Set.indicator, ht, htFail]

private theorem intervalIntegrable_inner_upper
    {Φ : ℝ → ℝ → ℝ} {tNow tPlan tHzn a b c : ℝ}
    (hΦ : IntegrableOn (Function.uncurry Φ) (Icc tNow tHzn ×ˢ Icc tNow tPlan))
    (hab : a ≤ b) (hca : c ≤ a)
    (hab_sub : Icc a b ⊆ Icc tNow tHzn) (hcb_sub : Icc c b ⊆ Icc tNow tPlan) :
    IntervalIntegrable (fun t => ∫ tFail in c..t, Φ t tFail) volume a b := by
  refine intervalIntegrable_inner_slice hab hΦ
    ((Ioc a b ×ˢ Ioc c b) ∩ {p : ℝ × ℝ | p.2 ≤ p.1})
    ((measurableSet_Ioc.prod measurableSet_Ioc).inter
      (measurableSet_le measurable_snd measurable_fst))
    (inter_subset_left.trans
      (prod_mono (Ioc_subset_Icc_self.trans hab_sub) (Ioc_subset_Icc_self.trans hcb_sub)))
    fun t ht => ?_
  have hct : c ≤ t := le_trans hca ht.1.le
  rw [intervalIntegral.integral_of_le hct, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext tFail
  by_cases htFail : tFail ∈ Ioc c t
  · have htFail' : tFail ∈ Ioc c b := ⟨htFail.1, le_trans htFail.2 ht.2⟩
    simp [Set.indicator, ht, htFail, htFail', htFail.2]
  · have hnot : ¬ ((t, tFail) ∈ (Ioc a b ×ˢ Ioc c b) ∩ {p : ℝ × ℝ | p.2 ≤ p.1}) := by
      rintro ⟨⟨_, h1⟩, h2⟩
      exact htFail ⟨h1.1, h2⟩
    simp [Set.indicator, htFail, hnot]

private theorem intervalIntegrable_sigmaC_upper
    (W : ℝ → ℝ → ℝ) {tNow tPlan tHzn v₀ κ aPrev aNext a b : ℝ}
    (hκ : 0 < κ)
    (hΦ : IntegrableOn
      (Function.uncurry fun t tFail => W t (familyTiming v₀ tNow κ aPrev aNext t tFail))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan))
    (hab : a ≤ b) (htva : valveTransitionTime tNow κ aPrev aNext ≤ a)
    (hab_sub : Icc a b ⊆ Icc tNow tHzn)
    (htvb_sub : Icc (valveTransitionTime tNow κ aPrev aNext) b ⊆ Icc tNow tPlan) :
    IntervalIntegrable
      (fun t => ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..t,
        W t (sigmaC v₀ aNext tFail t))
      volume a b := by
  refine (intervalIntegrable_inner_upper hΦ hab htva hab_sub htvb_sub).congr fun t ht => ?_
  rw [uIoc_of_le hab] at ht
  refine intervalIntegral.integral_congr fun tFail htFail => ?_
  rw [uIcc_of_le (le_trans htva ht.1.le)] at htFail
  simp only [familyTiming_eq_sigmaC hκ htFail.1]

private theorem intervalIntegrable_sigmaC_const
    (W : ℝ → ℝ → ℝ) {tNow tPlan tHzn v₀ κ aPrev aNext a b d : ℝ}
    (hκ : 0 < κ)
    (hΦ : IntegrableOn
      (Function.uncurry fun t tFail => W t (familyTiming v₀ tNow κ aPrev aNext t tFail))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan))
    (hab : a ≤ b) (htvd : valveTransitionTime tNow κ aPrev aNext ≤ d)
    (hab_sub : Icc a b ⊆ Icc tNow tHzn)
    (htvd_sub : Icc (valveTransitionTime tNow κ aPrev aNext) d ⊆ Icc tNow tPlan) :
    IntervalIntegrable
      (fun t => ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..d,
        W t (sigmaC v₀ aNext tFail t))
      volume a b := by
  refine (intervalIntegrable_inner_const hΦ hab htvd hab_sub htvd_sub).congr fun t _ => ?_
  refine intervalIntegral.integral_congr fun tFail htFail => ?_
  rw [uIcc_of_le htvd] at htFail
  simp only [familyTiming_eq_sigmaC hκ htFail.1]

private theorem intervalIntegrable_slice_tFail
    {Φ : ℝ → ℝ → ℝ} {tNow tPlan tHzn t u v : ℝ}
    (hΦc : ContinuousOn (Function.uncurry Φ) (Icc tNow tHzn ×ˢ Icc tNow tPlan))
    (ht : t ∈ Icc tNow tHzn) (huv : u ≤ v) (huv_sub : Icc u v ⊆ Icc tNow tPlan) :
    IntervalIntegrable (Φ t) volume u v := by
  have hcont : ContinuousOn (Φ t) (Icc u v) := by
    have hpair : ContinuousOn (fun s : ℝ => (t, s)) (Icc u v) :=
      continuous_const.continuousOn.prodMk continuous_id.continuousOn
    exact hΦc.comp hpair fun s hs => ⟨ht, huv_sub hs⟩
  exact hcont.intervalIntegrable_of_Icc huv

private theorem intervalIntegrable_regionA
    (W : ℝ → ℝ → ℝ) {tNow tPlan tHzn v₀ aPrev aNext a b : ℝ}
    (htNow : 0 ≤ tNow) (htHzn : tPlan ≤ tHzn) (hv : 0 ≤ v₀)
    (haPrev : aPrev < 0) (haNext : aNext < 0)
    (hab : a ≤ b) (hab_sub : Icc a b ⊆ Icc tNow tPlan)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ Icc 0 (stoppingDist v₀ tPlan (max aPrev aNext)))) :
    IntervalIntegrable (fun t => (tPlan - t) * W t (v₀ * t)) volume a b := by
  have hcontW : ContinuousOn (fun t => W t (v₀ * t)) (Icc a b) := by
    have hpair : ContinuousOn (fun t : ℝ => (t, v₀ * t)) (Icc a b) :=
      continuous_id.continuousOn.prodMk (continuous_const.mul continuous_id).continuousOn
    refine hW.comp hpair fun t ht => ?_
    have ht0p : t ∈ Icc tNow tPlan := hab_sub ht
    refine ⟨⟨ht0p.1, le_trans ht0p.2 htHzn⟩, mul_nonneg hv (le_trans htNow ht0p.1), ?_⟩
    rw [stoppingDist_def]
    have hmul : v₀ * t ≤ v₀ * tPlan := mul_le_mul_of_nonneg_left ht0p.2 hv
    have hmaxNeg : 2 * max aPrev aNext < 0 := by linarith [max_lt haPrev haNext]
    have hdiv : v₀ ^ 2 / (2 * max aPrev aNext) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (sq_nonneg v₀) hmaxNeg.le
    linarith
  exact ((continuous_const.sub continuous_id).continuousOn.mul hcontW).intervalIntegrable_of_Icc
    hab

/-- Five-region domain decomposition (`\langle P \rangle = \langle P \rangle^A +
\langle P \rangle^B + \langle P \rangle^C`): when `0 ≤ tNow`,
`valveTransitionTime tNow κ aPrev aNext ≤ tPlan ≤ tHzn`, `0 ≤ v₀`, `0 < κ`, `aPrev < 0`,
`aNext < 0`, and `W` is continuous on the compact space--time enclosure, the expected emergency
stop penalty decomposes into `penaltyA + penaltyB + penaltyC`. -/
theorem expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC
    (W : ℝ → ℝ → ℝ) {tNow tPlan tHzn v₀ κ aPrev aNext : ℝ}
    (htNow : 0 ≤ tNow) (htValve : valveTransitionTime tNow κ aPrev aNext ≤ tPlan)
    (htHzn : tPlan ≤ tHzn) (hv : 0 ≤ v₀) (hκ : 0 < κ)
    (haPrev : aPrev < 0) (haNext : aNext < 0)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ Icc 0 (stoppingDist v₀ tPlan (max aPrev aNext)))) :
    expectedPenalty W tNow tPlan tHzn v₀ κ aPrev aNext =
      penaltyA W tNow tPlan v₀ +
        penaltyB W tNow tHzn κ v₀ aPrev aNext +
        penaltyC W tNow tPlan tHzn κ v₀ aPrev aNext := by
  set tValve := valveTransitionTime tNow κ aPrev aNext
  have ht0v : tNow ≤ tValve := tNow_le_valveTransitionTime hκ
  have htvp : tValve ≤ tPlan := htValve
  have ht0p : tNow ≤ tPlan := le_trans ht0v htvp
  have ht0h : tNow ≤ tHzn := le_trans ht0p htHzn
  have htvh : tValve ≤ tHzn := le_trans htvp htHzn
  let Φ : ℝ → ℝ → ℝ := fun t tFail => W t (familyTiming v₀ tNow κ aPrev aNext t tFail)
  have hΦc : ContinuousOn (Function.uncurry Φ) (Icc tNow tHzn ×ˢ Icc tNow tPlan) :=
    continuousOn_familyTiming_comp_nonneg W htNow hv hκ haPrev haNext hW
  have hΦ : IntegrableOn (Function.uncurry Φ) (Icc tNow tHzn ×ˢ Icc tNow tPlan) :=
    hΦc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hSplitOuter1 :
      (∫ t in tNow..tHzn, ∫ tFail in tNow..tPlan, Φ t tFail) =
        (∫ t in tNow..tPlan, ∫ tFail in tNow..tPlan, Φ t tFail) +
          (∫ t in tPlan..tHzn, ∫ tFail in tNow..tPlan, Φ t tFail) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact intervalIntegrable_inner_const hΦ ht0p ht0p
        (Icc_subset_Icc_right htHzn) Subset.rfl
    · exact intervalIntegrable_inner_const hΦ htHzn ht0p
        (Icc_subset_Icc_left ht0p) Subset.rfl
  have hSplitOuter2 :
      (∫ t in tNow..tPlan, ∫ tFail in tNow..tPlan, Φ t tFail) =
        (∫ t in tNow..tValve, ∫ tFail in tNow..tPlan, Φ t tFail) +
          (∫ t in tValve..tPlan, ∫ tFail in tNow..tPlan, Φ t tFail) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact intervalIntegrable_inner_const hΦ ht0v ht0p
        (Icc_subset_Icc_right htvh) Subset.rfl
    · exact intervalIntegrable_inner_const hΦ htvp ht0p
        (Icc_subset_Icc ht0v htHzn) Subset.rfl
  have hI0v :
      (∫ t in tNow..tValve, ∫ tFail in tNow..tPlan, Φ t tFail) =
        penaltyB₁ W tNow κ v₀ aPrev aNext +
          ∫ t in tNow..tValve, (tPlan - t) * W t (v₀ * t) := by
    have hcongr :
        (∫ t in tNow..tValve, ∫ tFail in tNow..tPlan, Φ t tFail) =
          ∫ t in tNow..tValve,
            (∫ tFail in tNow..t, Φ t tFail) + (tPlan - t) * W t (v₀ * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht0v] at ht
      have ht0t : tNow ≤ t := ht.1
      have http : t ≤ tPlan := le_trans ht.2 htvp
      have hmem : t ∈ Icc tNow tHzn := ⟨ht0t, le_trans http htHzn⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_slice_tFail hΦc hmem ht0t (Icc_subset_Icc_right http))
        (intervalIntegrable_slice_tFail hΦc hmem http (Icc_subset_Icc_left ht0t))
      rw [← hadd, integral_regionA_eq W v₀ tNow κ aPrev aNext http]
    rw [hcongr, penaltyB₁_def]
    refine intervalIntegral.integral_add ?_ ?_
    · exact intervalIntegrable_inner_upper hΦ ht0v le_rfl
        (Icc_subset_Icc_right htvh) (Icc_subset_Icc_right htvp)
    · exact intervalIntegrable_regionA W htNow htHzn hv haPrev haNext
        ht0v (Icc_subset_Icc_right htvp) hW
  have hIvp :
      (∫ t in tValve..tPlan, ∫ tFail in tNow..tPlan, Φ t tFail) =
        (∫ t in tValve..tPlan, ∫ tFail in tNow..tValve, Φ t tFail) +
          penaltyC₁ W tNow tPlan κ v₀ aPrev aNext +
          ∫ t in tValve..tPlan, (tPlan - t) * W t (v₀ * t) := by
    have hcongr :
        (∫ t in tValve..tPlan, ∫ tFail in tNow..tPlan, Φ t tFail) =
          ∫ t in tValve..tPlan,
            ((∫ tFail in tNow..tValve, Φ t tFail) +
              (∫ tFail in tValve..t, W t (sigmaC v₀ aNext tFail t))) +
              (tPlan - t) * W t (v₀ * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le htvp] at ht
      have htvt : tValve ≤ t := ht.1
      have http : t ≤ tPlan := ht.2
      have hmem : t ∈ Icc tNow tHzn := ⟨le_trans ht0v htvt, le_trans http htHzn⟩
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_slice_tFail hΦc hmem ht0v (Icc_subset_Icc_right htvp))
        (intervalIntegrable_slice_tFail hΦc hmem htvt (Icc_subset_Icc ht0v http))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_slice_tFail hΦc hmem (le_trans ht0v htvt) (Icc_subset_Icc_right http))
        (intervalIntegrable_slice_tFail hΦc hmem http (Icc_subset_Icc_left (le_trans ht0v htvt)))
      have hC : (∫ tFail in tValve..t, Φ t tFail) =
          ∫ tFail in tValve..t, W t (sigmaC v₀ aNext tFail t) := by
        refine intervalIntegral.integral_congr fun tFail htFail => ?_
        rw [uIcc_of_le htvt] at htFail
        simp only [Φ, familyTiming_eq_sigmaC hκ htFail.1]
      rw [← h2, ← h1, hC, integral_regionA_eq W v₀ tNow κ aPrev aNext http]
    have hIntB : IntervalIntegrable
        (fun t => ∫ tFail in tNow..tValve, Φ t tFail) volume tValve tPlan :=
      intervalIntegrable_inner_const hΦ htvp ht0v
        (Icc_subset_Icc ht0v htHzn) (Icc_subset_Icc_right htvp)
    have hIntC : IntervalIntegrable
        (fun t => ∫ tFail in tValve..t, W t (sigmaC v₀ aNext tFail t)) volume tValve tPlan :=
      intervalIntegrable_sigmaC_upper W hκ hΦ htvp le_rfl
        (Icc_subset_Icc ht0v htHzn) (Icc_subset_Icc_left ht0v)
    have hIntA : IntervalIntegrable
        (fun t => (tPlan - t) * W t (v₀ * t)) volume tValve tPlan :=
      intervalIntegrable_regionA W htNow htHzn hv haPrev haNext
        htvp (Icc_subset_Icc_left ht0v) hW
    rw [hcongr, penaltyC₁_def, intervalIntegral.integral_add (hIntB.add hIntC) hIntA,
      intervalIntegral.integral_add hIntB hIntC]
  have hIph :
      (∫ t in tPlan..tHzn, ∫ tFail in tNow..tPlan, Φ t tFail) =
        (∫ t in tPlan..tHzn, ∫ tFail in tNow..tValve, Φ t tFail) +
          penaltyC₂ W tNow tPlan tHzn κ v₀ aPrev aNext := by
    have hcongr :
        (∫ t in tPlan..tHzn, ∫ tFail in tNow..tPlan, Φ t tFail) =
          ∫ t in tPlan..tHzn,
            (∫ tFail in tNow..tValve, Φ t tFail) +
              (∫ tFail in tValve..tPlan, W t (sigmaC v₀ aNext tFail t)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le htHzn] at ht
      have hmem : t ∈ Icc tNow tHzn := ⟨le_trans ht0p ht.1, ht.2⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_slice_tFail hΦc hmem ht0v (Icc_subset_Icc_right htvp))
        (intervalIntegrable_slice_tFail hΦc hmem htvp (Icc_subset_Icc_left ht0v))
      have hC : (∫ tFail in tValve..tPlan, Φ t tFail) =
          ∫ tFail in tValve..tPlan, W t (sigmaC v₀ aNext tFail t) := by
        refine intervalIntegral.integral_congr fun tFail htFail => ?_
        rw [uIcc_of_le htvp] at htFail
        simp only [Φ, familyTiming_eq_sigmaC hκ htFail.1]
      rw [← hadd, hC]
    have hIntB : IntervalIntegrable
        (fun t => ∫ tFail in tNow..tValve, Φ t tFail) volume tPlan tHzn :=
      intervalIntegrable_inner_const hΦ htHzn ht0v
        (Icc_subset_Icc_left ht0p) (Icc_subset_Icc_right htvp)
    have hIntC : IntervalIntegrable
        (fun t => ∫ tFail in tValve..tPlan, W t (sigmaC v₀ aNext tFail t)) volume tPlan tHzn :=
      intervalIntegrable_sigmaC_const W hκ hΦ htHzn htvp
        (Icc_subset_Icc_left ht0p) (Icc_subset_Icc_left ht0v)
    rw [hcongr, penaltyC₂_def, intervalIntegral.integral_add hIntB hIntC]
  have hCombineA :
      (∫ t in tNow..tValve, (tPlan - t) * W t (v₀ * t)) +
          (∫ t in tValve..tPlan, (tPlan - t) * W t (v₀ * t)) =
        penaltyA W tNow tPlan v₀ := by
    rw [penaltyA_def]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_regionA W htNow htHzn hv haPrev haNext
        ht0v (Icc_subset_Icc_right htvp) hW)
      (intervalIntegrable_regionA W htNow htHzn hv haPrev haNext
        htvp (Icc_subset_Icc_left ht0v) hW)
  have hCombineB2 :
      (∫ t in tValve..tPlan, ∫ tFail in tNow..tValve, Φ t tFail) +
          (∫ t in tPlan..tHzn, ∫ tFail in tNow..tValve, Φ t tFail) =
        penaltyB₂ W tNow tHzn κ v₀ aPrev aNext := by
    rw [penaltyB₂_def]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inner_const hΦ htvp ht0v
        (Icc_subset_Icc ht0v htHzn) (Icc_subset_Icc_right htvp))
      (intervalIntegrable_inner_const hΦ htHzn ht0v
        (Icc_subset_Icc_left ht0p) (Icc_subset_Icc_right htvp))
  rw [expectedPenalty_fubini_swap_of_nonneg W htNow ht0p ht0h hv hκ haPrev haNext hW,
    hSplitOuter1, hSplitOuter2, hI0v, hIvp, hIph, penaltyB_def, penaltyC_def]
  linarith [hCombineA, hCombineB2]

/-! ### Section IV: `A`-Invariance and Degenerate Valve Transition -/

/-- `A`-invariance of global emergency deceleration optimization: on any admissible subset
`S ⊆ [aMin, aMax]` with `aMax < 0` such that `valveTransitionTime tNow κ aPrev aNext ≤ tPlan`
for all `aNext ∈ S`, `aStar ∈ S` minimizes `expectedPenalty` on `S` if and only if `aStar`
minimizes `penaltyB + penaltyC` on `S`. -/
theorem isMinOn_expectedPenalty_iff_penaltyB_add_penaltyC
    (W : ℝ → ℝ → ℝ) {tNow tPlan tHzn v₀ κ aPrev aMin aMax aStar : ℝ}
    {S : Set ℝ} (hS : S ⊆ Icc aMin aMax) (haStar : aStar ∈ S)
    (htNow : 0 ≤ tNow) (htValve : ∀ aNext ∈ S, valveTransitionTime tNow κ aPrev aNext ≤ tPlan)
    (htHzn : tPlan ≤ tHzn) (hv : 0 ≤ v₀) (hκ : 0 < κ)
    (haPrev : aPrev < 0) (haMax : aMax < 0)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ Icc 0 (stoppingDist v₀ tPlan (max aPrev aMax)))) :
    IsMinOn (expectedPenalty W tNow tPlan tHzn v₀ κ aPrev) S aStar ↔
      IsMinOn (fun aNext =>
        penaltyB W tNow tHzn κ v₀ aPrev aNext +
          penaltyC W tNow tPlan tHzn κ v₀ aPrev aNext) S aStar := by
  have hEq : ∀ aNext ∈ S,
      expectedPenalty W tNow tPlan tHzn v₀ κ aPrev aNext =
        penaltyA W tNow tPlan v₀ +
          (penaltyB W tNow tHzn κ v₀ aPrev aNext +
            penaltyC W tNow tPlan tHzn κ v₀ aPrev aNext) := by
    intro aNext haNext
    have haLe : aNext ≤ aMax := (hS haNext).2
    have haNeg : aNext < 0 := lt_of_le_of_lt haLe haMax
    have haMaxNeg : max aPrev aMax < 0 := max_lt haPrev haMax
    have haNextMaxNeg : max aPrev aNext < 0 := max_lt haPrev haNeg
    have hDist : stoppingDist v₀ tPlan (max aPrev aNext) ≤
        stoppingDist v₀ tPlan (max aPrev aMax) :=
      stoppingDist_mono_accel hv haNextMaxNeg haMaxNeg (max_le_max_left aPrev haLe)
    have hWa : ContinuousOn (Function.uncurry W)
        (Icc tNow tHzn ×ˢ Icc 0 (stoppingDist v₀ tPlan (max aPrev aNext))) :=
      hW.mono (prod_mono_right (Icc_subset_Icc_right hDist))
    rw [expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC
      W htNow (htValve aNext haNext) htHzn hv hκ haPrev haNeg hWa, add_assoc]
  rw [isMinOn_iff, isMinOn_iff]
  refine forall₂_congr fun aNext haNext => ?_
  rw [hEq aStar haStar, hEq aNext haNext, add_le_add_iff_left]

/-- Equivalence of `IsOptimalDeceleration` over `S ⊆ [aMin, aMax]` with minimizing
`penaltyB + penaltyC` over `S` when `tNow < tPlan`. -/
theorem isOptimalDeceleration_iff_isMinOn_penaltyB_add_penaltyC
    (W : ℝ → ℝ → ℝ) {tNow tPlan tHzn v₀ κ aPrev aMin aMax aStar : ℝ}
    {S : Set ℝ} (hS : S ⊆ Icc aMin aMax) (htPlan : tNow < tPlan)
    (htNow : 0 ≤ tNow) (htValve : ∀ aNext ∈ S, valveTransitionTime tNow κ aPrev aNext ≤ tPlan)
    (htHzn : tPlan ≤ tHzn) (hv : 0 ≤ v₀) (hκ : 0 < κ)
    (haPrev : aPrev < 0) (haMax : aMax < 0)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ Icc 0 (stoppingDist v₀ tPlan (max aPrev aMax)))) :
    IsOptimalDeceleration W tNow tPlan tHzn v₀ κ aPrev S aStar ↔
      aStar ∈ S ∧ IsMinOn (fun aNext =>
        penaltyB W tNow tHzn κ v₀ aPrev aNext +
          penaltyC W tNow tPlan tHzn κ v₀ aPrev aNext) S aStar := by
  rw [isOptimalDeceleration_iff_isMinOn_expectedPenalty W htPlan tHzn v₀ κ aPrev S aStar]
  refine and_congr_right fun haStar => ?_
  exact isMinOn_expectedPenalty_iff_penaltyB_add_penaltyC
    W hS haStar htNow htValve htHzn hv hκ haPrev haMax hW

/-- Degeneracy of region `B` when the target deceleration equals the previous valve state
(`aNext = aPrev`): `tValve = tNow` and `penaltyB W tNow tHzn κ v₀ aPrev aNext = 0`. -/
theorem penaltyB_eq_zero_of_eq (W : ℝ → ℝ → ℝ) {tNow tHzn κ v₀ aPrev aNext : ℝ}
    (h : aNext = aPrev) :
    penaltyB W tNow tHzn κ v₀ aPrev aNext = 0 := by
  have htValve : valveTransitionTime tNow κ aPrev aNext = tNow := by
    rw [valveTransitionTime_def, h, sub_self, abs_zero, zero_div, add_zero]
  rw [penaltyB_def, penaltyB₁_def, penaltyB₂_def, htValve, intervalIntegral.integral_same]
  simp only [intervalIntegral.integral_same, intervalIntegral.integral_zero, add_zero]

/-! ### Section V-A: Short-Horizon Decomposition -/

/-- Short-horizon simplified `B`-region penalty integrating over `t ∈ [tNow + dtHat, tHzn]`. -/
noncomputable def penaltyBShort
    (W : ℝ → ℝ → ℝ) (tNow dtHat tHzn κ v₀ aPrev aNext : ℝ) : ℝ :=
  ∫ t in (tNow + dtHat)..tHzn,
    ∫ tFail in tNow..(valveTransitionTime tNow κ aPrev aNext),
      W t (familyTiming v₀ tNow κ aPrev aNext t tFail)

/-- Definitional unfolding of `penaltyBShort`. -/
theorem penaltyBShort_def
    (W : ℝ → ℝ → ℝ) (tNow dtHat tHzn κ v₀ aPrev aNext : ℝ) :
    penaltyBShort W tNow dtHat tHzn κ v₀ aPrev aNext =
      ∫ t in (tNow + dtHat)..tHzn,
        ∫ tFail in tNow..(valveTransitionTime tNow κ aPrev aNext),
          W t (familyTiming v₀ tNow κ aPrev aNext t tFail) :=
  rfl

/-- Short-horizon simplified `C`-region penalty integrating over `t ∈ [tNow + dtHat, tPlan]` and
`t ∈ [tPlan, tHzn]`. -/
noncomputable def penaltyCShort
    (W : ℝ → ℝ → ℝ) (tNow dtHat tPlan tHzn κ v₀ aPrev aNext : ℝ) : ℝ :=
  (∫ t in (tNow + dtHat)..tPlan,
    ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..t,
      W t (sigmaC v₀ aNext tFail t)) +
  (∫ t in tPlan..tHzn,
    ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..tPlan,
      W t (sigmaC v₀ aNext tFail t))

/-- Definitional unfolding of `penaltyCShort`. -/
theorem penaltyCShort_def
    (W : ℝ → ℝ → ℝ) (tNow dtHat tPlan tHzn κ v₀ aPrev aNext : ℝ) :
    penaltyCShort W tNow dtHat tPlan tHzn κ v₀ aPrev aNext =
      (∫ t in (tNow + dtHat)..tPlan,
        ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..t,
          W t (sigmaC v₀ aNext tFail t)) +
      (∫ t in tPlan..tHzn,
        ∫ tFail in (valveTransitionTime tNow κ aPrev aNext)..tPlan,
          W t (sigmaC v₀ aNext tFail t)) :=
  rfl

/-- Exact short-horizon remainder identity: when `valveTransitionTime tNow κ aPrev aNext ≤
tNow + dtHat ≤ tPlan ≤ tHzn`, the difference `(penaltyB + penaltyC) - (penaltyBShort +
penaltyCShort)` equals the double integral of `W(t, familyTiming ...)` over `t ∈ [tNow, tNow +
dtHat]` and `tFail ∈ [tNow, t]`. -/
theorem penaltyB_add_penaltyC_sub_short
    (W : ℝ → ℝ → ℝ) {tNow dtHat tPlan tHzn κ v₀ aPrev aNext : ℝ}
    (htNow : 0 ≤ tNow)
    (htValve : valveTransitionTime tNow κ aPrev aNext ≤ tNow + dtHat)
    (hdtHat : tNow + dtHat ≤ tPlan) (htHzn : tPlan ≤ tHzn)
    (hv : 0 ≤ v₀) (hκ : 0 < κ) (haPrev : aPrev < 0) (haNext : aNext < 0)
    (hW : ContinuousOn (Function.uncurry W)
      (Icc tNow tHzn ×ˢ Icc 0 (stoppingDist v₀ tPlan (max aPrev aNext)))) :
    penaltyB W tNow tHzn κ v₀ aPrev aNext +
        penaltyC W tNow tPlan tHzn κ v₀ aPrev aNext -
        (penaltyBShort W tNow dtHat tHzn κ v₀ aPrev aNext +
          penaltyCShort W tNow dtHat tPlan tHzn κ v₀ aPrev aNext) =
      ∫ t in tNow..(tNow + dtHat),
        ∫ tFail in tNow..t, W t (familyTiming v₀ tNow κ aPrev aNext t tFail) := by
  set tValve := valveTransitionTime tNow κ aPrev aNext
  set t₁ := tNow + dtHat
  have ht0v : tNow ≤ tValve := tNow_le_valveTransitionTime hκ
  have htv1 : tValve ≤ t₁ := htValve
  have ht1p : t₁ ≤ tPlan := hdtHat
  have htph : tPlan ≤ tHzn := htHzn
  have ht01 : tNow ≤ t₁ := le_trans ht0v htv1
  have htvp : tValve ≤ tPlan := le_trans htv1 ht1p
  have ht0p : tNow ≤ tPlan := le_trans ht01 ht1p
  have ht1h : t₁ ≤ tHzn := le_trans ht1p htph
  have htvh : tValve ≤ tHzn := le_trans htv1 ht1h
  let Φ : ℝ → ℝ → ℝ := fun t tFail => W t (familyTiming v₀ tNow κ aPrev aNext t tFail)
  have hΦc : ContinuousOn (Function.uncurry Φ) (Icc tNow tHzn ×ˢ Icc tNow tPlan) :=
    continuousOn_familyTiming_comp_nonneg W htNow hv hκ haPrev haNext hW
  have hΦ : IntegrableOn (Function.uncurry Φ) (Icc tNow tHzn ×ˢ Icc tNow tPlan) :=
    hΦc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hSplitB2 :
      penaltyB₂ W tNow tHzn κ v₀ aPrev aNext =
        (∫ t in tValve..t₁, ∫ tFail in tNow..tValve, Φ t tFail) +
          penaltyBShort W tNow dtHat tHzn κ v₀ aPrev aNext := by
    rw [penaltyB₂_def, penaltyBShort_def]
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact intervalIntegrable_inner_const hΦ htv1 ht0v
        (Icc_subset_Icc ht0v ht1h) (Icc_subset_Icc_right htvp)
    · exact intervalIntegrable_inner_const hΦ ht1h ht0v
        (Icc_subset_Icc_left ht01) (Icc_subset_Icc_right htvp)
  have hIntC1_01 : IntervalIntegrable
      (fun t => ∫ tFail in tValve..t, W t (sigmaC v₀ aNext tFail t)) volume tValve t₁ :=
    intervalIntegrable_sigmaC_upper W hκ hΦ htv1 le_rfl
      (Icc_subset_Icc ht0v ht1h) (Icc_subset_Icc ht0v ht1p)
  have hIntC1_1p : IntervalIntegrable
      (fun t => ∫ tFail in tValve..t, W t (sigmaC v₀ aNext tFail t)) volume t₁ tPlan :=
    intervalIntegrable_sigmaC_upper W hκ hΦ ht1p htv1
      (Icc_subset_Icc ht01 htph) (Icc_subset_Icc_left ht0v)
  have hSplitC1 :
      penaltyC₁ W tNow tPlan κ v₀ aPrev aNext =
        (∫ t in tValve..t₁, ∫ tFail in tValve..t, Φ t tFail) +
          (∫ t in t₁..tPlan, ∫ tFail in tValve..t, W t (sigmaC v₀ aNext tFail t)) := by
    rw [penaltyC₁_def, ← intervalIntegral.integral_add_adjacent_intervals hIntC1_01 hIntC1_1p]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le htv1] at ht
    refine intervalIntegral.integral_congr fun tFail htFail => ?_
    rw [uIcc_of_le ht.1] at htFail
    simp only [Φ, familyTiming_eq_sigmaC hκ htFail.1]
  have hCombineV1 :
      (∫ t in tValve..t₁, ∫ tFail in tNow..tValve, Φ t tFail) +
          (∫ t in tValve..t₁, ∫ tFail in tValve..t, Φ t tFail) =
        ∫ t in tValve..t₁, ∫ tFail in tNow..t, Φ t tFail := by
    have hIntB : IntervalIntegrable
        (fun t => ∫ tFail in tNow..tValve, Φ t tFail) volume tValve t₁ :=
      intervalIntegrable_inner_const hΦ htv1 ht0v
        (Icc_subset_Icc ht0v ht1h) (Icc_subset_Icc_right htvp)
    have hIntC : IntervalIntegrable
        (fun t => ∫ tFail in tValve..t, Φ t tFail) volume tValve t₁ :=
      intervalIntegrable_inner_upper hΦ htv1 le_rfl
        (Icc_subset_Icc ht0v ht1h) (Icc_subset_Icc ht0v ht1p)
    rw [← intervalIntegral.integral_add hIntB hIntC]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le htv1] at ht
    have hmem : t ∈ Icc tNow tHzn := ⟨le_trans ht0v ht.1, le_trans ht.2 ht1h⟩
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_slice_tFail hΦc hmem ht0v (Icc_subset_Icc_right htvp))
      (intervalIntegrable_slice_tFail hΦc hmem ht.1 (Icc_subset_Icc ht0v (le_trans ht.2 ht1p)))
  have hCombine01 :
      penaltyB₁ W tNow κ v₀ aPrev aNext +
          (∫ t in tValve..t₁, ∫ tFail in tNow..t, Φ t tFail) =
        ∫ t in tNow..t₁, ∫ tFail in tNow..t, Φ t tFail := by
    rw [penaltyB₁_def]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inner_upper hΦ ht0v le_rfl
        (Icc_subset_Icc_right htvh) (Icc_subset_Icc_right htvp))
      (intervalIntegrable_inner_upper hΦ htv1 ht0v
        (Icc_subset_Icc ht0v ht1h) (Icc_subset_Icc_right ht1p))
  rw [penaltyB_def, penaltyC_def, penaltyC₂_def, penaltyCShort_def, hSplitB2, hSplitC1]
  dsimp only [t₁, tValve] at hCombineV1 hCombine01 ⊢
  linarith [hCombineV1, hCombine01]

/-- Benchmark non-vacuity check on the reference scenario (`v₀ = 15 m/s`, `aPrev = -2.2 m/s²`,
`aNext = -3.0 m/s²`, `κ = 100 m/s³`, `tNow = 0 s`, `dtHat = 0.1 s`, `tPlan = 0.25 s`,
`tHzn = 10 s`, and admissible set `S = [-9, -1]`): verifies joint satisfiability of the Fubini
interchange, five-region domain decomposition, `A`-invariance, `aNext = aPrev` degeneracy, and
short-horizon remainder identity. -/
theorem benchmark_fubini_decomposition :
    let W : ℝ → ℝ → ℝ := fun t s => t + s
    expectedPenalty W 0 0.25 10 15 100 (-2.2) (-3.0) =
      penaltyA W 0 0.25 15 +
        penaltyB W 0 10 100 15 (-2.2) (-3.0) +
        penaltyC W 0 0.25 10 100 15 (-2.2) (-3.0) ∧
      (∀ aStar : ℝ,
        IsOptimalDeceleration W 0 0.25 10 15 100 (-2.2) (Icc (-9) (-1)) aStar ↔
          aStar ∈ Icc (-9 : ℝ) (-1) ∧
            IsMinOn (fun aNext =>
              penaltyB W 0 10 100 15 (-2.2) aNext +
                penaltyC W 0 0.25 10 100 15 (-2.2) aNext) (Icc (-9) (-1)) aStar) ∧
      penaltyB W 0 10 100 15 (-2.2) (-2.2) = 0 ∧
      penaltyB W 0 10 100 15 (-2.2) (-3.0) +
          penaltyC W 0 0.25 10 100 15 (-2.2) (-3.0) -
          (penaltyBShort W 0 0.1 10 100 15 (-2.2) (-3.0) +
            penaltyCShort W 0 0.1 0.25 10 100 15 (-2.2) (-3.0)) =
        ∫ t in (0 : ℝ)..(0 + 0.1),
          ∫ tFail in (0 : ℝ)..t, W t (familyTiming 15 0 100 (-2.2) (-3.0) t tFail) := by
  intro W
  have hWcont : Continuous (Function.uncurry W) := continuous_fst.add continuous_snd
  have htValve3 : valveTransitionTime 0 100 (-2.2) (-3.0) ≤ 0.25 := by
    rw [valveTransitionTime_def]
    norm_num
  have htValveShort : valveTransitionTime 0 100 (-2.2) (-3.0) ≤ 0 + 0.1 := by
    rw [valveTransitionTime_def]
    norm_num
  have htValveS : ∀ aNext ∈ Icc (-9 : ℝ) (-1), valveTransitionTime 0 100 (-2.2) aNext ≤ 0.25 := by
    intro aNext ha
    rw [valveTransitionTime_def]
    have habs : |aNext - (-2.2)| ≤ 6.8 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC W le_rfl htValve3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWcont.continuousOn
  · intro aStar
    exact isOptimalDeceleration_iff_isMinOn_penaltyB_add_penaltyC W Subset.rfl (by norm_num)
      le_rfl htValveS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hWcont.continuousOn
  · exact penaltyB_eq_zero_of_eq W rfl
  · exact penaltyB_add_penaltyC_sub_short W le_rfl htValveShort (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWcont.continuousOn

end Papers.arxiv_2405_08401
