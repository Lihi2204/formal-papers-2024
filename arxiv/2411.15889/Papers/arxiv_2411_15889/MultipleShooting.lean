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

public import Papers.arxiv_2411_15889.IntermediateState

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Module

/-!
# Repaired Multiple-Shooting Cost Decompositions and Subinterval Adjoint Targets

This module formalizes under standard Lean axioms the repaired time-parallel multiple-shooting
decompositions and shifted adjoint shooting targets for Getachew K. Befekadu, *"Further extensions
on the successive approximation method for hierarchical optimal control problems and its application
to learning"*, `arXiv:2411.15889v1`: trajectory semigroup restriction across subintervals, exact
follower and leader reduced-cost decompositions under initial node matching, global minimization of
the decomposed follower cost at an uncontrolled critical point, and exact directional-derivative
consistency of scaled subinterval follower costs with the shifted adjoint shooting target.

## Main declarations

* `Papers.«arxiv-2411.15889».eqOn_controlledTrajectory_subinterval`,
  `Papers.«arxiv-2411.15889».totalDecomposedFollowerCost_eq_followerReducedCost`,
  `Papers.«arxiv-2411.15889».totalDecomposedFollowerCost_min_of_gradient_zero`,
  `Papers.«arxiv-2411.15889».sum_subintervalLeaderCost_eq_leaderReducedCost`.
* `Papers.«arxiv-2411.15889».adjointShootingTarget`,
  `Papers.«arxiv-2411.15889».hasDerivAt_subintervalFollowerCost_adjointTarget`.

## Source correspondence

* Section 3.2 (`\label{S3.2}`–`\label{S3.2.2}`), `\label{Eq3.7}`–`\label{Eq3.10}`,
  `ALGORITHM - 2`.
-/

@[expose] public section

open Bornology Filter Function InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_15889

local notation "Euc[" p "]" => EuclideanSpace ℝ (Fin p)

/-! ### Subinterval trajectory restriction and repaired multiple-shooting decompositions -/

section MultipleShootingDecomposition

variable {p : ℕ}

private lemma div_timeStep_mul_timeStep_div {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    (T / timeStep T N) * (timeStep T N / T) = 1 := by
  rw [div_mul_div_comm, mul_comm T, div_self (mul_ne_zero (timeStep_pos hT hN).ne' hT.ne')]

/-- Semigroup restriction property of `controlledTrajectory`: on any `[c, d] ⊆ [a, b]`, starting
from `θ c` reproduces `θ` on `[c, d]`. -/
theorem eqOn_controlledTrajectory_subinterval {J₀ : Euc[p] → ℝ} {a b c d : ℝ} {L : ℝ≥0}
    {θ₀ : Euc[p]} {u : ℝ → Euc[p]} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hL : LipschitzWith L (gradient J₀)) (hu : IntegrableOn u (Icc a b) volume) :
    EqOn (controlledTrajectory J₀ c d (controlledTrajectory J₀ a b θ₀ u c) u)
      (controlledTrajectory J₀ a b θ₀ u) (Icc c d) := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  set θ := controlledTrajectory J₀ a b θ₀ u
  have hθ_cont := continuousOn_controlledTrajectory J₀ a b θ₀ u
  have hf_int := (isCaratheodoryLipschitzOn_controlledGrad hab hL hu).integrableOn_comp hθ_cont
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  refine (eqOn_controlledTrajectory_of_isControlledTrajectoryOn hcd hL (hu.mono_set hsub) ?_).symm
  rw [isControlledTrajectoryOn_iff_eq_add_intervalIntegral hcd hL (hu.mono_set hsub)]
  refine ⟨hθ_cont.mono hsub, fun t ht ↦ ?_⟩
  have hc_mem : c ∈ Icc a b := ⟨hac, hcd.trans hdb⟩
  have ht_mem : t ∈ Icc a b := hsub ht
  have h_at : θ t = θ₀ + ∫ s in a..t, (-gradient J₀ (θ s) + u s) :=
    controlledTrajectory_eq_add_intervalIntegral θ₀ hab hL hu t ht_mem
  have h_ac : θ c = θ₀ + ∫ s in a..c, (-gradient J₀ (θ s) + u s) :=
    controlledTrajectory_eq_add_intervalIntegral θ₀ hab hL hu c hc_mem
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr
      (hf_int.mono_set (Icc_subset_Icc_right hc_mem.2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf_int.mono_set (Icc_subset_Icc hac ht_mem.2)))] at h_at
  rw [h_at, h_ac, add_assoc]

private lemma integrableOn_splitControl_of_memLp {T : ℝ} {Ω₁ Ω₂ : Set ℝ} {u₁ u₂ : ℝ → Euc[p]}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hu₁ : IntegrableOn u₁ (Icc 0 T) volume)
    (hu₂ : MemLp u₂ 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn (splitControl Ω₁ Ω₂ u₁ u₂) (Icc 0 T) volume := by
  have hfin : Fact (volume (Icc 0 T) < ⊤) := ⟨measure_Icc_lt_top⟩
  have _ : IsFiniteMeasure (volume.restrict (Icc 0 T)) := isFiniteMeasure_restrict.mpr hfin.out.ne
  rw [splitControl_def]; exact (hu₁.indicator hΩ₁).add ((hu₂.integrable one_le_two).indicator hΩ₂)

/-- Repaired follower multiple-shooting decomposition: along the true trajectory grid nodes
`m_true k = θ (gridTime T N k)` under `u_lead = Ω₁.indicator u₁`, every subinterval trajectory
agrees with `θ`, every terminal defect norm vanishes, and `totalDecomposedFollowerCost` reproduces
`followerReducedCost`. -/
theorem totalDecomposedFollowerCost_eq_followerReducedCost {J₀ : Euc[p] → ℝ} {T α β : ℝ} {N : ℕ}
    {L : ℝ≥0} {Ω₁ Ω₂ : Set ℝ} (θ₀ : Euc[p]) {u₁ u₂ : ℝ → Euc[p]}
    (hT : 0 < T) (hN : 0 < N) (hL : LipschitzWith L (gradient J₀))
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hu₁ : IntegrableOn u₁ (Icc 0 T) volume)
    (hu₂ : MemLp u₂ 2 (volume.restrict (Icc 0 T))) :
    let θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)
    (∀ k < N,
      EqOn (controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1))
          (θ (gridTime T N k)) (fun t ↦ Ω₁.indicator u₁ t + Ω₂.indicator u₂ t))
        θ (Icc (gridTime T N k) (gridTime T N (k + 1))) ∧
      ‖θ (gridTime T N (k + 1)) - controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1))
          (θ (gridTime T N k)) (fun t ↦ Ω₁.indicator u₁ t + Ω₂.indicator u₂ t)
          (gridTime T N (k + 1))‖ = 0) ∧
    totalDecomposedFollowerCost J₀ T α β N Ω₂ (Ω₁.indicator u₁) u₂
      (fun k ↦ θ (gridTime T N k)) = followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ u₂ := by
  intro θ; have hus := integrableOn_splitControl_of_memLp hΩ₁ hΩ₂ hu₁ hu₂
  have hsub_eq : ∀ k < N, EqOn (controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1))
      (θ (gridTime T N k)) (fun t ↦ Ω₁.indicator u₁ t + Ω₂.indicator u₂ t))
      θ (Icc (gridTime T N k) (gridTime T N (k + 1))) := fun k hk ↦ by
    rw [funext fun t ↦ (splitControl_apply Ω₁ Ω₂ u₁ u₂ t).symm]
    exact eqOn_controlledTrajectory_subinterval (θ₀ := θ₀)
      (gridTime_mem_Icc hT.le hN (Nat.le_of_lt hk)).1
      (gridTime_le_gridTime N hT.le (Nat.le_succ k))
      (gridTime_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)).2 hL hus
  have hdef_zero : ∀ k < N, ‖θ (gridTime T N (k + 1)) -
      controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1))
        (θ (gridTime T N k)) (fun t ↦ Ω₁.indicator u₁ t + Ω₂.indicator u₂ t)
        (gridTime T N (k + 1))‖ = 0 := fun k hk ↦ by
    rw [hsub_eq k hk (right_mem_Icc.mpr (gridTime_le_gridTime N hT.le (Nat.le_succ k))),
      sub_self, norm_zero]
  refine ⟨fun k hk ↦ ⟨hsub_eq k hk, hdef_zero k hk⟩, ?_⟩
  rw [totalDecomposedFollowerCost_def, followerReducedCost_apply]
  have hterm : ∀ k ∈ Finset.range N,
      subintervalFollowerCost J₀ T α β N k Ω₂ (Ω₁.indicator u₁) u₂
        (θ (gridTime T N k)) (θ (gridTime T N (k + 1))) =
      (timeStep T N / T) * ∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
        ((α / 2) * ‖θ t‖ ^ 2 + (β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2) := by
    intro k hk; have hk_lt := Finset.mem_range.mp hk
    rw [subintervalFollowerCost_def, hdef_zero k hk_lt, zero_pow two_ne_zero, mul_zero, zero_add,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [hsub_eq k hk_lt (uIcc_of_le (gridTime_le_gridTime N hT.le (Nat.le_succ k)) ▸ ht),
      scaledWeight_def, scaledWeight_def]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have htot_int : IntegrableOn
      (fun t ↦ (α / 2) * ‖θ t‖ ^ 2 + (β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2) (Icc 0 T) volume :=
    Integrable.add ((((continuousOn_controlledTrajectory J₀ 0 T θ₀ _).norm.pow 2).const_mul
      (α / 2)).integrableOn_compact isCompact_Icc)
      (((MemLp.indicator hΩ₂.nullMeasurableSet hu₂).integrable_norm_pow two_ne_zero).const_mul
        (β / 2))
  rw [sum_intervalIntegral_gridTime (f := fun t ↦ (α / 2) * ‖θ t‖ ^ 2 +
      (β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2) hT.le hN htot_int,
    ← mul_assoc, div_timeStep_mul_timeStep_div hT hN, one_mul]

/-- At an uncontrolled critical point (`gradient J₀ 0 = 0`, `θ₀ = 0`, `u₁ = 0`, `u₂ = 0`) with
`0 ≤ α` and `0 ≤ β`, the true trajectory sequence `m_true = 0` achieves `followerReducedCost = 0`
and globally minimizes `totalDecomposedFollowerCost` over all sequences `m : ℕ → Euc[p]`. -/
theorem totalDecomposedFollowerCost_min_of_gradient_zero {J₀ : Euc[p] → ℝ} {T α β : ℝ} {N : ℕ}
    {L : ℝ≥0} {Ω₁ Ω₂ : Set ℝ} (hT : 0 < T) (hN : 0 < N) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL : LipschitzWith L (gradient J₀)) (hgrad0 : gradient J₀ 0 = 0)
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) :
    let m_true : ℕ → Euc[p] := fun k ↦
      controlledTrajectory J₀ 0 T 0 (splitControl Ω₁ Ω₂ 0 0) (gridTime T N k)
    followerReducedCost J₀ T α β Ω₁ Ω₂ 0 0 0 = 0 ∧
      totalDecomposedFollowerCost J₀ T α β N Ω₂ (Ω₁.indicator 0) 0 m_true = 0 ∧
      ∀ m : ℕ → Euc[p], totalDecomposedFollowerCost J₀ T α β N Ω₂ (Ω₁.indicator 0) 0 m_true ≤
        totalDecomposedFollowerCost J₀ T α β N Ω₂ (Ω₁.indicator 0) 0 m := by
  intro m_true
  have hsplit0 : splitControl Ω₁ Ω₂ (0 : ℝ → Euc[p]) 0 = 0 := by ext t; simp [splitControl_apply]
  have hz_int : IntegrableOn (0 : ℝ → Euc[p]) (Icc 0 T) volume := integrableOn_zero
  have hsol0 : IsControlledTrajectoryOn J₀ 0 T 0 (0 : ℝ → Euc[p]) (fun _ ↦ 0) :=
    (isControlledTrajectoryOn_iff_eq_add_intervalIntegral hT.le hL hz_int).mpr
      ⟨continuousOn_const, fun _ _ ↦ by simp [hgrad0]⟩
  have heq0 := eqOn_controlledTrajectory_of_isControlledTrajectoryOn hT.le hL hz_int hsol0
  have hred0 : followerReducedCost J₀ T α β Ω₁ Ω₂ 0 0 0 = 0 := by
    rw [followerReducedCost_apply, hsplit0]
    have hcongr : EqOn (fun t ↦ (α / 2) * ‖controlledTrajectory J₀ 0 T 0 0 t‖ ^ 2 +
        (β / 2) * ‖Ω₂.indicator (0 : ℝ → Euc[p]) t‖ ^ 2) (fun _ ↦ (0 : ℝ)) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; intro t ht; dsimp only; rw [← heq0 ht]; simp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have htot0 : totalDecomposedFollowerCost J₀ T α β N Ω₂ (Ω₁.indicator 0) 0 m_true = 0 := by
    rw [(totalDecomposedFollowerCost_eq_followerReducedCost (0 : Euc[p]) hT hN hL hΩ₁ hΩ₂
      hz_int (MemLp.zero (p := 2))).2, hred0]
  exact ⟨hred0, htot0, fun m ↦ htot0 ▸
    totalDecomposedFollowerCost_nonneg J₀ N Ω₂ (Ω₁.indicator 0) 0 m hT.le hα hβ⟩

/-- Repaired leader multiple-shooting cost identity: under initial node matching
`m_init = θ (gridTime T N k)` and `u_fol = Ω₂.indicator u₂`, the scaled sum of
`subintervalLeaderCost` across `k < N` equals `leaderReducedCost`. -/
theorem sum_subintervalLeaderCost_eq_leaderReducedCost {J₀ : Euc[p] → ℝ} {T : ℝ} {N : ℕ}
    {L : ℝ≥0} {Ω₁ Ω₂ : Set ℝ} (θ₀ : Euc[p]) {u₁ u₂ : ℝ → Euc[p]}
    (hT : 0 < T) (hN : 0 < N) (hL : LipschitzWith L (gradient J₀))
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hu₁ : IntegrableOn u₁ (Icc 0 T) volume) (hu₂ : IntegrableOn u₂ (Icc 0 T) volume) :
    (T / timeStep T N) * ∑ k ∈ Finset.range N,
      subintervalLeaderCost J₀ T N k Ω₁ u₁ (Ω₂.indicator u₂)
        (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂) (gridTime T N k)) =
      leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ u₁ u₂ := by
  set θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)
  have hus : IntegrableOn (splitControl Ω₁ Ω₂ u₁ u₂) (Icc 0 T) volume :=
    splitControl_def Ω₁ Ω₂ u₁ u₂ ▸ (hu₁.indicator hΩ₁).add (hu₂.indicator hΩ₂)
  have hterm : ∀ k ∈ Finset.range N,
      subintervalLeaderCost J₀ T N k Ω₁ u₁ (Ω₂.indicator u₂) (θ (gridTime T N k)) =
      (timeStep T N / T) * ∫ t in (gridTime T N k)..(gridTime T N (k + 1)), 2⁻¹ * ‖θ t‖ ^ 2 := by
    intro k hk; have hk_lt := Finset.mem_range.mp hk
    rw [subintervalLeaderCost_def, funext fun s ↦ (splitControl_apply Ω₁ Ω₂ u₁ u₂ s).symm,
      show timeStep T N / (2 * T) = (timeStep T N / T) * 2⁻¹ by ring,
      mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [eqOn_controlledTrajectory_subinterval (θ₀ := θ₀)
      (gridTime_mem_Icc hT.le hN (Nat.le_of_lt hk_lt)).1
      (gridTime_le_gridTime N hT.le (Nat.le_succ k))
      (gridTime_mem_Icc hT.le hN (Nat.succ_le_of_lt hk_lt)).2 hL hus
      (uIcc_of_le (gridTime_le_gridTime N hT.le (Nat.le_succ k)) ▸ ht)]
  have hθ_sq : IntegrableOn (fun t ↦ 2⁻¹ * ‖θ t‖ ^ 2) (Icc 0 T) volume :=
    (((continuousOn_controlledTrajectory J₀ 0 T θ₀ _).norm.pow 2).const_mul
      2⁻¹).integrableOn_compact isCompact_Icc
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_intervalIntegral_gridTime hT.le hN hθ_sq,
    leaderReducedCost_apply, ← mul_assoc, div_timeStep_mul_timeStep_div hT hN, one_mul]

end MultipleShootingDecomposition

/-! ### Variational trajectory derivative and repaired subinterval adjoint gradient -/

section SubintervalAdjointGradient

variable {p : ℕ}

/-- Shifted adjoint shooting target `θ(t_{k+1}) - (δ / T) • p₂(t_{k+1})` at the right endpoint of
subinterval `k`. -/
noncomputable def adjointShootingTarget (T : ℝ) (N : ℕ) (θ p₂ : ℝ → Euc[p]) (k : ℕ) : Euc[p] :=
  θ (gridTime T N (k + 1)) - (timeStep T N / T) • p₂ (gridTime T N (k + 1))
theorem adjointShootingTarget_def (T : ℝ) (N : ℕ) (θ p₂ : ℝ → Euc[p]) (k : ℕ) :
    adjointShootingTarget T N θ p₂ k =
      θ (gridTime T N (k + 1)) - (timeStep T N / T) • p₂ (gridTime T N (k + 1)) := rfl
@[simp, grind =] theorem adjointShootingTarget_apply (T : ℝ) (N : ℕ) (θ p₂ : ℝ → Euc[p]) (k : ℕ) :
    adjointShootingTarget T N θ p₂ k =
      θ (gridTime T N (k + 1)) - (T / (N : ℝ) / T) • p₂ (gridTime T N (k + 1)) := rfl

private lemma memLp_mono_Icc {a b c d : ℝ} {q : ℝ≥0∞} {f : ℝ → Euc[p]}
    (hsub : Icc c d ⊆ Icc a b) (hf : MemLp f q (volume.restrict (Icc a b))) :
    MemLp f q (volume.restrict (Icc c d)) := by
  have h := hf.restrict (Icc c d)
  rwa [Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub] at h
private lemma memLp_two_of_continuousOn {a b : ℝ} {f : ℝ → Euc[p]}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Icc a b)) := by
  have hfin : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  have _ : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict.mpr hfin.out.ne
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_Icc) M ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hM t ht
private lemma integrableOn_inner_of_memLp_two {a b : ℝ} {f g : ℝ → Euc[p]}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    IntegrableOn (fun t ↦ inner ℝ (f t) (g t)) (Icc a b) volume := by
  rw [funext fun t ↦ show inner ℝ (f t) (g t) =
    (1 / 4 : ℝ) * (‖(f + g) t‖ ^ 2 - ‖(f - g) t‖ ^ 2) by
    simp only [Pi.add_apply, Pi.sub_apply, norm_add_sq_real, norm_sub_sq_real]; ring]
  exact (Integrable.sub ((hf.add hg).integrable_norm_pow two_ne_zero)
    ((hf.sub hg).integrable_norm_pow two_ne_zero)).const_mul (1 / 4)
private lemma contDiff_one_gradient_of_contDiff_two {J₀ : Euc[p] → ℝ} (hJ₀ : ContDiff ℝ 2 J₀) :
    ContDiff ℝ 1 (gradient J₀) := by
  have hdiff : Differentiable ℝ J₀ := hJ₀.differentiable (by norm_num)
  have heq : gradient J₀ = fun x ↦ (toDual ℝ Euc[p]).symm (fderiv ℝ J₀ x) := funext fun x ↦ by
    have hf := congrArg (toDual ℝ Euc[p]).symm
      (hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt).fderiv
    rw [(toDual ℝ Euc[p]).symm_apply_apply] at hf; exact hf.symm
  rw [heq]; exact (toDual ℝ Euc[p]).symm.contDiff.comp (hJ₀.fderiv_right (m := 1) (by norm_num))
private lemma norm_gradient_sub_fderiv_le {J₀ : Euc[p] → ℝ} {x₁ x₂ : Euc[p]} {δ : ℝ}
    (hgrad : Differentiable ℝ (gradient J₀))
    (hbnd : ∀ z ∈ segment ℝ x₁ x₂, ‖fderiv ℝ (gradient J₀) z - fderiv ℝ (gradient J₀) x₁‖ ≤ δ) :
    ‖gradient J₀ x₂ - gradient J₀ x₁ - fderiv ℝ (gradient J₀) x₁ (x₂ - x₁)‖ ≤ δ * ‖x₂ - x₁‖ := by
  let g : Euc[p] → Euc[p] := fun z ↦ gradient J₀ z - fderiv ℝ (gradient J₀) x₁ z
  have hg_deriv : ∀ z ∈ segment ℝ x₁ x₂,
      HasFDerivWithinAt g (fderiv ℝ (gradient J₀) z - fderiv ℝ (gradient J₀) x₁)
        (segment ℝ x₁ x₂) z := fun z _ ↦
    ((hgrad z).hasFDerivAt.sub (fderiv ℝ (gradient J₀) x₁).hasFDerivAt).hasFDerivWithinAt
  have hmvt := (convex_segment x₁ x₂).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_deriv hbnd (left_mem_segment ℝ x₁ x₂) (right_mem_segment ℝ x₁ x₂)
  rwa [show g x₂ - g x₁ = gradient J₀ x₂ - gradient J₀ x₁ - fderiv ℝ (gradient J₀) x₁ (x₂ - x₁) by
    dsimp only [g]; rw [map_sub]; abel] at hmvt
private lemma controlledTrajectory_variation_remainder {J₀ : Euc[p] → ℝ} {a b : ℝ} {L : ℝ≥0}
    (x₀ : Euc[p]) {u₀ v : ℝ → Euc[p]} (hab : a ≤ b) (hJ₀ : ContDiff ℝ 2 J₀)
    (hL : LipschitzWith L (gradient J₀))
    (hu₀ : IntegrableOn u₀ (Icc a b) volume) (hv : IntegrableOn v (Icc a b) volume) :
    let x_base := controlledTrajectory J₀ a b x₀ u₀
    let A : ℝ → Euc[p] →L[ℝ] Euc[p] := fun t ↦ -fderiv ℝ (gradient J₀) (x_base t)
    ∃ y : ℝ → Euc[p], ContinuousOn y (Icc a b) ∧ y a = 0 ∧
      (∀ t ∈ Icc a b, y t = 0 + ∫ s in a..t, (A s (y s) + v s)) ∧
      (∃ C_v ≥ 0, ∀ (ε : ℝ), ∀ t ∈ Icc a b,
        ‖controlledTrajectory J₀ a b x₀ (fun s ↦ u₀ s + ε • v s) t - x_base t‖ ≤ |ε| * C_v) ∧
      ∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
        ‖controlledTrajectory J₀ a b x₀ (fun s ↦ u₀ s + ε • v s) t - x_base t - ε • y t‖ ≤
          δ * |ε| := by
  intro x_base A
  have hgrad_c1 := contDiff_one_gradient_of_contDiff_two hJ₀
  have hgrad_diff : Differentiable ℝ (gradient J₀) := hgrad_c1.differentiable (by norm_num)
  have hfderiv_cont : Continuous (fderiv ℝ (gradient J₀)) :=
    (hgrad_c1.fderiv_right (m := 0) (by norm_num)).continuous
  have hx_cont : ContinuousOn x_base (Icc a b) := continuousOn_controlledTrajectory J₀ a b x₀ u₀
  have hA_cont : ContinuousOn A (Icc a b) := (hfderiv_cont.comp_continuousOn hx_cont).neg
  have hA_norm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b) volume :=
    hA_cont.norm.integrableOn_compact isCompact_Icc
  have hlin := ODE.isCaratheodoryLipschitzOn_linear hab
    (hA_cont.aestronglyMeasurable measurableSet_Icc) hA_norm hv
  set y : ℝ → Euc[p] := hlin.forwardSol 0
  have hy_cont : ContinuousOn y (Icc a b) := hlin.continuousOn_forwardSol 0
  set C_v : ℝ := (∫ s in a..b, ‖v s‖) * Real.exp ((L : ℝ) * (b - a))
  have hCv_nn : 0 ≤ C_v := mul_nonneg
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _) (Real.exp_nonneg _)
  have hlip_ε : ∀ (ε : ℝ), ∀ t ∈ Icc a b,
      ‖controlledTrajectory J₀ a b x₀ (fun s ↦ u₀ s + ε • v s) t - x_base t‖ ≤ |ε| * C_v := by
    intro ε t ht
    have hu_ε : IntegrableOn (fun s ↦ u₀ s + ε • v s) (Icc a b) volume := hu₀.add (hv.smul ε)
    have hgr := norm_controlledTrajectory_sub_le x₀ x₀ hab hL hu_ε hu₀ t ht
    simp only [sub_self, norm_zero, zero_add, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs] at hgr
    have hint_le := intervalIntegral.integral_const_mul |ε| (fun s ↦ ‖v s‖) ▸
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hv.norm)) (abs_nonneg ε)
    have hexp_le : Real.exp ((L : ℝ) * (t - a)) ≤ Real.exp ((L : ℝ) * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (NNReal.coe_nonneg L))
    exact hgr.trans ((mul_le_mul hint_le hexp_le (Real.exp_nonneg _) (mul_nonneg (abs_nonneg ε)
      (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _))).trans_eq (mul_assoc _ _ _))
  refine ⟨y, hy_cont, hlin.forwardSol_initial 0, hlin.forwardSol_eq_add_intervalIntegral 0,
    ⟨C_v, hCv_nn, hlip_ε⟩, fun δ hδ ↦ ?_⟩
  obtain ⟨M_b, hM_b⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set K : Set Euc[p] := Metric.closedBall 0 (max M_b 0 + 1)
  have hunif : UniformContinuousOn (fderiv ℝ (gradient J₀)) K :=
    (isCompact_closedBall 0 _).uniformContinuousOn_of_continuous hfderiv_cont.continuousOn
  have hCv1_pos : 0 < C_v + 1 := by linarith
  set E_A : ℝ := (b - a + 1) * (C_v + 1) * Real.exp (∫ s in a..b, ‖A s‖)
  have hEA_pos : 0 < E_A := mul_pos (mul_pos (by linarith) hCv1_pos) (Real.exp_pos _)
  set δ₁ : ℝ := δ / E_A
  have hδ₁_pos : 0 < δ₁ := div_pos hδ hEA_pos
  obtain ⟨η_uc, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hunif δ₁ hδ₁_pos
  have hρ_pos : 0 < min (1 / (C_v + 1)) (η_uc / (C_v + 1)) :=
    lt_min (div_pos zero_lt_one hCv1_pos) (div_pos hη_pos hCv1_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ_pos] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hε_1 : |ε| * C_v < 1 := (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)).trans_lt
    ((mul_lt_mul_of_pos_right (lt_of_lt_of_le hε (min_le_left _ _)) hCv1_pos).trans_eq
      (one_div_mul_cancel hCv1_pos.ne'))
  have hε_η : |ε| * C_v < η_uc := (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)).trans_lt
    ((mul_lt_mul_of_pos_right (lt_of_lt_of_le hε (min_le_right _ _)) hCv1_pos).trans_eq
      (div_mul_cancel₀ η_uc hCv1_pos.ne'))
  set x_ε := controlledTrajectory J₀ a b x₀ (fun s ↦ u₀ s + ε • v s)
  have hx_ε_cont : ContinuousOn x_ε (Icc a b) :=
    continuousOn_controlledTrajectory J₀ a b x₀ (fun s ↦ u₀ s + ε • v s)
  set r : ℝ → Euc[p] := fun t ↦ x_ε t - x_base t - ε • y t
  have hr_cont : ContinuousOn r (Icc a b) := (hx_ε_cont.sub hx_cont).sub (hy_cont.const_smul ε)
  have hu_ε : IntegrableOn (fun s ↦ u₀ s + ε • v s) (Icc a b) volume := hu₀.add (hv.smul ε)
  have hf_ε_int : IntegrableOn (fun s ↦ -gradient J₀ (x_ε s) + (u₀ s + ε • v s)) (Icc a b) volume :=
    (isCaratheodoryLipschitzOn_controlledGrad hab hL hu_ε).integrableOn_comp hx_ε_cont
  have hf_0_int := (isCaratheodoryLipschitzOn_controlledGrad hab hL hu₀).integrableOn_comp hx_cont
  have hf_y_int : IntegrableOn (fun s ↦ ε • (A s (y s) + v s)) (Icc a b) volume :=
    (hlin.integrableOn_comp hy_cont).smul ε
  have hAr_int : IntegrableOn (fun s ↦ ‖A s‖ * ‖r s‖) (Icc a b) volume := by
    obtain ⟨M_r, hM_r⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont.norm
    refine (hA_norm.norm.mul_const (max M_r 0)).mono'
      (hA_norm.aestronglyMeasurable.mul (hr_cont.norm.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_norm]
    exact mul_le_mul_of_nonneg_left
      ((norm_norm (r s) ▸ hM_r s hs).trans (le_max_left M_r 0)) (norm_nonneg _)
  have hgr_in : ∀ t ∈ Icc a b,
      ‖r t‖ ≤ (δ₁ * C_v * (b - a) * |ε|) + ∫ s in a..t, ‖A s‖ * ‖r s‖ := by
    intro t ht; have hsub_t : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hi_ε := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hf_ε_int.mono_set hsub_t)
    have hi_0 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hf_0_int.mono_set hsub_t)
    have hi_y := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hf_y_int.mono_set hsub_t)
    have hr_eq : r t = ∫ s in a..t, ((-gradient J₀ (x_ε s) + (u₀ s + ε • v s)) -
        (-gradient J₀ (x_base s) + u₀ s) - ε • (A s (y s) + v s)) := by
      have hxε_eq : x_ε t = x₀ + ∫ s in a..t, (-gradient J₀ (x_ε s) + (u₀ s + ε • v s)) :=
        controlledTrajectory_eq_add_intervalIntegral x₀ hab hL hu_ε t ht
      have hx0_eq : x_base t = x₀ + ∫ s in a..t, (-gradient J₀ (x_base s) + u₀ s) :=
        controlledTrajectory_eq_add_intervalIntegral x₀ hab hL hu₀ t ht
      have hy_eq : y t = 0 + ∫ s in a..t, (A s (y s) + v s) :=
        hlin.forwardSol_eq_add_intervalIntegral 0 t ht
      dsimp only [r]
      rw [hxε_eq, hx0_eq, hy_eq, zero_add, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub hi_ε hi_0,
        ← intervalIntegral.integral_sub (hi_ε.sub hi_0) hi_y]
    have hpt : ∀ s ∈ Ioc a t, ‖(-gradient J₀ (x_ε s) + (u₀ s + ε • v s)) -
        (-gradient J₀ (x_base s) + u₀ s) - ε • (A s (y s) + v s)‖ ≤
        ‖A s‖ * ‖r s‖ + δ₁ * (|ε| * C_v) := by
      intro s hs; have hsb : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
      have halg : (-gradient J₀ (x_ε s) + (u₀ s + ε • v s)) - (-gradient J₀ (x_base s) + u₀ s) -
          ε • (A s (y s) + v s) = A s (r s) - (gradient J₀ (x_ε s) - gradient J₀ (x_base s) -
            fderiv ℝ (gradient J₀) (x_base s) (x_ε s - x_base s)) := by
        dsimp only [A, r]; rw [neg_apply, neg_apply, map_sub, map_sub, map_smul]; module
      rw [halg]
      have hrem_s : ‖gradient J₀ (x_ε s) - gradient J₀ (x_base s) -
          fderiv ℝ (gradient J₀) (x_base s) (x_ε s - x_base s)‖ ≤ δ₁ * (|ε| * C_v) := by
        refine (norm_gradient_sub_fderiv_le hgrad_diff fun z hz ↦ ?_).trans
          (mul_le_mul_of_nonneg_left (hlip_ε ε s hsb) hδ₁_pos.le)
        rcases hz with ⟨a₁, b₁, _, hb₁, hab₁, rfl⟩
        have hzb : (a₁ • x_base s + b₁ • x_ε s) - x_base s = b₁ • (x_ε s - x_base s) := by
          rw [show a₁ = 1 - b₁ by linarith]; module
        have hdist : ‖(a₁ • x_base s + b₁ • x_ε s) - x_base s‖ ≤ |ε| * C_v := by
          rw [hzb, norm_smul, Real.norm_of_nonneg hb₁]
          exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hlip_ε ε s hsb)
        have hx_mem : x_base s ∈ K := Metric.mem_closedBall.mpr (dist_zero_right (x_base s) ▸
          (hM_b s hsb).trans ((le_max_left M_b 0).trans (by linarith)))
        have hz_mem : a₁ • x_base s + b₁ • x_ε s ∈ K := Metric.mem_closedBall.mpr
          (dist_zero_right (a₁ • x_base s + b₁ • x_ε s) ▸
            (by abel_nf : a₁ • x_base s + b₁ • x_ε s =
              x_base s + ((a₁ • x_base s + b₁ • x_ε s) - x_base s)) ▸
            (norm_add_le _ _).trans (add_le_add ((hM_b s hsb).trans (le_max_left M_b 0))
              (hdist.trans hε_1.le)))
        rw [← dist_eq_norm]
        exact (hη_uc _ hz_mem _ hx_mem (by rw [dist_eq_norm]; exact hdist.trans_lt hε_η)).le
      exact (norm_sub_le _ _).trans (add_le_add ((A s).le_opNorm (r s)) hrem_s)
    have hi_Ar := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hAr_int.mono_set hsub_t)
    have hdom := intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall hpt)
      (hi_Ar.add intervalIntegrable_const)
    rw [← hr_eq, intervalIntegral.integral_add hi_Ar intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hdom
    have hta : t - a ≤ b - a := by linarith [ht.2]
    have hnn : 0 ≤ δ₁ * (|ε| * C_v) := by positivity
    linarith [mul_le_mul_of_nonneg_left hta hnn]
  have hgr_out := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hr_cont.norm hA_norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hgr_in
  intro t ht
  have hint_A := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hA_norm)
  have hc1 : C_v * (b - a) ≤ (C_v + 1) * (b - a + 1) := by nlinarith [hab]
  have hnn : 0 ≤ δ₁ * |ε| := by positivity
  calc ‖r t‖
    _ ≤ (δ₁ * C_v * (b - a) * |ε|) * Real.exp (∫ s in a..t, ‖A s‖) := hgr_out t ht
    _ ≤ (δ₁ * (C_v + 1) * (b - a + 1) * |ε|) * Real.exp (∫ s in a..b, ‖A s‖) :=
        mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hc1 hnn])
          (Real.exp_le_exp.mpr hint_A) (Real.exp_nonneg _) (by positivity)
    _ = (δ₁ * E_A) * |ε| := by dsimp only [E_A]; ring
    _ = δ * |ε| := by rw [div_mul_cancel₀ δ hEA_pos.ne']
private lemma hasDerivAt_controlledTrajectory_and_quad {J₀ : Euc[p] → ℝ} {a b c : ℝ} {L : ℝ≥0}
    (x₀ : Euc[p]) {u₀ v : ℝ → Euc[p]} (hab : a ≤ b) (hJ₀ : ContDiff ℝ 2 J₀)
    (hL : LipschitzWith L (gradient J₀))
    (hu₀ : IntegrableOn u₀ (Icc a b) volume) (hv : IntegrableOn v (Icc a b) volume) :
    let x_base := controlledTrajectory J₀ a b x₀ u₀
    let A : ℝ → Euc[p] →L[ℝ] Euc[p] := fun t ↦ -fderiv ℝ (gradient J₀) (x_base t)
    ∃ y : ℝ → Euc[p], ContinuousOn y (Icc a b) ∧ y a = 0 ∧
      (∀ t ∈ Icc a b, y t = 0 + ∫ s in a..t, (A s (y s) + v s)) ∧
      (∀ t ∈ Icc a b, HasDerivAt
        (fun ε : ℝ ↦ controlledTrajectory J₀ a b x₀ (fun s ↦ u₀ s + ε • v s) t) (y t) 0) ∧
      HasDerivAt (fun ε : ℝ ↦ ∫ t in a..b, (c / 2) *
          ‖controlledTrajectory J₀ a b x₀ (fun s ↦ u₀ s + ε • v s) t‖ ^ 2)
        (∫ t in a..b, inner ℝ (c • x_base t) (y t)) 0 := by
  intro x_base A
  obtain ⟨y, hy_cont, hy_a, hy_sol, ⟨C_v, hCv_nn, hlip_ε⟩, hrem⟩ :=
    controlledTrajectory_variation_remainder x₀ hab hJ₀ hL hu₀ hv
  set x_ε : ℝ → ℝ → Euc[p] := fun ε ↦ controlledTrajectory J₀ a b x₀ (fun s ↦ u₀ s + ε • v s)
  have hx0_eq : x_ε 0 = x_base := by dsimp only [x_ε, x_base]; congr 1; ext s; simp
  have hpt_deriv : ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ x_ε ε t) (y t) 0 := fun t ht ↦ by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.mpr fun η hη ↦ ?_
    filter_upwards [hrem η hη] with ε hε
    simpa only [zero_add, hx0_eq, Real.norm_eq_abs] using hε t ht
  refine ⟨y, hy_cont, hy_a, hy_sol, hpt_deriv, ?_⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.mpr fun η hη ↦ ?_
  have hx_cont : ContinuousOn x_base (Icc a b) := continuousOn_controlledTrajectory J₀ a b x₀ u₀
  obtain ⟨M_b, hM_b⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set K_c : ℝ := (|c| + 1) * (b - a + 1) * (max M_b 0 + C_v ^ 2 + 1)
  have hKc_pos : 0 < K_c := mul_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  set δ : ℝ := min 1 (η / (2 * K_c))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη (by positivity))
  filter_upwards [hrem δ hδ_pos, Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε_rem hε_ball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_ball
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs]
  change |((∫ t in a..b, (c / 2) * ‖x_ε ε t‖ ^ 2) - ∫ t in a..b, (c / 2) * ‖x_ε 0 t‖ ^ 2) -
    ε * ∫ t in a..b, inner ℝ (c • x_base t) (y t)| ≤ η * |ε|
  rw [hx0_eq]
  have hi_ε : IntervalIntegrable (fun t ↦ (c / 2) * ‖x_ε ε t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((((continuousOn_controlledTrajectory J₀ a b x₀
        (fun s ↦ u₀ s + ε • v s)).norm.pow 2).const_mul (c / 2)).integrableOn_compact isCompact_Icc)
  have hi_0 : IntervalIntegrable (fun t ↦ (c / 2) * ‖x_base t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((hx_cont.norm.pow 2).const_mul (c / 2)).integrableOn_compact isCompact_Icc)
  have hi_lin : IntervalIntegrable (fun t ↦ ε * inner ℝ (c • x_base t) (y t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn (hx_cont.const_smul c))
        (memLp_two_of_continuousOn hy_cont)).const_mul ε)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_ε hi_0,
    ← intervalIntegral.integral_sub (hi_ε.sub hi_0) hi_lin]
  have hpt : ∀ t ∈ Ioc a b,
      ‖(c / 2) * ‖x_ε ε t‖ ^ 2 - (c / 2) * ‖x_base t‖ ^ 2 - ε * inner ℝ (c • x_base t) (y t)‖ ≤
        (|c| + 1) * (max M_b 0 + C_v ^ 2 + 1) * δ * |ε| := by
    intro t ht; have htb := Ioc_subset_Icc_self ht
    have hid : (c / 2) * ‖x_ε ε t‖ ^ 2 - (c / 2) * ‖x_base t‖ ^ 2 -
        ε * inner ℝ (c • x_base t) (y t) = c * (inner ℝ (x_base t) (x_ε ε t - x_base t - ε • y t) +
          (1 / 2 : ℝ) * ‖x_ε ε t - x_base t‖ ^ 2) := by
      have hsq : ‖x_ε ε t‖ ^ 2 = ‖x_base t‖ ^ 2 + 2 * inner ℝ (x_base t) (x_ε ε t - x_base t) +
          ‖x_ε ε t - x_base t‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real (x_base t) (x_ε ε t - x_base t)
      simp only [hsq, inner_sub_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real]; ring
    rw [hid, Real.norm_eq_abs, abs_mul]
    have h1 := (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hM_b t htb).trans
      (le_max_left M_b 0)) (hε_rem t htb) (norm_nonneg _) (le_max_right M_b 0))
    have h2 : |(1 / 2 : ℝ) * ‖x_ε ε t - x_base t‖ ^ 2| ≤ C_v ^ 2 * (δ * |ε|) := by
      rw [abs_of_nonneg (by positivity)]
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) (hlip_ε ε t htb) 2
      have hε_sq := mul_le_mul_of_nonneg_right hε_ball.le (abs_nonneg ε)
      nlinarith [mul_le_mul_of_nonneg_left hε_sq (sq_nonneg C_v)]
    have hsum : |inner ℝ (x_base t) (x_ε ε t - x_base t - ε • y t) +
        (1 / 2 : ℝ) * ‖x_ε ε t - x_base t‖ ^ 2| ≤ (max M_b 0 + C_v ^ 2) * (δ * |ε|) :=
      ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hmul := mul_le_mul (show |c| ≤ |c| + 1 by linarith) hsum (abs_nonneg _) (by positivity)
    have hnn : 0 ≤ (|c| + 1) * (δ * |ε|) := by positivity
    nlinarith
  have hdom := intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hpt)
    (intervalIntegrable_const (μ := volume))
  rw [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hdom
  calc |∫ t in a..b, _|
    _ ≤ (b - a + 1) * ((|c| + 1) * (max M_b 0 + C_v ^ 2 + 1) * δ * |ε|) :=
        hdom.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = (K_c * δ) * |ε| := by dsimp only [K_c]; ring
    _ ≤ η * |ε| := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) hKc_pos.le).trans
          ((by field_simp [hKc_pos.ne'] : K_c * (η / (2 * K_c)) = η / 2).le.trans (by linarith)))
        (abs_nonneg ε)
private lemma hasDerivAt_integral_indicator_norm_sq {a b c : ℝ} {Ω : Set ℝ} {u η : ℝ → Euc[p]}
    (hab : a ≤ b) (hΩ : MeasurableSet Ω)
    (hu : MemLp u 2 (volume.restrict (Icc a b))) (hη : MemLp η 2 (volume.restrict (Icc a b))) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in a..b, (c / 2) * ‖Ω.indicator (u + ε • η) t‖ ^ 2)
      (∫ t in a..b, inner ℝ (Ω.indicator (fun s ↦ c • u s) t) (η t)) 0 := by
  set u_Ω := Ω.indicator u; set η_Ω := Ω.indicator η
  have hu_lp := MemLp.indicator hΩ.nullMeasurableSet hu
  have hη_lp := MemLp.indicator hΩ.nullMeasurableSet hη
  have hi_u := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((hu_lp.integrable_norm_pow two_ne_zero).const_mul (c / 2))
  have hi_η := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((hη_lp.integrable_norm_pow two_ne_zero).const_mul (c / 2))
  have hinner_pt : ∀ t, c * inner ℝ (u_Ω t) (η_Ω t) =
      inner ℝ (Ω.indicator (fun s ↦ c • u s) t) (η t) := fun t ↦ by
    by_cases ht : t ∈ Ω <;> simp [u_Ω, η_Ω, ht, inner_smul_left]
  have hi_in : IntervalIntegrable (fun t ↦ inner ℝ (Ω.indicator (fun s ↦ c • u s) t) (η t))
      volume a b := funext hinner_pt ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((integrableOn_inner_of_memLp_two hu_lp hη_lp).const_mul c)
  set I₀ : ℝ := ∫ t in a..b, (c / 2) * ‖u_Ω t‖ ^ 2
  set I₁ : ℝ := ∫ t in a..b, inner ℝ (Ω.indicator (fun s ↦ c • u s) t) (η t)
  set I₂ : ℝ := ∫ t in a..b, (c / 2) * ‖η_Ω t‖ ^ 2
  have hpoly : (fun ε : ℝ ↦ ∫ t in a..b, (c / 2) * ‖Ω.indicator (u + ε • η) t‖ ^ 2) =
      fun ε : ℝ ↦ (I₀ + ε * I₁) + ε ^ 2 * I₂ := funext fun ε ↦ by
    have hpt : (fun t ↦ (c / 2) * ‖Ω.indicator (u + ε • η) t‖ ^ 2) =
        fun t ↦ ((c / 2) * ‖u_Ω t‖ ^ 2 + ε * inner ℝ (Ω.indicator (fun s ↦ c • u s) t) (η t)) +
          ε ^ 2 * ((c / 2) * ‖η_Ω t‖ ^ 2) := funext fun t ↦ by
      have hind : Ω.indicator (u + ε • η) t = u_Ω t + ε • η_Ω t := by
        by_cases ht : t ∈ Ω <;> simp [u_Ω, η_Ω, ht]
      rw [hind, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, ← hinner_pt t]
      linear_combination (c / 2) * ‖η_Ω t‖ ^ 2 * sq_abs ε
    rw [hpt, intervalIntegral.integral_add (hi_u.add (hi_in.const_mul ε)) (hi_η.const_mul (ε ^ 2)),
      intervalIntegral.integral_add hi_u (hi_in.const_mul ε),
      show (∫ t in a..b, ε * inner ℝ (Ω.indicator (fun s ↦ c • u s) t) (η t)) = ε * I₁ from
        intervalIntegral.integral_const_mul _ _,
      show (∫ t in a..b, ε ^ 2 * ((c / 2) * ‖η_Ω t‖ ^ 2)) = ε ^ 2 * I₂ from
        intervalIntegral.integral_const_mul _ _]
  rw [hpoly]
  exact (((hasDerivAt_const (0 : ℝ) I₀).add ((hasDerivAt_id (0 : ℝ)).mul_const I₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const I₂)).congr_deriv (by ring)

private lemma hasDerivAt_weighted_endpoint_cost {J₀ : Euc[p] → ℝ} {a b w c_α c_β : ℝ}
    {L : ℝ≥0} {Ω₂ : Set ℝ} {u_lead u₂ η q : ℝ → Euc[p]} (m_init m_target : Euc[p])
    (hab : a ≤ b) (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀))
    (hΩ₂ : MeasurableSet Ω₂) (hlead : IntegrableOn u_lead (Icc a b) volume)
    (hu₂ : MemLp u₂ 2 (volume.restrict (Icc a b))) (hη : MemLp η 2 (volume.restrict (Icc a b)))
    (hq_cont : ContinuousOn q (Icc a b))
    (hq : ∀ t ∈ Icc a b,
      let θ_k := controlledTrajectory J₀ a b m_init (fun s ↦ u_lead s + Ω₂.indicator u₂ s)
      q t = w • (θ_k b - m_target) + ∫ s in t..b,
        (-(fderiv ℝ (gradient J₀) (θ_k s)).adjoint (q s) + c_α • θ_k s)) :
    HasDerivAt (fun ε : ℝ ↦
        let θ_ε := controlledTrajectory J₀ a b m_init
          (fun s ↦ u_lead s + Ω₂.indicator (u₂ + ε • η) s)
        (w / 2) * ‖m_target - θ_ε b‖ ^ 2 +
          ∫ t in a..b, ((c_α / 2) * ‖θ_ε t‖ ^ 2 + (c_β / 2) * ‖Ω₂.indicator (u₂ + ε • η) t‖ ^ 2))
      (∫ t in a..b, inner ℝ (Ω₂.indicator (fun s ↦ q s + c_β • u₂ s) t) (η t)) 0 := by
  have hfin : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  have _ : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict.mpr hfin.out.ne
  set u₀ : ℝ → Euc[p] := fun s ↦ u_lead s + Ω₂.indicator u₂ s
  have hu₀ : IntegrableOn u₀ (Icc a b) volume :=
    Integrable.add hlead ((hu₂.integrable one_le_two).indicator hΩ₂)
  have hv : IntegrableOn (Ω₂.indicator η) (Icc a b) volume :=
    (hη.integrable one_le_two).indicator hΩ₂
  set θ_k := controlledTrajectory J₀ a b m_init u₀
  have hθ_cont : ContinuousOn θ_k (Icc a b) := continuousOn_controlledTrajectory J₀ a b m_init u₀
  set A_k : ℝ → Euc[p] →L[ℝ] Euc[p] := fun t ↦ -fderiv ℝ (gradient J₀) (θ_k t)
  have hAk_cont : ContinuousOn A_k (Icc a b) :=
    (((contDiff_one_gradient_of_contDiff_two hJ₀).fderiv_right (m := 0)
      (by norm_num)).continuous.comp_continuousOn hθ_cont).neg
  obtain ⟨y_k, hyk_cont, hyk_a, hyk_sol, hd_pt, hd_quad⟩ :=
    hasDerivAt_controlledTrajectory_and_quad (c := c_α) m_init hab hJ₀ hL hu₀ hv
  have hd_def : HasDerivAt (fun ε : ℝ ↦ (w / 2) * ‖m_target -
        controlledTrajectory J₀ a b m_init (fun s ↦ u₀ s + ε • Ω₂.indicator η s) b‖ ^ 2)
      (inner ℝ (w • (θ_k b - m_target)) (y_k b)) 0 := by
    have hsub : HasDerivAt (fun ε : ℝ ↦ m_target -
        controlledTrajectory J₀ a b m_init (fun s ↦ u₀ s + ε • Ω₂.indicator η s) b) (-y_k b) 0 :=
      ((hasDerivAt_const (0 : ℝ) m_target).sub (hd_pt b (right_mem_Icc.mpr hab))).congr_deriv
        (zero_sub _)
    rw [funext fun ε ↦ show (w / 2) * ‖m_target - controlledTrajectory J₀ a b m_init
        (fun s ↦ u₀ s + ε • Ω₂.indicator η s) b‖ ^ 2 = (w / 2) * inner ℝ (m_target -
        controlledTrajectory J₀ a b m_init (fun s ↦ u₀ s + ε • Ω₂.indicator η s) b)
        (m_target - controlledTrajectory J₀ a b m_init (fun s ↦ u₀ s + ε • Ω₂.indicator η s) b) by
      rw [real_inner_self_eq_norm_sq]]
    refine ((hsub.inner ℝ hsub).const_mul (w / 2)).congr_deriv ?_
    rw [show (fun s ↦ u₀ s + (0 : ℝ) • Ω₂.indicator η s) = u₀ by ext s; simp]; dsimp only [θ_k]
    rw [inner_neg_left, inner_neg_right,
      real_inner_comm (m_target - controlledTrajectory J₀ a b m_init u₀ b) (y_k b),
      inner_sub_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real]; ring
  have hd_ctrl := hasDerivAt_integral_indicator_norm_sq (c := c_β) hab hΩ₂ hu₂ hη
  have hfun_eq : (fun ε : ℝ ↦
      let θ_ε := controlledTrajectory J₀ a b m_init
        (fun s ↦ u_lead s + Ω₂.indicator (u₂ + ε • η) s)
      (w / 2) * ‖m_target - θ_ε b‖ ^ 2 +
        ∫ t in a..b, ((c_α / 2) * ‖θ_ε t‖ ^ 2 + (c_β / 2) * ‖Ω₂.indicator (u₂ + ε • η) t‖ ^ 2)) =
      fun ε : ℝ ↦ ((w / 2) * ‖m_target - controlledTrajectory J₀ a b m_init
          (fun s ↦ u₀ s + ε • Ω₂.indicator η s) b‖ ^ 2 +
        ∫ t in a..b, (c_α / 2) *
          ‖controlledTrajectory J₀ a b m_init (fun s ↦ u₀ s + ε • Ω₂.indicator η s) t‖ ^ 2) +
        ∫ t in a..b, (c_β / 2) * ‖Ω₂.indicator (u₂ + ε • η) t‖ ^ 2 := funext fun ε ↦ by
    have hsp : (fun t ↦ u_lead t + Ω₂.indicator (u₂ + ε • η) t) =
        fun s ↦ u₀ s + ε • Ω₂.indicator η s := by
      ext s; by_cases hs : s ∈ Ω₂ <;> simp [u₀, hs, add_assoc]
    dsimp only; rw [hsp, add_assoc]; congr 1
    exact intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((((continuousOn_controlledTrajectory J₀ a b m_init
          (fun s ↦ u₀ s + ε • Ω₂.indicator η s)).norm.pow 2).const_mul _).integrableOn_compact
          isCompact_Icc))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (((MemLp.indicator hΩ₂.nullMeasurableSet (hu₂.add (hη.const_smul ε))).integrable_norm_pow
          two_ne_zero).const_mul _))
  have hqb : q b = w • (θ_k b - m_target) := by
    simpa only [intervalIntegral.integral_same, add_zero] using hq b (right_mem_Icc.mpr hab)
  have hq_adj : ∀ t ∈ Icc a b, q t = q b +
      ∫ s in t..b, ((A_k s).adjoint (q s) + c_α • θ_k s) := fun t ht ↦ by
    rw [hq t ht, hqb]; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [A_k, θ_k]; simp [map_neg]
  have hduality := ODE.inner_adjoint_sub_eq_integral hab
    (hAk_cont.aestronglyMeasurable measurableSet_Icc)
    (hAk_cont.norm.integrableOn_compact isCompact_Icc) hv
    ((hθ_cont.const_smul c_α).integrableOn_compact isCompact_Icc)
    hyk_cont hq_cont (fun t ht ↦ by rw [hyk_a]; exact hyk_sol t ht) hq_adj
  have hi_qv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn hq_cont)
      (MemLp.indicator hΩ₂.nullMeasurableSet hη))
  have hi_gy := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn (hθ_cont.const_smul c_α))
      (memLp_two_of_continuousOn hyk_cont))
  rw [hyk_a, inner_zero_right, sub_zero, intervalIntegral.integral_sub hi_qv hi_gy, hqb] at hduality
  dsimp only [Pi.smul_apply] at hduality
  rw [hfun_eq]; refine ((hd_def.add hd_quad).add hd_ctrl).congr_deriv ?_
  rw [show inner ℝ (w • (θ_k b - m_target)) (y_k b) + (∫ t in a..b, inner ℝ (c_α • θ_k t) (y_k t)) =
    ∫ t in a..b, inner ℝ (q t) (Ω₂.indicator η t) by linarith [hduality]]
  have hi_c : IntervalIntegrable
      (fun t ↦ inner ℝ (Ω₂.indicator (fun s ↦ c_β • u₂ s) t) (η t)) volume a b := by
    rw [show (fun t ↦ inner ℝ (Ω₂.indicator (fun s ↦ c_β • u₂ s) t) (η t)) =
      fun t ↦ c_β * inner ℝ (Ω₂.indicator u₂ t) (Ω₂.indicator η t) by
      ext t; by_cases ht : t ∈ Ω₂ <;> simp [ht, inner_smul_left]]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((integrableOn_inner_of_memLp_two (MemLp.indicator hΩ₂.nullMeasurableSet hu₂)
        (MemLp.indicator hΩ₂.nullMeasurableSet hη)).const_mul _)
  rw [← intervalIntegral.integral_add hi_qv hi_c]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  by_cases ht : t ∈ Ω₂ <;> simp [ht, inner_add_left]

/-- Repaired time-parallel subinterval adjoint and gradient theorem: when `m_init = θ(t_k)` and
`m_target = adjointShootingTarget T N θ p₂ k = θ(t_{k+1}) - (δ / T) • p₂(t_{k+1})`, the directional
derivative of `(T / δ) * subintervalFollowerCost` along any subinterval-supported perturbation
`η ∈ L^2([0, T])` coincides identically with the directional derivative of the global
`followerReducedCost`, and subtracting the known endpoint costate norms recovers
`followerReducedCost` across all subintervals. -/
theorem hasDerivAt_subintervalFollowerCost_adjointTarget {J₀ : Euc[p] → ℝ} {T α β : ℝ} {N k : ℕ}
    {L : ℝ≥0} {Ω₁ Ω₂ : Set ℝ} (θ₀ : Euc[p]) {u₁ u₂ η p₂ : ℝ → Euc[p]}
    (hT : 0 < T) (hN : 0 < N) (hk : k < N) (hJ₀ : ContDiff ℝ 2 J₀)
    (hL : LipschitzWith L (gradient J₀)) (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hu₁ : IntegrableOn u₁ (Icc 0 T) volume) (hu₂ : MemLp u₂ 2 (volume.restrict (Icc 0 T)))
    (hη : MemLp η 2 (volume.restrict (Icc 0 T)))
    (hsupp : ∀ t ∉ Icc (gridTime T N k) (gridTime T N (k + 1)), η t = 0)
    (hp₂_cont : ContinuousOn p₂ (Icc 0 T))
    (hp₂ : ∀ t ∈ Icc 0 T, p₂ t = ∫ s in t..T,
      (-(fderiv ℝ (gradient J₀)
        (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂) s)).adjoint (p₂ s) +
        α • controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂) s)) :
    let θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)
    HasDerivAt (fun ε : ℝ ↦ followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ (u₂ + ε • η))
      (∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
        inner ℝ (Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t) (η t)) 0 ∧
    HasDerivAt
      (fun ε : ℝ ↦ (T / timeStep T N) * subintervalFollowerCost J₀ T α β N k Ω₂
        (Ω₁.indicator u₁) (u₂ + ε • η) (θ (gridTime T N k)) (adjointShootingTarget T N θ p₂ k))
      (∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
        inner ℝ (Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t) (η t)) 0 ∧
    (T / timeStep T N) * ∑ j ∈ Finset.range N,
      (subintervalFollowerCost J₀ T α β N j Ω₂ (Ω₁.indicator u₁) u₂
          (θ (gridTime T N j)) (adjointShootingTarget T N θ p₂ j) -
        (timeStep T N ^ 2 / (2 * T ^ 2)) * ‖p₂ (gridTime T N (j + 1))‖ ^ 2) =
      followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ u₂ := by
  intro θ
  have hctrl_eq : ∀ v : ℝ → Euc[p], (fun s ↦ Ω₁.indicator u₁ s + Ω₂.indicator v s) =
      splitControl Ω₁ Ω₂ u₁ v := fun v ↦ funext fun s ↦ (splitControl_apply Ω₁ Ω₂ u₁ v s).symm
  have hglobal : HasDerivAt (fun ε : ℝ ↦ followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ (u₂ + ε • η))
      (∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
        inner ℝ (Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t) (η t)) 0 := by
    have hd0 := hasDerivAt_weighted_endpoint_cost (J₀ := J₀) (a := 0) (b := T) (w := 0)
      (c_α := α) (c_β := β) (Ω₂ := Ω₂) (u_lead := Ω₁.indicator u₁) (u₂ := u₂) (η := η) (q := p₂)
      θ₀ 0 hT.le hJ₀ hL hΩ₂ (hu₁.indicator hΩ₁) hu₂ hη hp₂_cont fun t ht ↦ by
        dsimp only; rw [hctrl_eq u₂, zero_smul, zero_add]; exact hp₂ t ht
    rw [show (fun ε : ℝ ↦
        let θ_ε := controlledTrajectory J₀ 0 T θ₀
          (fun s ↦ Ω₁.indicator u₁ s + Ω₂.indicator (u₂ + ε • η) s)
        ((0 : ℝ) / 2) * ‖(0 : Euc[p]) - θ_ε T‖ ^ 2 +
          ∫ t in 0..T, ((α / 2) * ‖θ_ε t‖ ^ 2 + (β / 2) * ‖Ω₂.indicator (u₂ + ε • η) t‖ ^ 2)) =
        fun ε : ℝ ↦ followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ (u₂ + ε • η) by
      ext ε; dsimp only; rw [hctrl_eq (u₂ + ε • η), zero_div, zero_mul, zero_add,
        followerReducedCost_apply]] at hd0
    refine hd0.congr_deriv ?_
    have hi_tot : IntegrableOn
        (fun t ↦ inner ℝ (Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t) (η t)) (Icc 0 T) volume := by
      rw [show (fun t ↦ inner ℝ (Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t) (η t)) =
        fun t ↦ inner ℝ (p₂ t + β • Ω₂.indicator u₂ t) (Ω₂.indicator η t) by
        ext t; by_cases ht : t ∈ Ω₂ <;> simp [ht]]
      exact integrableOn_inner_of_memLp_two
        ((memLp_two_of_continuousOn hp₂_cont).add
          ((MemLp.indicator hΩ₂.nullMeasurableSet hu₂).const_smul β))
        (MemLp.indicator hΩ₂.nullMeasurableSet hη)
    rw [← sum_intervalIntegral_gridTime hT.le hN hi_tot, Finset.sum_eq_single k]
    · intro j _ hjk; have hj_le := gridTime_le_gridTime N hT.le (Nat.le_succ j)
      have hae0 : ∀ᵐ t, t ∈ uIoc (gridTime T N j) (gridTime T N (j + 1)) →
          inner ℝ (Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t) (η t) = 0 := by
        filter_upwards [show ∀ᵐ t : ℝ, t ≠ gridTime T N (j + 1) by simp [ae_iff, measure_singleton]]
          with t hne ht_mem
        rw [uIoc_of_le hj_le] at ht_mem
        have hnot : t ∉ Icc (gridTime T N k) (gridTime T N (k + 1)) := fun htk ↦ by
          rcases lt_trichotomy j k with hlt | rfl | hgt
          · exact hne (le_antisymm ht_mem.2
              ((gridTime_le_gridTime N hT.le (Nat.succ_le_of_lt hlt)).trans htk.1))
          · exact hjk rfl
          · linarith [ht_mem.1, htk.2, gridTime_le_gridTime N hT.le (Nat.succ_le_of_lt hgt)]
        rw [hsupp t hnot, inner_zero_right]
      rw [intervalIntegral.integral_congr_ae hae0, intervalIntegral.integral_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  have htk_le := gridTime_le_gridTime N hT.le (Nat.le_succ k)
  have hsub_Icc : Icc (gridTime T N k) (gridTime T N (k + 1)) ⊆ Icc 0 T :=
    Icc_subset_Icc (gridTime_mem_Icc hT.le hN (Nat.le_of_lt hk)).1
      (gridTime_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)).2
  have hdecomp := totalDecomposedFollowerCost_eq_followerReducedCost (α := α) (β := β)
    θ₀ hT hN hL hΩ₁ hΩ₂ hu₁ hu₂
  have hsub_traj := (hdecomp.1 k hk).1
  have hlocal : HasDerivAt
      (fun ε : ℝ ↦ (T / timeStep T N) * subintervalFollowerCost J₀ T α β N k Ω₂
        (Ω₁.indicator u₁) (u₂ + ε • η) (θ (gridTime T N k)) (adjointShootingTarget T N θ p₂ k))
      (∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
        inner ℝ (Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t) (η t)) 0 := by
    set q_k : ℝ → Euc[p] := fun t ↦ (timeStep T N / T) • p₂ t
    have hd_raw := hasDerivAt_weighted_endpoint_cost (J₀ := J₀) (a := gridTime T N k)
      (b := gridTime T N (k + 1)) (w := 1) (c_α := scaledWeight T N α) (c_β := scaledWeight T N β)
      (Ω₂ := Ω₂) (u_lead := Ω₁.indicator u₁) (u₂ := u₂) (η := η) (q := q_k)
      (θ (gridTime T N k)) (adjointShootingTarget T N θ p₂ k) htk_le hJ₀ hL hΩ₂
      ((hu₁.indicator hΩ₁).mono_set hsub_Icc) (memLp_mono_Icc hsub_Icc hu₂)
      (memLp_mono_Icc hsub_Icc hη) ((hp₂_cont.mono hsub_Icc).const_smul (timeStep T N / T)) ?_
    · refine (hd_raw.const_mul (T / timeStep T N)).congr_deriv ?_
      have hfactor : (∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
          inner ℝ (Ω₂.indicator (fun s ↦ q_k s + scaledWeight T N β • u₂ s) t) (η t)) =
          (timeStep T N / T) * ∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
            inner ℝ (Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t) (η t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        by_cases ht : t ∈ Ω₂ <;>
          simp [q_k, ht, inner_add_left, inner_smul_left, mul_smul]; ring
      rw [hfactor, ← mul_assoc, div_timeStep_mul_timeStep_div hT hN, one_mul]
    · intro t ht θ_k; have ht_0T := hsub_Icc ht
      have hk1_0T := hsub_Icc (right_mem_Icc.mpr htk_le)
      have hfderiv_cont : Continuous (fderiv ℝ (gradient J₀)) :=
        ((contDiff_one_gradient_of_contDiff_two hJ₀).fderiv_right (m := 0) (by norm_num)).continuous
      have hθ_cont : ContinuousOn θ (Icc 0 T) := continuousOn_controlledTrajectory J₀ 0 T θ₀ _
      have hf_p : IntegrableOn (fun s ↦ -(fderiv ℝ (gradient J₀) (θ s)).adjoint (p₂ s) + α • θ s)
          (Icc 0 T) volume :=
        ((ContinuousOn.clm_apply (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
          (hfderiv_cont.comp_continuousOn hθ_cont)) hp₂_cont).neg.add
          (hθ_cont.const_smul α)).integrableOn_compact isCompact_Icc
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hf_p.mono_set (Icc_subset_Icc ht_0T.1 hk1_0T.2))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hk1_0T.2).mpr
        (hf_p.mono_set (Icc_subset_Icc_left hk1_0T.1))
      have hp_t := hp₂ t ht_0T
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← hp₂ _ hk1_0T,
        add_comm] at hp_t
      have hterm_q : (1 : ℝ) • (θ_k (gridTime T N (k + 1)) - adjointShootingTarget T N θ p₂ k) =
          q_k (gridTime T N (k + 1)) := by
        rw [one_smul]; change controlledTrajectory J₀ _ _ _ _ _ - _ = _
        rw [hsub_traj (right_mem_Icc.mpr htk_le), adjointShootingTarget_def]
        dsimp only [q_k]; abel
      rw [hterm_q]; dsimp only [q_k]; rw [hp_t, smul_add, ← intervalIntegral.integral_smul]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [show θ_k s = θ s from hsub_traj (Icc_subset_Icc_left ht.1 (uIcc_of_le ht.2 ▸ hs)),
        smul_add, smul_neg, map_smul, scaledWeight_def, mul_smul]
  refine ⟨hglobal, hlocal, ?_⟩
  rw [← hdecomp.2, totalDecomposedFollowerCost_def]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_eq := (hdecomp.1 j (Finset.mem_range.mp hj)).1
    (right_mem_Icc.mpr (gridTime_le_gridTime N hT.le (Nat.le_succ j)))
  rw [subintervalFollowerCost_def, subintervalFollowerCost_def, hj_eq, sub_self, norm_zero,
    zero_pow two_ne_zero, mul_zero, zero_add, adjointShootingTarget_def]
  rw [show θ (gridTime T N (j + 1)) - (timeStep T N / T) • p₂ (gridTime T N (j + 1)) -
    θ (gridTime T N (j + 1)) = -((timeStep T N / T) • p₂ (gridTime T N (j + 1))) by abel,
    norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg (timeStep_pos hT hN).le hT.le)]
  ring

end SubintervalAdjointGradient

end Papers.arxiv_2411_15889
