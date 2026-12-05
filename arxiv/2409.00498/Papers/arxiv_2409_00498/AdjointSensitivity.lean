module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian,
"An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers",
arXiv:2409.00498 (v1), https://arxiv.org/abs/2409.00498.
Original paper copyright (c) 2024 Wanyu Bian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2409_00498.VariationalFlow

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Time-Dependent Lipschitz ODEs, Co-State Trajectory, and Adjoint Sensitivity

This module establishes global existence and uniqueness on `[0, T]` for forward and backward
time-dependent globally state-Lipschitz ODEs, constructs the continuous-time Pontryagin co-state
trajectory `adjointTraj` and parameter-dependent state trajectory `controlStateTraj`, and proves
the continuous-time adjoint directional derivative identity `hasDerivAt_paramControlCost_ray` for
Wanyu Bian, *An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers*
(`arXiv:2409.00498v1`). All results are proved under standard Lean axioms.

## Main declarations

* `existsUnique_timeDepODE_forward`, `existsUnique_timeDepODE_backward`: global existence and
  uniqueness on `[0, T]` for forward and backward time-dependent state-Lipschitz ODEs.
* `adjointTraj`, `adjointTraj_terminal`, `hasDerivWithinAt_adjointTraj`,
  `hasDerivAt_adjointTraj_Ioo`, `eq_adjointTraj`: continuous-time Pontryagin co-state trajectory
  solving `p'(t) = -∇_x H(x(t); p(t); θ)` with terminal condition `p(T) = -∇Φ(x(T))`.
* `controlStateTraj`, `controlStateTraj_zero`, `continuous_controlStateTraj`,
  `hasDerivAt_controlStateTraj`, `eq_controlStateTraj`: global autonomous state trajectory
  solving `x'(t) = f(x(t), θ)` with `x(0) = x₀`.
* `hasDerivAt_paramControlCost_ray`: directional derivative of the Bolza control objective
  `J(θ) = Φ(x_θ(T)) + ∫ t in 0..T, r(x_θ(t), θ)` equals
  `-⟪∫ t in 0..T, ∇_θ H(x_θ(t); p_θ(t); θ), u⟫_ℝ`.

## Source correspondence

Corresponds to `ref.tex` (`arXiv:2409.00498v1`):
* Section 2, `(ODE)` and problem `(P)` (lines 150–160): `controlStateTraj`,
  `hasDerivAt_controlStateTraj`, `eq_controlStateTraj`.
* Section 3, `\label{theorem:pmp,eq:ode-p}` (lines 169–184): `adjointTraj`,
  `adjointTraj_terminal`, `hasDerivWithinAt_adjointTraj`, `eq_adjointTraj`,
  `hasDerivAt_paramControlCost_ray`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00498

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff NNReal

/-! ### 1. Time-Dependent Globally State-Lipschitz ODEs on `[0, T]` -/

section TimeDepODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma exists_timeDepODE_subinterval {g : ℝ → E → E} {tmin tmax : ℝ}
    (ht : tmin ≤ tmax) {K : ℝ≥0} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hg_cont : ∀ y : E, ContinuousOn (fun t ↦ g t y) (Icc tmin tmax))
    (hg_lip : ∀ t ∈ Icc tmin tmax, LipschitzWith K (g t))
    (hg_zero : ∀ t ∈ Icc tmin tmax, ‖g t 0‖ ≤ M₀)
    (hstep : 3 * ((K : ℝ) + 1) * (tmax - tmin) ≤ 1) (y₀ : E) :
    ∃ y : ℝ → E, y tmin = y₀ ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt y (g t (y t)) (Icc tmin tmax) t := by
  let C₀ : ℝ := ‖y₀‖ + M₀ + 1
  have hC₀ : 0 < C₀ := by positivity
  let a : ℝ≥0 := Real.toNNReal (2 * C₀)
  have ha : (a : ℝ) = 2 * C₀ := Real.coe_toNNReal _ (by positivity)
  let L : ℝ≥0 := Real.toNNReal ((K : ℝ) * (2 * C₀ + ‖y₀‖) + M₀)
  have hL : (L : ℝ) = (K : ℝ) * (2 * C₀ + ‖y₀‖) + M₀ := Real.coe_toNNReal _ (by positivity)
  have hPL : IsPicardLindelof g ⟨tmin, left_mem_Icc.mpr ht⟩ y₀ a 0 L K := by
    refine
      { lipschitzOnWith := fun t ht' ↦ (hg_lip t ht').lipschitzOnWith
        continuousOn := fun y _ ↦ hg_cont y
        norm_le := fun t ht' y hy ↦ ?_
        mul_max_le := ?_ }
    · have hy_norm : ‖y‖ ≤ 2 * C₀ + ‖y₀‖ := by
        have hd : ‖y - y₀‖ ≤ 2 * C₀ := by
          have hm := Metric.mem_closedBall.mp hy
          rw [dist_eq_norm, ha] at hm
          exact hm
        have htri : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - y₀) y₀
        linarith
      have hlip0 : ‖g t y - g t 0‖ ≤ (K : ℝ) * ‖y‖ := by
        have hl := (hg_lip t ht').dist_le_mul y 0
        simpa only [dist_eq_norm, sub_zero] using hl
      have htri2 : ‖g t y‖ ≤ ‖g t y - g t 0‖ + ‖g t 0‖ := by
        simpa [sub_add_cancel] using norm_add_le (g t y - g t 0) (g t 0)
      have hz0 := hg_zero t ht'
      rw [hL]
      nlinarith [NNReal.coe_nonneg K]
    · simp only [sub_self, max_eq_left (sub_nonneg.mpr ht), NNReal.coe_zero, sub_zero]
      rw [hL, ha]
      have hL_le : (K : ℝ) * (2 * C₀ + ‖y₀‖) + M₀ ≤ 3 * ((K : ℝ) + 1) * C₀ := by
        dsimp only [C₀]
        nlinarith [NNReal.coe_nonneg K, norm_nonneg y₀]
      calc
        ((K : ℝ) * (2 * C₀ + ‖y₀‖) + M₀) * (tmax - tmin)
            ≤ (3 * ((K : ℝ) + 1) * C₀) * (tmax - tmin) :=
              mul_le_mul_of_nonneg_right hL_le (sub_nonneg.mpr ht)
        _ = C₀ * (3 * ((K : ℝ) + 1) * (tmax - tmin)) := by ring
        _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hstep hC₀.le
        _ ≤ 2 * C₀ := by linarith
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Global existence and uniqueness on `[0, T]` (`0 ≤ T`) for the forward initial-value problem
`y(0) = y₀`, `y'(t) = g t (y t)` when `t ↦ g t y` is continuous on `[0, T]` and `g t` is
uniformly `K`-Lipschitz on `[0, T]`. -/
theorem existsUnique_timeDepODE_forward {g : ℝ → E → E} {T : ℝ} (hT : 0 ≤ T) {K : ℝ≥0}
    (hg_cont : ∀ y : E, ContinuousOn (fun t ↦ g t y) (Icc 0 T))
    (hg_lip : ∀ t ∈ Icc 0 T, LipschitzWith K (g t)) (y₀ : E) :
    ∃ y : ℝ → E,
      (y 0 = y₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt y (g t (y t)) (Icc 0 T) t) ∧
      ∀ y₂ : ℝ → E, y₂ 0 = y₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt y₂ (g t (y₂ t)) (Icc 0 T) t) →
        EqOn y₂ y (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont 0)
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hg_zero : ∀ t ∈ Icc 0 T, ‖g t 0‖ ≤ M₀ :=
    fun t ht ↦ (hM t ht).trans (le_max_left M 0)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * ((K : ℝ) + 1) * T)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let h : ℝ := T / (N : ℝ)
  have hh_nonneg : 0 ≤ h := div_nonneg hT hN_real.le
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hN_real.ne'
  have hstep : 3 * ((K : ℝ) + 1) * h ≤ 1 := by
    have hlt : 3 * ((K : ℝ) + 1) * T < (N : ℝ) :=
      hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
    have hmul : 3 * ((K : ℝ) + 1) * h * (N : ℝ) ≤ 1 * (N : ℝ) := by
      calc
        3 * ((K : ℝ) + 1) * h * (N : ℝ) = 3 * ((K : ℝ) + 1) * ((N : ℝ) * h) := by ring
        _ = 3 * ((K : ℝ) + 1) * T := by rw [hNh]
        _ ≤ 1 * (N : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hN_real
  have hstep_ind : ∀ k ≤ N, ∃ y : ℝ → E, y 0 = y₀ ∧
      ∀ t ∈ Icc 0 ((k : ℝ) * h), HasDerivWithinAt y (g t (y t)) (Icc 0 ((k : ℝ) * h)) t := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ y₀, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht
      subst ht
      have hsing : Icc (0 : ℝ) (↑(0 : ℕ) * h) = {0} := by simp
      dsimp only [HasDerivWithinAt, HasFDerivWithinAt]
      rw [hsing, nhdsWithin_singleton]
      constructor
      rw [Asymptotics.isLittleOTVS_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      rw [Filter.eventually_prod_iff]
      exact ⟨fun x ↦ x = 0, rfl, fun y ↦ y = 0, rfl, fun {_} hx {_} hy ↦ by simp [hx, hy]⟩
    | succ k ih =>
      obtain ⟨y_prev, hy_prev0, hy_prev⟩ := ih (Nat.le_of_succ_le hk)
      let a : ℝ := (k : ℝ) * h
      let b : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have hab : a ≤ b := by
        dsimp only [a, b]
        push_cast
        nlinarith
      have hbT : b ≤ T := by
        calc
          b ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_nonneg
          _ = T := hNh
      have hsub_Icc : Icc a b ⊆ Icc 0 T :=
        fun t ht ↦ ⟨(mul_nonneg (Nat.cast_nonneg k) hh_nonneg).trans ht.1, ht.2.trans hbT⟩
      have hba : 3 * ((K : ℝ) + 1) * (b - a) ≤ 1 := by
        have hdiff : b - a = h := by dsimp only [a, b]; push_cast; ring
        rwa [hdiff]
      obtain ⟨y_seg, hy_seg_a, hy_seg⟩ := exists_timeDepODE_subinterval hab hM₀
        (fun z ↦ (hg_cont z).mono hsub_Icc)
        (fun t ht ↦ hg_lip t (hsub_Icc ht))
        (fun t ht ↦ hg_zero t (hsub_Icc ht)) hba (y_prev a)
      let y_new : ℝ → E := fun t ↦ if t ≤ a then y_prev t else y_seg t
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hh_nonneg
      have hy_new_eq_prev : EqOn y_new y_prev (Icc 0 a) :=
        fun t ht ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot ht.2).elim
      have hy_new_eq_seg : EqOn y_new y_seg (Icc a b) := by
        intro t ht
        dsimp only [y_new]
        split_ifs with hle
        · have hta : t = a := le_antisymm hle ht.1
          rw [hta, hy_seg_a]
        · rfl
      refine ⟨y_new, ?_, ?_⟩
      · rw [hy_new_eq_prev (left_mem_Icc.mpr ha0), hy_prev0]
      · intro t ht
        have hunion : Icc 0 a ∪ Icc a b = Icc 0 b := Icc_union_Icc_eq_Icc ha0 hab
        rw [← hunion] at ht ⊢
        rcases ht with ht1 | ht2
        · have hd1 : HasDerivWithinAt y_new (g t (y_new t)) (Icc 0 a) t := by
            rw [hy_new_eq_prev ht1]
            exact (hy_prev t ht1).congr_of_eventuallyEq
              (eventuallyEq_of_mem self_mem_nhdsWithin hy_new_eq_prev) (hy_new_eq_prev ht1)
          rcases eq_or_lt_of_le ht1.2 with hta | hlt
          · have hmem : t ∈ Icc a b := by rw [hta]; exact left_mem_Icc.mpr hab
            have hd2 : HasDerivWithinAt y_new (g t (y_new t)) (Icc a b) t := by
              rw [hy_new_eq_seg hmem]
              exact (hy_seg t hmem).congr_of_eventuallyEq
                (eventuallyEq_of_mem self_mem_nhdsWithin hy_new_eq_seg) (hy_new_eq_seg hmem)
            exact hd1.union hd2
          · have hset_eq : (Icc 0 a ∪ Icc a b) ∩ Iio a = Ico 0 a := by
              ext s
              simp only [mem_inter_iff, mem_union, mem_Icc, mem_Iio, mem_Ico]
              constructor
              · rintro ⟨⟨hs0, _⟩ | ⟨hsa, _⟩, hlt_a⟩
                · exact ⟨hs0, hlt_a⟩
                · linarith
              · rintro ⟨hs0, hlt_a⟩
                exact ⟨Or.inl ⟨hs0, hlt_a.le⟩, hlt_a⟩
            have hmem : Iio a ∈ 𝓝[Icc 0 a ∪ Icc a b] t :=
              mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt)
            have hnhds_eq : 𝓝[Ico 0 a] t = 𝓝[Icc 0 a ∪ Icc a b] t := by
              rw [← hset_eq, inter_comm]
              exact nhdsWithin_inter_of_mem hmem
            have hd1_ico := hd1.mono Ico_subset_Icc_self
            dsimp only [HasDerivWithinAt, HasFDerivWithinAt] at hd1_ico ⊢
            rwa [hnhds_eq] at hd1_ico
        · have hd2 : HasDerivWithinAt y_new (g t (y_new t)) (Icc a b) t := by
            rw [hy_new_eq_seg ht2]
            exact (hy_seg t ht2).congr_of_eventuallyEq
              (eventuallyEq_of_mem self_mem_nhdsWithin hy_new_eq_seg) (hy_new_eq_seg ht2)
          rcases eq_or_lt_of_le ht2.1 with hat | hgt
          · have hmem : t ∈ Icc 0 a := by rw [← hat]; exact right_mem_Icc.mpr ha0
            have hd1 : HasDerivWithinAt y_new (g t (y_new t)) (Icc 0 a) t := by
              rw [hy_new_eq_prev hmem]
              exact (hy_prev t hmem).congr_of_eventuallyEq
                (eventuallyEq_of_mem self_mem_nhdsWithin hy_new_eq_prev) (hy_new_eq_prev hmem)
            exact hd1.union hd2
          · have hset_eq : (Icc 0 a ∪ Icc a b) ∩ Ioi a = Ioc a b := by
              ext s
              simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioi, mem_Ioc]
              constructor
              · rintro ⟨⟨_, hsa⟩ | ⟨_, hsb⟩, hgt_a⟩
                · linarith
                · exact ⟨hgt_a, hsb⟩
              · rintro ⟨hgt_a, hsb⟩
                exact ⟨Or.inr ⟨hgt_a.le, hsb⟩, hgt_a⟩
            have hmem : Ioi a ∈ 𝓝[Icc 0 a ∪ Icc a b] t :=
              mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt)
            have hnhds_eq : 𝓝[Ioc a b] t = 𝓝[Icc 0 a ∪ Icc a b] t := by
              rw [← hset_eq, inter_comm]
              exact nhdsWithin_inter_of_mem hmem
            have hd2_ioc := hd2.mono Ioc_subset_Icc_self
            dsimp only [HasDerivWithinAt, HasFDerivWithinAt] at hd2_ioc ⊢
            rwa [hnhds_eq] at hd2_ioc
  obtain ⟨y, hy0, hy⟩ := hstep_ind N le_rfl
  rw [hNh] at hy
  refine ⟨y, ⟨hy0, hy⟩, fun y₂ hy₂0 hy₂ t ht ↦ ?_⟩
  have hcont₁ : ContinuousOn y (Icc 0 T) := fun s hs ↦ (hy s hs).continuousWithinAt
  have hcont₂ : ContinuousOn y₂ (Icc 0 T) := fun s hs ↦ (hy₂ s hs).continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (K := K) (s := fun _ ↦ univ)
    (fun s hs ↦ (hg_lip s (Ico_subset_Icc_self hs)).lipschitzOnWith)
    hcont₂ (fun s hs ↦ by
      have hd := (hy₂ s (Ico_subset_Icc_self hs)).mono (Icc_subset_Icc_left hs.1)
      have hnhds : 𝓝[Icc s T] s = 𝓝[≥] s := by
        rw [← Ici_inter_Iic, inter_comm]
        exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hs.2))
      dsimp only [HasDerivWithinAt, HasFDerivWithinAt] at hd ⊢
      rwa [hnhds] at hd)
    (fun _ _ ↦ mem_univ _)
    hcont₁ (fun s hs ↦ by
      have hd := (hy s (Ico_subset_Icc_self hs)).mono (Icc_subset_Icc_left hs.1)
      have hnhds : 𝓝[Icc s T] s = 𝓝[≥] s := by
        rw [← Ici_inter_Iic, inter_comm]
        exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hs.2))
      dsimp only [HasDerivWithinAt, HasFDerivWithinAt] at hd ⊢
      rwa [hnhds] at hd)
    (fun _ _ ↦ mem_univ _)
    (hy₂0.trans hy0.symm) ht

/-- Global existence and uniqueness on `[0, T]` (`0 ≤ T`) for the backward terminal-value problem
`y(T) = y_T`, `y'(t) = g t (y t)` when `t ↦ g t y` is continuous on `[0, T]` and `g t` is
uniformly `K`-Lipschitz on `[0, T]`. -/
theorem existsUnique_timeDepODE_backward {g : ℝ → E → E} {T : ℝ} (hT : 0 ≤ T) {K : ℝ≥0}
    (hg_cont : ∀ y : E, ContinuousOn (fun t ↦ g t y) (Icc 0 T))
    (hg_lip : ∀ t ∈ Icc 0 T, LipschitzWith K (g t)) (y_T : E) :
    ∃ y : ℝ → E,
      (y T = y_T ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt y (g t (y t)) (Icc 0 T) t) ∧
      ∀ y₂ : ℝ → E, y₂ T = y_T →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt y₂ (g t (y₂ t)) (Icc 0 T) t) →
        EqOn y₂ y (Icc 0 T) := by
  let g_rev : ℝ → E → E := fun s z ↦ -g (T - s) z
  have hmap : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Icc 0 T) :=
    fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
  have hg_rev_cont : ∀ z : E, ContinuousOn (fun s ↦ g_rev s z) (Icc 0 T) := fun z ↦
    ((hg_cont z).comp (continuousOn_const.sub continuousOn_id) hmap).neg
  have hg_rev_lip : ∀ s ∈ Icc 0 T, LipschitzWith K (g_rev s) := fun s hs ↦
    (hg_lip (T - s) (hmap hs)).neg
  obtain ⟨z, ⟨hz0, hz⟩, hz_uniq⟩ :=
    existsUnique_timeDepODE_forward hT hg_rev_cont hg_rev_lip y_T
  let y : ℝ → E := fun t ↦ z (T - t)
  have hrev_deriv : ∀ {w : ℝ → E},
      (∀ t ∈ Icc 0 T, HasDerivWithinAt w (g t (w t)) (Icc 0 T) t) →
      ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r ↦ w (T - r)) (g_rev s (w (T - s))) (Icc 0 T) s := by
    intro w hw s hs
    have hsub : HasDerivWithinAt (fun r : ℝ ↦ T - r) (-1) (Icc 0 T) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 T)).const_sub T
    have hcomp := (hw (T - s) (hmap hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hsub hmap
    refine hcomp.congr_deriv ?_
    simp [g_rev]
  refine ⟨y, ⟨by simp [y, hz0], fun t ht ↦ ?_⟩, fun y₂ hy₂T hy₂ t ht ↦ ?_⟩
  · have hsub : HasDerivWithinAt (fun r : ℝ ↦ T - r) (-1) (Icc 0 T) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 T)).const_sub T
    have hcomp := (hz (T - t) (hmap ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hsub hmap
    refine hcomp.congr_deriv ?_
    simp [y, g_rev]
  · have huniq := hz_uniq (fun s ↦ y₂ (T - s)) (by simp [hy₂T]) (hrev_deriv hy₂) (hmap ht)
    simpa [y] using huniq

end TimeDepODE

/-! ### 2. Co-State Trajectory and Continuous-Time Adjoint Sensitivity -/

section CostateAndPMP

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

private noncomputable def adjointRHS (f : X × P → X) (r : X × P → ℝ) (x : ℝ → X) (θ : P)
    (t : ℝ) (p : X) : X :=
  -gradient (fun y ↦ controlHamiltonian f r y p θ) (x t)

omit [CompleteSpace P] in
private lemma adjointRHS_eq_adjoint_sub {f : X × P → X} {r : X × P → ℝ} {x : ℝ → X} {θ : P}
    (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r) (t : ℝ) (p : X) :
    adjointRHS f r x θ t p =
      -((fderiv ℝ (fun y ↦ f (y, θ)) (x t)).adjoint p - gradient (fun y ↦ r (y, θ)) (x t)) := by
  have hfx : DifferentiableAt ℝ (fun y ↦ f (y, θ)) (x t) :=
    (((hf.differentiable (by decide)) (x t, θ)).hasFDerivAt.comp (x t)
      (hasFDerivAt_prodMk_left (x t) θ)).differentiableAt
  have hrx : DifferentiableAt ℝ (fun y ↦ r (y, θ)) (x t) :=
    (((hr.differentiable (by decide)) (x t, θ)).hasFDerivAt.comp (x t)
      (hasFDerivAt_prodMk_left (x t) θ)).differentiableAt
  rw [adjointRHS, gradient_controlHamiltonian_state p hfx hrx]

omit [CompleteSpace P] in
private lemma exists_adjoint_lipschitz {f : X × P → X} {r : X × P → ℝ} {x : ℝ → X} {θ : P}
    {T : ℝ} (_hT : 0 ≤ T) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hx : ContinuousOn x (Icc 0 T)) :
    ∃ K : ℝ≥0,
      (∀ p : X, ContinuousOn (fun t ↦ adjointRHS f r x θ t p) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, LipschitzWith K (adjointRHS f r x θ t)) := by
  have hfx_cont : Continuous (fun z : X ↦ (fderiv ℝ (fun y ↦ f (y, θ)) z).adjoint) := by
    have hf_prod : Continuous (fun q : X × P ↦ fderiv ℝ f q) :=
      (contDiff_one_iff_fderiv.mp hf).2
    have hcomp : Continuous (fun z : X ↦
        (fderiv ℝ f (z, θ)).comp (ContinuousLinearMap.inl ℝ X P)) :=
      ((ContinuousLinearMap.compL ℝ X (X × P) X).flip
        (ContinuousLinearMap.inl ℝ X P)).continuous.comp
        (hf_prod.comp (continuous_id.prodMk continuous_const))
    have heq : (fun z : X ↦ fderiv ℝ (fun y ↦ f (y, θ)) z) =
        fun z : X ↦ (fderiv ℝ f (z, θ)).comp (ContinuousLinearMap.inl ℝ X P) :=
      funext fun z ↦ (((hf.differentiable (by decide)) (z, θ)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_left z θ) : HasFDerivAt (fun y ↦ f (y, θ)) _ z).fderiv
    have hadj : (fun z : X ↦ (fderiv ℝ (fun y ↦ f (y, θ)) z).adjoint) =
        fun z : X ↦ ContinuousLinearMap.adjoint
          ((fderiv ℝ f (z, θ)).comp (ContinuousLinearMap.inl ℝ X P)) :=
      funext fun z ↦ congrArg ContinuousLinearMap.adjoint (congrFun heq z)
    rw [hadj]
    exact (ContinuousLinearMap.adjoint : (X →L[ℝ] X) ≃ₗᵢ[ℝ] (X →L[ℝ] X)).continuous.comp hcomp
  have hrx_cont : Continuous (fun z : X ↦ gradient (fun y ↦ r (y, θ)) z) := by
    have hr_prod : Continuous (fun q : X × P ↦ fderiv ℝ r q) :=
      (contDiff_one_iff_fderiv.mp hr).2
    have hcomp : Continuous (fun z : X ↦
        (fderiv ℝ r (z, θ)).comp (ContinuousLinearMap.inl ℝ X P)) :=
      ((ContinuousLinearMap.compL ℝ X (X × P) ℝ).flip
        (ContinuousLinearMap.inl ℝ X P)).continuous.comp
        (hr_prod.comp (continuous_id.prodMk continuous_const))
    have heq : (fun z : X ↦ gradient (fun y ↦ r (y, θ)) z) =
        fun z : X ↦ (toDual ℝ X).symm
          ((fderiv ℝ r (z, θ)).comp (ContinuousLinearMap.inl ℝ X P)) := by
      ext z
      have hd : fderiv ℝ (fun y ↦ r (y, θ)) z =
          (fderiv ℝ r (z, θ)).comp (ContinuousLinearMap.inl ℝ X P) :=
        (((hr.differentiable (by decide)) (z, θ)).hasFDerivAt.comp z
          (hasFDerivAt_prodMk_left z θ) : HasFDerivAt (fun y ↦ r (y, θ)) _ z).fderiv
      rw [gradient, hd]
    rw [heq]
    exact (toDual ℝ X).symm.continuous.comp hcomp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfx_cont.comp_continuousOn hx)
  let K : ℝ≥0 := Real.toNNReal (max M 0)
  have hK : (K : ℝ) = max M 0 := Real.coe_toNNReal _ (le_max_right M 0)
  refine ⟨K, fun p ↦ ?_, fun t ht ↦ ?_⟩
  · have hfun : (fun t ↦ adjointRHS f r x θ t p) =
        fun t ↦ -((fderiv ℝ (fun y ↦ f (y, θ)) (x t)).adjoint p -
          gradient (fun y ↦ r (y, θ)) (x t)) :=
      funext fun t ↦ adjointRHS_eq_adjoint_sub hf hr t p
    rw [hfun]
    have happ : Continuous (fun A : X →L[ℝ] X ↦ A p) :=
      (ContinuousLinearMap.apply ℝ X p).continuous
    exact ((happ.comp_continuousOn (hfx_cont.comp_continuousOn hx)).sub
      (hrx_cont.comp_continuousOn hx)).neg
  · refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, adjointRHS_eq_adjoint_sub hf hr t p₁,
      adjointRHS_eq_adjoint_sub hf hr t p₂, hK]
    have hdiff : -((fderiv ℝ (fun y ↦ f (y, θ)) (x t)).adjoint p₁ -
          gradient (fun y ↦ r (y, θ)) (x t)) -
        -((fderiv ℝ (fun y ↦ f (y, θ)) (x t)).adjoint p₂ -
          gradient (fun y ↦ r (y, θ)) (x t)) =
        -((fderiv ℝ (fun y ↦ f (y, θ)) (x t)).adjoint (p₁ - p₂)) := by
      rw [map_sub]
      abel
    rw [hdiff, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _))

/-- Unique continuous-time Pontryagin co-state trajectory `p : ℝ → X` on `[0, T]` solving
`p'(t) = -∇_x H(x(t); p(t); θ)` with terminal condition `p(T) = -∇Φ(x(T))`. -/
noncomputable def adjointTraj (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T : ℝ) (x : ℝ → X) (θ : P) : ℝ → X := by
  classical
  exact if h : 0 ≤ T ∧ ContDiff ℝ 1 f ∧ ContDiff ℝ 1 r ∧ ContinuousOn x (Icc 0 T) then
    let ex := exists_adjoint_lipschitz (θ := θ) h.1 h.2.1 h.2.2.1 h.2.2.2
    (existsUnique_timeDepODE_backward h.1 ex.choose_spec.1 ex.choose_spec.2
      (-gradient Φ (x T))).choose
  else
    fun _ ↦ -gradient Φ (x T)

omit [CompleteSpace P] in
private lemma adjointTraj_spec (Φ : X → ℝ) {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X} (θ : P) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hx : ContinuousOn x (Icc 0 T)) :
    (adjointTraj Φ f r T x θ T = -gradient Φ (x T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (adjointTraj Φ f r T x θ)
        (-gradient (fun y ↦ controlHamiltonian f r y (adjointTraj Φ f r T x θ t) θ) (x t))
        (Icc 0 T) t) ∧
    ∀ p₂ : ℝ → X,
      p₂ T = -gradient Φ (x T) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt p₂
        (-gradient (fun y ↦ controlHamiltonian f r y (p₂ t) θ) (x t)) (Icc 0 T) t) →
      EqOn p₂ (adjointTraj Φ f r T x θ) (Icc 0 T) := by
  have _hcond : 0 ≤ T ∧ ContDiff ℝ 1 f ∧ ContDiff ℝ 1 r ∧ ContinuousOn x (Icc 0 T) :=
    ⟨hT, hf, hr, hx⟩
  rw [adjointTraj]
  split_ifs
  exact (existsUnique_timeDepODE_backward hT
    (exists_adjoint_lipschitz (θ := θ) hT hf hr hx).choose_spec.1
    (exists_adjoint_lipschitz (θ := θ) hT hf hr hx).choose_spec.2
    (-gradient Φ (x T))).choose_spec

omit [CompleteSpace P] in
/-- At terminal time `T`, `adjointTraj` satisfies `p(T) = -∇Φ(x(T))`. -/
@[simp, grind =]
theorem adjointTraj_terminal (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X} (θ : P) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hx : ContinuousOn x (Icc 0 T)) :
    adjointTraj Φ f r T x θ T = -gradient Φ (x T) :=
  (adjointTraj_spec Φ hT θ hf hr hx).1.1

omit [CompleteSpace P] in
/-- On `[0, T]`, `adjointTraj` solves the co-state differential equation
`p'(t) = -∇_x H(x(t); p(t); θ)` (`(ADJ)` in Pontryagin's Maximum Principle). -/
theorem hasDerivWithinAt_adjointTraj (Φ : X → ℝ) {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X} (θ : P) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hx : ContinuousOn x (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (adjointTraj Φ f r T x θ)
      (-gradient (fun y ↦ controlHamiltonian f r y (adjointTraj Φ f r T x θ t) θ) (x t))
      (Icc 0 T) t :=
  (adjointTraj_spec Φ hT θ hf hr hx).1.2 t ht

omit [CompleteSpace P] in
/-- On the open interval `(0, T)`, `adjointTraj` has ordinary two-sided derivative
`p'(t) = -∇_x H(x(t); p(t); θ)`. -/
theorem hasDerivAt_adjointTraj_Ioo (Φ : X → ℝ) {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X} (θ : P) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hx : ContinuousOn x (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (adjointTraj Φ f r T x θ)
      (-gradient (fun y ↦ controlHamiltonian f r y (adjointTraj Φ f r T x θ t) θ) (x t)) t :=
  (hasDerivWithinAt_adjointTraj Φ hT θ hf hr hx (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

omit [CompleteSpace P] in
/-- Uniqueness of the co-state trajectory on `[0, T]`: any continuous curve `p₂` on `[0, T]`
with `p₂(T) = -∇Φ(x(T))` and `p₂'(t) = -∇_x H(x(t); p₂(t); θ)` coincides with `adjointTraj` on
`[0, T]`. -/
theorem eq_adjointTraj {Φ : X → ℝ} {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X} {θ : P} (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hx : ContinuousOn x (Icc 0 T)) {p₂ : ℝ → X}
    (hp₂T : p₂ T = -gradient Φ (x T))
    (hp₂ : ∀ t ∈ Icc 0 T, HasDerivWithinAt p₂
      (-gradient (fun y ↦ controlHamiltonian f r y (p₂ t) θ) (x t)) (Icc 0 T) t) :
    EqOn p₂ (adjointTraj Φ f r T x θ) (Icc 0 T) :=
  (adjointTraj_spec Φ hT θ hf hr hx).2 p₂ hp₂T hp₂

/-- Global autonomous ODE solution trajectory `t ↦ x(t)` on `ℝ` for `x'(t) = f(x(t), θ)`,
`x(0) = x₀`, associated with a parameter-dependent globally state-Lipschitz drift `f`. -/
noncomputable def controlStateTraj (f : X × P → X)
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) (θ : P) : ℝ → X :=
  ODE.globalSolution (fun y ↦ f (y, θ))
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max (hLip θ).choose 1)) fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right _ _))]
      exact ((hLip θ).choose_spec x₁ x₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    x₀

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] in
@[simp, grind =]
theorem controlStateTraj_zero (f : X × P → X)
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) (θ : P) :
    controlStateTraj f hLip x₀ θ 0 = x₀ :=
  ODE.globalSolution_zero _ _ x₀

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] in
/-- Continuity of `controlStateTraj f hLip x₀ θ` on `ℝ`. -/
theorem continuous_controlStateTraj (f : X × P → X)
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) (θ : P) :
    Continuous (controlStateTraj f hLip x₀ θ) :=
  ODE.continuous_globalSolution_apply _ _ x₀

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] in
/-- At every `t : ℝ`, `controlStateTraj` solves `x'(t) = f(x(t), θ)`. -/
theorem hasDerivAt_controlStateTraj (f : X × P → X)
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) (θ : P) (t : ℝ) :
    HasDerivAt (controlStateTraj f hLip x₀ θ) (f (controlStateTraj f hLip x₀ θ t, θ)) t :=
  ODE.hasDerivAt_globalSolution _ _ x₀ t

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] in
/-- Uniqueness of `controlStateTraj`: any global solution `γ` of `γ(0) = x₀` and
`γ'(t) = f(γ(t), θ)` coincides with `controlStateTraj f hLip x₀ θ`. -/
theorem eq_controlStateTraj {f : X × P → X}
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    {x₀ : X} {θ : P} {γ : ℝ → X} (hγ₀ : γ 0 = x₀)
    (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t, θ)) t) :
    γ = controlStateTraj f hLip x₀ θ := by
  rw [controlStateTraj, ← hγ₀]
  exact ODE.eq_globalSolution _ _ hγ

omit [CompleteSpace X] [CompleteSpace P] in
private lemma exists_local_tube_lipschitz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × P → F} (hf : ContDiff ℝ 1 f)
    {x : ℝ → X} (hx : Continuous x) (θ : P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (δ Lx Lθ : ℝ), 0 < δ ∧ 0 ≤ Lx ∧ 0 ≤ Lθ ∧
      ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ {y₁ y₂ : X}, dist y₁ (x t) ≤ δ → dist y₂ (x t) ≤ δ →
        ∀ {θ₁ θ₂ : P}, dist θ₁ θ ≤ δ → dist θ₂ θ ≤ δ →
          ‖f (y₁, θ₁) - f (y₂, θ₂)‖ ≤ Lx * ‖y₁ - y₂‖ + Lθ * ‖θ₁ - θ₂‖ := by
  have hf_fderiv_cont : Continuous (fun q : X × P ↦ fderiv ℝ f q) :=
    (contDiff_one_iff_fderiv.mp hf).2
  let K : Set (X × P) := (x '' Icc 0 T) ×ˢ {θ}
  have hK_compact : IsCompact K := (isCompact_Icc.image hx).prod isCompact_singleton
  have hcover : ∀ q ∈ K, ∃ ρ > 0, ∃ M ≥ 0, ∀ z ∈ Metric.ball q ρ, ‖fderiv ℝ f z‖ ≤ M := by
    intro q _
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp (hf_fderiv_cont.continuousAt (x := q)) 1
      zero_lt_one
    refine ⟨ρ, hρ_pos, ‖fderiv ℝ f q‖ + 1, by positivity, fun z hz ↦ ?_⟩
    have hd : ‖fderiv ℝ f z - fderiv ℝ f q‖ < 1 := by simpa only [dist_eq_norm] using hρ hz
    have htri : ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z - fderiv ℝ f q‖ + ‖fderiv ℝ f q‖ := by
      simpa [sub_add_cancel] using norm_add_le (fderiv ℝ f z - fderiv ℝ f q) (fderiv ℝ f q)
    linarith
  choose ρ hρ_pos M hM_nonneg hM_bound using hcover
  obtain ⟨tfin, htfin⟩ := hK_compact.elim_finite_subcover
    (fun q : K ↦ Metric.ball q.1 (ρ q.1 q.2 / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hρ_pos q hq))⟩)
  have htfin_ne : tfin.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hmem := htfin (⟨⟨0, left_mem_Icc.mpr hT, rfl⟩, rfl⟩ : (x 0, θ) ∈ K)
    simp [hne] at hmem
  let δ₀ : ℝ := tfin.inf' htfin_ne (fun q ↦ ρ q.1 q.2 / 2)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ half_pos (hρ_pos q.1 q.2)
  let Bmax : ℝ := tfin.sup' htfin_ne (fun q ↦ M q.1 q.2)
  obtain ⟨q₀, hq₀⟩ := htfin_ne
  have hBmax_nonneg : 0 ≤ Bmax :=
    (hM_nonneg q₀.1 q₀.2).trans (Finset.le_sup' (f := fun q : K ↦ M q.1 q.2) hq₀)
  refine ⟨δ₀, Bmax, Bmax, hδ₀_pos, hBmax_nonneg, hBmax_nonneg, ?_⟩
  intro t ht y₁ y₂ hy₁ hy₂ θ₁ θ₂ hθ₁ hθ₂
  have hcov := htfin (⟨⟨t, ht, rfl⟩, rfl⟩ : (x t, θ) ∈ K)
  rw [Set.mem_iUnion] at hcov
  obtain ⟨q, hcov⟩ := hcov
  rw [Set.mem_iUnion] at hcov
  obtain ⟨hq_fin, hq_ball⟩ := hcov
  have hδ₀_le : δ₀ ≤ ρ q.1 q.2 / 2 := Finset.inf'_le _ hq_fin
  have hB_le : M q.1 q.2 ≤ Bmax := Finset.le_sup' (f := fun q : K ↦ M q.1 q.2) hq_fin
  have hball_sub : Metric.closedBall (x t, θ) δ₀ ⊆ Metric.ball q.1 (ρ q.1 q.2) := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball]
    have h1 : dist w (x t, θ) ≤ ρ q.1 q.2 / 2 := hw.trans hδ₀_le
    have h2 : dist (x t, θ) q.1 < ρ q.1 q.2 / 2 := Metric.mem_ball.mp hq_ball
    linarith [dist_triangle w (x t, θ) q.1]
  have hz₁ : (y₁, θ₁) ∈ Metric.closedBall (x t, θ) δ₀ := by
    rw [Metric.mem_closedBall, Prod.dist_eq]; exact max_le hy₁ hθ₁
  have hz₂ : (y₂, θ₂) ∈ Metric.closedBall (x t, θ) δ₀ := by
    rw [Metric.mem_closedBall, Prod.dist_eq]; exact max_le hy₂ hθ₂
  have hconv := (convex_closedBall (x t, θ) δ₀).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hf.differentiable (by decide)) z)
    (fun z hz ↦ (hM_bound q.1 q.2 z (hball_sub hz)).trans hB_le) hz₂ hz₁
  have hprod_norm : ‖(y₁, θ₁) - (y₂, θ₂)‖ ≤ ‖y₁ - y₂‖ + ‖θ₁ - θ₂‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc
    ‖f (y₁, θ₁) - f (y₂, θ₂)‖ ≤ Bmax * ‖(y₁, θ₁) - (y₂, θ₂)‖ := hconv
    _ ≤ Bmax * (‖y₁ - y₂‖ + ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left hprod_norm hBmax_nonneg
    _ = Bmax * ‖y₁ - y₂‖ + Bmax * ‖θ₁ - θ₂‖ := by ring

private lemma exists_tube_fderiv_diff_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g)
    {γ : ℝ → E} (hγ : Continuous γ) {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ ρ > 0, ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ {z : E}, dist z (γ t) ≤ ρ →
      ‖fderiv ℝ g z - fderiv ℝ g (γ t)‖ ≤ η := by
  have hg_cont : Continuous (fun q : E ↦ fderiv ℝ g q) := (contDiff_one_iff_fderiv.mp hg).2
  let K : Set E := γ '' Icc 0 T
  have hK_compact : IsCompact K := isCompact_Icc.image hγ
  have hcover : ∀ q ∈ K, ∃ r > 0, ∀ z ∈ Metric.ball q r, ‖fderiv ℝ g z - fderiv ℝ g q‖ < η / 2 := by
    intro q _
    obtain ⟨r, hr, hbound⟩ :=
      Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := q)) (η / 2) (half_pos hη)
    exact ⟨r, hr, fun z hz ↦ by simpa only [dist_eq_norm] using hbound hz⟩
  choose r hr_pos hr_bound using hcover
  obtain ⟨tfin, htfin⟩ := hK_compact.elim_finite_subcover
    (fun q : K ↦ Metric.ball q.1 (r q.1 q.2 / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_pos q hq))⟩)
  have htfin_ne : tfin.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hmem := htfin (⟨0, left_mem_Icc.mpr hT, rfl⟩ : γ 0 ∈ K)
    simp [hne] at hmem
  let ρ₀ : ℝ := tfin.inf' htfin_ne (fun q ↦ r q.1 q.2 / 2)
  have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ half_pos (hr_pos q.1 q.2)
  refine ⟨ρ₀, hρ₀_pos, fun {t} ht {z} hz ↦ ?_⟩
  have hcov := htfin (⟨t, ht, rfl⟩ : γ t ∈ K)
  rw [Set.mem_iUnion] at hcov
  obtain ⟨q, hcov⟩ := hcov
  rw [Set.mem_iUnion] at hcov
  obtain ⟨hq_fin, hq_ball⟩ := hcov
  have hρ₀_le : ρ₀ ≤ r q.1 q.2 / 2 := Finset.inf'_le _ hq_fin
  have hγt_ball : γ t ∈ Metric.ball q.1 (r q.1 q.2) :=
    Metric.ball_subset_ball (half_le_self (hr_pos q.1 q.2).le) hq_ball
  have hz_ball : z ∈ Metric.ball q.1 (r q.1 q.2) := by
    rw [Metric.mem_ball] at hq_ball ⊢
    linarith [hz.trans hρ₀_le, dist_triangle z (γ t) q.1]
  have h1 := hr_bound q.1 q.2 z hz_ball
  have h2 := hr_bound q.1 q.2 (γ t) hγt_ball
  have htri : ‖fderiv ℝ g z - fderiv ℝ g (γ t)‖ ≤
      ‖fderiv ℝ g z - fderiv ℝ g q.1‖ + ‖fderiv ℝ g q.1 - fderiv ℝ g (γ t)‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      (fderiv ℝ g z - fderiv ℝ g q.1) (fderiv ℝ g q.1 - fderiv ℝ g (γ t))
  rw [norm_sub_rev (fderiv ℝ g q.1) (fderiv ℝ g (γ t))] at htri
  linarith

/-- **Continuous-time adjoint directional derivative identity** for Problem `(P)`: for `0 ≤ T`,
`C^1` terminal cost `Φ`, `C^1` running cost `r`, and `C^1` globally state-Lipschitz drift `f`, the
directional derivative of `J(θ) = Φ(x_θ(T)) + ∫ t in 0..T, r(x_θ(t), θ)` along `u` equals
`-⟪∫ t in 0..T, ∇_θ H(x_θ(t); p_θ(t); θ), u⟫_ℝ`. -/
theorem hasDerivAt_paramControlCost_ray {Φ : X → ℝ} {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) (θ u : P) :
    let x : P → ℝ → X := controlStateTraj f hLip x₀
    let p : ℝ → X := adjointTraj Φ f r T (x θ) θ
    HasDerivAt (fun s : ℝ ↦ paramControlCost Φ r T (x (θ + s • u)) (θ + s • u))
      (-inner ℝ (∫ t in (0 : ℝ)..T,
        gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ) u) 0 := by
  intro x p
  have hxθ_cont : Continuous (x θ) := continuous_controlStateTraj f hLip x₀ θ
  have hxθ_deriv : ∀ t : ℝ, HasDerivAt (x θ) (f (x θ t, θ)) t :=
    hasDerivAt_controlStateTraj f hLip x₀ θ
  obtain ⟨δ, Lx, Lθ, hδ_pos, hLx_nonneg, hLθ_nonneg, htube_lip⟩ :=
    exists_local_tube_lipschitz (f := f) hf hxθ_cont θ hT
  let KL : ℝ≥0 := Real.toNNReal Lx
  have hKL : (KL : ℝ) = Lx := Real.coe_toNNReal Lx hLx_nonneg
  -- Step 1: Linearized variational trajectory `v(t)` on `[0, T]`.
  let fx_op (t : ℝ) : X →L[ℝ] X := fderiv ℝ (fun y ↦ f (y, θ)) (x θ t)
  let fθ_vec (t : ℝ) : X := fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ u
  let g_var : ℝ → X → X := fun t v ↦ fx_op t v + fθ_vec t
  have hfx_cont : Continuous fx_op := by
    have hf_prod : Continuous (fun q : X × P ↦ fderiv ℝ f q) :=
      (contDiff_one_iff_fderiv.mp hf).2
    have heq : fx_op = fun t ↦ (fderiv ℝ f (x θ t, θ)).comp (ContinuousLinearMap.inl ℝ X P) :=
      funext fun t ↦ (((hf.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp (x θ t)
        (hasFDerivAt_prodMk_left (x θ t) θ) :
        HasFDerivAt (fun y ↦ f (y, θ)) _ (x θ t)).fderiv
    have hfx_eq : fx_op = fun t ↦
        ((ContinuousLinearMap.compL ℝ X (X × P) X).flip (ContinuousLinearMap.inl ℝ X P))
          (fderiv ℝ f (x θ t, θ)) :=
      funext fun t ↦ congrFun heq t
    rw [hfx_eq]
    exact ((ContinuousLinearMap.compL ℝ X (X × P) X).flip
      (ContinuousLinearMap.inl ℝ X P)).continuous.comp
      (hf_prod.comp (hxθ_cont.prodMk continuous_const))
  have hfθ_cont : Continuous fθ_vec := by
    have hf_prod : Continuous (fun q : X × P ↦ fderiv ℝ f q) :=
      (contDiff_one_iff_fderiv.mp hf).2
    have heq : fθ_vec = fun t ↦
        ((ContinuousLinearMap.compL ℝ P (X × P) X).flip (ContinuousLinearMap.inr ℝ X P))
          (fderiv ℝ f (x θ t, θ)) u := by
      ext t
      have hd : fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ =
          (fderiv ℝ f (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P) :=
        (((hf.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_right (x θ t) θ) :
          HasFDerivAt (fun ξ ↦ f (x θ t, ξ)) _ θ).fderiv
      simp only [fθ_vec, hd, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ X u).continuous.comp
      (((ContinuousLinearMap.compL ℝ P (X × P) X).flip
        (ContinuousLinearMap.inr ℝ X P)).continuous.comp
        (hf_prod.comp (hxθ_cont.prodMk continuous_const)))
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hfx_cont.continuousOn
  let Kv : ℝ≥0 := Real.toNNReal (max Mv 0)
  have hKv : (Kv : ℝ) = max Mv 0 := Real.coe_toNNReal _ (le_max_right Mv 0)
  have hg_var_cont : ∀ w : X, ContinuousOn (fun t ↦ g_var t w) (Icc 0 T) := fun w ↦
    (((ContinuousLinearMap.apply ℝ X w).continuous.comp hfx_cont).add hfθ_cont).continuousOn
  have hg_var_lip : ∀ t ∈ Icc 0 T, LipschitzWith Kv (g_var t) := fun t ht ↦ by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hKv]
    have hsub : g_var t w₁ - g_var t w₂ = fx_op t (w₁ - w₂) := by
      dsimp only [g_var]; rw [map_sub]; abel
    rw [hsub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hMv t ht).trans (le_max_left Mv 0)) (norm_nonneg _))
  obtain ⟨v, ⟨hv0, hv_deriv⟩, _⟩ :=
    existsUnique_timeDepODE_forward hT hg_var_cont hg_var_lip 0
  have hv_cont : ContinuousOn v (Icc 0 T) := fun t ht ↦ (hv_deriv t ht).continuousWithinAt
  -- Step 2: Uniform `O(|s|)` bound on `‖x (θ + s • u) t - x θ t‖` for small `s`.
  let C_lip : ℝ := gronwallBound 0 Lx (Lθ * ‖u‖) T
  have hC_lip_nonneg : 0 ≤ C_lip := by
    simpa only [gronwallBound_x0] using gronwallBound_mono le_rfl (by positivity) hLx_nonneg hT
  let s_max : ℝ := min (δ / (‖u‖ + 1)) (δ / (C_lip + 1))
  have hs_max_pos : 0 < s_max :=
    lt_min (div_pos hδ_pos (by positivity)) (div_pos hδ_pos (by positivity))
  have h_unif_lip : ∀ {s : ℝ}, |s| < s_max →
      ∀ t ∈ Icc 0 T, ‖x (θ + s • u) t - x θ t‖ ≤ C_lip * |s| := by
    intro s hs t ht
    have hs_u : dist (θ + s • u) θ ≤ δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hs1 : |s| ≤ δ / (‖u‖ + 1) := hs.le.trans (min_le_left _ _)
      calc
        |s| * ‖u‖ ≤ (δ / (‖u‖ + 1)) * ‖u‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
        _ ≤ δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg u]
    have hs_C : C_lip * |s| < δ := by
      have hs2 : |s| < δ / (C_lip + 1) := hs.trans_le (min_le_right _ _)
      calc
        C_lip * |s| ≤ C_lip * (δ / (C_lip + 1)) :=
          mul_le_mul_of_nonneg_left hs2.le hC_lip_nonneg
        _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          linarith
    let η_s : ℝ := gronwallBound 0 Lx (Lθ * ‖u‖ * |s|) T
    have hη_eq : η_s = C_lip * |s| := by
      dsimp only [η_s, C_lip]
      rcases eq_or_lt_of_le hLx_nonneg with hLx0 | hLxpos
      · rw [← hLx0, gronwallBound_K0, gronwallBound_K0]; ring
      · rw [gronwallBound_of_K_ne_0 hLxpos.ne', gronwallBound_of_K_ne_0 hLxpos.ne']; ring
    suffices hlt_δ : ∀ r ∈ Icc 0 T, dist (x (θ + s • u) r) (x θ r) < δ by
      let d : ℝ → X := fun r ↦ x (θ + s • u) r - x θ r
      have hd_cont : ContinuousOn d (Icc 0 T) :=
        (continuous_controlStateTraj f hLip x₀ (θ + s • u)).continuousOn.sub hxθ_cont.continuousOn
      have hd_deriv : ∀ r ∈ Ico 0 T,
          HasDerivWithinAt d (f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ)) (Ici r) r :=
        fun r _ ↦ ((hasDerivAt_controlStateTraj f hLip x₀ (θ + s • u) r).sub
          (hxθ_deriv r)).hasDerivWithinAt
      have hd0 : ‖d 0‖ ≤ 0 := by simp [d, x, controlStateTraj_zero]
      have hd_bound : ∀ r ∈ Ico 0 T,
          ‖f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ)‖ ≤
            Lx * ‖d r‖ + Lθ * ‖u‖ * |s| := by
        intro r hr_ico
        have hr_icc := Ico_subset_Icc_self hr_ico
        have hb := htube_lip hr_icc
          (y₁ := x (θ + s • u) r) (y₂ := x θ r)
          (hlt_δ r hr_icc).le (by rw [dist_self]; exact hδ_pos.le)
          (θ₁ := θ + s • u) (θ₂ := θ) hs_u (by rw [dist_self]; exact hδ_pos.le)
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hb
        linarith
      have happrox := norm_le_gronwallBound_of_norm_deriv_right_le
        hd_cont hd_deriv hd0 hd_bound t ht
      rw [sub_zero] at happrox
      exact happrox.trans ((gronwallBound_mono le_rfl (by positivity) hLx_nonneg
        ht.2).trans_eq hη_eq)
    intro r hr
    by_contra hnot
    let S : Set ℝ := Icc 0 T ∩ {τ : ℝ | δ ≤ dist (x (θ + s • u) τ) (x θ τ)}
    have hS_comp : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const
      ((continuous_controlStateTraj f hLip x₀ (θ + s • u)).dist hxθ_cont))
    obtain ⟨τ, ⟨hτ_icc, hτ_ge⟩, hτ_min⟩ := hS_comp.exists_isLeast ⟨r, hr, not_lt.mp hnot⟩
    rw [Set.mem_ofPred_eq] at hτ_ge
    let d : ℝ → X := fun q ↦ x (θ + s • u) q - x θ q
    have hd_cont : ContinuousOn d (Icc 0 τ) :=
      (continuous_controlStateTraj f hLip x₀ (θ + s • u)).continuousOn.sub hxθ_cont.continuousOn
    have hd_deriv : ∀ q ∈ Ico 0 τ,
        HasDerivWithinAt d (f (x (θ + s • u) q, θ + s • u) - f (x θ q, θ)) (Ici q) q :=
      fun q _ ↦ ((hasDerivAt_controlStateTraj f hLip x₀ (θ + s • u) q).sub
        (hxθ_deriv q)).hasDerivWithinAt
    have hd0 : ‖d 0‖ ≤ 0 := by simp [d, x, controlStateTraj_zero]
    have hd_bound : ∀ q ∈ Ico 0 τ,
        ‖f (x (θ + s • u) q, θ + s • u) - f (x θ q, θ)‖ ≤
          Lx * ‖d q‖ + Lθ * ‖u‖ * |s| := by
      intro q hq
      have hq_icc : q ∈ Icc 0 T := ⟨hq.1, hq.2.le.trans hτ_icc.2⟩
      have hq_lt : dist (x (θ + s • u) q) (x θ q) < δ := by
        by_contra hq_not
        exact hq.2.not_ge (hτ_min ⟨hq_icc, not_lt.mp hq_not⟩)
      have hb := htube_lip hq_icc
        (y₁ := x (θ + s • u) q) (y₂ := x θ q)
        hq_lt.le (by rw [dist_self]; exact hδ_pos.le)
        (θ₁ := θ + s • u) (θ₂ := θ) hs_u (by rw [dist_self]; exact hδ_pos.le)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hb
      linarith
    have happ := norm_le_gronwallBound_of_norm_deriv_right_le
      hd_cont hd_deriv hd0 hd_bound τ ⟨hτ_icc.1, le_rfl⟩
    rw [sub_zero, ← dist_eq_norm] at happ
    have hmono : gronwallBound 0 Lx (Lθ * ‖u‖ * |s|) τ ≤ η_s :=
      gronwallBound_mono le_rfl (by positivity) hLx_nonneg hτ_icc.2
    linarith
  -- Step 3: Uniform `o(|s|)` remainder `‖x (θ + s • u) t - x θ t - s • v t‖` on `[0, T]`.
  have hx_hasDerivAt : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s : ℝ ↦ x (θ + s • u) t) (v t) 0 := by
    intro t ht
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    let Mv_bound : ℝ := C_lip + ‖u‖ + 1
    let Cg : ℝ := gronwallBound 0 Lx 1 T + 1
    have hCg_pos : 0 < Cg := by
      have h0 : 0 ≤ gronwallBound 0 Lx 1 T := by
        simpa only [gronwallBound_x0] using gronwallBound_mono le_rfl zero_le_one hLx_nonneg hT
      dsimp only [Cg]; linarith
    let η : ℝ := ε / (Cg * Mv_bound)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨ρ_f, hρ_f_pos, hρ_f⟩ :=
      exists_tube_fderiv_diff_le hf
        (hxθ_cont.prodMk (continuous_const : Continuous fun _ : ℝ ↦ θ)) hT hη_pos
    let ρ_s : ℝ := min s_max (ρ_f / (C_lip + ‖u‖ + 1))
    have hρ_s_pos : 0 < ρ_s := lt_min hs_max_pos (div_pos hρ_f_pos (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ_s_pos] with s hs_ball
    have hs_abs : |s| < ρ_s := by
      simpa only [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hs_ball
    have hs_lt_smax : |s| < s_max := hs_abs.trans_le (min_le_left _ _)
    let w : ℝ → X := fun r ↦ x (θ + s • u) r - x θ r - s • v r
    have hw_cont : ContinuousOn w (Icc 0 T) :=
      (((continuous_controlStateTraj f hLip x₀ (θ + s • u)).continuousOn.sub
        hxθ_cont.continuousOn).sub (continuousOn_const.smul hv_cont))
    have hw0 : ‖w 0‖ ≤ 0 := by simp [w, x, controlStateTraj_zero, hv0]
    have hw_deriv : ∀ r ∈ Ico 0 T,
        HasDerivWithinAt w
          (f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ) - s • g_var r (v r)) (Ici r) r := by
      intro r hr
      have hr_icc := Ico_subset_Icc_self hr
      have hd1 : HasDerivWithinAt (x (θ + s • u))
          (f (x (θ + s • u) r, θ + s • u)) (Ici r) r :=
        (hasDerivAt_controlStateTraj f hLip x₀ (θ + s • u) r).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (x θ) (f (x θ r, θ)) (Ici r) r :=
        (hxθ_deriv r).hasDerivWithinAt
      have hd3_icc : HasDerivWithinAt v (g_var r (v r)) (Icc r T) r :=
        (hv_deriv r hr_icc).mono (Icc_subset_Icc_left hr.1)
      have hd3_ici : HasDerivWithinAt v (g_var r (v r)) (Ici r) r := by
        have hnhds : 𝓝[Icc r T] r = 𝓝[≥] r := by
          rw [← Ici_inter_Iic, inter_comm]
          exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hr.2))
        dsimp only [HasDerivWithinAt, HasFDerivWithinAt] at hd3_icc ⊢
        rwa [hnhds] at hd3_icc
      have hd3 := hd3_ici.const_smul s
      exact (hd1.sub hd2).sub hd3
    have hw_bound : ∀ r ∈ Ico 0 T,
        ‖f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ) - s • g_var r (v r)‖ ≤
          Lx * ‖w r‖ + η * Mv_bound * |s| := by
      intro r hr
      have hr_icc := Ico_subset_Icc_self hr
      let dx : X := x (θ + s • u) r - x θ r
      let dθ : P := s • u
      have hdx_le : ‖dx‖ ≤ C_lip * |s| := h_unif_lip hs_lt_smax r hr_icc
      have hdθ_eq : ‖dθ‖ = |s| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hdist_prod : dist (x (θ + s • u) r, θ + s • u) (x θ r, θ) ≤ ρ_f := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, add_sub_cancel_left]
        have hsum : max ‖dx‖ ‖dθ‖ ≤ (C_lip + ‖u‖ + 1) * |s| := by
          rw [hdθ_eq]
          refine max_le ?_ ?_ <;> nlinarith [norm_nonneg u, abs_nonneg s, hC_lip_nonneg]
        have hs2 : |s| ≤ ρ_f / (C_lip + ‖u‖ + 1) := hs_abs.le.trans (min_le_right _ _)
        calc
          max ‖dx‖ ‖dθ‖ ≤ (C_lip + ‖u‖ + 1) * |s| := hsum
          _ ≤ (C_lip + ‖u‖ + 1) * (ρ_f / (C_lip + ‖u‖ + 1)) :=
              mul_le_mul_of_nonneg_left hs2 (by positivity)
          _ = ρ_f := mul_div_cancel₀ _ (by positivity)
      have hlin_fderiv : fderiv ℝ f (x θ r, θ) (dx, dθ) =
          fx_op r dx + s • fθ_vec r := by
        have hpair : (dx, dθ) = ContinuousLinearMap.inl ℝ X P dx +
            ContinuousLinearMap.inr ℝ X P (s • u) := by
          ext <;> simp [dθ]
        have hfx_eq : fx_op r = (fderiv ℝ f (x θ r, θ)).comp (ContinuousLinearMap.inl ℝ X P) :=
          (((hf.differentiable (by decide)) (x θ r, θ)).hasFDerivAt.comp (x θ r)
            (hasFDerivAt_prodMk_left (x θ r) θ) :
            HasFDerivAt (fun y ↦ f (y, θ)) _ (x θ r)).fderiv
        have hfθ_eq : fθ_vec r =
            ((fderiv ℝ f (x θ r, θ)).comp (ContinuousLinearMap.inr ℝ X P)) u := by
          have hd : fderiv ℝ (fun ξ ↦ f (x θ r, ξ)) θ =
              (fderiv ℝ f (x θ r, θ)).comp (ContinuousLinearMap.inr ℝ X P) :=
            (((hf.differentiable (by decide)) (x θ r, θ)).hasFDerivAt.comp θ
              (hasFDerivAt_prodMk_right (x θ r) θ) :
              HasFDerivAt (fun ξ ↦ f (x θ r, ξ)) _ θ).fderiv
          simp only [fθ_vec, hd]
        rw [hpair, map_add, map_smul, map_smul, hfx_eq, hfθ_eq,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have hrem_split :
          f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ) - s • g_var r (v r) =
            fx_op r (w r) +
              (f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ) -
                fderiv ℝ f (x θ r, θ) (dx, dθ)) := by
        rw [hlin_fderiv]
        have hwx : fx_op r (w r) = fx_op r dx - s • fx_op r (v r) := by
          dsimp only [w, dx]; rw [map_sub, map_smul]
        rw [hwx]
        dsimp only [g_var]
        rw [smul_add]
        abel
      let rem_fn : X × P → X := fun z ↦ f z - fderiv ℝ f (x θ r, θ) z
      have hrem_mvt :
          ‖f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ) -
              fderiv ℝ f (x θ r, θ) (dx, dθ)‖ ≤ η * ‖(dx, dθ)‖ := by
        have hsub_eq : rem_fn (x (θ + s • u) r, θ + s • u) - rem_fn (x θ r, θ) =
            f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ) - fderiv ℝ f (x θ r, θ) (dx, dθ) := by
          dsimp only [rem_fn]
          have hlin : fderiv ℝ f (x θ r, θ) (x (θ + s • u) r, θ + s • u) -
              fderiv ℝ f (x θ r, θ) (x θ r, θ) = fderiv ℝ f (x θ r, θ) (dx, dθ) := by
            rw [← map_sub]; congr 1; ext <;> simp [dx, dθ]
          rw [← hlin]; abel
        rw [← hsub_eq]
        have hprod_sub : (x (θ + s • u) r, θ + s • u) - (x θ r, θ) = (dx, dθ) := by
          ext <;> simp [dx, dθ]
        rw [← hprod_sub]
        refine (convex_closedBall (x θ r, θ) ρ_f).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ ((hf.differentiable (by decide)) z).hasFDerivAt.sub
            (fderiv ℝ f (x θ r, θ)).hasFDerivAt |>.differentiableAt)
          (fun z hz ↦ ?_)
          (Metric.mem_closedBall_self hρ_f_pos.le) (Metric.mem_closedBall.mpr hdist_prod)
        have hfd : fderiv ℝ rem_fn z = fderiv ℝ f z - fderiv ℝ f (x θ r, θ) :=
          (((hf.differentiable (by decide)) z).hasFDerivAt.sub
            (fderiv ℝ f (x θ r, θ)).hasFDerivAt).fderiv
        rw [hfd]
        exact hρ_f hr_icc (Metric.mem_closedBall.mp hz)
      have hprod_le : ‖(dx, dθ)‖ ≤ Mv_bound * |s| := by
        rw [Prod.norm_def, hdθ_eq]
        refine max_le ?_ ?_ <;> nlinarith [norm_nonneg u, abs_nonneg s, hC_lip_nonneg]
      have hfx_lip : LipschitzOnWith KL (fun y ↦ f (y, θ)) (Metric.closedBall (x θ r) δ) := by
        refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
        rw [dist_eq_norm, dist_eq_norm, hKL]
        simpa [dist_self] using htube_lip hr_icc (y₁ := y₁) (y₂ := y₂)
          (Metric.mem_closedBall.mp hy₁) (Metric.mem_closedBall.mp hy₂)
          (θ₁ := θ) (θ₂ := θ) (by rw [dist_self]; exact hδ_pos.le)
          (by rw [dist_self]; exact hδ_pos.le)
      have hfx_le : ‖fx_op r‖ ≤ Lx := by
        have hb := norm_fderiv_le_of_lipschitzOn ℝ
          (Metric.closedBall_mem_nhds (x θ r) hδ_pos) hfx_lip
        rwa [hKL] at hb
      rw [hrem_split]
      calc
        ‖fx_op r (w r) + (f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ) -
              fderiv ℝ f (x θ r, θ) (dx, dθ))‖
            ≤ ‖fx_op r (w r)‖ + ‖f (x (θ + s • u) r, θ + s • u) - f (x θ r, θ) -
                fderiv ℝ f (x θ r, θ) (dx, dθ)‖ := norm_add_le _ _
        _ ≤ Lx * ‖w r‖ + η * (Mv_bound * |s|) :=
            add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hfx_le (norm_nonneg _)))
              (hrem_mvt.trans (mul_le_mul_of_nonneg_left hprod_le hη_pos.le))
        _ = Lx * ‖w r‖ + η * Mv_bound * |s| := by ring
    have hgron :=
      (norm_le_gronwallBound_of_norm_deriv_right_le hw_cont hw_deriv hw0 hw_bound t ht).trans
        (gronwallBound_mono le_rfl (by positivity) hLx_nonneg
          (a := t - 0) (b := T) (by linarith [ht.2]))
    have hgb_eq : gronwallBound 0 Lx (η * Mv_bound * |s|) T ≤ Cg * (η * Mv_bound * |s|) := by
      have h1 : gronwallBound 0 Lx (η * Mv_bound * |s|) T =
          gronwallBound 0 Lx 1 T * (η * Mv_bound * |s|) := by
        rcases eq_or_lt_of_le hLx_nonneg with hLx0 | hLxpos
        · rw [← hLx0, gronwallBound_K0, gronwallBound_K0]; ring
        · rw [gronwallBound_of_K_ne_0 hLxpos.ne', gronwallBound_of_K_ne_0 hLxpos.ne']; ring
      rw [h1]
      dsimp only [Cg]
      have hprod_nonneg : 0 ≤ η * Mv_bound * |s| := by positivity
      linarith
    have hle_cg := hgron.trans hgb_eq
    have hcg_cancel : Cg * (η * Mv_bound * |s|) = ε * |s| := by
      dsimp only [η]
      have hne1 : Cg ≠ 0 := hCg_pos.ne'
      have hne2 : Mv_bound ≠ 0 := by positivity
      field_simp [hne1, hne2]
    rw [hcg_cancel] at hle_cg
    dsimp only [w] at hle_cg
    simpa only [Real.norm_eq_abs, zero_add, zero_smul, add_zero] using hle_cg
  -- Step 4: Differentiate `J(θ + s • u)` at `s = 0` and integrate `⟪p(t), v(t)⟫` by parts.
  have hd_Φ : HasDerivAt (fun s : ℝ ↦ Φ (x (θ + s • u) T))
      (inner ℝ (gradient Φ (x θ T)) (v T)) 0 := by
    have hΦ_grad : HasFDerivAt Φ (toDual ℝ X (gradient Φ (x θ T))) (x (θ + (0 : ℝ) • u) T) := by
      simpa only [zero_smul, add_zero] using
        ((hΦ.differentiable (by decide)) (x θ T)).hasGradientAt.hasFDerivAt
    have hxT := hx_hasDerivAt T (right_mem_Icc.mpr hT)
    have hcomp := hΦ_grad.comp_hasDerivAt 0 hxT
    rw [toDual_apply_apply] at hcomp
    exact hcomp
  -- Dominated convergence for differentiating `s ↦ ∫ t in 0..T, r(x (θ + s • u) t, θ + s • u)`.
  let rx_grad (t : ℝ) : X := gradient (fun y ↦ r (y, θ)) (x θ t)
  let rθ_grad (t : ℝ) : P := gradient (fun ξ ↦ r (x θ t, ξ)) θ
  let dr_dt (t : ℝ) : ℝ := inner ℝ (rx_grad t) (v t) + inner ℝ (rθ_grad t) u
  have hr_cont : Continuous r := hr.continuous
  have hrx_cont : Continuous rx_grad := by
    have hr_prod : Continuous (fun q : X × P ↦ fderiv ℝ r q) :=
      (contDiff_one_iff_fderiv.mp hr).2
    have hcomp : Continuous (fun t ↦
        (fderiv ℝ r (x θ t, θ)).comp (ContinuousLinearMap.inl ℝ X P)) :=
      ((ContinuousLinearMap.compL ℝ X (X × P) ℝ).flip
        (ContinuousLinearMap.inl ℝ X P)).continuous.comp
        (hr_prod.comp (hxθ_cont.prodMk continuous_const))
    have heq : rx_grad = fun t ↦ (toDual ℝ X).symm
        ((fderiv ℝ r (x θ t, θ)).comp (ContinuousLinearMap.inl ℝ X P)) := by
      ext t
      have hd : fderiv ℝ (fun y ↦ r (y, θ)) (x θ t) =
          (fderiv ℝ r (x θ t, θ)).comp (ContinuousLinearMap.inl ℝ X P) :=
        (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp (x θ t)
          (hasFDerivAt_prodMk_left (x θ t) θ) :
          HasFDerivAt (fun y ↦ r (y, θ)) _ (x θ t)).fderiv
      simp only [rx_grad, gradient, hd]
    rw [heq]
    exact (toDual ℝ X).symm.continuous.comp hcomp
  have hrθ_cont : Continuous rθ_grad := by
    have hr_prod : Continuous (fun q : X × P ↦ fderiv ℝ r q) :=
      (contDiff_one_iff_fderiv.mp hr).2
    have hcomp : Continuous (fun t ↦
        (fderiv ℝ r (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) :=
      ((ContinuousLinearMap.compL ℝ P (X × P) ℝ).flip
        (ContinuousLinearMap.inr ℝ X P)).continuous.comp
        (hr_prod.comp (hxθ_cont.prodMk continuous_const))
    have heq : rθ_grad = fun t ↦ (toDual ℝ P).symm
        ((fderiv ℝ r (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) := by
      ext t
      have hd : fderiv ℝ (fun ξ ↦ r (x θ t, ξ)) θ =
          (fderiv ℝ r (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P) :=
        (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_right (x θ t) θ) :
          HasFDerivAt (fun ξ ↦ r (x θ t, ξ)) _ θ).fderiv
      simp only [rθ_grad, gradient, hd]
    rw [heq]
    exact (toDual ℝ P).symm.continuous.comp hcomp
  have hdr_cont : ContinuousOn dr_dt (Icc 0 T) :=
    ((hrx_cont.continuousOn.inner hv_cont).add (hrθ_cont.continuousOn.inner continuousOn_const))
  -- Pointwise derivative of `s ↦ r(x (θ + s • u) t, θ + s • u)` for `t ∈ [0, T]` and `|s| < s_max`.
  have hr_pt_deriv : ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s : ℝ ↦ r (x (θ + s • u) t, θ + s • u)) (dr_dt t) 0 := by
    intro t ht
    have hpair : HasDerivAt (fun s : ℝ ↦ (x (θ + s • u) t, θ + s • u)) (v t, u) 0 := by
      have hu_d : HasDerivAt (fun s : ℝ ↦ θ + s • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ
      exact (hx_hasDerivAt t ht).prodMk hu_d
    have hr_fd : HasFDerivAt r (fderiv ℝ r (x θ t, θ))
        (x (θ + (0 : ℝ) • u) t, θ + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using
        ((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt
    have hcomp := hr_fd.comp_hasDerivAt 0 hpair
    refine hcomp.congr_deriv ?_
    have hsplit : (v t, u) = ContinuousLinearMap.inl ℝ X P (v t) +
        ContinuousLinearMap.inr ℝ X P u := by ext <;> simp
    have hfx_eq : (fderiv ℝ r (x θ t, θ)) (ContinuousLinearMap.inl ℝ X P (v t)) =
        inner ℝ (rx_grad t) (v t) := by
      have hd : fderiv ℝ (fun y ↦ r (y, θ)) (x θ t) =
          (fderiv ℝ r (x θ t, θ)).comp (ContinuousLinearMap.inl ℝ X P) :=
        (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp (x θ t)
          (hasFDerivAt_prodMk_left (x θ t) θ) :
          HasFDerivAt (fun y ↦ r (y, θ)) _ (x θ t)).fderiv
      have hg : fderiv ℝ (fun y ↦ r (y, θ)) (x θ t) = toDual ℝ X (rx_grad t) :=
        (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp (x θ t)
          (hasFDerivAt_prodMk_left (x θ t) θ) :
          HasFDerivAt (fun y ↦ r (y, θ)) _ (x θ t)).differentiableAt.hasGradientAt
            |>.hasFDerivAt.fderiv
      rw [← ContinuousLinearMap.comp_apply, ← hd, hg, toDual_apply_apply]
    have hfθ_eq : (fderiv ℝ r (x θ t, θ)) (ContinuousLinearMap.inr ℝ X P u) =
        inner ℝ (rθ_grad t) u := by
      have hd : fderiv ℝ (fun ξ ↦ r (x θ t, ξ)) θ =
          (fderiv ℝ r (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P) :=
        (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_right (x θ t) θ) :
          HasFDerivAt (fun ξ ↦ r (x θ t, ξ)) _ θ).fderiv
      have hg : fderiv ℝ (fun ξ ↦ r (x θ t, ξ)) θ = toDual ℝ P (rθ_grad t) :=
        (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_right (x θ t) θ) :
          HasFDerivAt (fun ξ ↦ r (x θ t, ξ)) _ θ).differentiableAt.hasGradientAt.hasFDerivAt.fderiv
      rw [← ContinuousLinearMap.comp_apply, ← hd, hg, toDual_apply_apply]
    rw [hsplit, map_add, hfx_eq, hfθ_eq]
  -- Uniform Lipschitz bound for `s ↦ r(x (θ + s • u) t, θ + s • u)` on `Metric.ball 0 s_rad`.
  obtain ⟨δr, Lrx, Lrθ, hδr_pos, hLrx_nonneg, hLrθ_nonneg, hr_tube_lip⟩ :=
    exists_local_tube_lipschitz hr hxθ_cont θ hT
  let s_rad : ℝ := min s_max (min (δr / (C_lip + 1)) (δr / (‖u‖ + 1)))
  have hs_rad_pos : 0 < s_rad :=
    lt_min hs_max_pos (lt_min (div_pos hδr_pos (by positivity)) (div_pos hδr_pos (by positivity)))
  let L_dom : ℝ := Lrx * C_lip + Lrθ * ‖u‖
  have hL_dom_nonneg : 0 ≤ L_dom := by positivity
  have hr_lip_s : ∀ t ∈ Icc 0 T, ∀ s₁ ∈ Metric.ball (0 : ℝ) s_rad,
      ∀ s₂ ∈ Metric.ball (0 : ℝ) s_rad,
        ‖r (x (θ + s₁ • u) t, θ + s₁ • u) - r (x (θ + s₂ • u) t, θ + s₂ • u)‖ ≤
          L_dom * dist s₁ s₂ := by
    intro t ht s₁ hs₁ s₂ hs₂
    have hs₁_abs : |s₁| < s_rad := by
      simpa only [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hs₁
    have hs₂_abs : |s₂| < s_rad := by
      simpa only [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hs₂
    have hx_dist : ∀ s : ℝ, |s| < s_rad → dist (x (θ + s • u) t) (x θ t) ≤ δr := fun s hs ↦ by
      rw [dist_eq_norm]
      have h1 := h_unif_lip (hs.trans_le (min_le_left _ _)) t ht
      have h2 : |s| ≤ δr / (C_lip + 1) :=
        hs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc
        ‖x (θ + s • u) t - x θ t‖ ≤ C_lip * |s| := h1
        _ ≤ C_lip * (δr / (C_lip + 1)) := mul_le_mul_of_nonneg_left h2 hC_lip_nonneg
        _ ≤ δr := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    have hθ_dist : ∀ s : ℝ, |s| < s_rad → dist (θ + s • u) θ ≤ δr := fun s hs ↦ by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h2 : |s| ≤ δr / (‖u‖ + 1) :=
        hs.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc
        |s| * ‖u‖ ≤ (δr / (‖u‖ + 1)) * ‖u‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ δr := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg u]
    have hlip_s12 : ‖x (θ + s₁ • u) t - x (θ + s₂ • u) t‖ ≤ C_lip * |s₁ - s₂| := by
      have hθ1_tube : dist (θ + s₁ • u) θ ≤ δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hs1 : |s₁| ≤ δ / (‖u‖ + 1) :=
          (hs₁_abs.trans_le (min_le_left _ _)).le.trans (min_le_left _ _)
        calc
          |s₁| * ‖u‖ ≤ (δ / (‖u‖ + 1)) * ‖u‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
          _ ≤ δ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg u]
      have hθ2_tube : dist (θ + s₂ • u) θ ≤ δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hs2 : |s₂| ≤ δ / (‖u‖ + 1) :=
          (hs₂_abs.trans_le (min_le_left _ _)).le.trans (min_le_left _ _)
        calc
          |s₂| * ‖u‖ ≤ (δ / (‖u‖ + 1)) * ‖u‖ := mul_le_mul_of_nonneg_right hs2 (norm_nonneg _)
          _ ≤ δ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg u]
      have hx_tube : ∀ s : ℝ, |s| < s_max → ∀ q ∈ Icc 0 T, dist (x (θ + s • u) q) (x θ q) ≤ δ :=
        fun s hs q hq ↦ by
          rw [dist_eq_norm]
          have h1 := h_unif_lip hs q hq
          have h2 : |s| ≤ δ / (C_lip + 1) := hs.le.trans (min_le_right _ _)
          calc
            ‖x (θ + s • u) q - x θ q‖ ≤ C_lip * |s| := h1
            _ ≤ C_lip * (δ / (C_lip + 1)) := mul_le_mul_of_nonneg_left h2 hC_lip_nonneg
            _ ≤ δ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
      let w₁₂ : ℝ → X := fun q ↦ x (θ + s₁ • u) q - x (θ + s₂ • u) q
      have hw₁₂_cont : ContinuousOn w₁₂ (Icc 0 T) :=
        (continuous_controlStateTraj f hLip x₀ (θ + s₁ • u)).continuousOn.sub
          (continuous_controlStateTraj f hLip x₀ (θ + s₂ • u)).continuousOn
      have hw₁₂_zero : ‖w₁₂ 0‖ ≤ 0 := by simp [w₁₂, x, controlStateTraj_zero]
      have hw₁₂_deriv : ∀ q ∈ Ico 0 T,
          HasDerivWithinAt w₁₂
            (f (x (θ + s₁ • u) q, θ + s₁ • u) - f (x (θ + s₂ • u) q, θ + s₂ • u)) (Ici q) q :=
        fun q _ ↦ ((hasDerivAt_controlStateTraj f hLip x₀ (θ + s₁ • u) q).sub
          (hasDerivAt_controlStateTraj f hLip x₀ (θ + s₂ • u) q)).hasDerivWithinAt
      have hw₁₂_bound : ∀ q ∈ Ico 0 T,
          ‖f (x (θ + s₁ • u) q, θ + s₁ • u) - f (x (θ + s₂ • u) q, θ + s₂ • u)‖ ≤
            Lx * ‖w₁₂ q‖ + Lθ * ‖u‖ * |s₁ - s₂| := by
        intro q hq_ico
        have hq_icc := Ico_subset_Icc_self hq_ico
        have hb := htube_lip hq_icc
          (hx_tube s₁ (hs₁_abs.trans_le (min_le_left _ _)) q hq_icc)
          (hx_tube s₂ (hs₂_abs.trans_le (min_le_left _ _)) q hq_icc)
          hθ1_tube hθ2_tube
        have hsub_θ : (θ + s₁ • u) - (θ + s₂ • u) = (s₁ - s₂) • u := by rw [sub_smul]; abel
        rw [hsub_θ, norm_smul, Real.norm_eq_abs] at hb
        linarith
      have happrox := (norm_le_gronwallBound_of_norm_deriv_right_le
        hw₁₂_cont hw₁₂_deriv hw₁₂_zero hw₁₂_bound t ht).trans
        (gronwallBound_mono le_rfl (by positivity) hLx_nonneg
          (a := t - 0) (b := T) (by linarith [ht.2]))
      have hgb_eq : gronwallBound 0 Lx (Lθ * ‖u‖ * |s₁ - s₂|) T = C_lip * |s₁ - s₂| := by
        dsimp only [C_lip]
        rcases eq_or_lt_of_le hLx_nonneg with hLx0 | hLxpos
        · rw [← hLx0, gronwallBound_K0, gronwallBound_K0]; ring
        · rw [gronwallBound_of_K_ne_0 hLxpos.ne', gronwallBound_of_K_ne_0 hLxpos.ne']; ring
      exact happrox.trans_eq hgb_eq
    have hb := hr_tube_lip ht (hx_dist s₁ hs₁_abs) (hx_dist s₂ hs₂_abs)
      (hθ_dist s₁ hs₁_abs) (hθ_dist s₂ hs₂_abs)
    have hsub_θ : ‖(θ + s₁ • u) - (θ + s₂ • u)‖ = |s₁ - s₂| * ‖u‖ := by
      have h : (θ + s₁ • u) - (θ + s₂ • u) = (s₁ - s₂) • u := by rw [sub_smul]; abel
      rw [h, norm_smul, Real.norm_eq_abs]
    rw [hsub_θ] at hb
    rw [Real.dist_eq]
    calc
      ‖r (x (θ + s₁ • u) t, θ + s₁ • u) - r (x (θ + s₂ • u) t, θ + s₂ • u)‖
          ≤ Lrx * ‖x (θ + s₁ • u) t - x (θ + s₂ • u) t‖ + Lrθ * (|s₁ - s₂| * ‖u‖) := hb
      _ ≤ Lrx * (C_lip * |s₁ - s₂|) + Lrθ * (|s₁ - s₂| * ‖u‖) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hlip_s12 hLrx_nonneg) _
      _ = L_dom * |s₁ - s₂| := by dsimp only [L_dom]; ring
  have hd_int_measure :
      HasDerivAt (fun s : ℝ ↦ ∫ t in Ioc (0 : ℝ) T, r (x (θ + s • u) t, θ + s • u))
        (∫ t in Ioc (0 : ℝ) T, dr_dt t) 0 := by
    have h0_int : Integrable (fun t ↦ r (x (θ + (0 : ℝ) • u) t, θ + (0 : ℝ) • u))
        (volume.restrict (Ioc 0 T)) := by
      have hbase : Integrable (fun t ↦ r (x θ t, θ)) (volume.restrict (Ioc 0 T)) :=
        (hr_cont.comp (hxθ_cont.prodMk continuous_const)).integrableOn_Ioc
      simpa only [zero_smul, add_zero] using hbase
    have hres := hasDerivAt_integral_of_dominated_loc_of_lip
      (F := fun s t ↦ r (x (θ + s • u) t, θ + s • u))
      (F' := dr_dt) (bound := fun _ ↦ L_dom)
      (Metric.ball_mem_nhds (0 : ℝ) hs_rad_pos)
      (Eventually.of_forall fun s ↦
        (hr_cont.comp ((continuous_controlStateTraj f hLip x₀ (θ + s • u)).prodMk
          continuous_const)).aestronglyMeasurable)
      h0_int
      ((hdr_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht ↦
        LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ by
          rw [dist_eq_norm, Real.coe_nnabs, abs_of_nonneg hL_dom_nonneg]
          exact hr_lip_s t (Ioc_subset_Icc_self ht) s₁ hs₁ s₂ hs₂)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht ↦
        hr_pt_deriv t (Ioc_subset_Icc_self ht))
    simpa only [zero_smul, add_zero] using hres.2
  have hd_int :
      HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, r (x (θ + s • u) t, θ + s • u))
        (∫ t in (0 : ℝ)..T, dr_dt t) 0 := by
    have hfun : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, r (x (θ + s • u) t, θ + s • u)) =
        fun s : ℝ ↦ ∫ t in Ioc (0 : ℝ) T, r (x (θ + s • u) t, θ + s • u) :=
      funext fun s ↦ intervalIntegral.integral_of_le hT
    rw [hfun, intervalIntegral.integral_of_le hT]
    exact hd_int_measure
  have hd_J : HasDerivAt (fun s : ℝ ↦ paramControlCost Φ r T (x (θ + s • u)) (θ + s • u))
      (inner ℝ (gradient Φ (x θ T)) (v T) + ∫ t in (0 : ℝ)..T, dr_dt t) 0 := by
    have hfun : (fun s : ℝ ↦ paramControlCost Φ r T (x (θ + s • u)) (θ + s • u)) =
        (fun s : ℝ ↦ Φ (x (θ + s • u) T)) +
          fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, r (x (θ + s • u) t, θ + s • u) :=
      funext fun s ↦ paramControlCost_apply Φ r T (x (θ + s • u)) (θ + s • u)
    rw [hfun]
    exact hd_Φ.add hd_int
  -- Step 5: Integrate `t ↦ inner ℝ (p t) (v t)` on `[0, T]` to eliminate `v`.
  have hp_terminal : p T = -gradient Φ (x θ T) :=
    adjointTraj_terminal Φ f r hT θ hf hr hxθ_cont.continuousOn
  have hp_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt p (-gradient (fun y ↦ controlHamiltonian f r y (p t) θ) (x θ t))
        (Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_adjointTraj Φ hT θ hf hr hxθ_cont.continuousOn ht
  let g_ibp (t : ℝ) : ℝ :=
    inner ℝ (rx_grad t) (v t) +
      inner ℝ (gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ + rθ_grad t) u
  have hpv_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s : ℝ ↦ inner ℝ (p s) (v s)) (g_ibp t) (Icc 0 T) t := by
    intro t ht
    have hinner := HasDerivWithinAt.inner ℝ (hp_deriv t ht) (hv_deriv t ht)
    refine hinner.congr_deriv ?_
    have hfx_diff : DifferentiableAt ℝ (fun y ↦ f (y, θ)) (x θ t) :=
      (((hf.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp (x θ t)
        (hasFDerivAt_prodMk_left (x θ t) θ)).differentiableAt
    have hfθ_diff : DifferentiableAt ℝ (fun ξ ↦ f (x θ t, ξ)) θ :=
      (((hf.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
        (hasFDerivAt_prodMk_right (x θ t) θ)).differentiableAt
    have hrx_diff : DifferentiableAt ℝ (fun y ↦ r (y, θ)) (x θ t) :=
      (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp (x θ t)
        (hasFDerivAt_prodMk_left (x θ t) θ)).differentiableAt
    have hrθ_diff : DifferentiableAt ℝ (fun ξ ↦ r (x θ t, ξ)) θ :=
      (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
        (hasFDerivAt_prodMk_right (x θ t) θ)).differentiableAt
    have hHx := gradient_controlHamiltonian_state (p t) hfx_diff hrx_diff
    have hHθ := gradient_controlHamiltonian_param (p t) hfθ_diff hrθ_diff
    dsimp only [g_ibp, g_var, fx_op, fθ_vec, rx_grad, rθ_grad]
    rw [hHx, hHθ, sub_add_cancel, inner_add_right, inner_neg_left, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hg_ibp_cont : ContinuousOn g_ibp (Icc 0 T) := by
    have hp_cont : ContinuousOn p (Icc 0 T) := fun t ht ↦ (hp_deriv t ht).continuousWithinAt
    have hHθ_eq : ∀ t : ℝ,
        gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ + rθ_grad t =
          (fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ).adjoint (p t) := by
      intro t
      have hfθ_diff : DifferentiableAt ℝ (fun ξ ↦ f (x θ t, ξ)) θ :=
        (((hf.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_right (x θ t) θ)).differentiableAt
      have hrθ_diff : DifferentiableAt ℝ (fun ξ ↦ r (x θ t, ξ)) θ :=
        (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_right (x θ t) θ)).differentiableAt
      rw [gradient_controlHamiltonian_param (p t) hfθ_diff hrθ_diff, sub_add_cancel]
    have hfθ_adj_cont : Continuous (fun t ↦ (fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ).adjoint) := by
      have hf_prod : Continuous (fun q : X × P ↦ fderiv ℝ f q) :=
        (contDiff_one_iff_fderiv.mp hf).2
      have hcomp : Continuous (fun t ↦
          (fderiv ℝ f (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) :=
        ((ContinuousLinearMap.compL ℝ P (X × P) X).flip
          (ContinuousLinearMap.inr ℝ X P)).continuous.comp
          (hf_prod.comp (hxθ_cont.prodMk continuous_const))
      have hadj : (fun t ↦ (fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ).adjoint) =
          fun t ↦ ContinuousLinearMap.adjoint
            ((fderiv ℝ f (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) := by
        ext t
        have hd : fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ =
            (fderiv ℝ f (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P) :=
          (((hf.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
            (hasFDerivAt_prodMk_right (x θ t) θ) :
            HasFDerivAt (fun ξ ↦ f (x θ t, ξ)) _ θ).fderiv
        rw [hd]
      rw [hadj]
      exact (ContinuousLinearMap.adjoint : (P →L[ℝ] X) ≃ₗᵢ[ℝ] (X →L[ℝ] P)).continuous.comp hcomp
    have h2_cont : ContinuousOn
        (fun t ↦ gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ + rθ_grad t)
        (Icc 0 T) := by
      have hfun : (fun t ↦
          gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ + rθ_grad t) =
          fun t ↦ (fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ).adjoint (p t) := funext hHθ_eq
      rw [hfun]
      exact (hfθ_adj_cont.continuousOn.clm_apply hp_cont)
    exact (hrx_cont.continuousOn.inner hv_cont).add (h2_cont.inner continuousOn_const)
  have hftc : ∫ t in (0 : ℝ)..T, g_ibp t = inner ℝ (p T) (v T) - inner ℝ (p 0) (v 0) := by
    have hcont_pv : ContinuousOn (fun s : ℝ ↦ inner ℝ (p s) (v s)) (Icc 0 T) :=
      fun t ht ↦ (hpv_deriv t ht).continuousWithinAt
    have hderiv_Ioo : ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s : ℝ ↦ inner ℝ (p s) (v s)) (g_ibp t) t :=
      fun t ht ↦ (hpv_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hint_uIcc : IntervalIntegrable g_ibp volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le hT]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont_pv hderiv_Ioo hint_uIcc
  rw [hp_terminal, hv0, inner_zero_right, sub_zero, inner_neg_left] at hftc
  have hHθ_cont : ContinuousOn
      (fun t ↦ gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ) (Icc 0 T) := by
    have hp_cont : ContinuousOn p (Icc 0 T) := fun t ht ↦ (hp_deriv t ht).continuousWithinAt
    have h2_cont : ContinuousOn
        (fun t ↦ gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ + rθ_grad t)
        (Icc 0 T) := by
      have hfun : (fun t ↦
          gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ + rθ_grad t) =
          fun t ↦ (fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ).adjoint (p t) := by
        ext t
        have hfθ_diff : DifferentiableAt ℝ (fun ξ ↦ f (x θ t, ξ)) θ :=
          (((hf.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
            (hasFDerivAt_prodMk_right (x θ t) θ)).differentiableAt
        have hrθ_diff : DifferentiableAt ℝ (fun ξ ↦ r (x θ t, ξ)) θ :=
          (((hr.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
            (hasFDerivAt_prodMk_right (x θ t) θ)).differentiableAt
        rw [gradient_controlHamiltonian_param (p t) hfθ_diff hrθ_diff, sub_add_cancel]
      rw [hfun]
      have hfθ_adj_cont : Continuous (fun t ↦ (fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ).adjoint) := by
        have hf_prod : Continuous (fun q : X × P ↦ fderiv ℝ f q) :=
          (contDiff_one_iff_fderiv.mp hf).2
        have hcomp : Continuous (fun t ↦
            (fderiv ℝ f (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) :=
          ((ContinuousLinearMap.compL ℝ P (X × P) X).flip
            (ContinuousLinearMap.inr ℝ X P)).continuous.comp
            (hf_prod.comp (hxθ_cont.prodMk continuous_const))
        have hadj : (fun t ↦ (fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ).adjoint) =
            fun t ↦ ContinuousLinearMap.adjoint
              ((fderiv ℝ f (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) := by
          ext t
          have hd : fderiv ℝ (fun ξ ↦ f (x θ t, ξ)) θ =
              (fderiv ℝ f (x θ t, θ)).comp (ContinuousLinearMap.inr ℝ X P) :=
            (((hf.differentiable (by decide)) (x θ t, θ)).hasFDerivAt.comp θ
              (hasFDerivAt_prodMk_right (x θ t) θ) :
              HasFDerivAt (fun ξ ↦ f (x θ t, ξ)) _ θ).fderiv
          rw [hd]
        rw [hadj]
        exact (ContinuousLinearMap.adjoint : (P →L[ℝ] X) ≃ₗᵢ[ℝ] (X →L[ℝ] P)).continuous.comp hcomp
      exact hfθ_adj_cont.continuousOn.clm_apply hp_cont
    have hsub_eq :
        (fun t ↦ gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ) =
          (fun t ↦ gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ + rθ_grad t) -
            rθ_grad := funext fun t ↦ (add_sub_cancel_right _ _).symm
    rw [hsub_eq]
    exact h2_cont.sub hrθ_cont.continuousOn
  have hint_Hθ : IntervalIntegrable
      (fun t ↦ gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hT]
  have hint_rθ : IntervalIntegrable (fun t ↦ inner ℝ (rθ_grad t) u) volume 0 T :=
    (hrθ_cont.inner continuous_const).intervalIntegrable 0 T
  have hint_rx : IntervalIntegrable (fun t ↦ inner ℝ (rx_grad t) (v t)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hrx_cont.continuousOn.inner hv_cont
  have hint_Hθ_u : IntervalIntegrable
      (fun t ↦ inner ℝ (gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ) u)
      volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hHθ_cont.inner continuousOn_const
  have hinner_int :
      inner ℝ (∫ t in (0 : ℝ)..T,
        gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ) u =
      ∫ t in (0 : ℝ)..T,
        inner ℝ (gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ) u := by
    rw [real_inner_comm]
    have hmap := ContinuousLinearMap.intervalIntegral_comp_comm
      (toDual ℝ P u) hint_Hθ
    simpa [toDual_apply_apply, real_inner_comm] using hmap.symm
  have hg_split : ∫ t in (0 : ℝ)..T, g_ibp t =
      (∫ t in (0 : ℝ)..T, dr_dt t) +
        ∫ t in (0 : ℝ)..T,
          inner ℝ (gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ) u := by
    have hfun : g_ibp = fun t ↦
        dr_dt t + inner ℝ (gradient (fun ξ ↦ controlHamiltonian f r (x θ t) (p t) ξ) θ) u := by
      ext t; dsimp only [g_ibp, dr_dt]; rw [inner_add_left]; ring
    rw [hfun, intervalIntegral.integral_add (hint_rx.add hint_rθ) hint_Hθ_u]
  refine hd_J.congr_deriv ?_
  rw [hinner_int]
  linarith

end CostateAndPMP

end Papers.arxiv_2409_00498
