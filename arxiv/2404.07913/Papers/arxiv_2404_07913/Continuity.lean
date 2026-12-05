module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07913.AttainableOpenness

import Mathlib.Topology.Sequences

/-!
# Continuity of the Finite-Horizon $L^1$-Optimal Cost

Joint continuity of the finite-horizon $L^1$-optimal stabilization cost $\mu_T(x_0; A, B)$ on the
open interior-attainable domain `interiorAttainableDomain n m`, proving the second half of
Theorem 2 (`L1.tex:260–362`) of Andrei Agrachev and Bettina Kazandjian, *Optimal Control for
Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`.

## Main declarations

- `Papers.«arxiv-2404.07913».continuousOn_optCostFinite`: Theorem 2 (part 2) — joint continuity
  of `(T, x₀, A, B) ↦ optCostFinite A B T x₀` on `interiorAttainableDomain n m`.

## Source correspondence

Formalizes lines 286–362 of `L1.tex` (Theorem 2, continuity of
$\mu_T(x_0; A, B)$).
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise Topology

namespace Papers.arxiv_2404_07913

/-! ### Continuity of the Finite-Horizon $L^1$-Optimal Cost (Theorem 2, Part 2) -/

section ContinuityOptCostFinite

variable {n m : ℕ}

private theorem optCostFinite_zero_dim (A : Matrix (Fin 0) (Fin 0) ℝ)
    (B : Matrix (Fin 0) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 0)) :
    optCostFinite A B T x₀ = 0 := by
  apply le_antisymm _ (optCostFinite_nonneg A B hT x₀)
  rw [Subsingleton.elim x₀ 0]
  calc optCostFinite A B T 0
      ≤ costFinite T 0 := optCostFinite_le_costFinite hT (isAdmissibleControl_zero T)
        (by rw [stateTrajectory_eq_zero_iff]; simp)
    _ = 0 := by rw [costFinite_def]; simp

/-- Right-continuity of `T' ↦ optCostFinite A B T' x₀` at `T` (`L1.tex:295-298`). -/
private theorem tendsto_optCostFinite_nhdsGE (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ attainableSet A B T) :
    Tendsto (fun T' ↦ optCostFinite A B T' x₀) (𝓝[≥] T) (𝓝 (optCostFinite A B T x₀)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hex : ∀ k : ℕ, ∃ T' ∈ Icc T (T + 1),
        dist T' T < 1 / ((k : ℝ) + 1) ∧ optCostFinite A B T' x₀ ≤ a := by
      intro k
      have hnhds : Metric.ball T (1 / ((k : ℝ) + 1)) ∩ Icc T (T + 1) ∈ 𝓝[≥] T := by
        rw [mem_nhdsWithin]
        refine ⟨Metric.ball T (1 / ((k : ℝ) + 1)) ∩ Iio (T + 1),
          Metric.isOpen_ball.inter isOpen_Iio,
          ⟨Metric.mem_ball_self (by positivity), lt_add_one T⟩, ?_⟩
        rintro t ⟨⟨hball, hlt⟩, hge⟩
        exact ⟨hball, hge, le_of_lt hlt⟩
      obtain ⟨T', hT'_not, hT'_ball, hT'_Icc⟩ := (hnot.and_eventually hnhds).exists
      exact ⟨T', hT'_Icc, hT'_ball, le_of_not_gt hT'_not⟩
    choose T_seq hT_prop hT_dist hT_cost using hex
    have hT_tend : Tendsto T_seq atTop (𝓝 T) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hT_dist k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    choose u hu_opt using fun k ↦ exists_optimalControl_finite
      (le_trans hT.le (hT_prop k).1) (attainableSet_mono A B hT.le (hT_prop k).1 hx₀)
    let uExt : ℕ → ℝ → EuclideanSpace ℝ (Fin m) := fun k ↦ extendControlByZero (T_seq k) (u k)
    have huExt_adm : ∀ k, IsAdmissibleControl (T + 1) (uExt k) := fun k ↦
      (hu_opt k).1.extendControlByZero
    obtain ⟨φ, u_lim, hφ_mono, hu_lim_adm, hweak⟩ :=
      exists_subseq_weak_tendsto_adm (by linarith : 0 ≤ T + 1) huExt_adm
    have hweak_T := tendsto_weak_restrict_left hT.le hweak
    obtain ⟨C₀, hC₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).image
      (continuous_norm.comp (continuous_exp_neg_smul_mul A B))).bddAbove
    set C : ℝ := max C₀ 1
    have h_int_T :
        Tendsto (fun r ↦ ∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (uExt (φ r) τ))
          atTop (𝓝 (∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u_lim τ))) :=
      tendsto_integral_exp_mul_weak A B hT.le
        (fun r ↦ (huExt_adm (φ r)).mono_horizon (by linarith))
        (hu_lim_adm.mono_horizon (by linarith)) hweak_T
    have h_tail :
        Tendsto (fun r ↦ ∫ τ in T..(T_seq (φ r)),
          matCLM (exp ((-τ) • A) * B) (uExt (φ r) τ)) atTop (𝓝 0) := by
      have hnorm_tend : Tendsto (fun r ↦ C * (T_seq (φ r) - T)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C)).mul
          ((hT_tend.comp hφ_mono.tendsto_atTop).sub (tendsto_const_nhds (x := T)))
      refine squeeze_zero_norm (fun r ↦ ?_) hnorm_tend
      have hsub : uIcc T (T_seq (φ r)) ⊆ Icc 0 (T + 1) := by
        rw [uIcc_of_le (hT_prop (φ r)).1]
        exact Icc_subset_Icc hT.le (hT_prop (φ r)).2
      calc ‖∫ τ in T..(T_seq (φ r)), matCLM (exp ((-τ) • A) * B) (uExt (φ r) τ)‖
          ≤ C * |T_seq (φ r) - T| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
            have hτM := hsub (uIoc_subset_uIcc hτ)
            calc ‖matCLM (exp ((-τ) • A) * B) (uExt (φ r) τ)‖
                ≤ ‖matCLM (exp ((-τ) • A) * B)‖ * ‖uExt (φ r) τ‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ C * 1 := by
                  gcongr
                  · exact (hC₀ ⟨τ, hτM, rfl⟩).trans (le_max_left C₀ 1)
                  · exact (huExt_adm (φ r)).2 τ hτM
              _ = C := mul_one _
        _ = C * (T_seq (φ r) - T) := by
            rw [abs_of_nonneg (sub_nonneg.mpr (hT_prop (φ r)).1)]
    have h_sum_const :
        (fun r ↦ (∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (uExt (φ r) τ)) +
          (∫ τ in T..(T_seq (φ r)), matCLM (exp ((-τ) • A) * B) (uExt (φ r) τ))) =
        fun _ ↦ -x₀ := by
      ext r
      have hTφ := le_trans hT.le (hT_prop (φ r)).1
      have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hTφ
        ((huExt_adm (φ r)).mono_horizon (hT_prop (φ r)).2)
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (by
          rw [uIcc_of_le hT.le, uIcc_of_le hTφ]
          exact Icc_subset_Icc_right (hT_prop (φ r)).1))
        (hint.mono_set (by
          rw [uIcc_of_le (hT_prop (φ r)).1, uIcc_of_le hTφ]
          exact Icc_subset_Icc_left hT.le))]
      have hcongr :
          (∫ τ in (0 : ℝ)..(T_seq (φ r)), matCLM (exp ((-τ) • A) * B) (uExt (φ r) τ)) =
            ∫ τ in (0 : ℝ)..(T_seq (φ r)), matCLM (exp ((-τ) • A) * B) (u (φ r) τ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hTφ] at hτ
        simp [uExt, hτ.2]
      rw [hcongr]
      have hx_steer := (stateTrajectory_eq_zero_iff A B x₀ (u (φ r)) (T_seq (φ r))).mp
        (hu_opt (φ r)).2.1
      rw [hx_steer, neg_neg]
    have h_steer_lim : stateTrajectory A B x₀ u_lim T = 0 := by
      rw [stateTrajectory_eq_zero_iff]
      have hcomb := h_int_T.add h_tail
      rw [h_sum_const, add_zero] at hcomb
      have heq := tendsto_nhds_unique tendsto_const_nhds hcomb
      rw [← heq, neg_neg]
    have h_cost_seq : ∀ r, costFinite T (uExt (φ r)) ≤ a := by
      intro r
      have hTφ := le_trans hT.le (hT_prop (φ r)).1
      have hnorm :=
        ((huExt_adm (φ r)).mono_horizon (hT_prop (φ r)).2).intervalIntegrable hTφ |>.norm
      have hle_Tseq : costFinite T (uExt (φ r)) ≤ costFinite (T_seq (φ r)) (uExt (φ r)) := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hnorm.mono_set (by
            rw [uIcc_of_le hT.le, uIcc_of_le hTφ]
            exact Icc_subset_Icc_right (hT_prop (φ r)).1))
          (hnorm.mono_set (by
            rw [uIcc_of_le (hT_prop (φ r)).1, uIcc_of_le hTφ]
            exact Icc_subset_Icc_left hT.le))
        rw [costFinite_def, costFinite_def, ← hsplit]
        have hnonneg : 0 ≤ ∫ t in T..(T_seq (φ r)), ‖uExt (φ r) t‖ :=
          intervalIntegral.integral_nonneg (hT_prop (φ r)).1 fun _ _ ↦ norm_nonneg _
        linarith
      have heq_Tseq :
          costFinite (T_seq (φ r)) (uExt (φ r)) = costFinite (T_seq (φ r)) (u (φ r)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hTφ] at ht
        simp [uExt, ht.2]
      calc costFinite T (uExt (φ r))
          ≤ costFinite (T_seq (φ r)) (u (φ r)) := by rwa [heq_Tseq] at hle_Tseq
        _ = optCostFinite A B (T_seq (φ r)) x₀ := (hu_opt (φ r)).2.2
        _ ≤ a := hT_cost (φ r)
    have h_cost_lim : costFinite T u_lim ≤ a :=
      costFinite_le_of_weak hT.le
        (fun r ↦ (huExt_adm (φ r)).mono_horizon (by linarith))
        (hu_lim_adm.mono_horizon (by linarith)) hweak_T h_cost_seq
    linarith [optCostFinite_le_costFinite hT.le
      (hu_lim_adm.mono_horizon (by linarith)) h_steer_lim]
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with T' (hT' : T ≤ T')
    exact (optCostFinite_antitone_horizon hT.le hT' hx₀).trans_lt hb

/-- Existence of a strictly shorter horizon `T_star < T` achieving cost `< b` (`L1.tex:300-329`). -/
private theorem exists_subhorizon_cost_lt (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ interior (attainableSet A B T))
    {b : ℝ} (hb : optCostFinite A B T x₀ < b) :
    ∃ T_star ∈ Ioo 0 T,
      x₀ ∈ attainableSet A B T_star ∧ optCostFinite A B T_star x₀ < b := by
  set ε : ℝ := b - optCostFinite A B T x₀
  have hε : 0 < ε := sub_pos.mpr hb
  obtain ⟨u_opt, hu_opt_adm, hu_opt_steer, hu_opt_cost⟩ :=
    exists_optimalControl_finite hT.le (interior_subset hx₀)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  set ν₀ : ℝ := (‖x₀‖ + r / 2) / (‖x₀‖ + r)
  have hν₀_pos : 0 < ν₀ := div_pos (by positivity) (by positivity)
  have hν₀_lt : ν₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h_scaled_mem : ν₀⁻¹ • x₀ ∈ attainableSet A B T := by
    refine interior_subset (hr_ball ?_)
    have hdiff_smul : ν₀⁻¹ • x₀ - x₀ = (ν₀⁻¹ - 1) • x₀ := by rw [sub_smul, one_smul]
    rw [Metric.mem_ball, dist_eq_norm, hdiff_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hν₀_pos).mpr hν₀_lt.le))]
    have h_eq_coeff : (ν₀⁻¹ - 1) * ‖x₀‖ = (r / 2) * ‖x₀‖ / (‖x₀‖ + r / 2) := by
      dsimp only [ν₀]
      have hpos1 : (0 : ℝ) < ‖x₀‖ + r / 2 := by positivity
      have hpos2 : (0 : ℝ) < ‖x₀‖ + r := by positivity
      field_simp
      ring
    rw [h_eq_coeff]
    calc (r / 2) * ‖x₀‖ / (‖x₀‖ + r / 2)
        ≤ (r / 2) * (‖x₀‖ + r / 2) / (‖x₀‖ + r / 2) := by gcongr; linarith
      _ = r / 2 := mul_div_cancel_right₀ (r / 2) (by positivity)
      _ < r := half_lt_self hr_pos
  obtain ⟨v₀, hv₀_adm, hv₀_int⟩ :=
    mem_attainableSet_iff_integral.mp (neg_mem_attainableSet h_scaled_mem)
  set s : ℝ := min (1 / 2) (ε / (8 * T))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hε (by positivity))
  have hs_lt : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let v : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ (s * ν₀) • v₀ t + (1 - s) • u_opt t
  set ν : ℝ := s * ν₀ + (1 - s)
  have hν_pos : 0 < ν := by positivity
  have hν_lt : ν < 1 := by dsimp only [ν]; nlinarith
  have hv_bound : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ ν := fun t ht ↦ by
    calc ‖v t‖ ≤ ‖(s * ν₀) • v₀ t‖ + ‖(1 - s) • u_opt t‖ := norm_add_le _ _
      _ = (s * ν₀) * ‖v₀ t‖ + (1 - s) * ‖u_opt t‖ := by
          simp [norm_smul, Real.norm_of_nonneg (mul_nonneg hs_pos.le hν₀_pos.le),
            Real.norm_of_nonneg (sub_nonneg.mpr hs_lt.le)]
      _ ≤ (s * ν₀) * 1 + (1 - s) * 1 := by
          gcongr
          · exact hv₀_adm.2 t ht
          · exact hu_opt_adm.2 t ht
      _ = ν := by dsimp only [ν]; ring
  have hv_adm : IsAdmissibleControl T v :=
    ⟨(hv₀_adm.1.const_smul (s * ν₀)).add (hu_opt_adm.1.const_smul (1 - s)),
      fun t ht ↦ (hv_bound t ht).trans hν_lt.le⟩
  have hv_steer : x₀ = -∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (v t) := by
    have h1 : IntervalIntegrable
        (fun t ↦ (s * ν₀) • matCLM (exp ((-t) • A) * B) (v₀ t)) volume 0 T :=
      (intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hv₀_adm).smul (s * ν₀)
    have h2 : IntervalIntegrable
        (fun t ↦ (1 - s) • matCLM (exp ((-t) • A) * B) (u_opt t)) volume 0 T :=
      (intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hu_opt_adm).smul (1 - s)
    have hfun : (fun t ↦ matCLM (exp ((-t) • A) * B) (v t)) =
        fun t ↦ (s * ν₀) • matCLM (exp ((-t) • A) * B) (v₀ t) +
          (1 - s) • matCLM (exp ((-t) • A) * B) (u_opt t) := by
      ext t; simp [v, map_add, map_smul]
    have h_u_opt_int : ∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (u_opt t) = -x₀ := by
      rw [← neg_eq_iff_eq_neg]
      exact ((stateTrajectory_eq_zero_iff A B x₀ u_opt T).mp hu_opt_steer).symm
    rw [hfun, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul, ← hv₀_int]
    have h_x₀_cancel : (s * ν₀) • (-(ν₀⁻¹ • x₀)) = -(s • x₀) := by
      rw [smul_neg, smul_smul, mul_assoc, mul_inv_cancel₀ hν₀_pos.ne', mul_one]
    rw [h_x₀_cancel, h_u_opt_int]
    module
  have hv_cost : costFinite T v ≤ optCostFinite A B T x₀ + ε / 4 := by
    have h_ptwise : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ ‖u_opt t‖ + 2 * s := by
      intro t ht
      have hdiff : v t - u_opt t = s • (ν₀ • v₀ t - u_opt t) := by
        dsimp only [v]; rw [smul_sub, sub_smul, one_smul, mul_smul]; abel
      have hnorm_diff : ‖v t - u_opt t‖ ≤ 2 * s := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have htri : ‖ν₀ • v₀ t - u_opt t‖ ≤ 2 := by
          calc ‖ν₀ • v₀ t - u_opt t‖ ≤ ‖ν₀ • v₀ t‖ + ‖u_opt t‖ := norm_sub_le _ _
            _ = ν₀ * ‖v₀ t‖ + ‖u_opt t‖ := by
                rw [norm_smul, Real.norm_of_nonneg hν₀_pos.le]
            _ ≤ 1 * 1 + 1 := by
                have hv₀_le : ‖v₀ t‖ ≤ 1 := hv₀_adm.2 t ht
                have hu_le : ‖u_opt t‖ ≤ 1 := hu_opt_adm.2 t ht
                nlinarith [hν₀_pos, hν₀_lt, norm_nonneg (v₀ t)]
            _ = 2 := by ring
        nlinarith
      linarith [norm_sub_norm_le (v t) (u_opt t)]
    calc costFinite T v
        ≤ ∫ t in (0 : ℝ)..T, (‖u_opt t‖ + 2 * s) :=
          intervalIntegral.integral_mono_on hT.le (hv_adm.intervalIntegrable hT.le).norm
            ((hu_opt_adm.intervalIntegrable hT.le).norm.add intervalIntegrable_const) h_ptwise
      _ = costFinite T u_opt + (2 * s) * T := by
          rw [intervalIntegral.integral_add (hu_opt_adm.intervalIntegrable hT.le).norm
            intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            mul_comm T]
          rfl
      _ ≤ optCostFinite A B T x₀ + ε / 4 := by
          rw [hu_opt_cost]
          have hmul : (2 * s) * T ≤ ε / 4 := by
            calc (2 * s) * T ≤ (2 * (ε / (8 * T))) * T := by
                  gcongr; exact min_le_right _ _
              _ = ε / 4 := by field_simp; norm_num
          linarith
  set τ : ℝ := max (T / 2) (T - ε / 8)
  have hτ_pos : 0 < τ := lt_of_lt_of_le (half_pos hT) (le_max_left _ _)
  have hτ_lt : τ < T := max_lt (half_lt_self hT) (by linarith)
  let w₀ : EuclideanSpace ℝ (Fin n) := -∫ t in τ..T, matCLM (exp ((-t) • A) * B) (v t)
  have hw₀_scaled_mem : ν⁻¹ • w₀ ∈ attainableSetInterval A B τ T := by
    refine mem_attainableSetInterval_iff.mpr ⟨fun t ↦ -(ν⁻¹ • v t), ?_, ?_⟩
    · refine ⟨(hv_adm.1.mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_left hτ_pos.le) le_rfl)).const_smul ν⁻¹ |>.neg,
        fun t ht ↦ ?_⟩
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hν_pos.le)]
      calc ν⁻¹ * ‖v t‖ ≤ ν⁻¹ * ν :=
            mul_le_mul_of_nonneg_left (hv_bound t (Icc_subset_Icc_left hτ_pos.le ht))
              (inv_nonneg.mpr hν_pos.le)
        _ = 1 := inv_mul_cancel₀ hν_pos.ne'
    · have hfun : (fun t ↦ matCLM (exp ((-t) • A) * B) (-(ν⁻¹ • v t))) =
          fun t ↦ (-ν⁻¹) • matCLM (exp ((-t) • A) * B) (v t) := by
        ext t; simp [map_neg, map_smul, neg_smul]
      rw [hfun, intervalIntegral.integral_smul, neg_smul]
      dsimp only [w₀]
      rw [smul_neg]
  have hw₀_int : w₀ ∈ interior (attainableSetInterval A B τ T) := by
    rw [show w₀ = ν • (ν⁻¹ • w₀) by rw [smul_smul, mul_inv_cancel₀ hν_pos.ne', one_smul]]
    exact smul_mem_interior_of_zero_mem_interior (convex_attainableSetInterval A B hτ_lt.le)
      (zero_mem_interior_attainableSetInterval hT ⟨x₀, hx₀⟩ hτ_lt)
      hw₀_scaled_mem hν_pos hν_lt
  obtain ⟨Ub, _, _, _, hUb_open, hT_Ub, _, _, _, hA_UA, _, hB_UB, h_pert⟩ :=
    eventually_mem_interior_attainableSetInterval hn hτ_pos.le hτ_lt hw₀_int
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hUb_open T hT_Ub
  set T_star : ℝ := max ((τ + T) / 2) (T - δ₁ / 2)
  have hT_star_gt : τ < T_star := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT_star_lt : T_star < T := max_lt (by linarith) (by linarith)
  have hT_star_Ub : T_star ∈ Ub := by
    refine hδ₁_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hT_star_lt.le), neg_sub]
    have : T - δ₁ / 2 ≤ T_star := le_max_right _ _
    linarith
  obtain ⟨_, hw₀_Tstar⟩ := h_pert T_star hT_star_Ub w₀ ‹_› A hA_UA B hB_UB
  obtain ⟨v_τ, hv_τ_adm, hw₀_eq⟩ := mem_attainableSetInterval_iff.mp (interior_subset hw₀_Tstar)
  let u_star : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ if t ≤ τ then v t else -v_τ t
  have hu_star_adm : IsAdmissibleControl T_star u_star := by
    classical
    have hmeas : AEStronglyMeasurable u_star (volume.restrict (Icc 0 T_star)) := by
      have heq : u_star = (Iic τ).indicator v + (Ioi τ).indicator (fun t ↦ -v_τ t) := by
        ext t i
        by_cases ht : t ≤ τ
        · simp [u_star, ht, Set.indicator_of_mem]
        · simp [u_star, ht, Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_not_ge ht))]
      rw [heq]
      refine AEStronglyMeasurable.add ?_ ?_
      · rw [aestronglyMeasurable_indicator_iff measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic]
        have hsub1 : Iic τ ∩ Icc 0 T_star ⊆ Icc 0 T := fun _ ht ↦ ⟨ht.2.1, ht.1.trans hτ_lt.le⟩
        exact hv_adm.1.mono_measure (Measure.restrict_mono hsub1 le_rfl)
      · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi]
        have hsub2 : Ioi τ ∩ Icc 0 T_star ⊆ Icc τ T_star := fun _ ht ↦ ⟨le_of_lt ht.1, ht.2.2⟩
        exact hv_τ_adm.1.neg.mono_measure (Measure.restrict_mono hsub2 le_rfl)
    refine ⟨hmeas, fun t ht ↦ ?_⟩
    by_cases htτ : t ≤ τ
    · simp only [u_star, htτ, ↓reduceIte]; exact hv_adm.2 t ⟨ht.1, htτ.trans hτ_lt.le⟩
    · simp only [u_star, htτ, ↓reduceIte, norm_neg]
      exact hv_τ_adm.2 t ⟨le_of_lt (lt_of_not_ge htτ), ht.2⟩
  have hu_star_steer : stateTrajectory A B x₀ u_star T_star = 0 := by
    rw [stateTrajectory_eq_zero_iff]
    have hTstar_nn : 0 ≤ T_star := le_trans hτ_pos.le hT_star_gt.le
    have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hTstar_nn hu_star_adm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le hτ_pos.le, uIcc_of_le hTstar_nn]
        exact Icc_subset_Icc_right hT_star_gt.le))
      (hint.mono_set (by
        rw [uIcc_of_le hT_star_gt.le, uIcc_of_le hTstar_nn]
        exact Icc_subset_Icc_left hτ_pos.le)),
      neg_add_rev]
    have hleft :
        (∫ t in (0 : ℝ)..τ, matCLM (exp ((-t) • A) * B) (u_star t)) =
          ∫ t in (0 : ℝ)..τ, matCLM (exp ((-t) • A) * B) (v t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hτ_pos.le] at ht; simp [u_star, ht.2]
    have hright :
        -(∫ t in τ..T_star, matCLM (exp ((-t) • A) * B) (u_star t)) = w₀ := by
      rw [hw₀_eq, intervalIntegral.integral_of_le hT_star_gt.le,
        intervalIntegral.integral_of_le hT_star_gt.le, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp only [u_star, not_le.mpr ht.1, ↓reduceIte, map_neg, neg_neg]
    rw [hleft, hright]
    have hv_split := intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hv_adm
    have hv_sum := intervalIntegral.integral_add_adjacent_intervals
      (hv_split.mono_set (by
        rw [uIcc_of_le hτ_pos.le, uIcc_of_le hT.le]
        exact Icc_subset_Icc_right hτ_lt.le))
      (hv_split.mono_set (by
        rw [uIcc_of_le hτ_lt.le, uIcc_of_le hT.le]
        exact Icc_subset_Icc_left hτ_pos.le))
    rw [hv_steer, ← hv_sum, neg_add_rev]
  have hu_star_cost : costFinite T_star u_star < b := by
    have hTstar_nn : 0 ≤ T_star := le_trans hτ_pos.le hT_star_gt.le
    have hnorm := (hu_star_adm.intervalIntegrable hTstar_nn).norm
    have hn1 := hnorm.mono_set (by
      rw [uIcc_of_le hτ_pos.le, uIcc_of_le hTstar_nn]; exact Icc_subset_Icc_right hT_star_gt.le)
    have hn2 := hnorm.mono_set (by
      rw [uIcc_of_le hT_star_gt.le, uIcc_of_le hTstar_nn]; exact Icc_subset_Icc_left hτ_pos.le)
    rw [costFinite_def, ← intervalIntegral.integral_add_adjacent_intervals hn1 hn2]
    have h1 : (∫ t in (0 : ℝ)..τ, ‖u_star t‖) ≤ costFinite T v := by
      have hv_norm := (hv_adm.intervalIntegrable hT.le).norm
      have hcongr : (∫ t in (0 : ℝ)..τ, ‖u_star t‖) = ∫ t in (0 : ℝ)..τ, ‖v t‖ := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hτ_pos.le] at ht; simp [u_star, ht.2]
      have hv_split_norm := intervalIntegral.integral_add_adjacent_intervals
        (hv_norm.mono_set (by
          rw [uIcc_of_le hτ_pos.le, uIcc_of_le hT.le]
          exact Icc_subset_Icc_right hτ_lt.le))
        (hv_norm.mono_set (by
          rw [uIcc_of_le hτ_lt.le, uIcc_of_le hT.le]
          exact Icc_subset_Icc_left hτ_pos.le))
      rw [hcongr, costFinite_def]
      have hnn : 0 ≤ ∫ t in τ..T, ‖v t‖ :=
        intervalIntegral.integral_nonneg hτ_lt.le fun _ _ ↦ norm_nonneg _
      linarith [hv_split_norm]
    have h2 : (∫ t in τ..T_star, ‖u_star t‖) ≤ T - τ := by
      calc (∫ t in τ..T_star, ‖u_star t‖)
          ≤ ∫ _ in τ..T_star, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hT_star_gt.le hn2 intervalIntegrable_const
              fun t ht ↦ by
                rw [mem_Icc] at ht
                exact hu_star_adm.2 t ⟨hτ_pos.le.trans ht.1, ht.2⟩
        _ = T_star - τ := by simp
        _ ≤ T - τ := sub_le_sub_right hT_star_lt.le τ
    have hTτ : T - τ ≤ ε / 8 := by
      have : T - ε / 8 ≤ τ := le_max_right _ _
      linarith
    linarith
  refine ⟨T_star, ⟨lt_trans hτ_pos hT_star_gt, hT_star_lt⟩,
    ⟨u_star, hu_star_adm, hu_star_steer⟩,
    (optCostFinite_le_costFinite (le_trans hτ_pos.le hT_star_gt.le)
      hu_star_adm hu_star_steer).trans_lt hu_star_cost⟩

/-- Left-continuity of `T' ↦ optCostFinite A B T' x₀` at `T` (`L1.tex:300-330`). -/
private theorem tendsto_optCostFinite_nhdsLE (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ interior (attainableSet A B T)) :
    Tendsto (fun T' ↦ optCostFinite A B T' x₀) (𝓝[≤] T) (𝓝 (optCostFinite A B T x₀)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hIcc : Icc 0 T ∈ 𝓝[≤] T := by
      rw [mem_nhdsWithin]
      refine ⟨Ioi 0, isOpen_Ioi, hT, fun t ht ↦ ⟨le_of_lt ht.1, ht.2⟩⟩
    rw [optCostFinite_zero_dim A B hT.le x₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hIcc] with T' hT'
    exact (optCostFinite_zero_dim A B hT'.1 x₀).symm
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have hopen := isOpen_interiorAttainableDomain n m
    have hdom0 : (T, x₀, A, B) ∈ interiorAttainableDomain n m :=
      mem_interiorAttainableDomain_iff.mpr ⟨hT, hx₀⟩
    have hmem_nhds : {T' : ℝ | (T', x₀, A, B) ∈ interiorAttainableDomain n m} ∈ 𝓝 T :=
      ((continuous_id.prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_const))).tendsto T).eventually
        (IsOpen.mem_nhds hopen hdom0)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    set T₁ : ℝ := max (T / 2) (T - δ₀ / 2)
    have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (half_pos hT) (le_max_left _ _)
    have hT₁_lt : T₁ < T := max_lt (half_lt_self hT) (by linarith)
    have hIcc : Icc T₁ T ∈ 𝓝[≤] T := by
      rw [mem_nhdsWithin]
      refine ⟨Ioi T₁, isOpen_Ioi, hT₁_lt, fun t ht ↦ ⟨le_of_lt ht.1, ht.2⟩⟩
    filter_upwards [hIcc] with T' hT'
    have hdist : dist T' T < δ₀ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hT'.2), neg_sub]
      have : T - δ₀ / 2 ≤ T' := (le_max_right _ _).trans hT'.1
      linarith
    have hx'_mem : x₀ ∈ attainableSet A B T' :=
      interior_subset (mem_interiorAttainableDomain_iff.mp (hδ₀_ball hdist)).2
    have hanti := optCostFinite_antitone_horizon (le_trans hT₁_pos.le hT'.1) hT'.2 hx'_mem
    linarith
  · intro b hb
    obtain ⟨T_star, ⟨hTstar_pos, hTstar_lt⟩, hx_Tstar, hcost_Tstar⟩ :=
      exists_subhorizon_cost_lt hn A B hT hx₀ hb
    have hIcc : Icc T_star T ∈ 𝓝[≤] T := by
      rw [mem_nhdsWithin]
      refine ⟨Ioi T_star, isOpen_Ioi, hTstar_lt, fun t ht ↦ ⟨le_of_lt ht.1, ht.2⟩⟩
    filter_upwards [hIcc] with T' hT'
    exact (optCostFinite_antitone_horizon hTstar_pos.le hT'.1 hx_Tstar).trans_lt hcost_Tstar

/-- Joint `liminf` lower bound (`L1.tex:338-346`). -/
private theorem eventually_lt_optCostFinite_of_tendsto
    {p : ℕ → ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    {p₀ : ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    (hp : ∀ k, p k ∈ interiorAttainableDomain n m) (hp_tend : Tendsto p atTop (𝓝 p₀))
    (hp₀ : p₀ ∈ interiorAttainableDomain n m)
    {a : ℝ} (ha : a < optCostFinite p₀.2.2.1 p₀.2.2.2 p₀.1 p₀.2.1) :
    ∀ᶠ k in atTop, a < optCostFinite (p k).2.2.1 (p k).2.2.2 (p k).1 (p k).2.1 := by
  rcases p₀ with ⟨T, x₀, A, B⟩
  have hT : 0 < T := (mem_interiorAttainableDomain_iff.mp hp₀).1
  have hp' : ∀ k,
      0 < (p k).1 ∧ (p k).2.1 ∈ interior (attainableSet (p k).2.2.1 (p k).2.2.2 (p k).1) :=
    fun k ↦ mem_interiorAttainableDomain_iff.mp (hp k)
  have hT_tend : Tendsto (fun k ↦ (p k).1) atTop (𝓝 T) :=
    continuous_fst.continuousAt.tendsto.comp hp_tend
  have hx_tend : Tendsto (fun k ↦ (p k).2.1) atTop (𝓝 x₀) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp_tend
  have hA_tend : Tendsto (fun k ↦ (p k).2.2.1) atTop (𝓝 A) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hp_tend
  have hB_tend : Tendsto (fun k ↦ (p k).2.2.2) atTop (𝓝 B) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hp_tend
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hT_le_ev : ∀ᶠ k in atTop, (p k).1 ≤ T + 1 :=
    (hT_tend.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ le_of_lt h
  have hfreq : ∃ᶠ k in atTop,
      (p k).1 ≤ T + 1 ∧ optCostFinite (p k).2.2.1 (p k).2.2.2 (p k).1 (p k).2.1 ≤ a :=
    (hnot.and_eventually hT_le_ev).mono fun _ h ↦ ⟨h.2, le_of_not_gt h.1⟩
  obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extraction_of_frequently_atTop hfreq
  choose u hu_opt using fun r ↦
    exists_optimalControl_finite (hp' (ψ r)).1.le (interior_subset (hp' (ψ r)).2)
  let uExt : ℕ → ℝ → EuclideanSpace ℝ (Fin m) := fun r ↦ extendControlByZero (p (ψ r)).1 (u r)
  have huExt_adm : ∀ r, IsAdmissibleControl (T + 1) (uExt r) := fun r ↦
    (hu_opt r).1.extendControlByZero
  obtain ⟨φ, u_lim, hφ_mono, hu_lim_adm, hweak⟩ :=
    exists_subseq_weak_tendsto_adm (by linarith : 0 ≤ T + 1) huExt_adm
  have hweak_T := tendsto_weak_restrict_left hT.le hweak
  let ρ : ℕ → ℕ := ψ ∘ φ
  have hρ_mono : StrictMono ρ := hψ_mono.comp hφ_mono
  have h_part1 :
      Tendsto (fun s ↦ ∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (uExt (φ s) τ))
        atTop (𝓝 (∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u_lim τ))) :=
    tendsto_integral_exp_mul_weak A B hT.le
      (fun s ↦ (huExt_adm (φ s)).mono_horizon (by linarith))
      (hu_lim_adm.mono_horizon (by linarith)) hweak_T
  let K : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) → ℝ →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun AB t ↦ matCLM (exp ((-t) • AB.1) * AB.2)
  have hK_cont : Continuous fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℝ ↦
      K q.1 q.2 := continuous_exp_neg_smul_mul_joint
  have h_unif : UniformContinuousOn
      (fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℝ ↦ K q.1 q.2)
      (Metric.closedBall (A, B) 1 ×ˢ Icc 0 (T + 1)) :=
    ((ProperSpace.isCompact_closedBall (A, B) 1).prod
      isCompact_Icc).uniformContinuousOn_of_continuous hK_cont.continuousOn
  obtain ⟨C₀, hC₀⟩ := (((ProperSpace.isCompact_closedBall (A, B) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T + 1))).image
      (continuous_norm.comp hK_cont)).bddAbove
  set C : ℝ := max C₀ 1
  have hAB_tend : Tendsto (fun s ↦ ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2)) atTop (𝓝 (A, B)) := by
    rw [nhds_prod_eq]
    exact (hA_tend.comp hρ_mono.tendsto_atTop).prodMk (hB_tend.comp hρ_mono.tendsto_atTop)
  have h_part2 :
      Tendsto (fun s ↦
        (∫ τ in (0 : ℝ)..T, K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ)) -
        (∫ τ in (0 : ℝ)..T, K (A, B) τ (uExt (φ s) τ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp h_unif
      (ε / (T + 1)) (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hAB_tend (min 1 δ₁) (lt_min zero_lt_one hδ₁_pos)
    refine ⟨N, fun s hs ↦ ?_⟩
    rw [dist_zero_right]
    have hint1 := (intervalIntegrable_exp_mul_control
      (A := (p (ρ s)).2.2.1) (B := (p (ρ s)).2.2.2) (by linarith : 0 ≤ T + 1)
      (huExt_adm (φ s))).mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le (by linarith : 0 ≤ T + 1)]
        exact Icc_subset_Icc_right (by linarith))
    have hint2 := (intervalIntegrable_exp_mul_control
      (A := A) (B := B) (by linarith : 0 ≤ T + 1)
      (huExt_adm (φ s))).mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le (by linarith : 0 ≤ T + 1)]
        exact Icc_subset_Icc_right (by linarith))
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hbd : ∀ τ ∈ uIoc 0 T,
        ‖K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ) -
          K (A, B) τ (uExt (φ s) τ)‖ ≤ ε / (T + 1) := by
      intro τ hτ
      have hτ_Icc : τ ∈ Icc 0 (T + 1) := by
        rw [uIoc_of_le hT.le] at hτ
        exact ⟨hτ.1.le, hτ.2.trans (by linarith)⟩
      have hd := hN s hs
      have hmem1 : (((p (ρ s)).2.2.1, (p (ρ s)).2.2.2), τ) ∈
          Metric.closedBall (A, B) 1 ×ˢ Icc 0 (T + 1) :=
        ⟨Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hd (min_le_left _ _))), hτ_Icc⟩
      have hmem2 : ((A, B), τ) ∈ Metric.closedBall (A, B) 1 ×ˢ Icc 0 (T + 1) :=
        ⟨Metric.mem_closedBall_self zero_le_one, hτ_Icc⟩
      have hdist_p : dist (((p (ρ s)).2.2.1, (p (ρ s)).2.2.2), τ) ((A, B), τ) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le hd (min_le_right _ _), by simp [hδ₁_pos]⟩
      have hK_diff :
          ‖K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ - K (A, B) τ‖ < ε / (T + 1) := by
        simpa [dist_eq_norm] using hδ₁ _ hmem1 _ hmem2 hdist_p
      calc ‖K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ) -
              K (A, B) τ (uExt (φ s) τ)‖
          = ‖(K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ - K (A, B) τ) (uExt (φ s) τ)‖ := rfl
        _ ≤ ‖K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ - K (A, B) τ‖ * ‖uExt (φ s) τ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ε / (T + 1)) * 1 := by gcongr; exact (huExt_adm (φ s)).2 τ hτ_Icc
        _ = ε / (T + 1) := mul_one _
    calc ‖∫ τ in (0 : ℝ)..T,
          (K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ) - K (A, B) τ (uExt (φ s) τ))‖
        ≤ (ε / (T + 1)) * |T - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = (ε / (T + 1)) * T := by rw [sub_zero, abs_of_pos hT]
      _ < (ε / (T + 1)) * (T + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have h_part3 :
      Tendsto (fun s ↦
        ∫ τ in T..(p (ρ s)).1, K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ))
        atTop (𝓝 0) := by
    have hnorm_tend : Tendsto (fun s ↦ C * |(p (ρ s)).1 - T|) atTop (𝓝 0) := by
      have hd : Tendsto (fun s ↦ |(p (ρ s)).1 - T|) atTop (𝓝 0) := by
        simpa [Real.dist_eq] using
          tendsto_iff_dist_tendsto_zero.mp (hT_tend.comp hρ_mono.tendsto_atTop)
      simpa using (tendsto_const_nhds (x := C)).mul hd
    refine squeeze_zero_norm' ?_ hnorm_tend
    have hAB_ball : ∀ᶠ s in atTop, dist ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) (A, B) < 1 :=
      hAB_tend.eventually (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hAB_ball] with s hs
    have hsub : uIcc T (p (ρ s)).1 ⊆ Icc 0 (T + 1) := by
      rw [← uIcc_of_le (by linarith : 0 ≤ T + 1)]
      exact uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨hT.le, by linarith⟩)
        (by rw [uIcc_of_le (by linarith)]; exact ⟨(hp' (ρ s)).1.le, (hψ_prop (φ s)).1⟩)
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτ_Icc := hsub (uIoc_subset_uIcc hτ)
    have hmem : (((p (ρ s)).2.2.1, (p (ρ s)).2.2.2), τ) ∈
        Metric.closedBall (A, B) 1 ×ˢ Icc 0 (T + 1) :=
      ⟨Metric.mem_closedBall.mpr hs.le, hτ_Icc⟩
    calc ‖K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ)‖
        ≤ ‖K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ‖ * ‖uExt (φ s) τ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := by
          gcongr
          · exact (hC₀ ⟨_, hmem, rfl⟩).trans (le_max_left C₀ 1)
          · exact (huExt_adm (φ s)).2 τ hτ_Icc
      _ = C := mul_one _
  have h_total_eq :
      (fun s ↦
        (∫ τ in (0 : ℝ)..T, K (A, B) τ (uExt (φ s) τ)) +
        ((∫ τ in (0 : ℝ)..T, K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ)) -
          (∫ τ in (0 : ℝ)..T, K (A, B) τ (uExt (φ s) τ))) +
        (∫ τ in T..(p (ρ s)).1, K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ))) =
      fun s ↦ -(p (ρ s)).2.1 := by
    ext s
    have hsimp :
        (∫ τ in (0 : ℝ)..T, K (A, B) τ (uExt (φ s) τ)) +
        ((∫ τ in (0 : ℝ)..T, K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ)) -
          (∫ τ in (0 : ℝ)..T, K (A, B) τ (uExt (φ s) τ))) =
        ∫ τ in (0 : ℝ)..T, K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ) := by
      abel
    rw [hsimp]
    have hint := intervalIntegrable_exp_mul_control
      (A := (p (ρ s)).2.2.1) (B := (p (ρ s)).2.2.2) (by linarith : 0 ≤ T + 1) (huExt_adm (φ s))
    have hint1 := hint.mono_set (by
      rw [uIcc_of_le hT.le, uIcc_of_le (by linarith : 0 ≤ T + 1)]
      exact Icc_subset_Icc_right (by linarith))
    have hint2 := hint.mono_set (
      uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨hT.le, by linarith⟩)
        (by rw [uIcc_of_le (by linarith)]; exact ⟨(hp' (ρ s)).1.le, (hψ_prop (φ s)).1⟩))
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hcongr :
        (∫ τ in (0 : ℝ)..(p (ρ s)).1,
          K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (uExt (φ s) τ)) =
          ∫ τ in (0 : ℝ)..(p (ρ s)).1,
            K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ (u (φ s) τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le (hp' (ρ s)).1.le] at hτ
      dsimp only [uExt]
      exact congrArg (K ((p (ρ s)).2.2.1, (p (ρ s)).2.2.2) τ)
        (extendControlByZero_of_le hτ.2 _)
    rw [hcongr]
    have hx_steer := (stateTrajectory_eq_zero_iff (p (ρ s)).2.2.1 (p (ρ s)).2.2.2
      (p (ρ s)).2.1 (u (φ s)) (p (ρ s)).1).mp (hu_opt (φ s)).2.1
    dsimp only [K]
    rw [hx_steer, neg_neg]
  have h_steer_lim : stateTrajectory A B x₀ u_lim T = 0 := by
    rw [stateTrajectory_eq_zero_iff]
    have hcomb := (h_part1.add h_part2).add h_part3
    rw [h_total_eq, add_zero, add_zero] at hcomb
    have heq := tendsto_nhds_unique (hx_tend.comp hρ_mono.tendsto_atTop).neg hcomb
    rw [← heq, neg_neg]
  have h_cost_seq : ∀ s, costFinite T (uExt (φ s)) ≤ a := by
    intro s
    have h_le_Tρ : costFinite T (uExt (φ s)) ≤ costFinite (p (ρ s)).1 (u (φ s)) := by
      rcases le_total T (p (ρ s)).1 with hT_le | hT_ge
      · have hnorm := ((huExt_adm (φ s)).mono_horizon (hψ_prop (φ s)).1).intervalIntegrable
          (hp' (ρ s)).1.le |>.norm
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hnorm.mono_set (by
            rw [uIcc_of_le hT.le, uIcc_of_le (hp' (ρ s)).1.le]
            exact Icc_subset_Icc_right hT_le))
          (hnorm.mono_set (by
            rw [uIcc_of_le hT_le, uIcc_of_le (hp' (ρ s)).1.le]
            exact Icc_subset_Icc_left hT.le))
        rw [costFinite_def, costFinite_def]
        have hcongr : (∫ t in (0 : ℝ)..(p (ρ s)).1, ‖uExt (φ s) t‖) =
            ∫ t in (0 : ℝ)..(p (ρ s)).1, ‖u (φ s) t‖ := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le (hp' (ρ s)).1.le] at ht
          exact congrArg norm (extendControlByZero_of_le ht.2 _)
        have hnn : 0 ≤ ∫ t in T..(p (ρ s)).1, ‖uExt (φ s) t‖ :=
          intervalIntegral.integral_nonneg hT_le fun _ _ ↦ norm_nonneg _
        linarith [hsplit, hcongr, hnn]
      · have hnorm :=
          ((huExt_adm (φ s)).mono_horizon (by linarith)).intervalIntegrable hT.le |>.norm
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hnorm.mono_set (by
            rw [uIcc_of_le (hp' (ρ s)).1.le, uIcc_of_le hT.le]
            exact Icc_subset_Icc_right hT_ge))
          (hnorm.mono_set (by
            rw [uIcc_of_le hT_ge, uIcc_of_le hT.le]
            exact Icc_subset_Icc_left (hp' (ρ s)).1.le))
        rw [costFinite_def, costFinite_def, ← hsplit]
        have hcongr : (∫ t in (0 : ℝ)..(p (ρ s)).1, ‖uExt (φ s) t‖) =
            ∫ t in (0 : ℝ)..(p (ρ s)).1, ‖u (φ s) t‖ := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le (hp' (ρ s)).1.le] at ht
          exact congrArg norm (extendControlByZero_of_le ht.2 _)
        have hright : (∫ t in (p (ρ s)).1..T, ‖uExt (φ s) t‖) = 0 := by
          rw [intervalIntegral.integral_of_le hT_ge]
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
          rw [mem_Ioc] at ht
          dsimp only [uExt]
          have hgt : (p (ψ (φ s))).1 < t := ht.1
          rw [extendControlByZero_of_gt hgt, norm_zero]
        linarith
    calc costFinite T (uExt (φ s))
        ≤ costFinite (p (ρ s)).1 (u (φ s)) := h_le_Tρ
      _ = optCostFinite (p (ρ s)).2.2.1 (p (ρ s)).2.2.2 (p (ρ s)).1 (p (ρ s)).2.1 :=
          (hu_opt (φ s)).2.2
      _ ≤ a := (hψ_prop (φ s)).2
  have h_cost_lim : costFinite T u_lim ≤ a :=
    costFinite_le_of_weak hT.le
      (fun s ↦ (huExt_adm (φ s)).mono_horizon (by linarith))
      (hu_lim_adm.mono_horizon (by linarith)) hweak_T h_cost_seq
  linarith [optCostFinite_le_costFinite hT.le (hu_lim_adm.mono_horizon (by linarith)) h_steer_lim]

/-- Joint `limsup` upper bound (`L1.tex:348-362`). -/
private theorem eventually_optCostFinite_lt_of_tendsto (hn : 0 < n)
    {p : ℕ → ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    {p₀ : ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    (hp : ∀ k, p k ∈ interiorAttainableDomain n m) (hp_tend : Tendsto p atTop (𝓝 p₀))
    (hp₀ : p₀ ∈ interiorAttainableDomain n m)
    {b : ℝ} (hb : optCostFinite p₀.2.2.1 p₀.2.2.2 p₀.1 p₀.2.1 < b) :
    ∀ᶠ k in atTop, optCostFinite (p k).2.2.1 (p k).2.2.2 (p k).1 (p k).2.1 < b := by
  rcases p₀ with ⟨T, x₀, A, B⟩
  have hdom_T : 0 < T ∧ x₀ ∈ interior (attainableSet A B T) :=
    mem_interiorAttainableDomain_iff.mp hp₀
  have hT : 0 < T := hdom_T.1
  have hx₀ : x₀ ∈ interior (attainableSet A B T) := hdom_T.2
  have hp' : ∀ k,
      0 < (p k).1 ∧ (p k).2.1 ∈ interior (attainableSet (p k).2.2.1 (p k).2.2.2 (p k).1) :=
    fun k ↦ mem_interiorAttainableDomain_iff.mp (hp k)
  have hT_tend : Tendsto (fun k ↦ (p k).1) atTop (𝓝 T) :=
    continuous_fst.continuousAt.tendsto.comp hp_tend
  have hx_tend : Tendsto (fun k ↦ (p k).2.1) atTop (𝓝 x₀) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp_tend
  have hA_tend : Tendsto (fun k ↦ (p k).2.2.1) atTop (𝓝 A) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hp_tend
  have hB_tend : Tendsto (fun k ↦ (p k).2.2.2) atTop (𝓝 B) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hp_tend
  set η : ℝ := (b - optCostFinite A B T x₀) / 2
  have hη : 0 < η := div_pos (sub_pos.mpr hb) two_pos
  have hleft_cont := tendsto_optCostFinite_nhdsLE A B hT hx₀
  have hopen := isOpen_interiorAttainableDomain n m
  have hdom0 : (T, x₀, A, B) ∈ interiorAttainableDomain n m :=
    mem_interiorAttainableDomain_iff.mpr ⟨hT, hx₀⟩
  have hdom_nhds : {T' : ℝ | (T', x₀, A, B) ∈ interiorAttainableDomain n m} ∈ 𝓝 T :=
    ((continuous_id.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_const))).tendsto T).eventually
      (IsOpen.mem_nhds hopen hdom0)
  have hcost_nhds : ∀ᶠ T' in 𝓝[≤] T, optCostFinite A B T' x₀ < optCostFinite A B T x₀ + η :=
    hleft_cont.eventually (Iio_mem_nhds (by linarith))
  have hboth_nhds : ∀ᶠ T' in 𝓝[≤] T,
      (T', x₀, A, B) ∈ interiorAttainableDomain n m ∧
        optCostFinite A B T' x₀ < optCostFinite A B T x₀ + η :=
    Filter.Eventually.and (nhdsWithin_le_nhds hdom_nhds) hcost_nhds
  obtain ⟨U₀, hU₀_open, hT_U₀, hU₀_sub⟩ := mem_nhdsWithin.mp hboth_nhds
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hU₀_open T hT_U₀
  set δ : ℝ := min (min (T / 2) (η / 2)) (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hT) (half_pos hη)) (half_pos hr₀_pos)
  have hδ_lt_T : δ < T :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hT)
  have hδ_le_η : 2 * δ ≤ η := by
    have h1 : δ ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hTδ_mem : T - δ ∈ U₀ ∩ Iic T := by
    refine ⟨hr₀_ball ?_, mem_Iic.mpr (sub_le_self T hδ_pos.le)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith), neg_sub, sub_sub_cancel]
    have : δ ≤ r₀ / 2 := min_le_right _ _
    linarith
  obtain ⟨hdom_Tδ, hcost_Tδ⟩ := hU₀_sub hTδ_mem
  have hTδ_pos : 0 < T - δ := (mem_interiorAttainableDomain_iff.mp hdom_Tδ).1
  have hx₀_Tδ : x₀ ∈ interior (attainableSet A B (T - δ)) :=
    (mem_interiorAttainableDomain_iff.mp hdom_Tδ).2
  obtain ⟨u_δ, hu_δ_adm, hu_δ_steer, hu_δ_cost⟩ :=
    exists_optimalControl_finite hTδ_pos.le (interior_subset hx₀_Tδ)
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (attainableSetInterval A B (T - δ) T) :=
    zero_mem_interior_attainableSetInterval hT ⟨x₀, hx₀⟩ (by linarith)
  obtain ⟨Ub, Uz, UA, UB, hUb_open, hT_Ub, hUz_open, h0_Uz, hUA_open, hA_UA, hUB_open, hB_UB,
      h_pert⟩ :=
    eventually_mem_interior_attainableSetInterval hn hTδ_pos.le (by linarith : T - δ < T) h0_int
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    (p k).2.1 + ∫ t in (0 : ℝ)..(T - δ),
      matCLM (exp ((-t) • (p k).2.2.1) * (p k).2.2.2) (u_δ t)
  have hy_tend : Tendsto y atTop (𝓝 0) := by
    have hcontOn := continuousOn_integral_exp_mul (n := n) hTδ_pos.le hu_δ_adm
    have hcomp : Continuous fun AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
        ((0, T - δ, AB.1, AB.2) :
          ℝ × ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    have hcont_AB : Continuous fun AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
        ∫ t in (0 : ℝ)..(T - δ), matCLM (exp ((-t) • AB.1) * AB.2) (u_δ t) :=
      continuousOn_univ.mp (hcontOn.comp hcomp.continuousOn fun AB _ ↦
        ⟨⟨le_rfl, hTδ_pos.le⟩, ⟨hTδ_pos.le, le_rfl⟩, trivial, trivial⟩)
    have h_int_tend :
        Tendsto (fun k ↦ ∫ t in (0 : ℝ)..(T - δ),
          matCLM (exp ((-t) • (p k).2.2.1) * (p k).2.2.2) (u_δ t))
          atTop (𝓝 (-x₀)) := by
      have h_eq : (∫ t in (0 : ℝ)..(T - δ), matCLM (exp ((-t) • A) * B) (u_δ t)) = -x₀ := by
        have hs := (stateTrajectory_eq_zero_iff A B x₀ u_δ (T - δ)).mp hu_δ_steer
        rw [hs, neg_neg]
      rw [← h_eq]
      have hAB_tend : Tendsto (fun k ↦ ((p k).2.2.1, (p k).2.2.2)) atTop (𝓝 (A, B)) := by
        rw [nhds_prod_eq]
        exact hA_tend.prodMk hB_tend
      exact (hcont_AB.tendsto (A, B)).comp hAB_tend
    simpa [y, add_neg_cancel] using hx_tend.add h_int_tend
  have hUz_nhds : Uz ∈ 𝓝 (-0 : EuclideanSpace ℝ (Fin n)) := by
    rw [neg_zero]
    exact IsOpen.mem_nhds hUz_open h0_Uz
  filter_upwards [
    hT_tend.eventually (Iio_mem_nhds (by linarith : T < T + δ)),
    hT_tend.eventually (IsOpen.mem_nhds hUb_open hT_Ub),
    hy_tend.neg.eventually hUz_nhds,
    hA_tend.eventually (IsOpen.mem_nhds hUA_open hA_UA),
    hB_tend.eventually (IsOpen.mem_nhds hUB_open hB_UB)] with
    k hTk_lt hTk_Ub hyk_Uz hAk_UA hBk_UB
  obtain ⟨hTδ_lt_Tk, hyk_int⟩ :=
    h_pert (p k).1 hTk_Ub (-y k) hyk_Uz (p k).2.2.1 hAk_UA (p k).2.2.2 hBk_UB
  obtain ⟨v_k, hv_k_adm, hyk_eq⟩ := mem_attainableSetInterval_iff.mp (interior_subset hyk_int)
  let u_hat : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ if t ≤ T - δ then u_δ t else v_k t
  have hu_hat_adm : IsAdmissibleControl (p k).1 u_hat := by
    classical
    have hmeas : AEStronglyMeasurable u_hat (volume.restrict (Icc 0 (p k).1)) := by
      have heq : u_hat = (Iic (T - δ)).indicator u_δ + (Ioi (T - δ)).indicator v_k := by
        ext t i
        by_cases ht : t ≤ T - δ
        · simp [u_hat, ht, Set.indicator_of_mem]
        · simp [u_hat, ht, Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_not_ge ht))]
      rw [heq]
      refine AEStronglyMeasurable.add ?_ ?_
      · rw [aestronglyMeasurable_indicator_iff measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic]
        have hsub1 : Iic (T - δ) ∩ Icc 0 (p k).1 ⊆ Icc 0 (T - δ) := fun _ ht ↦ ⟨ht.2.1, ht.1⟩
        exact hu_δ_adm.1.mono_measure (Measure.restrict_mono hsub1 le_rfl)
      · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi]
        have hsub2 : Ioi (T - δ) ∩ Icc 0 (p k).1 ⊆ Icc (T - δ) (p k).1 :=
          fun _ ht ↦ ⟨le_of_lt ht.1, ht.2.2⟩
        exact hv_k_adm.1.mono_measure (Measure.restrict_mono hsub2 le_rfl)
    refine ⟨hmeas, fun t ht ↦ ?_⟩
    rw [mem_Icc] at ht
    by_cases htδ : t ≤ T - δ
    · simp only [u_hat, htδ, ↓reduceIte]; exact hu_δ_adm.2 t ⟨ht.1, htδ⟩
    · simp only [u_hat, htδ, ↓reduceIte]; exact hv_k_adm.2 t ⟨le_of_lt (lt_of_not_ge htδ), ht.2⟩
  have hu_hat_steer : stateTrajectory (p k).2.2.1 (p k).2.2.2 (p k).2.1 u_hat (p k).1 = 0 := by
    rw [stateTrajectory_eq_zero_iff]
    have hint := intervalIntegrable_exp_mul_control
      (A := (p k).2.2.1) (B := (p k).2.2.2) (hp' k).1.le hu_hat_adm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le hTδ_pos.le, uIcc_of_le (hp' k).1.le]
        exact Icc_subset_Icc_right hTδ_lt_Tk.le))
      (hint.mono_set (by
        rw [uIcc_of_le hTδ_lt_Tk.le, uIcc_of_le (hp' k).1.le]
        exact Icc_subset_Icc_left hTδ_pos.le)),
      neg_add_rev]
    have h1 :
        (∫ t in (0 : ℝ)..(T - δ),
          matCLM (exp ((-t) • (p k).2.2.1) * (p k).2.2.2) (u_hat t)) =
          ∫ t in (0 : ℝ)..(T - δ),
            matCLM (exp ((-t) • (p k).2.2.1) * (p k).2.2.2) (u_δ t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hTδ_pos.le] at ht; simp [u_hat, ht.2]
    have h2 :
        (∫ t in (T - δ)..(p k).1,
          matCLM (exp ((-t) • (p k).2.2.1) * (p k).2.2.2) (u_hat t)) = -y k := by
      rw [hyk_eq, intervalIntegral.integral_of_le hTδ_lt_Tk.le,
        intervalIntegral.integral_of_le hTδ_lt_Tk.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [mem_Ioc] at ht
      simp [u_hat, not_le.mpr ht.1]
    rw [h1, h2]
    dsimp only [y]
    abel
  have hu_hat_cost : costFinite (p k).1 u_hat < b := by
    have hnorm := (hu_hat_adm.intervalIntegrable (hp' k).1.le).norm
    have hn1 := hnorm.mono_set (by
      rw [uIcc_of_le hTδ_pos.le, uIcc_of_le (hp' k).1.le]
      exact Icc_subset_Icc_right hTδ_lt_Tk.le)
    have hn2 := hnorm.mono_set (by
      rw [uIcc_of_le hTδ_lt_Tk.le, uIcc_of_le (hp' k).1.le]
      exact Icc_subset_Icc_left hTδ_pos.le)
    rw [costFinite_def, ← intervalIntegral.integral_add_adjacent_intervals hn1 hn2]
    have h1 : (∫ t in (0 : ℝ)..(T - δ), ‖u_hat t‖) = costFinite (T - δ) u_δ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hTδ_pos.le] at ht; simp [u_hat, ht.2]
    have hbd2 : ∀ t ∈ Icc (T - δ) (p k).1, ‖u_hat t‖ ≤ (1 : ℝ) :=
      fun t ht ↦ hu_hat_adm.2 t ⟨hTδ_pos.le.trans ht.1, ht.2⟩
    have h2 : (∫ t in (T - δ)..(p k).1, ‖u_hat t‖) ≤ (p k).1 - (T - δ) := by
      calc (∫ t in (T - δ)..(p k).1, ‖u_hat t‖)
          ≤ ∫ _ in (T - δ)..(p k).1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hTδ_lt_Tk.le hn2 intervalIntegrable_const hbd2
        _ = (p k).1 - (T - δ) := by simp
    have hdiff_lt : (p k).1 - (T - δ) < η := by linarith [hTk_lt, hδ_le_η]
    have hη_eq : 2 * η = b - optCostFinite A B T x₀ := by dsimp only [η]; ring
    linarith [hη_eq]
  exact (optCostFinite_le_costFinite (hp' k).1.le hu_hat_adm hu_hat_steer).trans_lt hu_hat_cost

/-- **Theorem 2 (part 2)** (`arXiv:2404.07913`, Section 2): the finite-horizon optimal cost
`(T, x₀, A, B) ↦ optCostFinite A B T x₀` is jointly continuous on `interiorAttainableDomain n m`. -/
theorem continuousOn_optCostFinite (n m : ℕ) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
        optCostFinite p.2.2.1 p.2.2.2 p.1 p.2.1)
      (interiorAttainableDomain n m) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨T, x₀, A, B⟩ hdom ε hε
  obtain ⟨hT, hx₀⟩ := mem_interiorAttainableDomain_iff.mp hdom
  by_contra hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ q ∈ interiorAttainableDomain n m,
      dist q (T, x₀, A, B) < 1 / ((k : ℝ) + 1) ∧
        ε ≤ dist (optCostFinite q.2.2.1 q.2.2.2 q.1 q.2.1)
          (optCostFinite A B T x₀) := fun k ↦
    hnot (1 / ((k : ℝ) + 1)) (by positivity)
  choose p hp hdist hfar using hex
  have hp_tend : Tendsto p atTop (𝓝 (T, x₀, A, B)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim :
      Tendsto (fun k ↦ optCostFinite (p k).2.2.1 (p k).2.2.2 (p k).1 (p k).2.1) atTop
        (𝓝 (optCostFinite A B T x₀)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h_const :
          (fun k ↦ optCostFinite (p k).2.2.1 (p k).2.2.2 (p k).1 (p k).2.1) =
            fun _ ↦ (0 : ℝ) := funext fun k ↦
          optCostFinite_zero_dim _ _ (mem_interiorAttainableDomain_iff.mp (hp k)).1.le _
      rw [h_const, optCostFinite_zero_dim _ _ hT.le _]
      exact tendsto_const_nhds
    · exact tendsto_order.mpr
        ⟨fun _ ha ↦ eventually_lt_optCostFinite_of_tendsto hp hp_tend hdom ha,
         fun _ hb ↦ eventually_optCostFinite_lt_of_tendsto hn hp hp_tend hdom hb⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  linarith [hfar N, hN N le_rfl]

end ContinuityOptCostFinite

end Papers.arxiv_2404_07913
