module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22703.Defs

import PaperLib.Analysis.Asymptotics.RegularVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Papers.arxiv_2410_22703.HillApprox
import Papers.arxiv_2410_22703.OrderAlignment
import Papers.arxiv_2410_22703.RenyiOrderStats
import Papers.arxiv_2410_22703.WeightHillCLT
import Papers.arxiv_2410_22703.WeightSpacings
import TauCeti.Probability.Quantile

/-!
# Degree-Based PWM Moment Approximation

Formalizes Lemma 14 (`\label{lem:pwm_approx}`, Section 6.6) from Cirkovic, Wang, and Cline
(*"On tail inference in scale-free inhomogeneous random graphs"*, `arXiv:2410.22703`): under
regular variation (`\eqref{eq:rv}`) with `α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`),
`k(n) → ∞`, and `k(n) (log n)^α / n^{1/(4α + 1)} → 0`, the degree-based PWM moments satisfy
`√(k(n)) |I^{(q)}_D(n) / a(n / k(n)) - I^{(q)}_W(n) / a(n / k(n))| →p 0`.

## Main declarations

* `Papers.«arxiv-2410.22703».lem_pwm_approx_norrosReittu`,
  `Papers.«arxiv-2410.22703».lem_pwm_approx_chungLu`: Lemma 14 (`\label{lem:pwm_approx}`) under
  the ordered Norros-Reittu and Chung-Lu models.

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 6.6 `\label{sec:tail_approx}`, `\label{lem:pwm_approx}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_22703

section PwmApproxHelpers

private lemma pwmMomentSeq_eq_ite (n q k : ℕ) (x : Fin n → ℝ) :
    pwmMomentSeq n q k x =
      if hk : 1 < k ∧ k ≤ n then
        ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
          (((i.val + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (q - 1) *
            (decreasingOrderStat n x ⟨i.val, by omega⟩ -
              decreasingOrderStat n x ⟨k - 1, by omega⟩)
      else 0 := rfl

private lemma measurable_tailQuantile_pwm (μ : Measure ℝ) : Measurable (tailQuantile μ) := by
  rw [tailQuantile_def]
  exact μ.measurable_quantile.comp (measurable_const.sub (measurable_const.div measurable_id))

private lemma sum_Icc_zero_inv_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 0 (n - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 + Real.log n := by
  rw [show Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  simp only [Nat.zero_add, Nat.cast_one, div_one]
  refine add_le_add le_rfl ?_
  have htel : ∑ j ∈ Finset.Icc 1 (n - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
      Real.log n := by
    rw [show Finset.Icc 1 (n - 1) = Finset.Ico 1 n by ext; simp; omega]
    have hs := sum_Ico_sub_succ (fun r ↦ Real.log (r : ℝ)) hn
    simpa [Real.log_one] using hs
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq htel
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hj1_pos hj_pos)
  rw [Real.log_div hj1_pos.ne' hj_pos.ne', inv_div,
    show 1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 / ((j + 1 : ℕ) : ℝ) by
      push_cast; field_simp [hj1_pos.ne']; ring] at hlog
  exact hlog

private lemma tendsto_prob_sqrt_mul_log_mul_max_div_tailQuantile_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα2 : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∀ hn : 0 < n, ε ≤ Real.sqrt ((k n : ℝ) * Real.log n *
        decreasingOrderStat n w ⟨0, hn⟩) / tailQuantile μ ((n : ℝ) / (k n : ℝ))})
      atTop (𝓝 0) := by
  have hα : 0 < α := hrv.1
  have ht₀_pos : 0 < t₀ := hlow.2.2.2.1
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hα hk_rate
  have hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hk_log
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      1] with n hlog1
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hlog1 hα.le)) (Nat.cast_nonneg _)
  have htn_top := tendsto_div_atTop_of_div_tendsto_zero hk_top hkn_zero
  let δ : ℝ := (3 * α - 1) / (2 * α * (4 * α + 1))
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨C₀_pot, hC₀_pot, T_p, hTp_pos, hU_pos_Tp, hpot⟩ :=
    hrv.2.hasPotterBound (measurable_tailQuantile_pwm μ) δ hδ
  let C_p : ℝ := C₀_pot * tailQuantile μ T_p * T_p ^ (-(α⁻¹ + δ))
  have hCp_pos : 0 < C_p :=
    mul_pos (mul_pos hC₀_pot (hU_pos_Tp T_p le_rfl)) (Real.rpow_pos_of_pos hTp_pos _)
  have hU_hi : ∀ y ≥ T_p, tailQuantile μ y ≤ C_p * y ^ (α⁻¹ + δ) := fun y hy ↦ by
    have hpy := hpot T_p le_rfl y hy
    have hy_pos : 0 < y := hTp_pos.trans_le hy
    have h1 : 1 ≤ y / T_p := (one_le_div hTp_pos).mpr hy
    rw [Asymptotics.max_rpow_eq_of_one_le h1 hδ] at hpy
    have hmul := (div_le_iff₀ (hU_pos_Tp T_p le_rfl)).mp hpy
    calc tailQuantile μ y
        ≤ C₀_pot * (y / T_p) ^ α⁻¹ * (y / T_p) ^ δ * tailQuantile μ T_p := hmul
      _ = (C₀_pot * tailQuantile μ T_p * T_p ^ (-(α⁻¹ + δ))) * y ^ (α⁻¹ + δ) := by
          rw [Real.div_rpow hy_pos.le hTp_pos.le, Real.div_rpow hy_pos.le hTp_pos.le,
            Real.rpow_add hy_pos, Real.rpow_neg hTp_pos.le, Real.rpow_add hTp_pos]
          field_simp [(Real.rpow_pos_of_pos hTp_pos α⁻¹).ne',
            (Real.rpow_pos_of_pos hTp_pos δ).ne']
  let c_low : ℝ := (1 - η) * t₀ ^ (-α⁻¹) * tailQuantile μ t₀
  have hc_low_pos : 0 < c_low := mul_pos (mul_pos (sub_pos.mpr hlow.2.2.1)
    (Real.rpow_pos_of_pos ht₀_pos (-α⁻¹))) (tailQuantile_pos_of_hasLowerQuantileSpacing hrv hlow)
  let M_n : ℕ → ℝ := fun n ↦ tailQuantile μ (Real.exp 1 * (n : ℝ) * Real.log n)
  let C' : ℝ := C_p * Real.exp (α⁻¹ + δ) / c_low ^ 2
  have h_log_rpow_zero :
      Tendsto (fun n : ℕ ↦ (Real.log n) ^ (1 + α⁻¹ + δ) / (n : ℝ) ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (1 + α⁻¹ + δ) hδ).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hlog1_ev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hprod_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log n) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_det_zero : Tendsto (fun n ↦ (k n : ℝ) * Real.log n * M_n n /
      (tailQuantile μ ((n : ℝ) / (k n : ℝ))) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using h_log_rpow_zero.const_mul C')
    · filter_upwards [htn_top.eventually hrv.2.eventually_pos, hlog1_ev,
        hprod_top.eventually_ge_atTop (max T_p 2)] with n hUn hlog1 hprod
      dsimp only [Function.comp_apply] at hlog1 hprod
      have hMn_nn : 0 ≤ M_n n := by
        dsimp only [M_n]
        have harg : T_p ≤ Real.exp 1 * (n : ℝ) * Real.log n := by
          have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          have htp : T_p ≤ (n : ℝ) * Real.log n := (le_max_left _ _).trans hprod
          nlinarith [htp, hTp_pos]
        exact (hU_pos_Tp _ harg).le
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hMn_nn)
        (sq_nonneg _)
    · filter_upwards [hk_top.eventually_ge_atTop 1, eventually_k_lt_n_of_log_rate hα hk_log,
        hlog1_ev, htn_top.eventually_ge_atTop t₀,
        hk_rate.eventually (gt_mem_nhds zero_lt_one),
        hprod_top.eventually_ge_atTop T_p] with n hk1 hkn hlog1 htn_t₀ hk_lt1 hnlog_Tp
      dsimp only [Function.comp_apply] at hlog1 hnlog_Tp
      have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log n := zero_lt_one.trans_le hlog1
      have harg_ge : T_p ≤ Real.exp 1 * (n : ℝ) * Real.log n := by
        have h1e : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have : (n : ℝ) * Real.log n ≤ Real.exp 1 * ((n : ℝ) * Real.log n) :=
          le_mul_of_one_le_left (mul_nonneg hn_pos.le hlog_pos.le) h1e
        linarith
      have hMn_le : M_n n ≤ C_p * Real.exp (α⁻¹ + δ) * ((n : ℝ) * Real.log n) ^ (α⁻¹ + δ) := by
        refine (hU_hi _ harg_ge).trans_eq ?_
        rw [mul_assoc (Real.exp 1), Real.mul_rpow (Real.exp_pos 1).le (by positivity),
          ← Real.exp_mul, one_mul]; ring
      have hU_ge : c_low * ((n : ℝ) / (k n : ℝ)) ^ α⁻¹ ≤ tailQuantile μ ((n : ℝ) / (k n : ℝ)) :=
        coeff_rpow_le_tailQuantile_of_hasLowerQuantileSpacing hrv hlow htn_t₀
      have hU_ge_sq : c_low ^ 2 * ((n : ℝ) / (k n : ℝ)) ^ (2 * α⁻¹) ≤
          (tailQuantile μ ((n : ℝ) / (k n : ℝ))) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hU_ge 2
        rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) / (k n : ℝ)) ^ α⁻¹) 2,
          ← Real.rpow_mul (by positivity)] at h1
        simpa [mul_comm α⁻¹ 2] using h1
      have hk_rpow_le : (k n : ℝ) ≤ (n : ℝ) ^ ((4 * α + 1)⁻¹) := by
        have h1 := (div_le_one (Real.rpow_pos_of_pos hn_pos (4 * α + 1)⁻¹)).mp hk_lt1.le
        exact (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (Real.one_le_rpow hlog1 hα.le)).trans h1
      have hk_pow_le : (k n : ℝ) ^ (1 + 2 * α⁻¹) ≤
          (n : ℝ) ^ ((1 + 2 * α⁻¹) * (4 * α + 1)⁻¹) := by
        calc (k n : ℝ) ^ (1 + 2 * α⁻¹)
            ≤ ((n : ℝ) ^ ((4 * α + 1)⁻¹)) ^ (1 + 2 * α⁻¹) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hk_rpow_le (by positivity)
          _ = (n : ℝ) ^ ((1 + 2 * α⁻¹) * (4 * α + 1)⁻¹) := by
              rw [← Real.rpow_mul hn_pos.le, mul_comm]
      have hexp_eq : α⁻¹ - δ - (1 + 2 * α⁻¹) * (4 * α + 1)⁻¹ = δ := by
        dsimp only [δ]; field_simp [hα.ne', (by linarith : 4 * α + 1 ≠ 0)]; ring
      have h_alg : ((k n : ℝ) * Real.log n * ((n : ℝ) * Real.log n) ^ (α⁻¹ + δ)) /
            ((n : ℝ) / (k n : ℝ)) ^ (2 * α⁻¹) =
          (k n : ℝ) ^ (1 + 2 * α⁻¹) * (Real.log n) ^ (1 + α⁻¹ + δ) / (n : ℝ) ^ (α⁻¹ - δ) := by
        rw [Real.mul_rpow hn_pos.le hlog_pos.le, Real.div_rpow hn_pos.le hk_pos.le,
          Real.rpow_add hk_pos 1 (2 * α⁻¹), Real.rpow_one,
          Real.rpow_add hlog_pos (1 + α⁻¹) δ, Real.rpow_add hlog_pos 1 α⁻¹, Real.rpow_one,
          Real.rpow_add hlog_pos α⁻¹ δ, Real.rpow_add hn_pos α⁻¹ δ,
          Real.rpow_sub hn_pos α⁻¹ δ, show (2 * α⁻¹ : ℝ) = α⁻¹ + α⁻¹ from two_mul α⁻¹,
          Real.rpow_add hn_pos α⁻¹ α⁻¹]
        field_simp [hn_pos.ne', hk_pos.ne', hlog_pos.ne',
          (Real.rpow_pos_of_pos hn_pos α⁻¹).ne',
          (Real.rpow_pos_of_pos hn_pos δ).ne',
          (Real.rpow_pos_of_pos hk_pos (α⁻¹ + α⁻¹)).ne',
          (Real.rpow_pos_of_pos hlog_pos α⁻¹).ne',
          (Real.rpow_pos_of_pos hlog_pos δ).ne']
      have h_n_split : (n : ℝ) ^ (α⁻¹ - δ) =
          (n : ℝ) ^ ((1 + 2 * α⁻¹) * (4 * α + 1)⁻¹) * (n : ℝ) ^ δ := by
        rw [← Real.rpow_add hn_pos]; congr 1; linarith [hexp_eq]
      calc (k n : ℝ) * Real.log n * M_n n / (tailQuantile μ ((n : ℝ) / (k n : ℝ))) ^ 2
          ≤ ((k n : ℝ) * Real.log n * (C_p * Real.exp (α⁻¹ + δ) *
                ((n : ℝ) * Real.log n) ^ (α⁻¹ + δ))) /
              (c_low ^ 2 * ((n : ℝ) / (k n : ℝ)) ^ (2 * α⁻¹)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hMn_le (by positivity))
              (by positivity) hU_ge_sq
        _ = C' * (((k n : ℝ) * Real.log n * ((n : ℝ) * Real.log n) ^ (α⁻¹ + δ)) /
              ((n : ℝ) / (k n : ℝ)) ^ (2 * α⁻¹)) := by
            dsimp only [C']; rw [div_mul_div_comm]; ring
        _ = C' * ((k n : ℝ) ^ (1 + 2 * α⁻¹) * (Real.log n) ^ (1 + α⁻¹ + δ) /
              (n : ℝ) ^ (α⁻¹ - δ)) := by rw [h_alg]
        _ ≤ C' * ((n : ℝ) ^ ((1 + 2 * α⁻¹) * (4 * α + 1)⁻¹) * (Real.log n) ^ (1 + α⁻¹ + δ) /
              ((n : ℝ) ^ ((1 + 2 * α⁻¹) * (4 * α + 1)⁻¹) * (n : ℝ) ^ δ)) := by
            rw [h_n_split]; gcongr
        _ = C' * ((Real.log n) ^ (1 + α⁻¹ + δ) / (n : ℝ) ^ δ) := by
            congr 1; field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
  have h_loglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_tail_zero : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(1 / 4 : ℝ) *
      Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (by norm_num : -(1 / 4 : ℝ) < 0) h_loglog_top)).const_mul 2
    rw [mul_zero] at h1
    exact h1.congr fun _ ↦ rfl
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_tail_zero
  filter_upwards [eventually_ge_atTop 3, hlog1_ev,
    h_loglog_top.eventually_gt_atTop (Real.pi ^ 2 / 3),
    htn_top.eventually hrv.2.eventually_pos, hprod_top.eventually_ge_atTop T_p,
    h_det_zero.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with
    n hn3 hlog1 hloglog_pi hUn_pos hnlog_Tp h_det_lt
  dsimp only [Function.comp_apply] at hlog1 hnlog_Tp
  have hn_pos : 0 < n := by omega
  have hlog_pos : 0 < Real.log n := zero_lt_one.trans_le hlog1
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hMn_pos : 0 < M_n n := by
    refine hU_pos_Tp _ ?_
    have h1e : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have : (n : ℝ) * Real.log n ≤ Real.exp 1 * ((n : ℝ) * Real.log n) :=
      le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le) h1e
    linarith
  have hS_le : (∑ j ∈ Finset.Icc i₀.val (n - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) +
      Real.log (Real.log n) ≤ Real.log (Real.exp 1 * (n : ℝ) * Real.log n) := by
    have hlog_eq : 1 + Real.log n + Real.log (Real.log n) =
        Real.log (Real.exp 1 * (n : ℝ) * Real.log n) := by
      rw [Real.log_mul (by positivity) hlog_pos.ne', Real.log_mul (Real.exp_pos 1).ne'
        (by positivity : (n : ℝ) ≠ 0), Real.log_exp]
    linarith [sum_Icc_zero_inv_le_one_add_log (by omega : 1 ≤ n)]
  have hS_pos : 1 < Real.exp ((∑ j ∈ Finset.Icc i₀.val (n - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) +
      Real.log (Real.log n)) := by
    rw [Real.one_lt_exp_iff]
    have h1 : 0 ≤ ∑ j ∈ Finset.Icc i₀.val (n - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hll : 0 < Real.log (Real.log n) := lt_trans (by positivity) hloglog_pi
    linarith
  have hexp_le_arg : Real.exp ((∑ j ∈ Finset.Icc i₀.val (n - 1),
      (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) + Real.log (Real.log n)) ≤
      Real.exp 1 * (n : ℝ) * Real.log n :=
    (Real.exp_le_exp.mpr hS_le).trans_eq (Real.exp_log (by positivity))
  have h_mon : tailQuantile μ (Real.exp ((∑ j ∈ Finset.Icc i₀.val (n - 1),
      (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) + Real.log (Real.log n))) ≤ M_n n :=
    tailQuantile_monotoneOn μ hS_pos (hS_pos.trans_le hexp_le_arg) hexp_le_arg
  have hsub : {w : Fin n → ℝ | ∀ hn : 0 < n, ε ≤ Real.sqrt ((k n : ℝ) * Real.log n *
        decreasingOrderStat n w ⟨0, hn⟩) / tailQuantile μ ((n : ℝ) / (k n : ℝ))} ⊆
      {w | tailQuantile μ (Real.exp ((∑ j ∈ Finset.Icc i₀.val (n - 1),
        (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) + Real.log (Real.log n))) <
        decreasingOrderStat n w i₀} := fun w hw ↦ by
    have hw' := hw hn_pos
    simp only [mem_ofPred_eq] at hw' ⊢
    by_contra! hle
    have hW_le : decreasingOrderStat n w i₀ ≤ M_n n := hle.trans h_mon
    have hsqrt_le : Real.sqrt ((k n : ℝ) * Real.log n * decreasingOrderStat n w i₀) ≤
        Real.sqrt ((k n : ℝ) * Real.log n * M_n n) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hW_le (by positivity))
    have hsq_lt : Real.sqrt ((k n : ℝ) * Real.log n * M_n n) /
        tailQuantile μ ((n : ℝ) / (k n : ℝ)) < ε := by
      have hsq : (Real.sqrt ((k n : ℝ) * Real.log n * M_n n) /
          tailQuantile μ ((n : ℝ) / (k n : ℝ))) ^ 2 < ε ^ 2 := by
        rw [div_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le)
          hMn_pos.le)]
        exact h_det_lt
      exact (lt_of_pow_lt_pow_left₀ 2 hε.le hsq)
    linarith [div_le_div_of_nonneg_right hsqrt_le hUn_pos.le]
  have hthr := (two_mul_idx_mul_sum_inv_sq_le_pi_sq_div_three n i₀).trans_lt hloglog_pi
  refine ((measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
    (lem_bounds_upper hpos hcont n i₀ hthr)).trans ?_
  dsimp only [i₀]; norm_num

end PwmApproxHelpers

section PwmApprox

private lemma lem_pwm_approx_of_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα2 : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (κ : ∀ n, Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ)) [∀ n, IsMarkovKernel (κ n)]
    (hjoint : Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ∀ i : Fin n, i.val < k n →
        decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i = (adjDegree n p.2 i : ℝ) ∧
        |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
          Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) ∧
        5 * Real.log n < decreasingOrderStat n p.1 i ∧
        ∀ hi : i.val + 1 < n,
          2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
            decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩})
      atTop (𝓝 1)) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |pwmMomentSeq n q (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
          pwmMomentSeq n q (k n) p.1 /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|}) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hα hk_rate
  have hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hk_log
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      1] with n hlog1
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hlog1 hα.le)) (Nat.cast_nonneg _)
  have htn_top := tendsto_div_atTop_of_div_tendsto_zero hk_top hkn_zero
  let P (n : ℕ) : Measure ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
    (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n
  let Good (n : ℕ) : Set ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
    {p | ∀ i : Fin n, i.val < k n →
      decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i = (adjDegree n p.2 i : ℝ) ∧
      |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) ∧
      5 * Real.log n < decreasingOrderStat n p.1 i ∧
      ∀ hi : i.val + 1 < n,
        2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
          decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩}
  have hGood_meas (n : ℕ) : MeasurableSet (Good n) := by
    have hadj (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        (adjDegree n p.2 i : ℝ)) := by
      have hm : Measurable (fun a : UpperTriIdx n → ℕ ↦ adjDegree n a i) := by
        simp_rw [adjDegree_apply]; exact Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
      exact measurable_from_top.comp (hm.comp measurable_snd)
    have hdeg_ord (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i) :=
      (measurable_decreasingOrderStat n i).comp (measurable_pi_iff.mpr fun j ↦ hadj j)
    have hW (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        decreasingOrderStat n p.1 i) :=
      (measurable_decreasingOrderStat n i).comp measurable_fst
    rw [show Good n = ⋂ i : Fin n, ⋂ (_ : i.val < k n),
        ({p | decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i =
            (adjDegree n p.2 i : ℝ)} ∩
         {p | |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
            Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)} ∩
         {p | 5 * Real.log n < decreasingOrderStat n p.1 i} ∩
         ⋂ hi : i.val + 1 < n, {p | 2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
            decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩}) by
      ext p; simp [Good, and_assoc]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (((measurableSet_eq_fun (hdeg_ord i) (hadj i)).inter
        (measurableSet_lt (continuous_abs.measurable.comp ((hadj i).sub (hW i)))
          ((measurable_const.mul (hW i)).sqrt))).inter
        (measurableSet_lt measurable_const (hW i))).inter
        (MeasurableSet.iInter fun hi ↦ measurableSet_lt
          (((measurable_const.mul (hW i)).sqrt).const_mul 2) ((hW i).sub (hW ⟨i.val + 1, hi⟩)))
  have hGood_compl : Tendsto (fun n ↦ (P n).real (Good n)ᶜ) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hjoint
    rw [sub_self] at h
    exact h.congr fun n ↦ (probReal_compl_eq_one_sub (hGood_meas n)).symm
  let c_bd : ℝ := ε / (2 * α * Real.sqrt 5)
  have hc_bd_pos : 0 < c_bd := by positivity
  let MaxBad (n : ℕ) : Set (Fin n → ℝ) :=
    {w | ∀ hn : 0 < n, c_bd ≤ Real.sqrt ((k n : ℝ) * Real.log n *
      decreasingOrderStat n w ⟨0, hn⟩) / tailQuantile μ ((n : ℝ) / (k n : ℝ))}
  have hMaxBad_meas (n : ℕ) : MeasurableSet (MaxBad n) :=
    (show MaxBad n = ⋂ hn : 0 < n, {w | c_bd ≤ Real.sqrt ((k n : ℝ) * Real.log n *
        decreasingOrderStat n w ⟨0, hn⟩) / tailQuantile μ ((n : ℝ) / (k n : ℝ))} by
      ext; simp [MaxBad]) ▸ MeasurableSet.iInter fun hn ↦
      measurableSet_le measurable_const (((measurable_const.mul
        (measurable_decreasingOrderStat n ⟨0, hn⟩)).sqrt).div_const _)
  have hMax_zero : Tendsto (fun n ↦ (P n).real (Prod.fst ⁻¹' MaxBad n)) atTop (𝓝 0) :=
    (tendsto_prob_sqrt_mul_log_mul_max_div_tailQuantile_zero hpos hcont hα2 hrv hlow hk_top hk_rate
      hc_bd_pos).congr fun n ↦ by
      dsimp only [P]
      have hfst : ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real (Prod.fst ⁻¹' MaxBad n) =
          (Measure.pi fun _ : Fin n ↦ μ).real (MaxBad n) := by
        rw [measureReal_def, ← Measure.fst_apply (hMaxBad_meas n), Measure.fst_compProd,
          measureReal_def]
      exact hfst.symm
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hGood_compl.add hMax_zero)
  filter_upwards [eventually_ge_atTop 2, hk_top.eventually_ge_atTop 2,
    eventually_k_lt_n_of_log_rate hα hk_log,
    htn_top.eventually hrv.2.eventually_pos] with n hn2 hk2 hkn hUn_pos
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ha_pos : 0 < α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)) :=
    mul_pos (inv_pos.mpr hα) hUn_pos
  have hsub : {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ε ≤ Real.sqrt (k n : ℝ) *
        |pwmMomentSeq n q (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
          pwmMomentSeq n q (k n) p.1 /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|} ⊆
      (Good n)ᶜ ∪ Prod.fst ⁻¹' MaxBad n := fun p hp ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_preimage] at hnot
    obtain ⟨hp_good, hp_max⟩ := hnot
    have hmax_lt : Real.sqrt ((k n : ℝ) * Real.log n *
        decreasingOrderStat n p.1 ⟨0, hn_pos⟩) / tailQuantile μ ((n : ℝ) / (k n : ℝ)) < c_bd := by
      by_contra! hge
      exact hp_max fun _ ↦ hge
    have hpair : 1 < k n ∧ k n ≤ n := ⟨hk2, hkn.le⟩
    let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n p.2 j : ℝ)
    let W0 := decreasingOrderStat n p.1 ⟨0, hn_pos⟩
    have hm_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW_err : ∀ i : Fin n, i.val < k n →
        |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
          Real.sqrt (5 * Real.log n * W0) := fun i hi ↦
      (hp_good i hi).2.1.trans_le (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (decreasingOrderStat_antitone n p.1 (Fin.zero_le i)) (by positivity)))
    have hdiff_eq : pwmMomentSeq n q (k n) Dvec - pwmMomentSeq n q (k n) p.1 =
        ((k n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k n - 1),
          (((i.val + 1 : ℕ) : ℝ) / ((k n - 1 : ℕ) : ℝ)) ^ (q - 1) *
            (((adjDegree n p.2 ⟨i.val, by omega⟩ : ℝ) -
                decreasingOrderStat n p.1 ⟨i.val, by omega⟩) -
              ((adjDegree n p.2 ⟨k n - 1, by omega⟩ : ℝ) -
                decreasingOrderStat n p.1 ⟨k n - 1, by omega⟩)) := by
      rw [pwmMomentSeq_eq_ite, pwmMomentSeq_eq_ite, dite_eq_left hpair, dite_eq_left hpair,
        ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hp_good ⟨i.val, by omega⟩ (by simp; omega)).1,
        (hp_good ⟨k n - 1, by omega⟩ (by simp; omega)).1]
      ring
    have hdiff_bd : |pwmMomentSeq n q (k n) Dvec - pwmMomentSeq n q (k n) p.1| ≤
        2 * Real.sqrt (5 * Real.log n * W0) := by
      rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      have hsum_bd : |∑ i : Fin (k n - 1),
          (((i.val + 1 : ℕ) : ℝ) / ((k n - 1 : ℕ) : ℝ)) ^ (q - 1) *
            (((adjDegree n p.2 ⟨i.val, by omega⟩ : ℝ) -
                decreasingOrderStat n p.1 ⟨i.val, by omega⟩) -
              ((adjDegree n p.2 ⟨k n - 1, by omega⟩ : ℝ) -
                decreasingOrderStat n p.1 ⟨k n - 1, by omega⟩))| ≤
          ((k n - 1 : ℕ) : ℝ) * (2 * Real.sqrt (5 * Real.log n * W0)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
        rw [abs_mul]
        have hc_le1 : |(((i.val + 1 : ℕ) : ℝ) / ((k n - 1 : ℕ) : ℝ)) ^ (q - 1)| ≤ 1 := by
          rw [abs_of_nonneg (by positivity)]
          exact pow_le_one₀ (by positivity)
            ((div_le_one hm_pos).mpr (by exact_mod_cast (by omega : i.val + 1 ≤ k n - 1)))
        have herr_le : |((adjDegree n p.2 ⟨i.val, by omega⟩ : ℝ) -
              decreasingOrderStat n p.1 ⟨i.val, by omega⟩) -
            ((adjDegree n p.2 ⟨k n - 1, by omega⟩ : ℝ) -
              decreasingOrderStat n p.1 ⟨k n - 1, by omega⟩)| ≤
            2 * Real.sqrt (5 * Real.log n * W0) := by
          refine (abs_sub _ _).trans ?_
          linarith [hW_err ⟨i.val, by omega⟩ (by simp; omega),
            hW_err ⟨k n - 1, by omega⟩ (by simp; omega)]
        exact (mul_le_mul hc_le1 herr_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hm_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hm_pos.ne' _)
    have h_div_lt : Real.sqrt (k n : ℝ) * (2 * Real.sqrt (5 * Real.log n * W0)) /
        (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) < ε := by
      have hW0_nn : 0 ≤ W0 :=
        (mul_nonneg (by norm_num) hlog_nn).trans
          (hp_good ⟨0, hn_pos⟩ (by simp; omega)).2.2.1.le
      have h_id : Real.sqrt (k n : ℝ) * (2 * Real.sqrt (5 * Real.log n * W0)) /
          (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) =
          (2 * α * Real.sqrt 5) * (Real.sqrt ((k n : ℝ) * Real.log n * W0) /
            tailQuantile μ ((n : ℝ) / (k n : ℝ))) := by
        rw [show (k n : ℝ) * Real.log n * W0 = (k n : ℝ) * (Real.log n * W0) by ring,
          Real.sqrt_mul (Nat.cast_nonneg _), show 5 * Real.log n * W0 = 5 * (Real.log n * W0) by
            ring, Real.sqrt_mul (by norm_num)]
        field_simp [hα.ne', hUn_pos.ne']
      rw [h_id]
      have hmul := mul_lt_mul_of_pos_left hmax_lt (by positivity : 0 < 2 * α * Real.sqrt 5)
      dsimp only [c_bd] at hmul
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul
    have hp' : ε ≤ Real.sqrt (k n : ℝ) *
        |pwmMomentSeq n q (k n) Dvec / (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
          pwmMomentSeq n q (k n) p.1 / (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))| := hp
    rw [← sub_div, abs_div, abs_of_pos ha_pos, ← mul_div_assoc] at hp'
    linarith [div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff_bd (Real.sqrt_nonneg (k n : ℝ))) ha_pos.le]
  exact (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans (measureReal_union_le _ _)

/-- **Lemma 14 (Norros-Reittu, `\label{lem:pwm_approx}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, for any `q : ℕ`,
`√(k(n)) |I^{(q)}_D(n) / a(n / k(n)) - I^{(q)}_W(n) / a(n / k(n))| →p 0`. -/
theorem lem_pwm_approx_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |pwmMomentSeq n q (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
          pwmMomentSeq n q (k n) p.1 /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|}) atTop (𝓝 0) :=
  lem_pwm_approx_of_kernel hpos hcont hα hrv hlow hk_top hk_rate norrosReittuKernel
    (tendsto_aligned_and_deg_conc_norrosReittu hpos hcont hrv hlow hk_top hk_rate) q hε

/-- **Lemma 14 (Chung-Lu, `\label{lem:pwm_approx}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, for any `q : ℕ`,
`√(k(n)) |I^{(q)}_D(n) / a(n / k(n)) - I^{(q)}_W(n) / a(n / k(n))| →p 0`. -/
theorem lem_pwm_approx_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |pwmMomentSeq n q (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
          pwmMomentSeq n q (k n) p.1 /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|}) atTop (𝓝 0) :=
  lem_pwm_approx_of_kernel hpos hcont hα hrv hlow hk_top hk_rate chungLuKernel
    (tendsto_aligned_and_deg_conc_chungLu hpos hcont hα hrv hlow hk_top hk_rate) q hε

end PwmApprox

end Papers.arxiv_2410_22703
